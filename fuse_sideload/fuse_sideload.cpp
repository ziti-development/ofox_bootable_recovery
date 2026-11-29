/*
 * Copyright (C) 2014 The Android Open Source Project
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

// This module creates a special filesystem containing two files.
//
// "/sideload/package.zip" appears to be a normal file, but reading
// from it causes data to be fetched from the adb host.  We can use
// this to sideload packages over an adb connection without having to
// store the entire package in RAM on the device.
//
// Because we may not trust the adb host, this filesystem maintains
// the following invariant: each read of a given position returns the
// same data as the first read at that position.  That is, once a
// section of the file is read, future reads of that section return
// the same data.  (Otherwise, a malicious adb host process could
// return one set of bits when the package is read for signature
// verification, and then different bits for when the package is
// accessed by the installer.)  If the adb host returns something
// different than it did on the first read, the reader of the file
// will see their read fail with EINVAL.
//
// The other file, "/sideload/exit", is used to control the subprocess
// that creates this filesystem.  Calling stat() on the exit file
// causes the filesystem to be unmounted and the adb process on the
// device shut down.
//
// Note that only the minimal set of file operations needed for these
// two files is implemented.  In particular, you can't opendir() or
// readdir() on the "/sideload" directory; ls on it won't work.

#include "fuse_sideload.h"

#include <errno.h>
#include <fcntl.h>
#include <limits.h>  // PATH_MAX
#include <linux/fuse.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mount.h>
#include <sys/param.h>  // MIN
#include <sys/stat.h>
#include <sys/uio.h>
#include <unistd.h>

#include <algorithm>
#include <array>
#include <condition_variable>
#include <mutex>
#include <string>
#include <thread>
#include <unordered_map>
#include <vector>

#include <android-base/stringprintf.h>
#include <android-base/unique_fd.h>
#include <openssl/sha.h>

static constexpr uint64_t PACKAGE_FILE_ID = FUSE_ROOT_ID + 1;
static constexpr uint64_t EXIT_FLAG_ID = FUSE_ROOT_ID + 2;

static constexpr int NO_STATUS = 1;
static constexpr int NO_STATUS_EXIT = 2;

// Cache up to 16 MiB of sideload blocks in RAM and prefetch sequentially ahead
// over USB so decompression/flashing overlaps with USB transfer.
static constexpr size_t kTargetCacheBytes = 16 * 1024 * 1024;
static constexpr size_t kMinCacheSlots = 16;
static constexpr size_t kMaxCacheSlots = 256;
static constexpr uint32_t kPrefetchWindow = 16;

using SHA256Digest = std::array<uint8_t, SHA256_DIGEST_LENGTH>;

struct CacheSlot {
  uint32_t block = UINT32_MAX;
  uint64_t last_used = 0;
  bool valid = false;
};

struct fuse_data {
  android::base::unique_fd ffd;  // file descriptor for the fuse socket

  FuseDataProvider* provider = nullptr;  // Provider of the source data.

  uint64_t file_size = 0;  // bytes

  uint32_t block_size = 0;   // block size that the adb host is using to send the file to us
  uint32_t file_blocks = 0;  // file size in block_size blocks

  uid_t uid = 0;
  gid_t gid = 0;

  std::vector<SHA256Digest>
      hashes;  // SHA-256 hash of each block (all zeros if block hasn't been read yet)

  // Multi-block LRU cache + dedicated USB prefetch I/O thread
  size_t cache_slots = 0;
  std::vector<uint8_t> cache_storage;
  std::vector<CacheSlot> slots;
  std::unordered_map<uint32_t, size_t> block_to_slot;
  uint64_t lru_clock = 0;

  std::vector<uint8_t> reply_buf;  // staging buffer for handle_read (main thread only)

  std::mutex mu;
  std::condition_variable io_cv;
  std::condition_variable reply_cv;
  bool stop_io = false;
  bool has_demand = false;
  uint32_t demand_block = 0;
  int demand_error = 0;
  bool demand_done = false;
  uint32_t prefetch_anchor = 0;
  bool prefetch_enabled = false;
  std::thread io_thread;
};

static void fuse_reply(const fuse_data* fd, uint64_t unique, const void* data, size_t len) {
  fuse_out_header hdr;
  hdr.len = len + sizeof(hdr);
  hdr.error = 0;
  hdr.unique = unique;

  struct iovec vec[2];
  vec[0].iov_base = &hdr;
  vec[0].iov_len = sizeof(hdr);
  vec[1].iov_base = const_cast<void*>(data);
  vec[1].iov_len = len;

  int res = writev(fd->ffd, vec, 2);
  if (res == -1) {
    printf("*** REPLY FAILED *** %s\n", strerror(errno));
  }
}

static int handle_init(void* data, fuse_data* fd, const fuse_in_header* hdr) {
  const fuse_init_in* req = static_cast<const fuse_init_in*>(data);

  // Kernel 2.6.16 is the first stable kernel with struct fuse_init_out defined (fuse version 7.6).
  // The structure is the same from 7.6 through 7.22. Beginning with 7.23, the structure increased
  // in size and added new parameters.
  if (req->major != FUSE_KERNEL_VERSION || req->minor < 6) {
    printf("Fuse kernel version mismatch: Kernel version %d.%d, Expected at least %d.6", req->major,
           req->minor, FUSE_KERNEL_VERSION);
    return -1;
  }

  fuse_init_out out;
  out.minor = MIN(req->minor, FUSE_KERNEL_MINOR_VERSION);
  size_t fuse_struct_size = sizeof(out);
#if defined(FUSE_COMPAT_22_INIT_OUT_SIZE)
  /* FUSE_KERNEL_VERSION >= 23. */

  // If the kernel only works on minor revs older than or equal to 22, then use the older structure
  // size since this code only uses the 7.22 version of the structure.
  if (req->minor <= 22) {
    fuse_struct_size = FUSE_COMPAT_22_INIT_OUT_SIZE;
  }
#endif

  out.major = FUSE_KERNEL_VERSION;
  out.max_readahead = req->max_readahead;
  out.flags = 0;
  out.max_background = 32;
  out.congestion_threshold = 32;
  out.max_write = 4096;
  fuse_reply(fd, hdr->unique, &out, fuse_struct_size);

  return NO_STATUS;
}

static void fill_attr(fuse_attr* attr, const fuse_data* fd, uint64_t nodeid, uint64_t size,
                      uint32_t mode) {
  *attr = {};
  attr->nlink = 1;
  attr->uid = fd->uid;
  attr->gid = fd->gid;
  attr->blksize = 4096;

  attr->ino = nodeid;
  attr->size = size;
  attr->blocks = (size == 0) ? 0 : (((size - 1) / attr->blksize) + 1);
  attr->mode = mode;
}

static int handle_getattr(void* /* data */, const fuse_data* fd, const fuse_in_header* hdr) {
  fuse_attr_out out = {};
  out.attr_valid = 10;

  if (hdr->nodeid == FUSE_ROOT_ID) {
    fill_attr(&(out.attr), fd, hdr->nodeid, 4096, S_IFDIR | 0555);
  } else if (hdr->nodeid == PACKAGE_FILE_ID) {
    fill_attr(&(out.attr), fd, PACKAGE_FILE_ID, fd->file_size, S_IFREG | 0444);
  } else if (hdr->nodeid == EXIT_FLAG_ID) {
    fill_attr(&(out.attr), fd, EXIT_FLAG_ID, 0, S_IFREG | 0);
  } else {
    return -ENOENT;
  }

  fuse_reply(fd, hdr->unique, &out, sizeof(out));
  return (hdr->nodeid == EXIT_FLAG_ID) ? NO_STATUS_EXIT : NO_STATUS;
}

static int handle_lookup(void* data, const fuse_data* fd, const fuse_in_header* hdr) {
  if (data == nullptr) return -ENOENT;

  fuse_entry_out out = {};
  out.entry_valid = 10;
  out.attr_valid = 10;

  std::string filename(static_cast<const char*>(data));
  if (filename == FUSE_SIDELOAD_HOST_FILENAME) {
    out.nodeid = PACKAGE_FILE_ID;
    out.generation = PACKAGE_FILE_ID;
    fill_attr(&(out.attr), fd, PACKAGE_FILE_ID, fd->file_size, S_IFREG | 0444);
  } else if (filename == FUSE_SIDELOAD_HOST_EXIT_FLAG) {
    out.nodeid = EXIT_FLAG_ID;
    out.generation = EXIT_FLAG_ID;
    fill_attr(&(out.attr), fd, EXIT_FLAG_ID, 0, S_IFREG | 0);
  } else {
    return -ENOENT;
  }

  fuse_reply(fd, hdr->unique, &out, sizeof(out));
  return (out.nodeid == EXIT_FLAG_ID) ? NO_STATUS_EXIT : NO_STATUS;
}

static int handle_open(void* /* data */, const fuse_data* fd, const fuse_in_header* hdr) {
  if (hdr->nodeid == EXIT_FLAG_ID) return -EPERM;
  if (hdr->nodeid != PACKAGE_FILE_ID) return -ENOENT;

  fuse_open_out out = {};
  out.fh = 10;  // an arbitrary number; we always use the same handle
  fuse_reply(fd, hdr->unique, &out, sizeof(out));
  return NO_STATUS;
}

static int handle_flush(void* /* data */, fuse_data* /* fd */, const fuse_in_header* /* hdr */) {
  return 0;
}

static int handle_release(void* /* data */, fuse_data* /* fd */, const fuse_in_header* /* hdr */) {
  return 0;
}

// Fetch a block from the host into |out_buf| and verify its SHA-256 invariant.
// Called exclusively by io_thread_main (single owner of fd->provider).
static int fetch_block_from_provider(fuse_data* fd, uint32_t block, uint8_t* out_buf) {
  if (block >= fd->file_blocks) {
    memset(out_buf, 0, fd->block_size);
    return 0;
  }

  uint32_t fetch_size = fd->block_size;
  if (static_cast<uint64_t>(block) * fd->block_size + fetch_size > fd->file_size) {
    fetch_size = fd->file_size - (static_cast<uint64_t>(block) * fd->block_size);
    memset(out_buf + fetch_size, 0, fd->block_size - fetch_size);
  }

  if (!fd->provider->ReadBlockAlignedData(out_buf, fetch_size, block)) {
    return -EIO;
  }

  // Verify the hash invariant: once a block is read, future reads must match.
  SHA256Digest hash;
  SHA256(out_buf, fd->block_size, hash.data());

  const SHA256Digest& blockhash = fd->hashes[block];
  if (hash == blockhash) {
    return 0;
  }

  for (uint8_t b : blockhash) {
    if (b != 0) {
      return -EIO;
    }
  }

  fd->hashes[block] = hash;
  return 0;
}

// Insert a freshly fetched block into the LRU cache. Caller must hold fd->mu.
static void insert_cache_block_locked(fuse_data* fd, uint32_t block, const uint8_t* data) {
  auto it = fd->block_to_slot.find(block);
  size_t slot_idx = 0;
  if (it != fd->block_to_slot.end()) {
    slot_idx = it->second;
  } else {
    // Find an unused slot or evict least-recently-used slot.
    uint64_t oldest = UINT64_MAX;
    for (size_t i = 0; i < fd->cache_slots; ++i) {
      if (!fd->slots[i].valid) {
        slot_idx = i;
        break;
      }
      if (fd->slots[i].last_used < oldest) {
        oldest = fd->slots[i].last_used;
        slot_idx = i;
      }
    }
    if (fd->slots[slot_idx].valid) {
      fd->block_to_slot.erase(fd->slots[slot_idx].block);
    }
    fd->slots[slot_idx].block = block;
    fd->slots[slot_idx].valid = true;
    fd->block_to_slot[block] = slot_idx;
  }

  memcpy(fd->cache_storage.data() + slot_idx * fd->block_size, data, fd->block_size);
  fd->slots[slot_idx].last_used = ++fd->lru_clock;
}

static void io_thread_main(fuse_data* fd) {
  std::vector<uint8_t> tmp_buf(fd->block_size);
  for (;;) {
    bool is_demand = false;
    uint32_t block_to_fetch = 0;

    {
      std::unique_lock<std::mutex> lock(fd->mu);
      fd->io_cv.wait(lock, [fd]() {
        if (fd->stop_io || fd->has_demand) return true;
        if (fd->prefetch_enabled) {
          uint32_t limit = std::min<uint32_t>(fd->file_blocks,
                                              fd->prefetch_anchor + kPrefetchWindow);
          for (uint32_t b = fd->prefetch_anchor; b < limit; ++b) {
            if (fd->block_to_slot.find(b) == fd->block_to_slot.end()) {
              return true;
            }
          }
        }
        return false;
      });

      if (fd->stop_io) {
        return;
      }

      if (fd->has_demand) {
        is_demand = true;
        block_to_fetch = fd->demand_block;
        // If another prefetch already loaded it, complete immediately.
        if (fd->block_to_slot.find(block_to_fetch) != fd->block_to_slot.end()) {
          fd->demand_error = 0;
          fd->has_demand = false;
          fd->demand_done = true;
          fd->reply_cv.notify_one();
          continue;
        }
      } else if (fd->prefetch_enabled) {
        uint32_t limit = std::min<uint32_t>(fd->file_blocks,
                                            fd->prefetch_anchor + kPrefetchWindow);
        bool found = false;
        for (uint32_t b = fd->prefetch_anchor; b < limit; ++b) {
          if (fd->block_to_slot.find(b) == fd->block_to_slot.end()) {
            block_to_fetch = b;
            found = true;
            break;
          }
        }
        if (!found) continue;
      } else {
        continue;
      }
    }

    int err = fetch_block_from_provider(fd, block_to_fetch, tmp_buf.data());

    {
      std::lock_guard<std::mutex> lock(fd->mu);
      if (err == 0 && block_to_fetch < fd->file_blocks) {
        insert_cache_block_locked(fd, block_to_fetch, tmp_buf.data());
      } else if (err != 0 && !is_demand) {
        // Pause prefetch on transient/EOF error until next demand read.
        fd->prefetch_enabled = false;
      }
      if (is_demand) {
        fd->demand_error = err;
        fd->has_demand = false;
        fd->demand_done = true;
        fd->reply_cv.notify_one();
      }
    }
  }
}

// Copy [block_offset, block_offset + copy_len) from |block| into |dst|.
static int read_cached_block(fuse_data* fd, uint32_t block, uint32_t block_offset,
                             uint32_t copy_len, uint8_t* dst) {
  if (block >= fd->file_blocks) {
    memset(dst, 0, copy_len);
    return 0;
  }

  std::unique_lock<std::mutex> lock(fd->mu);
  auto it = fd->block_to_slot.find(block);
  if (it == fd->block_to_slot.end()) {
    fd->demand_block = block;
    fd->demand_error = 0;
    fd->demand_done = false;
    fd->has_demand = true;
    fd->io_cv.notify_one();
    fd->reply_cv.wait(lock, [fd]() { return fd->demand_done || fd->stop_io; });
    if (fd->demand_error != 0) {
      return fd->demand_error;
    }
    it = fd->block_to_slot.find(block);
    if (it == fd->block_to_slot.end()) {
      return -EIO;
    }
  }

  size_t slot_idx = it->second;
  fd->slots[slot_idx].last_used = ++fd->lru_clock;
  memcpy(dst, fd->cache_storage.data() + slot_idx * fd->block_size + block_offset, copy_len);

  // Advance sequential prefetch anchor past the block just consumed.
  if (block + 1 < fd->file_blocks) {
    fd->prefetch_anchor = block + 1;
    fd->prefetch_enabled = true;
    fd->io_cv.notify_one();
  }
  return 0;
}

static int handle_read(void* data, fuse_data* fd, const fuse_in_header* hdr) {
  if (hdr->nodeid != PACKAGE_FILE_ID) return -ENOENT;

  const fuse_read_in* req = static_cast<const fuse_read_in*>(data);
  uint64_t offset = req->offset;
  uint32_t size = req->size;

  if (size > fd->reply_buf.size()) {
    fd->reply_buf.resize(size);
  }

  uint32_t block = offset / fd->block_size;
  uint32_t block_offset = offset - (static_cast<uint64_t>(block) * fd->block_size);

  if (size + block_offset <= fd->block_size) {
    int result = read_cached_block(fd, block, block_offset, size, fd->reply_buf.data());
    if (result != 0) return result;
  } else {
    uint32_t first_len = fd->block_size - block_offset;
    int result = read_cached_block(fd, block, block_offset, first_len, fd->reply_buf.data());
    if (result != 0) return result;

    uint32_t second_len = size - first_len;
    result = read_cached_block(fd, block + 1, 0, second_len, fd->reply_buf.data() + first_len);
    if (result != 0) return result;
  }

  fuse_out_header outhdr;
  outhdr.len = sizeof(outhdr) + size;
  outhdr.error = 0;
  outhdr.unique = hdr->unique;

  struct iovec vec[2];
  vec[0].iov_base = &outhdr;
  vec[0].iov_len = sizeof(outhdr);
  vec[1].iov_base = fd->reply_buf.data();
  vec[1].iov_len = size;

  if (writev(fd->ffd, vec, 2) == -1) {
    printf("*** READ REPLY FAILED: %s ***\n", strerror(errno));
  }
  return NO_STATUS;
}

int run_fuse_sideload(std::unique_ptr<FuseDataProvider>&& provider, const char* mount_point) {
  // If something's already mounted on our mountpoint, try to remove it. (Mostly in case of a
  // previous abnormal exit.)
  umount2(mount_point, MNT_FORCE);

  uint64_t file_size = provider->file_size();
  uint32_t block_size = provider->fuse_block_size();

  // fs/fuse/inode.c in kernel code uses the greater of 4096 and the passed-in max_read.
  if (block_size < 4096) {
    fprintf(stderr, "block size (%u) is too small\n", block_size);
    return -1;
  }
  if (block_size > (1 << 22)) {  // 4 MiB
    fprintf(stderr, "block size (%u) is too large\n", block_size);
    return -1;
  }

  fuse_data fd;
  fd.provider = provider.get();
  fd.file_size = file_size;
  fd.block_size = block_size;
  fd.file_blocks = (file_size == 0) ? 0 : (((file_size - 1) / block_size) + 1);

  int result;
  if (fd.file_blocks > (1 << 18)) {
    fprintf(stderr, "file has too many blocks (%u)\n", fd.file_blocks);
    result = -1;
    goto done;
  }

  // All hashes will be zero-initialized.
  fd.hashes.resize(fd.file_blocks);
  fd.uid = getuid();
  fd.gid = getgid();

  fd.cache_slots = std::clamp<size_t>(kTargetCacheBytes / block_size, kMinCacheSlots, kMaxCacheSlots);
  fd.cache_storage.resize(fd.cache_slots * block_size);
  fd.slots.resize(fd.cache_slots);
  fd.block_to_slot.reserve(fd.cache_slots * 2);
  fd.reply_buf.resize(block_size);

  fd.ffd.reset(open("/dev/fuse", O_RDWR));
  if (fd.ffd == -1) {
    perror("open /dev/fuse");
    result = -1;
    goto done;
  }

  {
    std::string opts = android::base::StringPrintf(
        "fd=%d,user_id=%d,group_id=%d,max_read=%u,allow_other,rootmode=040000", fd.ffd.get(),
        fd.uid, fd.gid, block_size);

    result = mount("/dev/fuse", mount_point, "fuse", MS_NOSUID | MS_NODEV | MS_RDONLY | MS_NOEXEC,
                   opts.c_str());
    if (result == -1) {
      perror("mount");
      goto done;
    }
  }

  fd.io_thread = std::thread(io_thread_main, &fd);

  uint8_t request_buffer[sizeof(fuse_in_header) + PATH_MAX * 8];
  for (;;) {
    ssize_t len = TEMP_FAILURE_RETRY(read(fd.ffd, request_buffer, sizeof(request_buffer)));
    if (len == -1) {
      perror("read request");
      if (errno == ENODEV) {
        result = -1;
        break;
      }
      continue;
    }

    if (static_cast<size_t>(len) < sizeof(fuse_in_header)) {
      fprintf(stderr, "request too short: len=%zd\n", len);
      continue;
    }

    fuse_in_header* hdr = reinterpret_cast<fuse_in_header*>(request_buffer);
    void* data = request_buffer + sizeof(fuse_in_header);

    result = -ENOSYS;

    switch (hdr->opcode) {
      case FUSE_INIT:
        result = handle_init(data, &fd, hdr);
        break;

      case FUSE_LOOKUP:
        result = handle_lookup(data, &fd, hdr);
        break;

      case FUSE_GETATTR:
        result = handle_getattr(data, &fd, hdr);
        break;

      case FUSE_OPEN:
        result = handle_open(data, &fd, hdr);
        break;

      case FUSE_READ:
        result = handle_read(data, &fd, hdr);
        break;

      case FUSE_FLUSH:
        result = handle_flush(data, &fd, hdr);
        break;

      case FUSE_RELEASE:
        result = handle_release(data, &fd, hdr);
        break;

      default:
        fprintf(stderr, "unknown fuse request opcode %d\n", hdr->opcode);
        break;
    }

    if (result == NO_STATUS_EXIT) {
      result = 0;
      break;
    }

    if (result != NO_STATUS) {
      fuse_out_header outhdr;
      outhdr.len = sizeof(outhdr);
      outhdr.error = result;
      outhdr.unique = hdr->unique;
      TEMP_FAILURE_RETRY(write(fd.ffd, &outhdr, sizeof(outhdr)));
    }
  }

done:
  if (fd.io_thread.joinable()) {
    {
      std::lock_guard<std::mutex> lock(fd.mu);
      fd.stop_io = true;
      fd.io_cv.notify_all();
      fd.reply_cv.notify_all();
    }
    fd.io_thread.join();
  }

  provider->Close();

  if (umount2(mount_point, MNT_DETACH) == -1) {
    fprintf(stderr, "fuse_sideload umount failed: %s\n", strerror(errno));
  }

  return result;
}
