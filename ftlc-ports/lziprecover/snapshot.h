#include <cstdlib>

static void *read_snapshot(void *, size_t size, int, int, int fd, off_t offset) {
    char *buf = (char *)std::malloc(size);
    if (!buf) return MAP_FAILED;
    for (size_t pos = 0; pos < size;) {
        ssize_t n = pread(fd, buf + pos, size - pos, offset + pos);
        if (n < 0 && errno == EINTR) continue;
        if (n <= 0) {
            int saved = n ? errno : EIO;
            std::free(buf);
            errno = saved;
            return MAP_FAILED;
        }
        pos += n;
    }
    return buf;
}

static void free_snapshot(void *buf, size_t) { std::free(buf); }
