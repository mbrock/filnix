#include <fcntl.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

unsigned long __ftlc_collect(void);

static int format(char *out, size_t n, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    __ftlc_collect();
    int len = vsnprintf(out, n, fmt, ap);
    va_end(ap);
    return len;
}

int main(int argc, char **argv) {
    char out[64], raw[3] = {'x', 'y', 'z'};
    switch (argc) {
    case 1: {
        const char *expected = "a   :xyz:0x2a:-1:1.25:%";
        int n = format(out, sizeof out, "%*s:%.*s:%#x:%hhd:%.2f:%%", -4, strdup("a"), 3, raw, 42, 255, 1.25);
        if (n != strlen(expected) || strcmp(out, expected)) return 1;
        if (format(out, 3, "%04u", 42) != 4 || strcmp(out, "00")) return 2;
        if (snprintf(out, sizeof out, "%.*s", argc, raw) != 1 || strcmp(out, "x")) return 6;
        if ((printf)("%s", out) != 1) return 7;
        if (snprintf(out, sizeof out, "[%5.3s]", raw) != 7 || strcmp(out, "[  xyz]")) return 3;
        int fd = open("var.tmp", O_CREAT | O_TRUNC | O_WRONLY, 0600);
        if (fd < 0 || write(fd, out, 7) != 7 || close(fd)) return 4;
        fd = open("var.tmp", O_RDONLY);
        if (fd < 0 || read(fd, out, 7) != 7 || close(fd) || remove("var.tmp")) return 5;
        return memcmp(out, "[  xyz]", 7);
    }
    case 2: return format(out, sizeof out, "%s", raw);
    case 3: return format(out, sizeof out, "%s", (unsigned long)raw);
    case 4: return format(out, sizeof out, "%d %d", 1);
    case 5: return format(out, sizeof out, "%d");
    case 6: return format(out, sizeof out, raw);
    case 7: return open(raw, O_RDONLY);
    case 8: return open("var.tmp", O_CREAT | O_WRONLY);
    case 9: perror(raw); return 1;
    default: return remove(raw);
    }
}
