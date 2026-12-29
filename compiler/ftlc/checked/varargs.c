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

// SQLite stores unrelated system calls in one table and casts back at use.
typedef void (*generic)(void);
typedef int (*formatter)(char *, size_t, const char *, ...);
typedef int (*fixed)(char *, size_t, const char *);
static int plain(char *out, size_t n, const char *s) { return n; }
static generic table[] = {(generic)format, (generic)plain};

int main(int argc, char **argv) {
    char out[64], raw[3] = {'x', 'y', 'z'};
    switch (argc) {
    case 1: {
        const char *expected = "a   :xyz:0x2a:-1:1.25:%";
        int n = ((formatter)table[0])(out, sizeof out, "%*s:%.*s:%#x:%hhd:%.2f:%%", -4, strdup("a"), 3, raw, 42, 255, 1.25);
        if (n != strlen(expected) || strcmp(out, expected)) return 1;
        if (((fixed)table[1])(out, 19, raw) != 19) return 15;
        if (format(out, 3, "%04u", 42) != 4 || strcmp(out, "00")) return 2;
        if (snprintf(out, sizeof out, "%.*s", argc, raw) != 1 || strcmp(out, "x")) return 6;
        if ((printf)("%s", out) != 1) return 7;
        if (snprintf(out, sizeof out, "[%5.3s]", raw) != 7 || strcmp(out, "[  xyz]")) return 3;
        int fd = open("var.tmp", O_CREAT | O_TRUNC | O_WRONLY, 0600);
        if (fd < 0 || write(fd, out, 7) != 7 || close(fd)) return 4;
        fd = open("var.tmp", O_RDONLY);
        if (fd < 0 || read(fd, out, 7) != 7 || close(fd) || remove("var.tmp")) return 5;
        if (memcmp(out, "[  xyz]", 7)) return 8;
        long value;
        unsigned int u;
        char last;
        if (sscanf(" -71, 99 skip abcd", "%ld, %u %*s %3s%c", &value, &u, out, &last) != 4) return 9;
        if (value != -71 || u != 99 || strcmp(out, "abc") || last != 'd') return 10;
        if (sscanf("", "%d", &n) != EOF || sscanf("!", "%d", &n) != 0) return 11;
        if (scanf("%d", &n) != 0 || getchar() != 'x') return 12;
        if (sscanf("52", "%*d %d", &n) != EOF) return 13;
        if (sscanf("0x1Fa3", "%5x%c", &u, &last) != 2 || u != 506 || last != '3') return 16;
        if (sscanf("-0x1a 27 0178", "%li %o %i%c", &value, &u, &n, &last) != 4 ||
            value != -26 || u != 23 || n != 15 || last != '8') return 17;
        return 0;
    }
    case 2: return format(out, sizeof out, "%s", raw);
    case 3: return format(out, sizeof out, "%s", (unsigned long)raw);
    case 4: return format(out, sizeof out, "%d %d", 1);
    case 5: return format(out, sizeof out, "%d");
    case 6: return format(out, sizeof out, raw);
    case 7: return open(raw, O_RDONLY);
    case 8: return open("var.tmp", O_CREAT | O_WRONLY);
    case 9: perror(raw); return 1;
    case 10: return remove(raw);
    case 11: return sscanf("abc", "%3s", raw);
    case 12: return sscanf("123", "%d", (int *)raw);
    case 13: return sscanf("x", "%c", (char *)"y");
    case 14: return sscanf(raw, "%s", out);
    case 15: return sscanf("x", "%c", (char *)(unsigned long)raw);
    case 17: return ((fixed)table[0])(out, sizeof out, "");
    case 18: return ((formatter)table[1])(out, sizeof out, "%d", 1);
    case 19: table[0](); return 16;
    default: {
        char *p = raw;
        // Writing the same address bits through a conversion clears the slot.
        snprintf(out, sizeof out, "%lu", (unsigned long)p);
        if (sscanf(out, "%lu", (unsigned long *)&p) != 1 || p != raw) return 14;
        return *p;
    }
    }
}
