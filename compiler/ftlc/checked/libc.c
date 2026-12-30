#include <byteswap.h>
#include <errno.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <wchar.h>

unsigned long __ftlc_collect(void);

__attribute__((noinline)) static void save(char *slot) {
    char *p = strdup("one::two");
    memcpy(slot, &p, sizeof p);
}

__attribute__((noinline)) static void parse_local(char **pair) {
    char text[] = "2kg";
    strtol(text, pair, 10);
}

int main(int argc, char **argv) {
    char *s = realloc(NULL, 4);
    memcpy(s, "cat", 4);
    char **pair = malloc(2 * sizeof *pair);
    if (pair[0] || pair[1]) return 6;
    char *values[] = {s, s + 1};
    memcpy(pair, values, sizeof values);
    char **old = pair;
    pair = realloc(pair, 32);
    if (!pair || realloc(pair, (size_t)-1)) return 1;
    __ftlc_collect();
    if (strlen(pair[1]) != 2 || strcmp(pair[0], "cat") || memcmp(pair[1], "at", 2)) return 2;
    switch (argc) {
    case 1: {
        if (bswap_16(0x8100 | argc) != 0x0181) return 26;
        char *name = argv[0];
        if (argv[argc] || strlen(name) < sizeof(char *)) return 7;
        save(name);
        argv[0] = 0;
        if (__ftlc_collect()) return 8;
        char *line;
        memcpy(&line, name, sizeof line);
        if (strcmp(strtok(line, ":"), "one")) return 9;
        __ftlc_collect();
        if (strcmp(strtok(NULL, ":"), "two") || strtok(NULL, ":")) return 10;
        char text[5] = {'a', ':', 'b', ':', 0}, *cursor;
        if (strtok_r(text, ":", &cursor) != text || strtok_r(NULL, ":", &cursor) != text + 2) return 11;
        if (strchr(s, 0) != s + 3 || strrchr(s, 'c') != s || memchr(s, 't', 3) != s + 2) return 12;
        if (strstr(s, "at") != s + 1 || strpbrk(s, "st") != s + 2 || strncmp(s, "cab", 2)) return 13;
        wchar_t wide[] = {300, ':', 300, 0, 9}, copy[5], *next;
        if (wcsncpy(copy, wide, 5) != copy || copy[4] || wcscmp(copy, wide) ||
            wcsncmp(copy, wide + 2, 1) || wcscoll(wide, wide + 2) <= 0 ||
            wmemcmp(copy, wide, 5) >= 0 || wmemchr(wide, 9, 5) != wide + 4 ||
            wcschr(wide, 0) != wide + 3 || wcsrchr(wide, 300) != wide + 2) return 22;
        if (wcstok(copy, L":", &next) != copy || *wcstok(NULL, L":", &next) != 300 || next) return 23;
        wchar_t hex[] = {' ', '-', 'A', '2', 300, 0};
        if (wcstol(hex, &next, 16) != -162 || next != hex + 4 || *next != 300) return 24;
        char narrow[3] = "..";
        if (wcstombs(NULL, L"abc", 0) != 3 || wcstombs(narrow, L"xy", 1) != 1 ||
            strcmp(narrow, "x.") || wcstombs(narrow, L"a", 3) != 1 || strcmp(narrow, "a")) return 25;
        // Only the parsed suffix keeps the duplicated string alive.
        char **suffix = malloc(sizeof *suffix);
        char *number = strdup("1.25kg");
        errno = EDOM;
        if (strtod(number, suffix) != 1.25 || errno != EDOM) return 15;
        __ftlc_collect();
        if ((*suffix)[-4] != '1' || strcmp(*suffix, "kg")) return 16;
        if (strtol(*suffix, &cursor, 10) || cursor != *suffix || cursor[-1] != '5') return 18;
        if (strtold("-2.75ms", suffix) != -2.75L || strtold("4", NULL) != 4) return 26;
        __ftlc_collect();
        if ((*suffix)[-1] != '5' || strcmp(*suffix, "ms")) return 27;
        errno = 0;
        if (strtoul("18446744073709551616", NULL, 10) != ~0UL || errno != ERANGE) return 17;
        char *known = strerror(ENOENT), *unknown = strerror(-777);
        errno = 123456;
        perror(NULL);
        __ftlc_collect();
        if (strcmp(known, "No such file or directory") || strlen(unknown) != sizeof "Unknown error -777" - 1 ||
            strcmp(unknown, "Unknown error -777")) return 19;
        if (read(0, pair, 16) != 1 || strcmp(pair[1], "at")) return 3;
        if (write(1, pair[1], 2) != 2) return 4;
        puts(s);
        return realloc(pair, 0) != NULL;
    }
    case 2: return **old;
    case 3: return realloc(pair + 1, 20) != NULL;
    case 4: s[3] = 's'; return strlen(s);
    case 5: free(s); return puts(s);
    case 6: return read(0, s + 1, 4);
    case 7: return read(0, (char *)"x", 1);
    case 8: return write(1, s, 5);
    case 9: return memcmp(s, s + 3, 2);
    case 10: return memcmp(s + 3, s, 2);
    case 11: if (read(0, pair, 16) != 1) return 5; return **pair;
    case 12: {
        // The address bits survive the trip through an integer buffer.
        // Copying from a buffer without a shadow must revoke the old slot.
        unsigned long *bits = malloc(sizeof *bits);
        *bits = (unsigned long)s;
        memcpy(pair, bits, sizeof *bits);
        return **pair;
    }
    case 13: strcpy(s, "four"); return 14;
    case 14: s[3] = 'x'; return memchr(s, 'q', 5) != 0;
    case 15: free(s); return *strdup(s);
    case 16:
        pair = realloc(pair, 15);
        pair = realloc(pair, 16);
        return *pair[1];
    case 17: s[3] = 'x'; return atoi(s);
    case 18: return strtol("1", (char **)s, 10);
    case 19: return strtod("1", (char **)(unsigned long)pair);
    case 20: return strtoll("2", (char **)(void *)"readonly", 10);
    case 21: return *((char *)&errno + sizeof errno);
    case 22:
        parse_local(pair);
        return **pair;
    case 23: *strerror(ENOENT) = 'x'; return 20;
    case 24: return strerror(0)[sizeof "Success"];
    default: *strerror(-777) = 'x'; return 21;
    }
}
