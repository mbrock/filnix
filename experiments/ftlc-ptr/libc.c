#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

unsigned long __ftlc_collect(void);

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
    case 1:
        if (read(0, pair, 16) != 1 || strcmp(pair[1], "at")) return 3;
        if (write(1, pair[1], 2) != 2) return 4;
        puts(s);
        return realloc(pair, 0) != NULL;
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
    default:
        pair = realloc(pair, 15);
        pair = realloc(pair, 16);
        return *pair[1];
    }
}
