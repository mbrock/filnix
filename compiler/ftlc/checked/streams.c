#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

unsigned long __ftlc_collect(void);
static const struct stat readonly = {0};

int main(int argc, char **argv) {
    char buf[4] = "abc";
    char *pair[] = {buf, buf + 1};
    FILE *f = fopen("stream.tmp", "w+");
    fpos_t start;
    if (!f || fgetpos(f, &start) || fwrite(pair, 1, 1, f) != 1 || fsetpos(f, &start)) return 1;
    // The file holds the first byte of the pointer itself. Reading it back
    // changes no bits but must invalidate the first slot and only that slot.
    if (fread(NULL, 0, 1, f) || fread(NULL, 1, 0, f) || **pair != 'a') return 2;
    if (fread(pair, 8, 2, f) || !feof(f) || ferror(f) || *pair[1] != 'b') return 3;
    switch (argc) {
    case 1: {
        union { struct stat st; char *p; } data;
        data.p = malloc(17);
        *data.p = 'x';
        if (fstat(-1, &data.st) != -1 || *data.p != 'x' || __ftlc_collect()) return 14;
        if (fstat(fileno(f), &data.st) || data.st.st_size != 1 || __ftlc_collect() != 17) return 15;
        char *line = NULL;
        size_t size = 0;
        rewind(f);
        if (fwrite("a\0b", 1, 3, f) != 3) return 10;
        rewind(f);
        if (getdelim(&line, &size, 0, f) != 2 || memcmp(line, "a\0\0", 3)) return 11;
        if (getline(&line, &size, f) != 1 || strcmp(line, "b")) return 12;
        if (getline(&line, &size, f) != -1) return 13;
        free(line);
        // A descriptor past the old 256-stream limit must work through checked stdio.
        if (dup2(fileno(f), 256) != 256) return 21;
        FILE *high = fdopen(256, "r");
        if (!high || fileno(high) != 256) return 22;
        rewind(high);
        if (fgetc(high) != 'a' || fclose(high)) return 23;
        rewind(f);
        if (fprintf(f, "%s %d\n", "x", 4) != 4 || ftell(f) != 4) return 4;
        rewind(f);
        if (fgets(buf, sizeof buf, f) != buf || strcmp(buf, "x 4")) return 5;
        if (fgetc(f) != '\n' || fgets(buf, sizeof buf, f) || fclose(f)) return 6;
        if (snprintf(NULL, 0, "%s", "hello") != 5) return 7;
        if (snprintf(buf, 3, "%s", "hello") != 5 || strcmp(buf, "he")) return 8;
        if (sprintf(buf + 1, "%d", 42) != 2 || strcmp(buf, "h42")) return 9;
        int exp = 0;
        if (frexp(6.0, &exp) != 0.75 || exp != 3) return 16;
        double whole;
        if (modf(-3.25, &whole) != -0.25 || whole != -3.0 || hypot(whole, 4.0) != 5.0) return 20;
        char name[L_tmpnam];
        char *static_name = tmpnam(NULL);
        if (!static_name || !static_name[0] || tmpnam(name) != name || !name[0]) return 17;
        if (strcoll("a", "b") >= 0 || system(NULL) == 0) return 18;
        FILE *re = fopen("stream.tmp", "w+");
        if (!re || freopen("stream.tmp", "r+", re) != re || fclose(re)) return 19;
        return fflush(NULL);
    }
    case 2: return **pair;
    case 3: return fread(buf, 2, 3, f);
    case 4: return fwrite(buf, (size_t)-1 / 2 + 1, 2, f);
    case 5: return fread((char *)"a", 1, 1, f);
    case 6: return fgetc((FILE *)1025);
    case 7: return fclose(NULL);
    case 8: return sprintf(buf, "%s", "abcd");
    case 9: return snprintf(buf + 2, 3, "%d", 42);
    case 10:
        snprintf((char *)&pair[1] + 7, 1, "%s", "a");
        return *pair[1];
    case 11: buf[3] = 'd'; return fopen(buf, "r") != NULL;
    case 12: buf[3] = 'd'; return fopen("stream.tmp", buf) != NULL;
    case 13: return fgets(buf, 1, (FILE *)1025) != NULL;
    case 14: {
        size_t size = 100;
        char *line = malloc(1);
        rewind(f);
        return getline(&line, &size, f);
    }
    case 15: return fprintf(f, "%s", buf + 4);
    case 16: return fstat(fileno(f), malloc(sizeof(struct stat) - 1));
    case 17: return fstat(fileno(f), (struct stat *)&readonly);
    case 18: return freopen("stream.tmp", "r", (FILE *)1025) != NULL;
    case 19: return tmpnam(buf) != NULL;
    case 20: return frexp(2.5, (int *)buf + 1) != 0;
    case 21: return modf(2.5, (double *)buf) != 0;
    default: buf[3] = 'd'; return system(buf);
    }
}
