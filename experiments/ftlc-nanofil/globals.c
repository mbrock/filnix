#include <stdio.h>
#include <stdlib.h>

extern int bias;
static int values[] = {2, 5, 11, 19};
static const int zero;
int *cursor = values + 2;
int *saved;

struct entry {
    const char *name;
    int *value;
};
static const struct entry items[] = {{"bias", &bias}, {"second", values + 1}};

// The caller passes p's address in r9 and its capability on the stack.
int score(int a, int b, int c, int *p, int d, int e) {
    return *p + 2 * a + 3 * b + 5 * c + 7 * d + 11 * e;
}

void remember(void) {
    static int calls;
    struct entry item = items[calls++];
    saved = malloc(sizeof *saved);
    *saved = score(1, 2, 3, item.value, 4, 5);
    printf("%s: %d\n", item.name, *saved);
    bias += *cursor;
}

int probe(char mode) {
    switch (mode) {
        case 'r': return cursor[2];
        case 's': ((char *)items[0].name)[0] = '!'; break;
        case 'z': *(int *)&zero = 1; break;
        default: return -1;
    }
    return 0;
}
