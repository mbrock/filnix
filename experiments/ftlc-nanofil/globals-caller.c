#include <stdfil.h>
#include <stdlib.h>

int bias = 7;
extern int *cursor, *saved;
int score(int, int, int, int *, int, int);
void remember(void);
int probe(char);

int main(int argc, char **argv) {
    if (argc > 1) return probe(argv[1][0]);
    if (saved || *cursor != 11 || cursor[-2] != 2) return 1;
    if (score(5, 4, 3, cursor, 2, 1) != 73) return 2;
    remember();
    // The FTLC frame is gone. Only the global keeps the allocation alive.
    zgc_request_and_wait();
    zgc_request_and_wait();
    if (*saved != 113 || bias != 18) return 3;
    free(saved);
    ++cursor;
    remember();
    if (*saved != 111 || bias != 37) return 4;
    free(saved);
    return 0;
}
