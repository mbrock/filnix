/* A pointer member of a union at byte 12 of a packed record is a packed
 * pointer: storing through it at a misaligned address traps, as it does for
 * a pointer member of any packed struct. */
#include <stdfil.h>
#include <stdlib.h>
#include "utils.h"

struct control {
    unsigned id;
    unsigned size;
    unsigned reserved[1];
    union {
        int value;
        long long value64;
        char *string;
    } __attribute__((packed));
} __attribute__((packed));

int main(void)
{
    struct control *control = opaque(malloc(sizeof(struct control)));
    char target = 'x';
    control->string = &target;
    zprint("nono\n");
    return 0;
}
