/* Misaligned union words are bytes, so a pointer copied through them arrives
 * without a capability. The source instance below has its union at a word
 * boundary, so the store keeps a capability there. Copying the record into a
 * word-aligned instance moves the union to byte 12, and copying it back into
 * a shifted instance moves it to a word again. Neither copy can carry a
 * capability across words that start at different alignments, so the
 * pointer read back at the end must not be usable. */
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

__attribute__((noinline)) static void copy_control(struct control *to, const struct control *from)
{
    *to = *from;
}

int main(void)
{
    char target = 'x';
    char *source_buffer = opaque(malloc(32));
    struct control *source = (struct control *)(source_buffer + 4);
    source->string = &target;

    struct control *middle = opaque(malloc(sizeof(struct control)));
    copy_control(middle, source);

    char *result_buffer = opaque(malloc(32));
    struct control *result = (struct control *)(result_buffer + 4);
    copy_control(result, middle);
    zprintf("%c\n", *result->string);
    zprint("nono\n");
    return 0;
}
