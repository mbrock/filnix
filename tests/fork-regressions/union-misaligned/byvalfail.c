/* A pointer-bearing union keeps pointer words at word offsets from its own
 * start, so copying the union subobject out of a record that places it at a
 * misaligned offset (here, passing it by value, as with uhid_event.u) checks
 * that its words are aligned and traps, even though the union holds an
 * integer. This shape used to be rejected at compile time. */
#include <stdfil.h>
#include <stdlib.h>
#include "utils.h"

union payload {
    long long value;
    char *string;
};

struct event {
    unsigned type;
    union payload u;
} __attribute__((packed));

__attribute__((noinline)) static long long take(union payload payload)
{
    return payload.value;
}

int main(void)
{
    struct event *event = opaque(malloc(sizeof(struct event)));
    event->type = 1;
    event->u.value = 5;
    long long value = take(event->u);
    zprint("nono\n");
    return (int)value;
}
