#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdfil.h>

int jump_here(void);
static sigjmp_buf target;
static int seen, found;

static void handler(int sig) { ++seen; siglongjmp(target, 7); }
void *signal_buffer(void) { return target; }

static filc_bool frame(const zstack_frame_description *d, void *arg)
{
    if (d->function_name && strstr(d->function_name, "jump_here")) {
        found = d->can_catch ? 2 : 1;
        return 0;
    }
    return 1;
}
int can_catch(void) { found = 0; zstack_scan(frame, 0); return found; }

int main(void)
{
    if (signal(SIGUSR1, handler) == SIG_ERR)
        abort();
    int r = jump_here();
    printf("jumps %d, frame %s\n", seen, r == 2 ? "can catch" : r == 1 ? "cannot catch" : "not found");
    return 0;
}
