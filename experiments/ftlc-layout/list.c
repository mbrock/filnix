#include <stdlib.h>

struct node { struct node *next; long value; };

#ifdef PRIVATE_HEAP
unsigned long __ftlc_collect(void);
#define zgc_request_and_wait __ftlc_collect
#else
void zgc_request_and_wait(void);
#endif

// Keep an interior pointer in the caller while this frame allocates.
static void churn(void) {
    zgc_request_and_wait();
    zgc_request_and_wait();
    for (int i = 0; i < 8192; ++i) {
        struct node *p = malloc(sizeof *p);
        p->next = p;
    }
}

int main(int argc, char **argv) {
    if (argc == 1) return 0;
    if (argc > 2) {
        struct node *box = malloc(sizeof *box);
        struct node *p = malloc(sizeof *p);
        box->next = p;
        long *inside = &p->value;
        *inside = 73;
        churn();
        if (*inside != 73 || box->next->value != 73) return 1;
        free(p);
        churn();
        if (argc == 4) return *inside;
        if (argc == 5) return box->next->value;
        return 0;
    }
    long sum = 0;
    for (int i = 0; i < 1024; ++i) {
        struct node *p = NULL;
        for (int j = 0; j < 1024; ++j) {
            struct node *q = malloc(sizeof *q);
            q->next = p;
            q->value = i + j;
            p = q;
        }
        while (p) {
            sum += p->value;
            p = p->next;
        }
    }
    return sum != 1072693248;
}
