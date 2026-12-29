// run: $after_cas
static union { void *p; long bits; } cell;
long after_cas(void) {
    void *expected = 0;
    if (!__atomic_compare_exchange_n(&cell.p, &expected, (void *)32, 0,
                                     __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST))
        return -1;
    cell.bits = 40;
    return (long)__atomic_load_n(&cell.p, __ATOMIC_SEQ_CST);
}
