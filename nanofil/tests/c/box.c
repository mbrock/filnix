// run: $mixed
static union { void *p; long bits; } cell;
long mixed(void) {
    __atomic_store_n(&cell.p, (void *)16, __ATOMIC_SEQ_CST);
    cell.bits = 24;
    return (long)__atomic_load_n(&cell.p, __ATOMIC_SEQ_CST);
}
