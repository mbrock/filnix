extern int adjust(int *p, int delta);
extern int *make_value(int value);
extern void collect(void);

int sum(int *p, int n) {
    int s = 0;
    for (int i = 0; i < n; ++i) s += p[i];
    return s;
}

int *offset(int *p, long i) { return p + i; }

int *replace(int **slot, int *p) {
    int *old = *slot;
    *slot = p;
    return old;
}

int relay(int *p, int delta) {
    *p = delta + 3;
    return adjust(p, delta);
}

int *across_gc(int value) {
    int *p = make_value(value);
    collect();
    *p += 7;
    return p;
}
