int target(int x) { return x; }
int alternate(void *) __attribute__((weak, alias("target")));
int f(void *p) { return alternate(p); }
int probe(void) { return f((void *)37); }
// run: $probe
