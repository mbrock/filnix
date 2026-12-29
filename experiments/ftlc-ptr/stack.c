// The same loop runs over two arrays of different sizes. The cursor may
// reach one past the array, but the next store must trap.
__attribute__((noinline)) static int fill(int large, int count, int index, int cast) {
    int small[2], big[5];
    int *start = large ? big : small;
    int *p = start;
    for (int i = 0; i < count; ++i) *p++ = 11 + 3 * i;
    if (cast) p = (int *)(unsigned long)p;
    return p[index];
}

int main(int argc, char **argv) {
    switch (argc) {
    case 1: return fill(0, 2, -1, 0) != 14 || fill(1, 5, -5, 0) != 11 || fill(1, 3, -1, 0) != 17;
    case 2: return fill(0, 3, -1, 0); // The same three stores fit only in big.
    case 3: return fill(1, 5, 0, 0);  // Read one past big.
    case 4: return fill(0, 2, -3, 0); // Read before small.
    case 5: return fill(1, 5, -1, 1); // Integer casts discard bounds.
    default: {
        // Promotion must not erase this eight-byte access to a one-byte slot.
        _Alignas(8) unsigned char byte[1];
        *(long *)byte = 77;
        return *(long *)byte;
    }
    }
}
