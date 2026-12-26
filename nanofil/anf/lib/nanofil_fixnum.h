/* Emit a Nanofil IR block for a JIT that has guarded both operands as
 * fixnums and checked that Ruby still uses the built-in operator.
 * Ruby's 64-bit LONG2FIX encodes -2^62 <= n < 2^62 as 2*n + 1 (see
 * ruby/internal/arithmetic/{long,fixnum}.h and RUBY_FIXNUM_FLAG in
 * ruby/internal/special_consts.h). Pass those bits in class l, never
 * an arbitrary VALUE whose pointer capability the VM might need.
 *
 * All names are trusted, unquoted IR identifiers. The caller supplies
 * the block label, two input temporary names and a fresh result name
 * dst, reserving dst_* for scratch temporaries. Supply the surrounding
 * list separators and the two successor blocks. Only the success path
 * may consume tmp(dst). On overflow, resume the original operation with
 * both inputs intact so Ruby can produce a larger Integer.
 *
 * The emitter returns 0 on success. On -1 (invalid op or write error),
 * discard the partial IR. See test_fixnum.c. */
#ifndef NANOFIL_FIXNUM_H
#define NANOFIL_FIXNUM_H

#include <stdio.h>

enum nanofil_fixnum_op { NANOFIL_FIXNUM_ADD, NANOFIL_FIXNUM_SUB, NANOFIL_FIXNUM_MUL };

static inline int nanofil_fixnum_block(FILE *ir, enum nanofil_fixnum_op op,
                                      const char *label, const char *dst,
                                      const char *lhs, const char *rhs,
                                      const char *ok, const char *overflow)
{
    fprintf(ir, "block(%s, [], [\n", label);
    fprintf(ir, "  let(tmp(%s_twice), l, sub, [tmp(%s), const(1)]),\n", dst, rhs);
    switch (op) {
    case NANOFIL_FIXNUM_ADD:
    case NANOFIL_FIXNUM_SUB:
        /* (2*x + 1) +/- 2*y is already tagged. Adding a negative y
         * must decrease lhs; subtracting it must increase lhs. Exactly
         * when the signed result wraps, the comparison flips. */
        fprintf(ir, "  let(tmp(%s), l, %s, [tmp(%s), tmp(%s_twice)]),\n",
                dst, op == NANOFIL_FIXNUM_ADD ? "add" : "sub", lhs, dst);
        fprintf(ir, "  let(tmp(%s_neg), w, cmp(slt, l), [tmp(%s), const(0)]),\n", dst, rhs);
        fprintf(ir, "  let(tmp(%s_move), w, cmp(%s, l), [tmp(%s), tmp(%s)]),\n",
                dst, op == NANOFIL_FIXNUM_ADD ? "slt" : "sgt", dst, lhs);
        fprintf(ir, "  let(tmp(%s_exit), w, xor, [tmp(%s_neg), tmp(%s_move)])\n", dst, dst, dst);
        break;
    case NANOFIL_FIXNUM_MUL:
        /* The product fits iff 2*x*y fits a signed long. Divide the
         * wrapped product by 2*y, which can never be -1. If we recover
         * x, the remainder is a multiple of 2^64 smaller in magnitude
         * than |2*y|, hence zero. Nanofil div by zero yields zero;
         * accept y == 0 regardless of the quotient. */
        fprintf(ir, "  let(tmp(%s_x), l, sar, [tmp(%s), const(1)]),\n", dst, lhs);
        fprintf(ir, "  let(tmp(%s_p), l, mul, [tmp(%s_x), tmp(%s_twice)]),\n", dst, dst, dst);
        fprintf(ir, "  let(tmp(%s), l, or, [tmp(%s_p), const(1)]),\n", dst, dst);
        fprintf(ir, "  let(tmp(%s_q), l, div, [tmp(%s_p), tmp(%s_twice)]),\n", dst, dst, dst);
        fprintf(ir, "  let(tmp(%s_lost), w, cmp(ne, l), [tmp(%s_q), tmp(%s_x)]),\n", dst, dst, dst);
        fprintf(ir, "  let(tmp(%s_nz), w, cmp(ne, l), [tmp(%s_twice), const(0)]),\n", dst, dst);
        fprintf(ir, "  let(tmp(%s_exit), w, and, [tmp(%s_nz), tmp(%s_lost)])\n", dst, dst, dst);
        break;
    default:
        return -1;
    }
    fprintf(ir, "], branch(tmp(%s_exit), %s, %s))", dst, overflow, ok);
    return ferror(ir) ? -1 : 0;
}

#endif
