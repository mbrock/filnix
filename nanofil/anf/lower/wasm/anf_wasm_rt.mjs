// WebAssembly 32-bit arena, Cheney minor GC, and stdlib primitive runtime
// for modules emitted by SfiWasm.v (`anf-lower --wasm`).
//
// Zero external dependencies; works identically in Node.js (v20+) and browsers.

const ANF_ST_SCAN = 0;
const ANF_ST_BYTES = 1;
const ANF_ST_BIGINT = 2;
const ANF_FWD_HDR = 0xffffffff;
const ANF_MAX_ARITY = (1 << 22) - 1;
const ANF_Z_MIN_IMM = -1073741824n;
const ANF_Z_MAX_IMM = 1073741823n;
const SLICE_MIN = 64;

export const DEFAULT_ARENA_BASE = 0x400000; // 4 MiB
export const DEFAULT_ROOTS_BASE = 0x010000; // 64 KiB
export const DEFAULT_SLAB_WORDS = 1 << 25;  // 32M words (128 MiB)
export const DEFAULT_NURSERY_WORDS = 1 << 20; // 1M words (4 MiB)

const isImm = (w) => (w & 1) !== 0;
const immS31 = (w) => (w | 0) >> 1;
const immU31 = (w) => w >>> 1;
const makeImm = (v) => (((v | 0) << 1) | 1) >>> 0;
const boxIdx = (w) => w >>> 1;
const makeBox = (idx) => (idx << 1) >>> 0;
const makeHdr = (arity, st, ord) =>
  (((arity << 10) | ((st & 3) << 8) | (ord & 0xff)) >>> 0);
const hdrArity = (h) => h >>> 10;
const hdrSt = (h) => (h >>> 8) & 3;
const hdrOrd = (h) => h & 0xff;

export class AnfWasmRuntime {
  constructor(opts = {}) {
    this.arenaBase = opts.arenaBase ?? DEFAULT_ARENA_BASE;
    this.rootsBase = opts.rootsBase ?? DEFAULT_ROOTS_BASE;
    this.slabWords = (opts.slabWords ?? DEFAULT_SLAB_WORDS) >>> 0;
    this.nurseryWords = (opts.nurseryWords ?? DEFAULT_NURSERY_WORDS) >>> 0;
    if (this.nurseryWords < 16 || this.slabWords <= this.nurseryWords + 1) {
      throw new Error("anf-wasm: invalid slab/nursery sizes");
    }

    const totalBytes = this.arenaBase + this.slabWords * 4;
    const pages = Math.ceil(totalBytes / 65536);
    if (pages > 65536) {
      throw new Error(`anf-wasm: slab requires ${pages} Wasm pages (max 65536)`);
    }

    this.memory = new WebAssembly.Memory({ initial: pages, maximum: 65536 });
    this.u32 = new Uint32Array(this.memory.buffer);
    this.u8 = new Uint8Array(this.memory.buffer);

    this.arenaWordBase = this.arenaBase >>> 2;
    this.rootsWordBase = this.rootsBase >>> 2;
    this.rootCap = (this.arenaBase - this.rootsBase) >>> 2;

    this.nurseryBase = (this.slabWords - this.nurseryWords) >>> 0;
    this.nurseryEnd = this.slabWords >>> 0;
    this.majorLimit = this.nurseryBase >>> 0;
    this.poolEnd = 1;
    this.majorIdx = 1;
    this.youngIdx = this.nurseryBase;
    this.rootSp = 0;

    this.gcCount = 0;
    this.promotedWords = 0;
    this.maxRootSp = 0;

    this.youngGlobal = new WebAssembly.Global(
      { value: "i32", mutable: true },
      this.youngIdx | 0
    );
    this.nurseryEndGlobal = new WebAssembly.Global(
      { value: "i32", mutable: true },
      this.nurseryEnd | 0
    );
    this.rpGlobal = new WebAssembly.Global(
      { value: "i32", mutable: true },
      this.rootsBase | 0
    );
  }

  oom(msg = "anf-wasm: out of memory") {
    throw new Error(msg);
  }

  syncIn() {
    this.youngIdx = this.youngGlobal.value >>> 0;
    const rp = this.rpGlobal.value >>> 0;
    if (rp < this.rootsBase || ((rp - this.rootsBase) & 3) !== 0) {
      this.oom(`anf-wasm: invalid rp ${rp}`);
    }
    this.rootSp = (rp - this.rootsBase) >>> 2;
    if (this.rootSp > this.rootCap) {
      this.oom("anf-wasm: shadow root stack overflow");
    }
    if (this.rootSp > this.maxRootSp) {
      this.maxRootSp = this.rootSp;
    }
  }

  syncOut() {
    this.youngGlobal.value = this.youngIdx | 0;
  }

  rootPush(w) {
    if (this.rootSp >= this.rootCap) this.oom("anf-wasm: shadow root stack overflow");
    this.u32[this.rootsWordBase + this.rootSp] = w >>> 0;
    this.rootSp++;
  }

  rootPop() {
    if (this.rootSp === 0) this.oom("anf-wasm: shadow root stack underflow");
    this.rootSp--;
    return this.u32[this.rootsWordBase + this.rootSp];
  }

  evacuateWord(w) {
    w = w >>> 0;
    if (isImm(w)) return w;
    const idx = boxIdx(w);
    if (idx < this.nurseryBase) return w;
    const u32 = this.u32;
    const ab = this.arenaWordBase;
    const hdr = u32[ab + idx];
    if (hdr === ANF_FWD_HDR) {
      return makeBox(u32[ab + idx + 1]);
    }
    const arity = hdrArity(hdr);
    const len = arity + 1;
    if (len > this.majorLimit - this.majorIdx) {
      this.oom("anf-wasm: major heap exhausted during minor GC");
    }
    const dst = this.majorIdx;
    this.majorIdx = dst + len;
    u32[ab + dst] = hdr;
    for (let i = 1; i <= arity; i++) {
      u32[ab + dst + i] = u32[ab + idx + i];
    }
    u32[ab + idx] = ANF_FWD_HDR;
    u32[ab + idx + 1] = dst;
    return makeBox(dst);
  }

  minorGc() {
    const u32 = this.u32;
    const ab = this.arenaWordBase;
    const rb = this.rootsWordBase;
    const start = this.majorIdx;
    let scan = start;

    for (let r = 0; r < this.rootSp; r++) {
      u32[rb + r] = this.evacuateWord(u32[rb + r]);
    }
    while (scan < this.majorIdx) {
      const hdr = u32[ab + scan];
      const arity = hdrArity(hdr);
      if (hdrSt(hdr) === ANF_ST_SCAN) {
        for (let i = 1; i <= arity; i++) {
          u32[ab + scan + i] = this.evacuateWord(u32[ab + scan + i]);
        }
      }
      scan += arity + 1;
    }

    this.promotedWords += this.majorIdx - start;
    this.gcCount += 1;
    this.youngIdx = this.nurseryBase;
  }

  allocWords(words) {
    if (words < 2 || words - 1 > ANF_MAX_ARITY) {
      this.oom(`anf-wasm: invalid alloc size ${words}`);
    }
    if (words <= this.nurseryEnd - this.youngIdx) {
      const dst = this.youngIdx;
      this.youngIdx = dst + words;
      return dst;
    }
    this.minorGc();
    if (words <= this.nurseryEnd - this.nurseryBase) {
      const dst = this.youngIdx;
      this.youngIdx = dst + words;
      return dst;
    }
    if (words > this.majorLimit - this.majorIdx) {
      this.oom("anf-wasm: major heap exhausted");
    }
    const dst = this.majorIdx;
    this.majorIdx = dst + words;
    return dst;
  }

  // ---- Arbitrary-precision integers (BigInt <-> Arena) ----

  zLoad(w) {
    w = w >>> 0;
    if (isImm(w)) return BigInt(immS31(w));
    const idx = boxIdx(w);
    const ab = this.arenaWordBase;
    const hdr = this.u32[ab + idx];
    const n = hdrArity(hdr);
    const neg = hdrOrd(hdr) !== 0;
    let mag = 0n;
    for (let i = n - 1; i >= 0; i--) {
      mag = (mag << 32n) | BigInt(this.u32[ab + idx + 1 + i]);
    }
    return neg ? -mag : mag;
  }

  zStore(v) {
    if (v >= ANF_Z_MIN_IMM && v <= ANF_Z_MAX_IMM) {
      return makeImm(Number(v));
    }
    const neg = v < 0n ? 1 : 0;
    let mag = neg ? -v : v;
    const limbs = [];
    while (mag > 0n) {
      limbs.push(Number(mag & 0xffffffffn));
      mag >>= 32n;
    }
    const n = limbs.length;
    if (n > ANF_MAX_ARITY || n + 1 > this.majorLimit - this.majorIdx) {
      this.oom("anf-wasm: major heap exhausted storing bigint");
    }
    const idx = this.majorIdx;
    this.majorIdx = idx + 1 + n;
    const ab = this.arenaWordBase;
    this.u32[ab + idx] = makeHdr(n, ANF_ST_BIGINT, neg);
    for (let i = 0; i < n; i++) {
      this.u32[ab + idx + 1 + i] = limbs[i];
    }
    return makeBox(idx);
  }

  zDivide(a, b, floor, rem) {
    const y = this.zLoad(b);
    if (y === 0n) return rem ? (a >>> 0) : makeImm(0);
    const x = this.zLoad(a);
    let q = x / y;
    let r = x % y;
    if (floor && r !== 0n && (r < 0n) !== (y < 0n)) {
      q -= 1n;
      r += y;
    }
    return this.zStore(rem ? r : q);
  }

  zShift(a, b, left) {
    const x = this.zLoad(a);
    let k = this.zLoad(b);
    if (!left) k = -k;
    if (k >= 0n) {
      if (x === 0n) return makeImm(0);
      if (k > BigInt(ANF_MAX_ARITY) * 32n) this.oom("anf-wasm: shift overflow");
      return this.zStore(x << k);
    }
    const r = -k;
    if (r > BigInt(ANF_MAX_ARITY) * 32n) {
      return makeImm(x < 0n ? -1 : 0);
    }
    return this.zStore(x >> r);
  }

  // ---- Strings (ANF_ST_BYTES and 3-field slices) ----

  sIsSlice(s) {
    return hdrSt(this.u32[this.arenaWordBase + boxIdx(s)]) === ANF_ST_SCAN;
  }

  sLen(s) {
    s = s >>> 0;
    if (isImm(s)) return 0;
    const idx = boxIdx(s);
    const ab = this.arenaWordBase;
    return this.sIsSlice(s) ? immU31(this.u32[ab + idx + 3]) : this.u32[ab + idx + 1];
  }

  sByteOff(s) {
    const idx = boxIdx(s);
    const ab = this.arenaWordBase;
    if (!this.sIsSlice(s)) {
      return this.arenaBase + (idx + 2) * 4;
    }
    const base = this.u32[ab + idx + 1];
    const off = immU31(this.u32[ab + idx + 2]);
    return this.arenaBase + (boxIdx(base) + 2) * 4 + off;
  }

  sAlloc(len) {
    if (len > (ANF_MAX_ARITY - 1) * 4) this.oom("anf-wasm: string too long");
    const data = (len + 3) >>> 2;
    const idx = this.allocWords(2 + data);
    const ab = this.arenaWordBase;
    this.u32[ab + idx] = makeHdr(1 + data, ANF_ST_BYTES, 0);
    this.u32[ab + idx + 1] = len;
    this.u32[ab + idx + 1 + data] = 0;
    return idx;
  }

  sSlice(s, off, len) {
    if (len === 0) return makeImm(0);
    this.rootPush(s);
    const idx = len < SLICE_MIN ? this.sAlloc(len) : this.allocWords(4);
    s = this.rootPop();
    if (len < SLICE_MIN) {
      const srcOff = this.sByteOff(s) + off;
      const dstOff = this.arenaBase + (idx + 2) * 4;
      this.u8.copyWithin(dstOff, srcOff, srcOff + len);
      return makeBox(idx);
    }
    const ab = this.arenaWordBase;
    let base = s;
    let at = off;
    if (this.sIsSlice(s)) {
      const sidx = boxIdx(s);
      base = this.u32[ab + sidx + 1];
      at += immU31(this.u32[ab + sidx + 2]);
    }
    this.u32[ab + idx] = makeHdr(3, ANF_ST_SCAN, 0);
    this.u32[ab + idx + 1] = base;
    this.u32[ab + idx + 2] = makeImm(at);
    this.u32[ab + idx + 3] = makeImm(len);
    return makeBox(idx);
  }

  ofList(l, reversed) {
    const ab = this.arenaWordBase;
    let n = 0;
    for (let k = l >>> 0; !isImm(k); k = this.u32[ab + boxIdx(k) + 2]) {
      n++;
    }
    if (n === 0) return makeImm(0);
    this.rootPush(l);
    const idx = this.sAlloc(n);
    l = this.rootPop();
    const dstOff = this.arenaBase + (idx + 2) * 4;
    let i = 0;
    for (let k = l >>> 0; !isImm(k); k = this.u32[ab + boxIdx(k) + 2], i++) {
      const ch = immU31(this.u32[ab + boxIdx(k) + 1]) & 0xff;
      this.u8[dstOff + (reversed ? n - 1 - i : i)] = ch;
    }
    return makeBox(idx);
  }

  // ---- WebAssembly `env` imports object ----

  makeImports() {
    const rt = this;
    return {
      env: {
        memory: rt.memory,
        young: rt.youngGlobal,
        nursery_end: rt.nurseryEndGlobal,
        rp: rt.rpGlobal,

        // GC slow path
        anf_lower_reserve(words) {
          words = words >>> 0;
          rt.syncIn();
          rt.minorGc();
          if (words > rt.nurseryEnd - rt.youngIdx) {
            rt.oom(`anf-wasm: stretch of ${words} words exceeds nursery`);
          }
          rt.syncOut();
        },

        // Non-collecting integer primitives
        anf_p_cmp(a, b) {
          const x = rt.zLoad(a);
          const y = rt.zLoad(b);
          return x < y ? -1 : x > y ? 1 : 0;
        },
        anf_p_add(a, b) { return rt.zStore(rt.zLoad(a) + rt.zLoad(b)) | 0; },
        anf_p_sub(a, b) { return rt.zStore(rt.zLoad(a) - rt.zLoad(b)) | 0; },
        anf_p_mul(a, b) { return rt.zStore(rt.zLoad(a) * rt.zLoad(b)) | 0; },
        anf_p_succ(a) { return rt.zStore(rt.zLoad(a) + 1n) | 0; },
        anf_p_pred(a) { return rt.zStore(rt.zLoad(a) - 1n) | 0; },
        anf_p_pred0(a) {
          const x = rt.zLoad(a);
          return (x === 0n ? (a >>> 0) : rt.zStore(x - 1n)) | 0;
        },
        anf_p_pred1(a) {
          const x = rt.zLoad(a);
          return (x === 1n ? (a >>> 0) : rt.zStore(x - 1n)) | 0;
        },
        anf_p_neg(a) { return rt.zStore(-rt.zLoad(a)) | 0; },
        anf_p_abs(a) {
          const x = rt.zLoad(a);
          return rt.zStore(x < 0n ? -x : x) | 0;
        },
        anf_p_max0(a) {
          const x = rt.zLoad(a);
          return (x < 0n ? makeImm(0) : (a >>> 0)) | 0;
        },
        anf_p_lowbyte(a) {
          a = a >>> 0;
          if (isImm(a)) return makeImm(immU31(a) & 255) | 0;
          return makeImm(rt.u32[rt.arenaWordBase + boxIdx(a) + 1] & 255) | 0;
        },
        anf_p_max(a, b) { return (rt.zLoad(a) >= rt.zLoad(b) ? a : b) | 0; },
        anf_p_min(a, b) { return (rt.zLoad(a) <= rt.zLoad(b) ? a : b) | 0; },
        anf_p_sub0(a, b) {
          const x = rt.zLoad(a), y = rt.zLoad(b);
          return (x <= y ? makeImm(0) : rt.zStore(x - y)) | 0;
        },
        anf_p_sub1(a, b) {
          const x = rt.zLoad(a), y = rt.zLoad(b);
          return (x <= y ? makeImm(1) : rt.zStore(x - y)) | 0;
        },
        anf_p_xI(a) { return rt.zStore(rt.zLoad(a) * 2n + 1n) | 0; },
        anf_p_xO(a) { return rt.zStore(rt.zLoad(a) * 2n) | 0; },
        anf_p_half(a) { return rt.zStore(rt.zLoad(a) >> 1n) | 0; },
        anf_p_odd(a) { return Number(rt.zLoad(a) & 1n); },
        anf_p_even(a) { return Number((rt.zLoad(a) & 1n) ^ 1n); },
        anf_p_zpos(a) { return rt.zLoad(a) > 0n ? 1 : 0; },
        anf_p_div(a, b) { return rt.zDivide(a, b, true, false) | 0; },
        anf_p_mod(a, b) { return rt.zDivide(a, b, true, true) | 0; },
        anf_p_quot(a, b) { return rt.zDivide(a, b, false, false) | 0; },
        anf_p_rem(a, b) { return rt.zDivide(a, b, false, true) | 0; },
        anf_p_pow(a, b) {
          const e = rt.zLoad(b);
          if (e < 0n) return makeImm(0) | 0;
          if (e === 0n) return makeImm(1) | 0;
          const base = rt.zLoad(a);
          if (base === 0n || base === 1n) return (a >>> 0) | 0;
          return rt.zStore(base ** e) | 0;
        },
        anf_p_land(a, b) { return rt.zStore(rt.zLoad(a) & rt.zLoad(b)) | 0; },
        anf_p_lor(a, b) { return rt.zStore(rt.zLoad(a) | rt.zLoad(b)) | 0; },
        anf_p_lxor(a, b) { return rt.zStore(rt.zLoad(a) ^ rt.zLoad(b)) | 0; },
        anf_p_shiftl(a, b) { return rt.zShift(a, b, true) | 0; },
        anf_p_shiftr(a, b) { return rt.zShift(a, b, false) | 0; },
        anf_p_testbit(a, b) {
          const k = rt.zLoad(b);
          if (k < 0n) return 0;
          const x = rt.zLoad(a);
          if (k > BigInt(ANF_MAX_ARITY) * 32n) return x < 0n ? 1 : 0;
          return Number((x >> k) & 1n);
        },

        // Non-collecting string & list queries
        anf_p_str_eqb(a, b) {
          const la = rt.sLen(a), lb = rt.sLen(b);
          if (la !== lb) return 0;
          if (la === 0) return 1;
          const pa = rt.sByteOff(a), pb = rt.sByteOff(b);
          const u8 = rt.u8;
          for (let i = 0; i < la; i++) {
            if (u8[pa + i] !== u8[pb + i]) return 0;
          }
          return 1;
        },
        anf_p_str_compare(a, b) {
          const la = rt.sLen(a), lb = rt.sLen(b);
          const n = la < lb ? la : lb;
          if (n > 0) {
            const pa = rt.sByteOff(a), pb = rt.sByteOff(b);
            const u8 = rt.u8;
            for (let i = 0; i < n; i++) {
              if (u8[pa + i] !== u8[pb + i]) return u8[pa + i] < u8[pb + i] ? -1 : 1;
            }
          }
          return la < lb ? -1 : la > lb ? 1 : 0;
        },
        anf_p_str_length(s) { return makeImm(rt.sLen(s)) | 0; },
        anf_p_str_head(s) { return makeImm(rt.u8[rt.sByteOff(s)]) | 0; },
        anf_p_str_hash(s, h) {
          let v = Number(rt.zLoad(h) & 0xfffffn);
          const n = rt.sLen(s);
          if (n > 0) {
            const p = rt.sByteOff(s);
            const u8 = rt.u8;
            for (let i = 0; i < n; i++) {
              v = (Math.imul(v, 31) + u8[p + i]) & 0xfffff;
            }
          }
          return makeImm(v) | 0;
        },
        anf_p_list_length(l) {
          let n = 0;
          const ab = rt.arenaWordBase;
          for (let k = l >>> 0; !isImm(k); k = rt.u32[ab + boxIdx(k) + 2]) n++;
          return makeImm(n) | 0;
        },

        // Collecting string & list constructors
        anf_p_str_cons(c, s) {
          rt.syncIn();
          const len = rt.sLen(s) + 1;
          rt.rootPush(s);
          const idx = rt.sAlloc(len);
          s = rt.rootPop();
          const dstOff = rt.arenaBase + (idx + 2) * 4;
          rt.u8[dstOff] = immU31(c >>> 0) & 0xff;
          if (len > 1) {
            const srcOff = rt.sByteOff(s);
            rt.u8.copyWithin(dstOff + 1, srcOff, srcOff + len - 1);
          }
          rt.syncOut();
          return makeBox(idx) | 0;
        },
        anf_p_str_tail(s) {
          rt.syncIn();
          const len = rt.sLen(s);
          const r = rt.sSlice(s, 1, len - 1);
          rt.syncOut();
          return r | 0;
        },
        anf_p_substring(n, m, s) {
          rt.syncIn();
          const len = rt.sLen(s);
          const from = isImm(n >>> 0) ? immU31(n >>> 0) : Number.MAX_SAFE_INTEGER;
          let want = isImm(m >>> 0) ? immU31(m >>> 0) : Number.MAX_SAFE_INTEGER;
          let r;
          if (from >= len) {
            r = makeImm(0);
          } else {
            if (want > len - from) want = len - from;
            r = rt.sSlice(s, from, want);
          }
          rt.syncOut();
          return r | 0;
        },
        anf_p_str_append(a, b) {
          a = a >>> 0;
          b = b >>> 0;
          if (isImm(a)) return b | 0;
          if (isImm(b)) return a | 0;
          rt.syncIn();
          const la = rt.sLen(a), lb = rt.sLen(b);
          let r;
          if (la + lb === 0) {
            r = makeImm(0);
          } else {
            rt.rootPush(a);
            rt.rootPush(b);
            const idx = rt.sAlloc(la + lb);
            b = rt.rootPop();
            a = rt.rootPop();
            const dstOff = rt.arenaBase + (idx + 2) * 4;
            if (la > 0) {
              const pa = rt.sByteOff(a);
              rt.u8.copyWithin(dstOff, pa, pa + la);
            }
            if (lb > 0) {
              const pb = rt.sByteOff(b);
              rt.u8.copyWithin(dstOff + la, pb, pb + lb);
            }
            r = makeBox(idx);
          }
          rt.syncOut();
          return r | 0;
        },
        anf_p_str_concat(sep, l, _nil, _cons) {
          rt.syncIn();
          const ab = rt.arenaWordBase;
          let total = 0;
          let count = 0;
          for (let k = l >>> 0; !isImm(k); k = rt.u32[ab + boxIdx(k) + 2]) {
            total += rt.sLen(rt.u32[ab + boxIdx(k) + 1]);
            count++;
          }
          if (count > 1) total += (count - 1) * rt.sLen(sep);
          let r;
          if (total === 0) {
            r = makeImm(0);
          } else {
            rt.rootPush(sep);
            rt.rootPush(l);
            const idx = rt.sAlloc(total);
            l = rt.rootPop();
            sep = rt.rootPop();
            const dstOff = rt.arenaBase + (idx + 2) * 4;
            let at = 0;
            for (let k = l >>> 0; !isImm(k); k = rt.u32[ab + boxIdx(k) + 2]) {
              if (k !== (l >>> 0)) {
                const sn = rt.sLen(sep);
                if (sn > 0) {
                  const sp = rt.sByteOff(sep);
                  rt.u8.copyWithin(dstOff + at, sp, sp + sn);
                  at += sn;
                }
              }
              const e = rt.u32[ab + boxIdx(k) + 1];
              const en = rt.sLen(e);
              if (en > 0) {
                const ep = rt.sByteOff(e);
                rt.u8.copyWithin(dstOff + at, ep, ep + en);
                at += en;
              }
            }
            r = makeBox(idx);
          }
          rt.syncOut();
          return r | 0;
        },
        anf_p_str_of_list(l, _nil, _cons) {
          rt.syncIn();
          const r = rt.ofList(l, false);
          rt.syncOut();
          return r | 0;
        },
        anf_p_str_of_rev(l, _nil, _cons) {
          rt.syncIn();
          const r = rt.ofList(l, true);
          rt.syncOut();
          return r | 0;
        },
        anf_p_list_of_str(s, nil, cons) {
          rt.syncIn();
          nil = nil >>> 0;
          cons = cons >>> 0;
          const n = rt.sLen(s);
          let r;
          if (n === 0) {
            r = nil;
          } else {
            if (n * 3 > ANF_MAX_ARITY) rt.oom("anf-wasm: list_of_str too long");
            rt.rootPush(s);
            rt.rootPush(nil);
            const idx = rt.allocWords(3 * n);
            nil = rt.rootPop();
            s = rt.rootPop();
            const sp = rt.sByteOff(s);
            const ab = rt.arenaWordBase;
            for (let i = 0; i < n; i++) {
              const c = idx + 3 * i;
              rt.u32[ab + c] = cons;
              rt.u32[ab + c + 1] = makeImm(rt.u8[sp + i]);
              rt.u32[ab + c + 2] = i + 1 < n ? makeBox(c + 3) : nil;
            }
            r = makeBox(idx);
          }
          rt.syncOut();
          return r | 0;
        },
      },
    };
  }

  initInstance(instance) {
    const exp = instance.exports;
    if (exp.anf_arena_base && exp.anf_arena_base.value !== this.arenaBase) {
      throw new Error(
        `anf-wasm: arena base mismatch (module ${exp.anf_arena_base.value}, runtime ${this.arenaBase})`
      );
    }
    if (exp.anf_roots_base && exp.anf_roots_base.value !== this.rootsBase) {
      throw new Error(
        `anf-wasm: roots base mismatch (module ${exp.anf_roots_base.value}, runtime ${this.rootsBase})`
      );
    }
    const poolWords = exp.anf_pool_words ? exp.anf_pool_words.value >>> 0 : 0;
    if (1 + poolWords > this.majorLimit) {
      this.oom("anf-wasm: constant pool exceeds major heap");
    }
    this.poolEnd = 1 + poolWords;
    this.reset();
    return instance;
  }

  /** Reset arena bump pointers, root stack, and GC stats while keeping the immutable constant pool. */
  reset() {
    this.majorIdx = this.poolEnd;
    this.youngIdx = this.nurseryBase;
    this.rootSp = 0;
    this.gcCount = 0;
    this.promotedWords = 0;
    this.maxRootSp = 0;
    this.youngGlobal.value = this.youngIdx | 0;
    this.rpGlobal.value = this.rootsBase | 0;
  }

  async instantiate(wasmBytes) {
    const { instance } = await WebAssembly.instantiate(wasmBytes, this.makeImports());
    return this.initInstance(instance);
  }

  async instantiateStreaming(responseOrPromise) {
    if (typeof WebAssembly.instantiateStreaming === "function") {
      try {
        const { instance } = await WebAssembly.instantiateStreaming(
          responseOrPromise,
          this.makeImports()
        );
        return this.initInstance(instance);
      } catch (e) {
        if (e instanceof WebAssembly.CompileError || e instanceof WebAssembly.LinkError) {
          throw e;
        }
        // Fall back if the server sent a non-application/wasm MIME type.
      }
    }
    const resp = await responseOrPromise;
    return this.instantiate(await resp.arrayBuffer());
  }

  /** Decode a `list Byte.byte` arena word into a Uint8Array (as driver.c does). */
  decodeByteList(v) {
    const ab = this.arenaWordBase;
    const u32 = this.u32;
    const out = [];
    v = v >>> 0;
    while (!isImm(v)) {
      const idx = boxIdx(v);
      if (hdrArity(u32[ab + idx]) !== 2 || !isImm(u32[ab + idx + 1])) {
        throw new Error("anf-wasm: result is not a list of bytes");
      }
      out.push(immU31(u32[ab + idx + 1]) & 0xff);
      v = u32[ab + idx + 2];
    }
    return Uint8Array.from(out);
  }

  /** Allocate an ANF_ST_BYTES string block from a Uint8Array slice. */
  bytesFromBuf(buf, start = 0, end = buf.length) {
    const len = end - start;
    if (len === 0) return makeImm(0);
    this.syncIn();
    const idx = this.sAlloc(len);
    const dstOff = this.arenaBase + (idx + 2) * 4;
    this.u8.set(buf.subarray(start, end), dstOff);
    this.syncOut();
    return makeBox(idx);
  }

  /** Allocate a 2-field scanned pair box from the top two shadow roots (a under b). */
  allocPairFromRoots(ord = 0) {
    this.syncIn();
    const idx = this.allocWords(3);
    const b = this.rootPop();
    const a = this.rootPop();
    const ab = this.arenaWordBase;
    this.u32[ab + idx] = makeHdr(2, ANF_ST_SCAN, ord);
    this.u32[ab + idx + 1] = a;
    this.u32[ab + idx + 2] = b;
    this.rpGlobal.value = (this.rootsBase + this.rootSp * 4) | 0;
    this.syncOut();
    return makeBox(idx);
  }

  /** Push a root onto the Wasm shadow-root stack and advance env.rp. */
  hostRootPush(w) {
    this.syncIn();
    this.rootPush(w);
    this.rpGlobal.value = (this.rootsBase + this.rootSp * 4) | 0;
  }

  /** Pop a root from the Wasm shadow-root stack and rewind env.rp. */
  hostRootPop() {
    this.syncIn();
    const w = this.rootPop();
    this.rpGlobal.value = (this.rootsBase + this.rootSp * 4) | 0;
    return w;
  }

  /** Return a Uint8Array view of an arena string's bytes (empty view for empty string). */
  stringBytes(s) {
    const len = this.sLen(s);
    if (len === 0) return new Uint8Array(0);
    const off = this.sByteOff(s);
    return this.u8.subarray(off, off + len);
  }

  /** Apply a 1-argument CertiRocq closure (2-field block: fid, env) via anf_apply2. */
  applyClosure(instance, clo, arg) {
    const ab = this.arenaWordBase;
    const idx = boxIdx(clo >>> 0);
    const fid = this.u32[ab + idx + 1];
    const env = this.u32[ab + idx + 2];
    return instance.exports.anf_apply2(fid | 0, env | 0, arg | 0) >>> 0;
  }
}
