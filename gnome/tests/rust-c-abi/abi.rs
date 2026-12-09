// The Rust half of the C ABI check in ../../rust.nix (rustc.tests.c-abi).
// Each function crosses the x86-64 C ABI with an aggregate of 16 bytes or
// less that holds a pointer, so the aggregate travels in registers. Under
// Fil-C the pointer must arrive with its capability: every function that
// receives one reads through it.
use std::mem::ManuallyDrop;

#[repr(C)]
pub struct Seg {
    n: u64,
}

fn seg(n: u64) -> *mut Seg {
    Box::into_raw(Box::new(Seg { n }))
}

#[repr(C)]
pub struct Pair {
    p: *mut Seg,
    ok: bool,
}

#[repr(C)]
pub union U {
    p: *mut Seg,
    e: i32,
}

// diplomat's result type: a union of the value and the error, and a flag.
#[repr(C)]
pub union Val<T, E> {
    ok: ManuallyDrop<T>,
    err: ManuallyDrop<E>,
}
#[repr(C)]
pub struct Res<T, E> {
    v: Val<T, E>,
    is_ok: bool,
}

#[repr(C)]
pub struct Slice {
    p: *const u8,
    len: usize,
}

#[repr(C)]
pub struct FloatPtr {
    x: f64,
    p: *const u64,
}

#[repr(C)]
pub struct TwoPtrs {
    a: *const u64,
    b: *const u64,
}

// A union whose pointer member is in its second word, while its first word
// carries a pointer that was stored through the byte view.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct CountPtr {
    n: u64,
    p: *const u64,
}
#[repr(C)]
pub union Hidden {
    s: CountPtr,
    b: [u8; 16],
}

// Rust returns to C.
#[no_mangle]
pub extern "C" fn rs_pair() -> Pair {
    Pair { p: seg(1), ok: true }
}
#[no_mangle]
pub extern "C" fn rs_union() -> U {
    U { p: seg(2) }
}
#[no_mangle]
pub extern "C" fn rs_res() -> Res<Box<Seg>, i32> {
    Res { v: Val { ok: ManuallyDrop::new(Box::new(Seg { n: 3 })) }, is_ok: true }
}
#[no_mangle]
pub extern "C" fn rs_slice() -> Slice {
    static B: [u8; 3] = [4, 5, 6];
    Slice { p: B.as_ptr(), len: 3 }
}
#[no_mangle]
pub extern "C" fn rs_float_ptr() -> FloatPtr {
    static X: u64 = 7;
    FloatPtr { x: 0.5, p: &X }
}

#[no_mangle]
pub extern "C" fn rs_hidden() -> Hidden {
    static X: u64 = 9;
    let mut h = Hidden { b: [0; 16] };
    unsafe { std::ptr::write(h.b.as_mut_ptr() as *mut *const u64, &X) };
    h
}

// C passes to Rust.
#[no_mangle]
pub extern "C" fn rs_read_hidden(h: Hidden) -> u64 {
    unsafe { *std::ptr::read(h.b.as_ptr() as *const *const u64) + *h.s.p }
}
// The six integer registers are taken, so the slice goes on the stack.
#[no_mangle]
pub extern "C" fn rs_stack(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64, s: Slice) -> u64 {
    a + b + c + d + e + f + rs_sum_slice(s)
}
#[no_mangle]
pub extern "C" fn rs_sum_slice(s: Slice) -> u64 {
    unsafe { std::slice::from_raw_parts(s.p, s.len).iter().map(|&b| b as u64).sum() }
}
#[no_mangle]
pub extern "C" fn rs_read_pair(s: Pair) -> u64 {
    if s.ok { unsafe { (*s.p).n } } else { 0 }
}
#[no_mangle]
pub extern "C" fn rs_read_union(u: U) -> u64 {
    unsafe { (*u.p).n }
}
#[no_mangle]
pub extern "C" fn rs_read_two(s: TwoPtrs, f: FloatPtr) -> u64 {
    unsafe { *s.a + *s.b + *f.p + f.x as u64 }
}

// Rust calls C: Rust receives a returned aggregate and passes one.
extern "C" {
    fn c_pair(n: u64) -> Pair;
    fn c_union(n: u64) -> U;
    fn c_sum_slice(s: Slice) -> u64;
    fn c_read_pair(s: Pair) -> u64;
}

#[no_mangle]
pub extern "C" fn rs_calls_c() -> u64 {
    unsafe {
        let p = c_pair(10);
        let u = c_union(20);
        let b = [1u8, 2, 3, 4];
        let total = (*p.p).n + (*u.p).n + c_sum_slice(Slice { p: b.as_ptr(), len: 4 });
        total + c_read_pair(Pair { p: seg(30), ok: true })
    }
}
