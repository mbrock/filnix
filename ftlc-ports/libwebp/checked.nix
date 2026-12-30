{ ports, ... }:
with ports;
[
  # Checked FTLC cannot lower WebP's SSE2 intrinsics.
  (addCMakeFlag "-DWEBP_ENABLE_SIMD=OFF")
  (addCMakeFlag "-DWEBP_USE_THREAD=OFF")
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Keep the allocation's bounds when aligning the pixel buffer.
      sed -i '/^#define WEBP_ALIGN(PTR)/,+1c\#define WEBP_ALIGN(PTR) ((uint8_t*)(PTR) + (-(uintptr_t)(PTR) \& WEBP_ALIGN_CST))' src/utils/utils.h
      # No x86 dispatch is needed in a scalar build.
      substituteInPlace src/dsp/cpu.c \
        --replace-fail '#if defined(__i386__) || defined(__x86_64__) || defined(WEBP_HAVE_MSC_CPUID)' '#if 0'
      substituteInPlace src/dec/vp8_dec.c \
        --replace-fail 'VP8GetCPUInfo != NULL && VP8GetCPUInfo(kSlowSSSE3)' '0'
      substituteInPlace sharpyuv/sharpyuv_gamma.c \
        --replace-fail 'logf(' 'log(' --replace-fail 'expf(' 'exp(' --replace-fail 'sqrtf(' 'sqrt('
    '';
  }))
]
