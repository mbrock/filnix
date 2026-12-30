{ ports, final, ... }:
with ports;
[
  (addCMakeFlag "-DZINT_STATIC=ON")
  # The C wrapper needs a thread-local error string. Keep the C++ API.
  (addCMakeFlag "-DZXING_C_API=OFF")
  (addCMakeFlag "-DCMAKE_DISABLE_PRECOMPILE_HEADERS=ON")
  (use (old: {
    postPatch =
      (old.postPatch or "")
      + ''
        sed -i 's/ZX_THREAD_LOCAL std::vector/std::vector/' core/src/GlobalHistogramBinarizer.cpp
        sed -i 's/thread_local std::vector/std::vector/' core/src/LocalGrid.cpp
        # FTLC merges the installed class and the library definition at link time.
        substituteInPlace core/src/ReaderOptions.h --replace-fail '#ifdef ZXING_INTERNAL' '#if 1'
        sed -i 's/defined(__cpp_lib_format)/0/g' core/src/{JSON.h,GTIN.cpp}
        substituteInPlace core/src/librscpp/field.h \
          --replace-fail 'std::function<T(T)> next' 'auto next' \
          --replace-fail 'x = next(x);' 'x = T(next(T(x)));'
        substituteInPlace core/src/datamatrix/DMDetector.cpp \
          --replace-fail 'const std::function<double(double)>& edgeFracToModule' 'const auto& edgeFracToModule'
        # Checked FTLC cannot suspend a checked stack in a native coroutine.
        # Collect each detector's candidates in order before visiting them.
        sed -i 's/"StdGenerator.h"/<vector>/; s/std::generator</std::vector</g' \
          core/src/{BitMatrixCursor,datamatrix/DMDetector,qrcode/QRDetector}.h
        sed -i -E '/^(static )?DetectorResults [A-Za-z]+\(/,/^}/ {
          /^\{/a DetectorResults candidates;
          s/co_yield (.*);/candidates.push_back(\1);/
          s/co_return;/return candidates;/
          /^}/i return candidates;
        }' core/src/{datamatrix/DMDetector,qrcode/QRDetector}.cpp
        # QR scans can stop at any bin. Walk each ring lazily instead of
        # allocating the whole square for an image-dependent radius.
        sed -i '/^inline std::vector<PointI> Spiral/,/^}/c#include "Spiral.h"' core/src/BitMatrixCursor.h
        cp ${./Spiral.h} core/src/Spiral.h
      ''
      + final.lib.optionalString (final.lib.hasInfix "fil-ftlc-small" final.stdenv.cc.name) ''
        sed -i '/find_package(Threads REQUIRED)/d; /target_link_libraries (ZXing PRIVATE Threads::Threads)/d' core/CMakeLists.txt
      '';
  }))
]
