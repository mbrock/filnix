{ ports, ... }:
with ports;
[
  # The classic locale folds only ASCII capitals. Avoid loading C++ facets
  # just to compare a character in the Infinity and NaN spellings.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace double-conversion/string-to-double.cc \
        --replace-fail '#include <locale>' "" \
        --replace-fail 'static const std::ctype<char>& cType =
            std::use_facet<std::ctype<char> >(std::locale::classic());
        return cType.tolower(ch);' "return ch >= 'A' && ch <= 'Z' ? ch + ('a' - 'A') : ch;"
    '';
  }))
]
