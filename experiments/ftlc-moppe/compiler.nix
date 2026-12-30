# Use the ELF writer from ftlc-ptr without turning on pointer instrumentation.
{ ftlc-ptr }:
ftlc-ptr.overrideAttrs (old: {
  pname = "ftlc-moppe";
  patches = old.patches ++ [ ./ftlc.patch ];
})
