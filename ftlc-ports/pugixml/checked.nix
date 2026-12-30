{ ports, ... }:
with ports;
[
  # FTLC loses the default function tokens in static initialization. Set
  # them at startup, before the application can install its own callbacks.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      substituteInPlace src/pugixml.cpp \
        --replace-fail 'typedef xml_memory_management_function_storage<int> xml_memory;' \
          'typedef xml_memory_management_function_storage<int> xml_memory;
           __attribute__((constructor)) static void init_xml_memory() {
             xml_memory::allocate = default_allocate;
             xml_memory::deallocate = default_deallocate;
           }'
    '';
  }))
]
