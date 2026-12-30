{ ports, ... }:
with ports;
[
  # FTLC selects the local three-argument overload for a four-argument call.
  (use (old: {
    postPatch = (old.postPatch or "") + ''
      # Each private mapping is a snapshot. Read it into a checked buffer.
      cp ${./snapshot.h} snapshot.h
      sed -i '/^#include <sys\/mman.h>/a #include "snapshot.h"
        s/\bmmap( /read_snapshot( /g; s/\bmunmap( /free_snapshot( /g' \
        fec_create.cc fec_repair.cc nrep_stats.cc reproduce.cc
      # Checked fork and worker threads cannot coexist. Use serial FEC.
      substituteInPlace main.cc --replace-fail 'sysconf( _SC_THREAD_THREADS_MAX )' '-1L'
      sed -i '/^void xinit_mutex/,/^inline void set_le/{ /^inline void set_le/!d; };
        /^inline void set_le/i unsigned long out_size;
        s/pthread_mutex_lock( \&cmutex );/;/' fec_create.cc
      sed -i '/^  if( fec_random ) num_workers = 1;/,/^    }$/c\  num_workers = 1;' fec_create.cc
      sed -i '/^  else if( num_workers > 1 )$/,/^    }$/d' fec_create.cc
      substituteInPlace fec_repair.cc \
        --replace-fail 'void replace_dirname(' 'void replace_repair_dirname(' \
        --replace-fail 'replace_dirname( input_filename, cl_fec_filename,' \
                       'replace_repair_dirname( input_filename, cl_fec_filename,'
    '';
  }))
]
