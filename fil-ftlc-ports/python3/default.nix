{ ports, final, ... }:
with ports;
[
  # Keep GC links and tagged stack references in pointer slots. The bytecode
  # specializer and packed traceback frames can put pointers between slots.
  (patch ./checked.patch)
  (use (old: {
    buildInputs = with final; [
      bzip2
      zlib
    ];
    postPatch = old.postPatch + ''
      # A contended raw mutex encodes its waiter list as an integer. Use
      # FTLC's zero-initialized pthread mutex for the parking lot instead.
      substituteInPlace Python/parking_lot.c \
        --replace-fail '_PyRawMutex mutex;' 'pthread_mutex_t mutex;' \
        --replace-fail '_PyRawMutex_Lock(' 'pthread_mutex_lock(' \
        --replace-fail '_PyRawMutex_Unlock(' 'pthread_mutex_unlock('
      # Checked FTLC exposes the timezone through struct tm, and does not
      # support the raw pidfd_send_signal syscall.
      sed -i 's/^#if defined(__linux__) && !defined(__GLIBC__)$/#if 0/' Modules/timemodule.c
      sed -i 's/defined(__NR_pidfd_send_signal)/0/g' Modules/{signalmodule.c,clinic/signalmodule.c.h}
    '';
    configurePhase = ''
      # Some configure probes only check for a declaration. Disable the
      # optional interfaces that the checked linker cannot call yet.
      for fn in fork vfork pause sigaltstack sigaction sigfillset pthread_sigmask sigwait \
                sigwaitinfo sigtimedwait sigpending eventfd timerfd_create memfd_create setgroups strerror_r; do
        export ac_cv_func_$fn=no
      done
      export ac_cv_gcc_asm_for_x64=no ac_cv_gcc_asm_for_x87=no
      export ac_cv_header_sys_xattr_h=no ac_cv_header_sys_syscall_h=no ac_cv_header_sys_resource_h=no
      for mod in _curses _curses_panel readline _sqlite3 _lzma _zstd _socket _asyncio _decimal \
                 _multiprocessing _posixshmem _posixsubprocess _hmac _blake2 select mmap resource termios fcntl; do
        export py_cv_module_$mod=n/a
      done
    ''
    +
      builtins.replaceStrings
        [ "./configure " "-DPy_STRERROR_R_GNU" ]
        [
          "./configure --disable-ipv6 --without-pymalloc --without-mimalloc --without-computed-gotos "
          "-D_Py_FORCE_UTF8_LOCALE"
        ]
        old.configurePhase;
    postInstall = ''
      ln -s python3 $out/bin/python
      $out/bin/python3 -I - <<'PY'
      import bz2, marshal, threading, zlib
      assert bz2.decompress(bz2.compress(b"hello")) == b"hello"
      assert marshal.loads(marshal.dumps(2**130)) == 2**130
      result = []
      for i in range(20):
          worker = threading.Thread(target=result.append, args=(i,))
          worker.start()
          worker.join()
      assert result == list(range(20))
      PY
      PYTHONPATH=$PWD/Lib $out/bin/python3 -B -m unittest test.test_float test.test_bool \
        test.test_enumerate test.test_binop test.test_operator test.test_slice test.test_iter
    '';
  }))
]
