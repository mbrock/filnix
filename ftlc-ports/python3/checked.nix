{ ports, final, ... }:
with ports;
[
  # Keep GC links and tagged stack references in pointer slots. The bytecode
  # specializer and packed traceback frames can put pointers between slots.
  (patch ./checked.patch)
  (patch ./checked-allocations.patch)
  (use (old: {
    buildInputs = with final; [
      bzip2
      ncurses
      sqlite
      xz
      zlib
      zstd
    ];
    postPatch = old.postPatch + ''
      # Fail the install if the checked interpreter cannot compile the library.
      substituteInPlace Makefile.pre.in --replace-fail \
        '-PYTHONPATH=$(DESTDIR)$(LIBDEST)' 'PYTHONPATH=$(DESTDIR)$(LIBDEST)'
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
      # The checked scanner lacks scansets. Static linking makes the
      # ncurses header version authoritative.
      substituteInPlace Modules/_cursesmodule.c --replace-fail \
        'const char *str = curses_version();' 'const char *str = NULL;'
      # The checked socket calls do not yet support ancillary messages.
      sed -i '/^#include "socketmodule.h"/a #undef CMSG_LEN\n#undef CMSG_SPACE' Modules/socketmodule.c
      # Use fcntl for nonblocking sockets. Checked ioctl rejects FIONBIO.
      substituteInPlace Modules/socketmodule.c --replace-fail 'defined(FIONBIO)' '0'
      # Use CPython's no-fork path so asyncio can import subprocess.
      sed -i 's/^_can_fork_exec = .*/_can_fork_exec = False/' Lib/subprocess.py
    '';
    configurePhase = ''
      # Some configure probes only check for a declaration. Disable the
      # optional interfaces that the checked linker cannot call yet.
      for fn in fork vfork pause sigaltstack sigaction sigfillset pthread_sigmask sigwait \
                sigwaitinfo sigtimedwait sigpending eventfd timerfd_create memfd_create setgroups strerror_r \
                epoll_create epoll_create1; do
        export ac_cv_func_$fn=no
      done
      # The checked linker rejects Autoconf's char(void) prototypes for
      # these functions. The extension modules include the actual headers.
      for fn in bind_double column_decltype complete progress_handler result_double set_authorizer trace_v2 serialize; do
        export ac_cv_lib_sqlite3_sqlite3_$fn=yes
      done
      # FTLC declares sockaddr_alg, but sendmsg_afalg needs the ancillary
      # message support that we disable in socketmodule.c above.
      export ac_cv_struct_sockaddr_alg=no
      export ac_cv_gcc_asm_for_x64=no ac_cv_gcc_asm_for_x87=no
      export ac_cv_header_sys_xattr_h=no ac_cv_header_sys_syscall_h=no ac_cv_header_sys_resource_h=no
      # Readline uses setjmp, which checked FTLC rejects in threaded programs.
      for mod in readline _decimal \
                 _multiprocessing _posixshmem _posixsubprocess _hmac _blake2 mmap resource termios fcntl; do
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
      $out/bin/python3 -I -X faulthandler - <<'PY'
      import bz2, curses.panel, lzma, marshal, select, socket, sqlite3, threading, zlib
      import faulthandler, re, sys, weakref
      from compression import zstd
      assert faulthandler.is_enabled()
      assert faulthandler.disable()
      def frames(n):
          if n:
              yield from frames(n - 1)
          else:
              yield sys._getframe()
      gen = frames(100)
      ref = weakref.ref(gen)
      frame, = gen
      assert frame.f_locals["n"] == 0 and ref() is gen
      match = re.fullmatch(r"((a|b)+)b", "ab" * 1000)
      assert match.groups() == ("ab" * 999 + "a", "a")
      for codec in (bz2, lzma, zlib, zstd):
          assert codec.decompress(codec.compress(b"hello")) == b"hello"
      db = sqlite3.connect(":memory:")
      db.create_function("twice", 1, lambda x: x * 2)
      assert db.execute("select twice(?)", (1.25,)).fetchone() == (2.5,)
      db.close()
      assert socket.inet_aton("127.1") == bytes([127, 0, 0, 1])
      assert "127.0.0.1" in socket.gethostbyaddr("127.0.0.1")[2]
      assert socket.getservbyport(80, "tcp") == "http"
      assert socket.getprotobyname("udp") == socket.IPPROTO_UDP
      a, b = socket.socketpair()
      with a, b:
          b.settimeout(1)
          a.sendall(b"abc")
          assert select.select([b], [], [], 1)[0] == [b]
          assert b.recv(3) == b"abc"
      assert marshal.loads(marshal.dumps(2**130)) == 2**130
      result = []
      for i in range(20):
          worker = threading.Thread(target=result.append, args=(i,))
          worker.start()
          worker.join()
      assert result == list(range(20))
      PY
      PYTHONPATH=$PWD/Lib $out/bin/python3 -B -m unittest test.test_float test.test_bool \
        test.test_enumerate test.test_binop test.test_operator test.test_slice test.test_iter \
        test.test_sqlite3.test_userfunctions test.test_zstd test.test_select
    '';
  }))
]
