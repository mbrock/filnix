{ ports, final, ... }:
with ports;
[
  (arg {
    withMinimalDeps = true;
    allowedReferenceNames = [ ];
  })
  (patch ./openpty.patch)
  (use {
    # Link only libraries available as FTLC archives.
    buildInputs = with final; [
      bzip2
      ncurses
      readline
      sqlite
      xz
      zlib
      zstd
    ];
    nativeBuildInputs = [ final.buildPackages.pkg-config ];
    propagatedBuildInputs = [ ];
    configureFlags = [ ];
    separateDebugInfo = false;
    env.PYTHONHASHSEED = "0";
    postPatch = ''
      # FTLC can dispatch directly on the opcode when the label table is immutable.
      substituteInPlace Python/opcode_targets.h \
        --replace-fail 'static void *opcode_targets[' 'static void *const opcode_targets['

      # FTLC defines F_GETOWN_EX without struct f_owner_ex.
      substituteInPlace Modules/fcntlmodule.c --replace-fail '#ifdef F_GETOWN_EX' '#if 0'

      # FTLC still exposes these address families after socketmodule.h
      # undefines them. Only compile handlers with a matching Linux header.
      sed -i '/^#if/ {
        s/AF_QIPCRTR/HAVE_LINUX_QRTR_H/g
        s/AF_CAN\>/HAVE_LINUX_CAN_H/g
        s/AF_VSOCK/HAVE_LINUX_VM_SOCKETS_H/g
      }' Modules/socketmodule.{c,h}

      # FTLC provides functions where CPython tests for wait status macros.
      for name in WIFEXITED WEXITSTATUS WIFSIGNALED WTERMSIG WIFSTOPPED WSTOPSIG WIFCONTINUED; do
        sed -i "/^#ifdef UNION_WAIT/i #define $name $name" Modules/posixmodule.c
      done

      # sysconf raises ValueError for an unknown name. Use asyncio's send fallback.
      substituteInPlace Lib/asyncio/selector_events.py \
        --replace-fail "_HAS_SENDMSG = hasattr(socket.socket, 'sendmsg')" \
          "_HAS_SENDMSG = hasattr(socket.socket, 'sendmsg') and 'SC_IOV_MAX' in os.sysconf_names"
    '';
    preConfigure = "";
    # FTLC's static binaries run on the build machine, so configure can
    # probe its libc directly.
    configurePhase = ''
      # Use the scalar BLAKE2 implementation. FTLC reports conflicting
      # block state types when linking the SIMD translation units.
      export ax_cv_check_cflags__Werror__msse__msse2__msse3__msse4_1__msse4_2=no
      export ax_cv_check_cflags__Werror__mavx2=no
      # Autoconf declares both functions as char(void). FTLC checks those
      # declarations against SQLite's definitions at link time.
      export ac_cv_lib_sqlite3_sqlite3_column_double=yes
      export ac_cv_lib_sqlite3_sqlite3_value_double=yes
      # The probes declare initscr and update_panels as returning char.
      # pkg-config already supplies the ncursesw and panelw linker flags.
      export ac_cv_search_initscr='none required'
      export ac_cv_search_update_panels='none required'
      # FTLC provides the xattr calls but omits the Linux buffer limits.
      export CPPFLAGS='-DXATTR_SIZE_MAX=65536 -DXATTR_LIST_MAX=65536'
      ./configure --prefix="$out" --disable-shared --without-static-libpython \
        --without-ensurepip --disable-test-modules MODULE_BUILDTYPE=static \
        ac_cv_func_dlopen=no ac_cv_file__dev_ptmx=yes \
        ac_cv_func_clock_nanosleep=no ac_cv_lib_rt_clock_nanosleep=no \
        ac_cv_func_ttyname_r=no ac_cv_func_posix_spawn=no ac_cv_func_posix_spawnp=no \
        ac_cv_header_libintl_h=no ac_cv_header_langinfo_h=no \
        ac_cv_header_sys_devpoll_h=no ac_cv_header_syslog_h=no py_cv_module__remote_debugging=n/a \
        ac_cv_header_linux_tipc_h=no ac_cv_header_linux_can_h=no \
        ac_cv_header_linux_can_bcm_h=no ac_cv_header_linux_can_j1939_h=no ac_cv_header_linux_can_raw_h=no \
        ac_cv_header_linux_qrtr_h=no ac_cv_header_linux_vm_sockets_h=no \
        ac_cv_header_netpacket_packet_h=no ac_cv_header_sys_kern_control_h=no \
        CFLAGS='-O2 -DPy_STRERROR_R_GNU'
    '';
    makeFlags = [
      # Use CPython's cross-build freezer. Linking the two bootstrap tools
      # recompiles the interpreter twice.
      "PYTHON_FOR_FREEZE=${final.buildPackages.python3}/bin/python3"
      "FREEZE_MODULE_DEPS=Programs/_freeze_module.py"
      "FREEZE_MODULE_BOOTSTRAP=$(FREEZE_MODULE)"
      "FREEZE_MODULE_BOOTSTRAP_DEPS=$(FREEZE_MODULE_DEPS)"
      # The install target otherwise links a fourth copy for embedding tests.
      "--old-file=Programs/_testembed"
      "LINKFORSHARED="
      "OPT=-DNDEBUG"
      "COMPILEALL_OPTS=-j1"
    ];
    buildFlags = [ "python" ];
    postInstall = ''
      ln -s python3 $out/bin/python
      $out/bin/python3 -I - <<'PY'
      import asyncio, bz2, lzma, sqlite3, subprocess, sys, zlib
      import curses.panel, readline
      from compression import zstd
      readline.add_history("first")
      assert readline.get_history_item(1) == "first"
      assert subprocess.call([sys.executable, "-c", "raise SystemExit(7)"]) == 7
      db = sqlite3.connect(":memory:")
      db.create_function("twice", 1, lambda x: x * 2)
      assert db.execute("select twice(1.25)").fetchone() == (2.5,)
      db.close()
      PY
    '';
    disallowedReferences = [ ];
  })
]
