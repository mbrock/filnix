const {GLib, GObject, Gio} = imports.gi;
const System = imports.system;

const Counter = GObject.registerClass({
  Properties: {
    count: GObject.ParamSpec.int('count', '', '', GObject.ParamFlags.READWRITE, 0, 1000, 0),
  },
  Signals: {bumped: {param_types: [GObject.TYPE_INT]}},
}, class Counter extends GObject.Object {
  bump() {
    this.count += 1;
    this.emit('bumped', this.count);
  }
});

const c = new Counter();
let seen = 0;
c.connect('bumped', (_o, n) => { seen = n; });
c.connect('notify::count', () => {});
for (let i = 0; i < 5; i++)
  c.bump();
if (c.count !== 5 || seen !== 5 || !(c instanceof GObject.Object))
  throw new Error(`counter: count=${c.count} seen=${seen}`);

const file = Gio.File.new_for_path(GLib.build_filenamev([GLib.get_current_dir(), 'out.txt']));
file.replace_contents(new TextEncoder().encode('héllo, Fil-C'), null, false,
  Gio.FileCreateFlags.NONE, null);
const [, bytes] = file.load_contents(null);
if (new TextDecoder().decode(bytes) !== 'héllo, Fil-C')
  throw new Error('Gio round trip');

try {
  Gio.File.new_for_path('/nonexistent/x').load_contents(null);
  throw new Error('expected a GError');
} catch (e) {
  if (!e.matches(Gio.IOErrorEnum, Gio.IOErrorEnum.NOT_FOUND))
    throw e;
}

// Garbage: wrappers, closures and GErrors for the collector to finalize.
for (let i = 0; i < 2000; i++) {
  const o = new Counter();
  o.connect('bumped', () => {});
  o.bump();
  try { Gio.File.new_for_path(`/nonexistent/${i}`).query_info('*', 0, null); } catch (e) {}
}
System.gc();
System.gc();

// Errors still alive when gjs-console disposes its context, whose final GC
// finalizes them: a missing typelib (a plain JS Error) and a Gio GError.
globalThis.keptErrors = [];
try { imports.gi.NoSuchNamespace; } catch (e) { keptErrors.push(e); }
try { Gio.File.new_for_path('/nonexistent/kept').load_contents(null); } catch (e) { keptErrors.push(e); }
if (!(keptErrors[1] instanceof Gio.IOErrorEnum))
  throw new Error('kept GError');
print('gjs ok');
