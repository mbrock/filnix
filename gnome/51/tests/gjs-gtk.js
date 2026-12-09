imports.gi.versions.Gtk = '4.0';
const {GLib, GObject, Gtk} = imports.gi;
const System = imports.system;

// 77 tells the check that Broadway is not listening yet.
if (!Gtk.init_check())
    System.exit(77);

const Clicker = GObject.registerClass(class Clicker extends Gtk.Button {
    _init() {
        super._init({label: 'Click'});
        this.clicks = 0;
    }

    vfunc_clicked() {
        this.clicks += 1;
    }
});

const win = new Gtk.Window({title: 'gjs on Fil-C', default_width: 200, default_height: 100});
const box = new Gtk.Box({orientation: Gtk.Orientation.VERTICAL, spacing: 6});
const label = new Gtk.Label({label: 'hello'});
const button = new Clicker();
button.connect('clicked', () => {
    label.label = `clicked ${button.clicks}`;
});
box.append(label);
box.append(button);
win.set_child(box);
win.present();

const loop = GLib.MainLoop.new(null, false);
GLib.timeout_add(GLib.PRIORITY_DEFAULT, 300, () => {
    button.emit('clicked');
    button.emit('clicked');
    System.gc();
    loop.quit();
    return GLib.SOURCE_REMOVE;
});
loop.run();

if (label.label !== 'clicked 2' || button.clicks !== 2 || !win.get_visible())
    throw new Error(`gtk: label=${label.label} clicks=${button.clicks}`);

win.destroy();
System.gc();
System.gc();
print('gtk ok');
