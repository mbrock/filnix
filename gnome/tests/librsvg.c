/* Checks the Fil-C librsvg three ways on a 64x64 SVG whose top-left
 * quarter is red and whose background is blue: rendering through the C API
 * into a Cairo surface, loading the SVG through gdk-pixbuf's SVG loader,
 * and loading the PNG that rsvg-convert wrote (argv[2]). */
#include <librsvg/rsvg.h>
#include <gdk-pixbuf/gdk-pixbuf.h>
#include <stdio.h>
#include <string.h>

static const char svg[] =
    "<svg xmlns='http://www.w3.org/2000/svg' width='64' height='64'>"
    "<rect width='64' height='64' fill='#0000ff'/>"
    "<rect width='32' height='32' fill='#ff0000'/>"
    "</svg>";

static int failures;

static void expect(const char *what, int x, int y, int r, int g, int b,
                   int er, int eg, int eb)
{
    int ok = r == er && g == eg && b == eb;
    printf("%s (%d,%d): %d %d %d %s\n", what, x, y, r, g, b, ok ? "ok" : "WRONG");
    if (!ok)
        failures++;
}

static void check_pixbuf(const char *what, GdkPixbuf *pb)
{
    int n = gdk_pixbuf_get_n_channels(pb), rs = gdk_pixbuf_get_rowstride(pb);
    const guchar *d = gdk_pixbuf_read_pixels(pb);
    if (gdk_pixbuf_get_width(pb) != 64 || gdk_pixbuf_get_height(pb) != 64) {
        printf("%s: size %dx%d WRONG\n", what, gdk_pixbuf_get_width(pb),
               gdk_pixbuf_get_height(pb));
        failures++;
        return;
    }
    const guchar *p = d + 8 * rs + 8 * n, *q = d + 48 * rs + 48 * n;
    expect(what, 8, 8, p[0], p[1], p[2], 255, 0, 0);
    expect(what, 48, 48, q[0], q[1], q[2], 0, 0, 255);
}

int main(int argc, char **argv)
{
    GError *err = NULL;
    RsvgHandle *h = rsvg_handle_new_from_data((const guint8 *)svg, strlen(svg), &err);
    if (!h) {
        printf("rsvg_handle_new_from_data: %s\n", err->message);
        return 1;
    }
    cairo_surface_t *s = cairo_image_surface_create(CAIRO_FORMAT_ARGB32, 64, 64);
    cairo_t *cr = cairo_create(s);
    RsvgRectangle vp = {0, 0, 64, 64};
    if (!rsvg_handle_render_document(h, cr, &vp, &err)) {
        printf("rsvg_handle_render_document: %s\n", err->message);
        return 1;
    }
    cairo_surface_flush(s);
    const unsigned char *d = cairo_image_surface_get_data(s);
    int st = cairo_image_surface_get_stride(s);
    /* ARGB32 is a native-endian word: bytes B, G, R, A on x86. */
    const unsigned char *p = d + 8 * st + 8 * 4, *q = d + 48 * st + 48 * 4;
    expect("cairo", 8, 8, p[2], p[1], p[0], 255, 0, 0);
    expect("cairo", 48, 48, q[2], q[1], q[0], 0, 0, 255);
    cairo_destroy(cr);
    cairo_surface_destroy(s);
    g_object_unref(h);

    GdkPixbuf *pb = gdk_pixbuf_new_from_file(argv[1], &err);
    if (!pb) {
        printf("gdk-pixbuf %s: %s\n", argv[1], err->message);
        return 1;
    }
    check_pixbuf("gdk-pixbuf svg loader", pb);
    g_object_unref(pb);

    pb = gdk_pixbuf_new_from_file(argv[2], &err);
    if (!pb) {
        printf("gdk-pixbuf %s: %s\n", argv[2], err->message);
        return 1;
    }
    check_pixbuf("rsvg-convert png", pb);
    g_object_unref(pb);

    if (failures)
        return 1;
    puts("librsvg ok");
    return 0;
}
