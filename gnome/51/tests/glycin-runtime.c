/* Decodes a PNG and a JPEG through libglycin-2 and compares the pixels with
   GdkPixbuf's decode of the same files. GdkPixbuf first encodes a test
   pattern into both files. The PNG has an alpha channel and must decode to
   the same bytes. The JPEG goes through different decoders (image-rs in
   glycin, libjpeg in GdkPixbuf), so its pixels may differ by rounding.

   The first argument selects glycin's sandbox: "none" runs the loaders
   directly, and "auto" lets glycin choose, as applications do. The Fil-C
   bubblewrap cannot start, so automatic selection must also run them
   without the sandbox. */
#include <glycin.h>
#include <gdk-pixbuf/gdk-pixbuf.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { WIDTH = 67, HEIGHT = 41 };

static GdkPixbuf *pattern(gboolean alpha)
{
    GdkPixbuf *p = gdk_pixbuf_new(GDK_COLORSPACE_RGB, alpha, 8, WIDTH, HEIGHT);
    int stride = gdk_pixbuf_get_rowstride(p);
    int channels = gdk_pixbuf_get_n_channels(p);
    guchar *pixels = gdk_pixbuf_get_pixels(p);
    for (int y = 0; y < HEIGHT; y++)
        for (int x = 0; x < WIDTH; x++) {
            guchar *px = pixels + y * stride + x * channels;
            /* Smooth gradients, so JPEG keeps them nearly intact. */
            px[0] = x * 255 / (WIDTH - 1);
            px[1] = y * 255 / (HEIGHT - 1);
            px[2] = (x + y) * 255 / (WIDTH + HEIGHT - 2);
            if (alpha)
                px[3] = (x * 7 + y * 13) % 256;
        }
    return p;
}

static void save(GdkPixbuf *p, const char *path, const char *type)
{
    GError *error = NULL;
    if (!gdk_pixbuf_save(p, path, type, &error, NULL)) {
        fprintf(stderr, "saving %s: %s\n", path, error->message);
        exit(1);
    }
}

/* Decodes PATH with glycin and with GdkPixbuf and returns the largest
   difference of any channel, or exits on an error. */
static int compare(const char *path, GlySandboxSelector sandbox,
                   GlyMemoryFormatSelection format, GlyMemoryFormat expected,
                   int channels, const char *mime)
{
    GError *error = NULL;
    GFile *file = g_file_new_for_path(path);
    GlyLoader *loader = gly_loader_new(file);
    gly_loader_set_sandbox_selector(loader, sandbox);
    gly_loader_set_accepted_memory_formats(loader, format);
    GlyImage *image = gly_loader_load(loader, &error);
    if (!image) {
        fprintf(stderr, "glycin loading %s: %s\n", path, error->message);
        exit(1);
    }
    if (strcmp(gly_image_get_mime_type(image), mime) != 0) {
        fprintf(stderr, "%s: mime type %s\n", path, gly_image_get_mime_type(image));
        exit(1);
    }
    GlyFrame *frame = gly_image_next_frame(image, &error);
    if (!frame) {
        fprintf(stderr, "glycin decoding %s: %s\n", path, error->message);
        exit(1);
    }
    if (gly_frame_get_width(frame) != WIDTH || gly_frame_get_height(frame) != HEIGHT ||
        gly_frame_get_memory_format(frame) != expected) {
        fprintf(stderr, "%s: %ux%u in format %d\n", path, gly_frame_get_width(frame),
                gly_frame_get_height(frame), gly_frame_get_memory_format(frame));
        exit(1);
    }
    gsize size;
    const guchar *glycin_pixels = g_bytes_get_data(gly_frame_get_buf_bytes(frame), &size);
    guint glycin_stride = gly_frame_get_stride(frame);
    g_assert_cmpuint(size, >=, (gsize)glycin_stride * (HEIGHT - 1) + WIDTH * channels);

    GdkPixbuf *reference = gdk_pixbuf_new_from_file(path, &error);
    if (!reference) {
        fprintf(stderr, "GdkPixbuf loading %s: %s\n", path, error->message);
        exit(1);
    }
    g_assert_cmpint(gdk_pixbuf_get_n_channels(reference), ==, channels);
    const guchar *reference_pixels = gdk_pixbuf_read_pixels(reference);
    int reference_stride = gdk_pixbuf_get_rowstride(reference);

    int largest = 0;
    for (int y = 0; y < HEIGHT; y++)
        for (int i = 0; i < WIDTH * channels; i++) {
            int d = abs(glycin_pixels[y * glycin_stride + i] -
                        reference_pixels[y * reference_stride + i]);
            if (d > largest)
                largest = d;
        }
    printf("%s: %ux%u, largest difference %d\n", path, WIDTH, HEIGHT, largest);

    g_object_unref(reference);
    g_object_unref(frame);
    g_object_unref(image);
    g_object_unref(loader);
    g_object_unref(file);
    return largest;
}

int main(int argc, char **argv)
{
    if (argc != 2 || (strcmp(argv[1], "auto") && strcmp(argv[1], "none"))) {
        fprintf(stderr, "usage: %s auto|none\n", argv[0]);
        return 2;
    }
    GlySandboxSelector sandbox = strcmp(argv[1], "auto") == 0
                                     ? GLY_SANDBOX_SELECTOR_AUTO
                                     : GLY_SANDBOX_SELECTOR_NOT_SANDBOXED;

    GdkPixbuf *rgba = pattern(TRUE), *rgb = pattern(FALSE);
    save(rgba, "pattern.png", "png");
    save(rgb, "pattern.jpeg", "jpeg");

    int png = compare("pattern.png", sandbox, GLY_MEMORY_SELECTION_R8G8B8A8,
                      GLY_MEMORY_R8G8B8A8, 4, "image/png");
    int jpeg = compare("pattern.jpeg", sandbox, GLY_MEMORY_SELECTION_R8G8B8,
                       GLY_MEMORY_R8G8B8, 3, "image/jpeg");
    if (png != 0 || jpeg > 8)
        return 1;
    printf("glycin ok\n");
    return 0;
}
