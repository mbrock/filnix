/* Loads a page over HTTPS in a WebKitWebView and waits for the <video> on
 * it to play for two seconds, then saves a snapshot of the view as a PNG.
 *
 * The server's self-signed certificate is the only one the network session
 * accepts for localhost, so the page loads only after a full TLS handshake
 * in the network process. The check fails if the load fails, the video
 * reports an error, the web process dies, or four minutes pass.
 *
 * Usage: check URI CERT.pem SNAPSHOT.png */
#include <webkit/webkit.h>
#include <stdio.h>
#include <string.h>

static GMainLoop *loop;
static int status = 1;
static const char *snapshot_path;

static const char *probe =
    "(() => { const v = document.getElementById('v');"
    "  return JSON.stringify({ title: document.title, url: location.href,"
    "    ready: v.readyState, network: v.networkState,"
    "    error: v.error && v.error.code, time: v.currentTime,"
    "    paused: v.paused,"
    "    frames: v.getVideoPlaybackQuality().totalVideoFrames,"
    "    size: v.videoWidth + 'x' + v.videoHeight }); })()";

static void snapshotted(GObject *object, GAsyncResult *result, gpointer data)
{
    GError *error = NULL;
    GdkTexture *texture = webkit_web_view_get_snapshot_finish(
        WEBKIT_WEB_VIEW(object), result, &error);
    if (!texture) {
        fprintf(stderr, "snapshot: %s\n", error->message);
    } else if (!gdk_texture_save_to_png(texture, snapshot_path)) {
        fprintf(stderr, "could not write %s\n", snapshot_path);
    } else {
        printf("snapshot %dx%d saved\n", gdk_texture_get_width(texture),
               gdk_texture_get_height(texture));
        status = 0;
    }
    g_clear_object(&texture);
    g_main_loop_quit(loop);
}

static void evaluated(GObject *object, GAsyncResult *result, gpointer data)
{
    WebKitWebView *view = WEBKIT_WEB_VIEW(object);
    GError *error = NULL;
    JSCValue *value = webkit_web_view_evaluate_javascript_finish(view, result,
                                                                 &error);
    if (!value) {
        fprintf(stderr, "evaluate_javascript: %s\n", error->message);
        g_main_loop_quit(loop);
        return;
    }
    char *text = jsc_value_to_string(value);
    printf("video: %s\n", text);
    if (strstr(text, "\"error\":null") == NULL)
        g_main_loop_quit(loop);
    else if (g_str_has_prefix(webkit_web_view_get_title(view), "playing ")) {
        g_source_remove_by_user_data(view);
        webkit_web_view_get_snapshot(view, WEBKIT_SNAPSHOT_REGION_VISIBLE,
                                     WEBKIT_SNAPSHOT_OPTIONS_NONE, NULL,
                                     snapshotted, NULL);
    }
    g_free(text);
    g_object_unref(value);
}

static gboolean ask(gpointer view)
{
    webkit_web_view_evaluate_javascript(view, probe, -1, NULL, NULL, NULL,
                                        evaluated, NULL);
    return G_SOURCE_CONTINUE;
}

static void load_changed(WebKitWebView *view, WebKitLoadEvent event, gpointer data)
{
    printf("load event %d\n", event);
    if (event == WEBKIT_LOAD_FINISHED)
        g_timeout_add_seconds(1, ask, view);
}

static gboolean load_failed(WebKitWebView *view, WebKitLoadEvent event,
                            char *uri, GError *error, gpointer data)
{
    fprintf(stderr, "load of %s failed: %s\n", uri, error->message);
    g_main_loop_quit(loop);
    return TRUE;
}

static gboolean tls_failed(WebKitWebView *view, char *uri,
                           GTlsCertificate *certificate,
                           GTlsCertificateFlags errors, gpointer data)
{
    fprintf(stderr, "TLS errors 0x%x for %s\n", errors, uri);
    g_main_loop_quit(loop);
    return TRUE;
}

static void web_process_terminated(WebKitWebView *view,
                                   WebKitWebProcessTerminationReason reason,
                                   gpointer data)
{
    fprintf(stderr, "web process terminated: %d\n", reason);
    g_main_loop_quit(loop);
}

static gboolean timeout(gpointer data)
{
    fprintf(stderr, "timed out\n");
    g_main_loop_quit(loop);
    return G_SOURCE_REMOVE;
}

int main(int argc, char **argv)
{
    if (argc != 4) {
        fprintf(stderr, "usage: %s URI CERT.pem SNAPSHOT.png\n", argv[0]);
        return 2;
    }
    snapshot_path = argv[3];
    setvbuf(stdout, NULL, _IOLBF, 0);
    gtk_init();
    loop = g_main_loop_new(NULL, FALSE);

    GError *error = NULL;
    GTlsCertificate *certificate = g_tls_certificate_new_from_file(argv[2],
                                                                   &error);
    if (!certificate) {
        fprintf(stderr, "certificate: %s\n", error->message);
        return 1;
    }

    WebKitNetworkSession *session = webkit_network_session_new_ephemeral();
    webkit_network_session_allow_tls_certificate_for_host(session, certificate,
                                                          "localhost");
    WebKitWebView *view = g_object_new(WEBKIT_TYPE_WEB_VIEW,
                                       "network-session", session, NULL);
    WebKitSettings *settings = webkit_web_view_get_settings(view);
    webkit_settings_set_hardware_acceleration_policy(
        settings, WEBKIT_HARDWARE_ACCELERATION_POLICY_NEVER);
    webkit_settings_set_media_playback_requires_user_gesture(settings, FALSE);

    GtkWidget *window = gtk_window_new();
    gtk_window_set_default_size(GTK_WINDOW(window), 640, 480);
    gtk_window_set_child(GTK_WINDOW(window), GTK_WIDGET(view));
    gtk_window_present(GTK_WINDOW(window));

    g_signal_connect(view, "load-changed", G_CALLBACK(load_changed), NULL);
    g_signal_connect(view, "load-failed", G_CALLBACK(load_failed), NULL);
    g_signal_connect(view, "load-failed-with-tls-errors",
                     G_CALLBACK(tls_failed), NULL);
    g_signal_connect(view, "web-process-terminated",
                     G_CALLBACK(web_process_terminated), NULL);
    g_timeout_add_seconds(240, timeout, NULL);

    webkit_web_view_load_uri(view, argv[1]);
    g_main_loop_run(loop);
    printf(status ? "webkitgtk https media failed\n"
                  : "webkitgtk https media ok\n");
    return status;
}
