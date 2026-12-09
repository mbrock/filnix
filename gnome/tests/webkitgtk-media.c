/* Loads a local page with a <video> in a WebKitWebView and asks the page
 * every second how far the video has played. It succeeds once the video
 * has played for two seconds, and fails if the video reports an error, the
 * web process dies, or four minutes pass. The web process plays the video
 * through GStreamer and paints its frames into the view. */
#include <webkit/webkit.h>
#include <stdio.h>
#include <string.h>

static GMainLoop *loop;
static int status = 1;

static const char *probe =
    "(() => { const v = document.getElementById('v');"
    "  return JSON.stringify({ title: document.title, ready: v.readyState,"
    "    network: v.networkState, error: v.error && v.error.code,"
    "    time: v.currentTime, paused: v.paused,"
    "    frames: v.getVideoPlaybackQuality().totalVideoFrames,"
    "    size: v.videoWidth + 'x' + v.videoHeight }); })()";

static void evaluated(GObject *object, GAsyncResult *result, gpointer data)
{
    GError *error = NULL;
    JSCValue *value = webkit_web_view_evaluate_javascript_finish(
        WEBKIT_WEB_VIEW(object), result, &error);
    if (!value) {
        fprintf(stderr, "evaluate_javascript: %s\n", error->message);
        g_main_loop_quit(loop);
        return;
    }
    char *text = jsc_value_to_string(value);
    printf("video: %s\n", text);
    if (strstr(text, "\"error\":null") == NULL)
        g_main_loop_quit(loop);
    else if (g_str_has_prefix(webkit_web_view_get_title(WEBKIT_WEB_VIEW(object)),
                              "playing ")) {
        status = 0;
        g_main_loop_quit(loop);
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

static void load_failed(WebKitWebView *view, WebKitLoadEvent event, char *uri,
                        GError *error, gpointer data)
{
    fprintf(stderr, "load failed: %s\n", error->message);
    g_main_loop_quit(loop);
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
    setvbuf(stdout, NULL, _IOLBF, 0);
    gtk_init();
    loop = g_main_loop_new(NULL, FALSE);

    WebKitNetworkSession *session = webkit_network_session_new_ephemeral();
    WebKitWebView *view = g_object_new(WEBKIT_TYPE_WEB_VIEW,
                                       "network-session", session, NULL);
    WebKitSettings *settings = webkit_web_view_get_settings(view);
    webkit_settings_set_hardware_acceleration_policy(
        settings, WEBKIT_HARDWARE_ACCELERATION_POLICY_NEVER);
    webkit_settings_set_media_playback_requires_user_gesture(settings, FALSE);

    GtkWidget *window = gtk_window_new();
    gtk_window_set_default_size(GTK_WINDOW(window), 640, 400);
    gtk_window_set_child(GTK_WINDOW(window), GTK_WIDGET(view));
    gtk_window_present(GTK_WINDOW(window));

    g_signal_connect(view, "load-changed", G_CALLBACK(load_changed), NULL);
    g_signal_connect(view, "load-failed", G_CALLBACK(load_failed), NULL);
    g_signal_connect(view, "web-process-terminated",
                     G_CALLBACK(web_process_terminated), NULL);
    g_timeout_add_seconds(240, timeout, NULL);

    webkit_web_view_load_uri(view, argv[1]);
    g_main_loop_run(loop);
    printf(status ? "webkitgtk media failed\n" : "webkitgtk media ok\n");
    return status;
}
