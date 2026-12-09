/* Loads a data: page in a WebKitWebView and reads the page back through
 * JavaScript. The view lives in a GTK 4 window on a broadway display, so
 * the UI process, the network process and the web process all start, and
 * the web process parses the page and runs its script. */
#include <webkit/webkit.h>
#include <stdio.h>
#include <stdlib.h>

static GMainLoop *loop;
static int status = 1;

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
    printf("page says: %s\n", text);
    if (!g_strcmp0(text, "filc 42"))
        status = 0;
    g_free(text);
    g_object_unref(value);
    g_main_loop_quit(loop);
}

static void load_changed(WebKitWebView *view, WebKitLoadEvent event, gpointer data)
{
    printf("load event %d\n", event);
    if (event != WEBKIT_LOAD_FINISHED)
        return;
    printf("title: %s\n", webkit_web_view_get_title(view));
    webkit_web_view_evaluate_javascript(view,
        "document.title + ' ' + document.getElementById('n').textContent",
        -1, NULL, NULL, NULL, evaluated, NULL);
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

int main(void)
{
    gtk_init();
    loop = g_main_loop_new(NULL, FALSE);

    WebKitNetworkSession *session = webkit_network_session_new_ephemeral();
    WebKitWebView *view = g_object_new(WEBKIT_TYPE_WEB_VIEW,
                                       "network-session", session, NULL);
    WebKitSettings *settings = webkit_web_view_get_settings(view);
    webkit_settings_set_hardware_acceleration_policy(
        settings, WEBKIT_HARDWARE_ACCELERATION_POLICY_NEVER);

    GtkWidget *window = gtk_window_new();
    gtk_window_set_default_size(GTK_WINDOW(window), 400, 300);
    gtk_window_set_child(GTK_WINDOW(window), GTK_WIDGET(view));
    gtk_window_present(GTK_WINDOW(window));

    g_signal_connect(view, "load-changed", G_CALLBACK(load_changed), NULL);
    g_signal_connect(view, "load-failed", G_CALLBACK(load_failed), NULL);
    g_signal_connect(view, "web-process-terminated",
                     G_CALLBACK(web_process_terminated), NULL);
    g_timeout_add_seconds(600, timeout, NULL);

    webkit_web_view_load_html(view,
        "<html><head><title>filc</title></head><body>"
        "<p id='n'></p><script>"
        "document.getElementById('n').textContent = String(6 * 7);"
        "</script></body></html>",
        "about:blank");

    g_main_loop_run(loop);
    printf(status ? "webkitgtk FAILED\n" : "webkitgtk ok\n");
    return status;
}
