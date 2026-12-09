/* Runs GLib 2.90 code paths the GNOME 51 desktop depends on under Fil-C:
 * GObject's generic libffi marshaller, GIO's asynchronous file I/O on a main
 * loop, a GDBus method call between two connections on a socket pair, and
 * GIRepository calling a C function through a typelib. */
#include <gio/gio.h>
#include <girepository/girepository.h>
#include <glib/gstdio.h>
#include <stdfil.h>
#include <string.h>
#include <sys/socket.h>

/* A signal with no specialized marshaller goes through
 * g_cclosure_marshal_generic, which builds a libffi call from GValues. */
typedef struct { GObject parent; } Probe;
typedef struct { GObjectClass parent; } ProbeClass;
G_DEFINE_TYPE(Probe, probe, G_TYPE_OBJECT)
static guint probe_signal;
static void probe_init(Probe *self) { (void)self; }
static void probe_class_init(ProbeClass *klass)
{
    probe_signal = g_signal_new("mixed", G_TYPE_FROM_CLASS(klass),
                                G_SIGNAL_RUN_LAST, 0, NULL, NULL, NULL,
                                G_TYPE_STRING, 4, G_TYPE_INT, G_TYPE_STRING,
                                G_TYPE_DOUBLE,
                                /* GType is a pointer under Fil-C; ports
                                 * add the flag bit with zorptr. */
                                zorptr(G_TYPE_OBJECT,
                                       (uintptr_t)G_SIGNAL_TYPE_STATIC_SCOPE));
}

static char *on_mixed(Probe *self, int n, const char *s, double d,
                      GObject *other, gpointer data)
{
    g_assert_true(G_IS_OBJECT(other));
    g_assert_true((gpointer)self != (gpointer)other);
    ++*(int *)data;
    return g_strdup_printf("%s:%d:%.1f", s, n, d);
}

static void check_marshal(void)
{
    Probe *probe = g_object_new(probe_get_type(), NULL);
    GObject *other = g_object_new(G_TYPE_OBJECT, NULL);
    int calls = 0;
    char *result = NULL;
    g_signal_connect(probe, "mixed", G_CALLBACK(on_mixed), &calls);
    g_signal_emit(probe, probe_signal, 0, 7, "fil", 2.5, other, &result);
    g_assert_cmpint(calls, ==, 1);
    g_assert_cmpstr(result, ==, "fil:7:2.5");
    g_free(result);
    g_object_unref(other);
    g_object_unref(probe);
}

/* Asynchronous file I/O completes on the main loop through GTask. */
static void loaded(GObject *source, GAsyncResult *res, gpointer data)
{
    char *contents = NULL;
    gsize length = 0;
    GError *error = NULL;
    g_assert_true(g_file_load_contents_finish(G_FILE(source), res, &contents,
                                              &length, NULL, &error));
    g_assert_no_error(error);
    g_assert_cmpstr(contents, ==, "memory-safe GNOME");
    g_free(contents);
    g_main_loop_quit(data);
}

static void check_file_io(void)
{
    GError *error = NULL;
    char *dir = g_dir_make_tmp("glib-runtime-XXXXXX", &error);
    g_assert_no_error(error);
    char *path = g_build_filename(dir, "file", NULL);
    GFile *file = g_file_new_for_path(path);
    g_assert_true(g_file_replace_contents(file, "memory-safe GNOME", 17, NULL,
                                          FALSE, 0, NULL, NULL, &error));
    g_assert_no_error(error);
    GMainLoop *loop = g_main_loop_new(NULL, FALSE);
    g_file_load_contents_async(file, NULL, loaded, loop);
    g_main_loop_run(loop);
    g_main_loop_unref(loop);
    g_assert_true(g_file_delete(file, NULL, &error));
    g_object_unref(file);
    g_rmdir(dir);
    g_free(path);
    g_free(dir);
}

/* GDBus between a server and a client connection over a socket pair:
 * introspection XML parsing, the worker thread, GVariant marshalling and
 * method dispatch. */
static const char introspection[] =
    "<node><interface name='org.filnix.Probe'>"
    "<method name='Join'><arg type='as' direction='in'/>"
    "<arg type='s' direction='out'/></method>"
    "</interface></node>";

static void method_call(GDBusConnection *connection, const char *sender,
                        const char *object_path, const char *interface_name,
                        const char *method_name, GVariant *parameters,
                        GDBusMethodInvocation *invocation, gpointer data)
{
    (void)connection; (void)sender; (void)object_path; (void)interface_name;
    (void)data;
    g_assert_cmpstr(method_name, ==, "Join");
    const char **words = NULL;
    g_variant_get(parameters, "(^a&s)", &words);
    char *joined = g_strjoinv(" ", (char **)words);
    g_free(words);
    g_dbus_method_invocation_return_value(invocation,
                                          g_variant_new("(s)", joined));
    g_free(joined);
}

static const GDBusInterfaceVTable vtable = { method_call, NULL, NULL, { 0 } };

static GSocketConnection *socket_end(int fd)
{
    GError *error = NULL;
    GSocket *socket = g_socket_new_from_fd(fd, &error);
    g_assert_no_error(error);
    GSocketConnection *stream = g_socket_connection_factory_create_connection(socket);
    g_object_unref(socket);
    return stream;
}

typedef struct {
    int fd;
    char *guid;
    GMainContext *context;
    GMainLoop *loop;
    GMutex mutex;
    GCond cond;
    gboolean ready;
} Server;

/* The server dispatches calls on its own thread's main context, so the
 * client can make blocking calls from the main thread. */
static gpointer server_thread(gpointer data)
{
    Server *server = data;
    GError *error = NULL;
    g_main_context_push_thread_default(server->context);
    GSocketConnection *stream = socket_end(server->fd);
    GDBusConnection *connection = g_dbus_connection_new_sync(
        G_IO_STREAM(stream), server->guid,
        G_DBUS_CONNECTION_FLAGS_AUTHENTICATION_SERVER |
            G_DBUS_CONNECTION_FLAGS_AUTHENTICATION_ALLOW_ANONYMOUS,
        NULL, NULL, &error);
    g_assert_no_error(error);
    GDBusNodeInfo *info = g_dbus_node_info_new_for_xml(introspection, &error);
    g_assert_no_error(error);
    guint id = g_dbus_connection_register_object(
        connection, "/org/filnix/Probe", info->interfaces[0], &vtable, NULL,
        NULL, &error);
    g_assert_no_error(error);
    g_mutex_lock(&server->mutex);
    server->ready = TRUE;
    g_cond_signal(&server->cond);
    g_mutex_unlock(&server->mutex);
    g_main_loop_run(server->loop);
    g_dbus_connection_unregister_object(connection, id);
    g_dbus_node_info_unref(info);
    g_dbus_connection_close_sync(connection, NULL, NULL);
    g_object_unref(connection);
    g_object_unref(stream);
    g_main_context_pop_thread_default(server->context);
    return NULL;
}

static gboolean quit(gpointer loop)
{
    g_main_loop_quit(loop);
    return G_SOURCE_REMOVE;
}

static void check_dbus(void)
{
    int fds[2];
    g_assert_cmpint(socketpair(AF_UNIX, SOCK_STREAM, 0, fds), ==, 0);
    GError *error = NULL;
    Server server = { .fd = fds[0], .guid = g_dbus_generate_guid() };
    server.context = g_main_context_new();
    server.loop = g_main_loop_new(server.context, FALSE);
    g_mutex_init(&server.mutex);
    g_cond_init(&server.cond);
    GThread *thread = g_thread_new("dbus-server", server_thread, &server);

    GSocketConnection *stream = socket_end(fds[1]);
    GDBusConnection *client = g_dbus_connection_new_sync(
        G_IO_STREAM(stream), NULL,
        G_DBUS_CONNECTION_FLAGS_AUTHENTICATION_CLIENT, NULL, NULL, &error);
    g_assert_no_error(error);
    g_mutex_lock(&server.mutex);
    while (!server.ready)
        g_cond_wait(&server.cond, &server.mutex);
    g_mutex_unlock(&server.mutex);

    const char *words[] = { "memory-safe", "GNOME", "51", NULL };
    for (int i = 0; i < 50; ++i) {
        GVariant *reply = g_dbus_connection_call_sync(
            client, NULL, "/org/filnix/Probe", "org.filnix.Probe", "Join",
            g_variant_new("(^as)", words), G_VARIANT_TYPE("(s)"), 0, -1,
            NULL, &error);
        g_assert_no_error(error);
        const char *joined = NULL;
        g_variant_get(reply, "(&s)", &joined);
        g_assert_cmpstr(joined, ==, "memory-safe GNOME 51");
        g_variant_unref(reply);
    }

    g_object_unref(client);
    g_object_unref(stream);
    g_main_context_invoke(server.context, quit, server.loop);
    g_thread_join(thread);
    g_main_loop_unref(server.loop);
    g_main_context_unref(server.context);
    g_free(server.guid);
}

/* g_once_init_enter and g_once_init_leave take a gsize, which drops a
 * pointer's capability under Fil-C. GLib's macros route pointer and GType
 * locations through the pointer variants, so these keep their capabilities. */
typedef struct { int value; } Thing;

static Thing *once_thing(void)
{
    static Thing *thing;
    if (g_once_init_enter(&thing)) {
        Thing *t = g_new(Thing, 1);
        t->value = 42;
        g_once_init_leave(&thing, t);
    }
    return thing;
}

static GType once_type(void)
{
    static GType type;
    if (g_once_init_enter(&type))
        g_once_init_leave(&type, g_type_register_static_simple(
                                     G_TYPE_OBJECT, "FilnixOnce",
                                     sizeof(GObjectClass), NULL,
                                     sizeof(GObject), NULL, 0));
    return type;
}

static void check_once(void)
{
    g_assert_cmpint(once_thing()->value, ==, 42);
    g_assert_true(once_thing() == once_thing());
    GObject *object = g_object_new(once_type(), NULL);
    g_assert_cmpstr(G_OBJECT_TYPE_NAME(object), ==, "FilnixOnce");
    g_object_unref(object);
}

/* GIRepository, which moved into GLib, loads GLib's typelib and calls
 * g_ascii_strup through libffi, as gjs does for every introspected call. */
static void check_girepository(void)
{
    GError *error = NULL;
    /* gi_repository_dup_default once-initializes its singleton, as gjs
     * uses it. */
    GIRepository *repository = gi_repository_dup_default();
    GIRepository *again = gi_repository_dup_default();
    g_assert_true(repository == again);
    g_object_unref(again);
    g_assert_nonnull(gi_repository_require(repository, "GLib", "2.0", 0, &error));
    g_assert_no_error(error);
    g_assert_nonnull(gi_repository_require(repository, "GioUnix", "2.0", 0, &error));
    g_assert_no_error(error);
    GIBaseInfo *info = gi_repository_find_by_name(repository, "GLib", "ascii_strup");
    g_assert_nonnull(info);
    g_assert_true(GI_IS_FUNCTION_INFO(info));
    GIArgument in[2], out;
    in[0].v_string = "fil-c";
    in[1].v_ssize = -1;
    g_assert_true(gi_function_info_invoke(GI_FUNCTION_INFO(info), in, 2, NULL,
                                          0, &out, &error));
    g_assert_no_error(error);
    g_assert_cmpstr(out.v_string, ==, "FIL-C");
    g_free(out.v_string);
    gi_base_info_unref(info);
    g_object_unref(repository);
}

int main(void)
{
    check_once();
    check_marshal();
    check_file_io();
    check_dbus();
    check_girepository();
    g_print("glib runtime ok\n");
    return 0;
}
