/* Runs a command in a VTE terminal on GTK's Broadway backend and reads its
   output back from the terminal's screen. Exit status 77 means the display
   is not up yet. */
#include <vte/vte.h>
#include <string.h>

static int status = 1;
static GMainLoop *loop;

static void spawned(VteTerminal *terminal, GPid pid, GError *error, gpointer data)
{
    (void)terminal;
    (void)data;
    g_assert_no_error(error);
    g_assert_cmpint(pid, >, 0);
}

static void exited(VteTerminal *terminal, int child_status, gpointer data)
{
    (void)data;
    g_assert_cmpint(child_status, ==, 0);
    char *text = vte_terminal_get_text_format(terminal, VTE_FORMAT_TEXT);
    g_assert_nonnull(text);
    if (strstr(text, "vte says 42") != NULL)
        status = 0;
    else
        g_printerr("terminal text: %s\n", text);
    g_free(text);
    g_main_loop_quit(loop);
}

static gboolean give_up(gpointer data)
{
    (void)data;
    g_printerr("timed out waiting for the child\n");
    g_main_loop_quit(loop);
    return G_SOURCE_REMOVE;
}

int main(int argc, char **argv)
{
    (void)argc;
    if (!gtk_init_check())
        return 77;
    loop = g_main_loop_new(NULL, FALSE);
    GtkWidget *window = gtk_window_new();
    GtkWidget *terminal = vte_terminal_new();
    g_assert_true(VTE_IS_TERMINAL(terminal));
    gtk_window_set_child(GTK_WINDOW(window), terminal);
    gtk_window_present(GTK_WINDOW(window));
    g_signal_connect(terminal, "child-exited", G_CALLBACK(exited), NULL);

    /* The shell does the arithmetic, so the text can only come from the
       child process through the pty and VTE's parser. */
    char *command[] = {argv[1], "-c", "echo vte says $((6 * 7)); sleep 0.5", NULL};
    vte_terminal_spawn_async(VTE_TERMINAL(terminal), VTE_PTY_DEFAULT, NULL,
                             command, NULL, G_SPAWN_DEFAULT, NULL, NULL, NULL,
                             -1, NULL, spawned, NULL);
    g_timeout_add_seconds(60, give_up, NULL);
    g_main_loop_run(loop);
    if (status == 0)
        g_print("vte ok\n");
    return status;
}
