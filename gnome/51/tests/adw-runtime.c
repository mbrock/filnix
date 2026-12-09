/* Opens an AdwApplicationWindow with an AdwAboutDialog on GTK's Broadway
   backend. Exit status 77 means the display is not up yet. */
#include <adwaita.h>

static int status = 1;

static gboolean quit(gpointer data)
{
    g_application_quit(G_APPLICATION(data));
    return G_SOURCE_REMOVE;
}

static void activate(GtkApplication *app, gpointer data)
{
    (void)data;
    GtkWidget *window = adw_application_window_new(app);
    g_assert_true(ADW_IS_APPLICATION_WINDOW(window));
    GtkWidget *view = adw_toolbar_view_new();
    adw_toolbar_view_add_top_bar(ADW_TOOLBAR_VIEW(view), adw_header_bar_new());
    GtkWidget *page = adw_status_page_new();
    adw_status_page_set_title(ADW_STATUS_PAGE(page), "Fil-C");
    adw_toolbar_view_set_content(ADW_TOOLBAR_VIEW(view), page);
    adw_application_window_set_content(ADW_APPLICATION_WINDOW(window), view);
    gtk_window_present(GTK_WINDOW(window));

    AdwDialog *about = adw_about_dialog_new();
    g_assert_true(ADW_IS_ABOUT_DIALOG(about));
    adw_about_dialog_set_application_name(ADW_ABOUT_DIALOG(about), "Memory-safe GNOME");
    adw_about_dialog_set_version(ADW_ABOUT_DIALOG(about), "51");
    const char *developers[] = {"Fil-C", NULL};
    adw_about_dialog_set_developers(ADW_ABOUT_DIALOG(about), developers);
    adw_dialog_present(about, window);

    char *name = NULL;
    g_object_get(about, "application-name", &name, NULL);
    g_assert_cmpstr(name, ==, "Memory-safe GNOME");
    g_free(name);
    g_assert_true(adw_style_manager_get_default() != NULL);

    status = 0;
    g_timeout_add(500, quit, app);
}

int main(void)
{
    if (!gtk_init_check())
        return 77;
    adw_init();
    AdwApplication *app = adw_application_new("org.filnix.AdwCheck", G_APPLICATION_NON_UNIQUE);
    g_signal_connect(app, "activate", G_CALLBACK(activate), NULL);
    g_application_run(G_APPLICATION(app), 0, NULL);
    g_object_unref(app);
    if (status == 0)
        g_print("libadwaita ok\n");
    return status;
}
