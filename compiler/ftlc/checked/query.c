// Run a SQL script against a fresh in-memory database. This exercises the
// public SQLite API without the shell's terminal and extension machinery.
#include <stdio.h>
#include "sqlite3.h"

int main(int argc, char **argv) {
    if (argc != 2) {
        fprintf(stderr, "usage: %s SQL\n", argv[0]);
        return 2;
    }
    sqlite3 *db = NULL;
    int rc = sqlite3_open(":memory:", &db);
    const char *sql = argv[1];
    while (rc == SQLITE_OK && *sql) {
        sqlite3_stmt *stmt = NULL;
        rc = sqlite3_prepare_v2(db, sql, -1, &stmt, &sql);
        if (rc != SQLITE_OK || !stmt) continue;
        while ((rc = sqlite3_step(stmt)) == SQLITE_ROW) {
            for (int i = 0; i < sqlite3_column_count(stmt); ++i) {
                if (i) putchar('|');
                const unsigned char *text = sqlite3_column_text(stmt, i);
                if (text) fwrite(text, 1, sqlite3_column_bytes(stmt, i), stdout);
            }
            putchar('\n');
        }
        int status = sqlite3_finalize(stmt);
        if (rc == SQLITE_DONE) rc = status;
    }
    if (rc != SQLITE_OK) fprintf(stderr, "%s\n", sqlite3_errmsg(db));
    return sqlite3_close(db) != SQLITE_OK || rc != SQLITE_OK || fflush(stdout) || ferror(stdout);
}
