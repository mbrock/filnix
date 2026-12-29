// Four clients use the same serialized SQLite connection. Each statement
// updates the counter in one transaction, so the final sum is deterministic.
#include <pthread.h>
#include <stdio.h>
#include "sqlite3.h"

static void *update(void *arg) {
    sqlite3 *db = arg;
    sqlite3_stmt *stmt;
    if (sqlite3_prepare_v2(db, "UPDATE t SET n=n+1", -1, &stmt, 0)) return 0;
    for (int i = 0; i < 10000; ++i)
        if (sqlite3_step(stmt) != SQLITE_DONE || sqlite3_reset(stmt)) return 0;
    return sqlite3_finalize(stmt) ? 0 : db;
}

int main(void) {
    sqlite3 *db;
    pthread_t clients[4];
    if (!sqlite3_threadsafe() || sqlite3_open(":memory:", &db)) return 1;
    if (sqlite3_exec(db, "CREATE TABLE t(n); INSERT INTO t VALUES(0)", 0, 0, 0)) return 2;
    for (int i = 0; i < 4; ++i)
        if (pthread_create(&clients[i], 0, update, db)) return 3;
    for (int i = 0; i < 4; ++i) {
        void *result;
        if (pthread_join(clients[i], &result) || result != db) return 4;
    }
    sqlite3_stmt *stmt;
    if (sqlite3_prepare_v2(db, "SELECT n FROM t", -1, &stmt, 0) || sqlite3_step(stmt) != SQLITE_ROW) return 5;
    int n = sqlite3_column_int(stmt, 0);
    fprintf(stdout, "%d\n", n);
    return sqlite3_finalize(stmt) || sqlite3_close(db) || n != 40000;
}
