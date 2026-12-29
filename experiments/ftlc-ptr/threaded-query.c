// Four clients either share a serialized connection or each get their own.
#include <pthread.h>
#include <stdio.h>
#include <stdlib.h>
#include "sqlite3.h"

static void *update(void *arg) {
    sqlite3 *db = arg;
    sqlite3_stmt *stmt;
    if (sqlite3_prepare_v2(db, "UPDATE t SET n=n+1", -1, &stmt, 0)) return 0;
    for (int i = 0; i < 10000; ++i)
        if (sqlite3_step(stmt) != SQLITE_DONE || sqlite3_reset(stmt)) return 0;
    return sqlite3_finalize(stmt) ? 0 : db;
}

int main(int argc, char **argv) {
    int count = argc > 1 ? 4 : 1;
    int workers = argc > 2 ? atoi(argv[2]) : 4;
    if (workers != 1 && workers != 2 && workers != 4) return 7;
    sqlite3 *db[4];
    pthread_t clients[4];
    for (int i = 0; i < count; ++i) {
        if (!sqlite3_threadsafe() || sqlite3_open(":memory:", &db[i])) return 1;
        if (sqlite3_exec(db[i], "CREATE TABLE t(n); INSERT INTO t VALUES(0)", 0, 0, 0)) return 2;
    }
    for (int start = 0; start < 4; start += workers) {
        for (int i = start; i < start + workers; ++i)
            if (pthread_create(&clients[i], 0, update, db[i % count])) return 3;
        for (int i = start; i < start + workers; ++i) {
            void *result;
            if (pthread_join(clients[i], &result) || result != db[i % count]) return 4;
        }
    }
    int n = 0;
    for (int i = 0; i < count; ++i) {
        sqlite3_stmt *stmt;
        if (sqlite3_prepare_v2(db[i], "SELECT n FROM t", -1, &stmt, 0) || sqlite3_step(stmt) != SQLITE_ROW) return 5;
        int value = sqlite3_column_int(stmt, 0);
        if (sqlite3_finalize(stmt) || sqlite3_close(db[i]) || value != 40000 / count) return 6;
        n += value;
    }
    fprintf(stdout, "%d\n", n);
    return 0;
}
