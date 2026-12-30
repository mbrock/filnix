#include <string>
#include <vector>
#include <unordered_map>
#include <cstdio>
#include <iostream>
#ifdef THREADED
#include <pthread.h>
static int caught;
#endif

struct Report {
    ~Report() { putchar('D'); }
};

static int check(int *p) {
    static Report report;
    std::string key("a long enough key to require heap storage");
    key += key;
    std::unordered_map<std::string, std::vector<int *>> m;
    for (int i = 0; i < 70; ++i) m[key].push_back(p);
    try {
        try { throw m[key]; }
        catch (const std::vector<int *> &v) {
            if (v.size() != 70 || v[1] != p) return 1;
#ifdef THREADED
            // Keep both exceptions live so a shared catch slot cannot pass.
            __atomic_fetch_add(&caught, 1, __ATOMIC_RELEASE);
            while (__atomic_load_n(&caught, __ATOMIC_ACQUIRE) != 2) {}
#endif
            throw;
        }
    } catch (const std::vector<int *> &v) {
        return v[69] != p || *v[69] != 73;
    }
    return 2;
}

#ifdef THREADED
static void *worker(void *p) { return check((int *)p) ? p : nullptr; }
#endif

int main(int argc, char **) {
    std::string path("a/b.c/d");
    if (path.rfind('/') != 5 || path.find_last_of("./", 4) != 3) return 5;
    if (argc > 2) return path.find_first_of("x", 0, 3);
    int *p = new int(73);
    if (argc > 1) delete p;
#ifdef THREADED
    pthread_t t;
    void *result;
    int other = 73;
    if (pthread_create(&t, nullptr, worker, &other)) return 3;
    int rc = check(p);
    if (pthread_join(t, &result) || result) return 4;
#else
    auto *out = std::cout.rdbuf();
    out->sputc('A');
    putchar('B');
    out->pubsync();
    std::clog << "C";
    std::cerr << "!";
    int rc = check(p);
#endif
    if (argc == 1) delete p;
    return rc;
}
