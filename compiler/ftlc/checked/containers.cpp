#include <string>
#include <string_view>
#include <vector>
#include <unordered_map>
#include <cstdio>
#include <iostream>
#include <iomanip>
#include <memory>
#include <sstream>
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
    if (argc == 3) return path.find_first_of("x", 0, 3);
    std::string dst("ab"), src("wxyz");
    dst.append(src, 1, 2);
    char bytes[] = {'4', '2'};
    std::string_view view(bytes, argc == 7 ? 3 : 2);
    try {
        return view.at(2) != 0;
    } catch (const std::out_of_range &e) {
        if (!*e.what() || view.at(1) != '2') return 9;
    }
    std::vector<int> numbers(1, 42);
    try {
        numbers.at(1);
        return 11;
    } catch (const std::out_of_range &e) {
        if (!*e.what() || numbers.at(0) != 42) return 12;
    }
    int &first = numbers.at(0);
    numbers.reserve(numbers.capacity() + 1);
    if (numbers.at(0) != 42) return 13;
    if (argc == 8) return first != 42;
    std::ostringstream output;
    output << std::setw(4) << std::hex << std::uppercase << 42 << std::nouppercase << 42;
    if (output.str() != "  2A2a") return 10;
#ifndef THREADED
    if (argc == 1 || argc == 9) {
        int n = 0;
        std::cin >> n;
        if (n != 42 || std::cin.peek() != 'x' || getchar() != 'x') return 14;
        bytes[0] = bytes[1] = 0;
        std::cin.read(bytes, argc == 9 ? 3 : 2);
        if (std::cin.gcount() != 2 || bytes[0] != '4' || bytes[1] != '2') return 15;
    }
#endif
    dst.replace(1, 1, bytes, argc == 4 ? 3 : 2);
    if (dst != "a42xy") return 6;
    // Splicing a string into itself must copy the source before growth frees it.
    std::string text("abcdefghijklmnopqrstuvwxyz");
    const char *old = text.data();
    text.replace(1, 1, text);
    if (text != "aabcdefghijklmnopqrstuvwxyzcdefghijklmnopqrstuvwxyz") return 7;
    if (argc == 5) return old[1];
    std::istringstream input("  2a");
    auto value = std::shared_ptr<int>(new int(0));
    int *raw = value.get();
    auto copy = value;
    value.reset();
    input >> std::ws >> std::hex >> *copy;
    if (*raw != 42 || path.compare("a/") <= 0) return 8;
    copy.reset();
    if (argc == 6) return *raw;
    int *p = new int(73);
    if (argc == 2) delete p;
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
