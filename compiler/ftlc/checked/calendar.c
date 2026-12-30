#include <errno.h>
#include <fnmatch.h>
#include <langinfo.h>
#include <locale.h>
#include <regex.h>
#include <setjmp.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <time.h>
#include <unistd.h>
#include <wchar.h>

extern void __ftlc_collect(void);

struct small_copy_box {
    char *p;
    int val;
};

static int sub8_global_int = 7;
static volatile int sig_hits = 0;
static volatile int sig_do_jump = 0;
static jmp_buf sig_jmp;

static void sig_alrm_handler(int sig) {
    (void)sig;
    ++sig_hits;
    if (sig_do_jump) {
        sig_do_jump = 0;
        longjmp(sig_jmp, 42);
    }
}

int main(int argc, char **argv) {
    time_t t = 1709210096;
    struct tm tm;
    struct timespec ts = {0};
    struct timeval tv;
    char buf[64], shortbuf[1] = {'x'};
    struct lconv *lc = localeconv();
    if (gmtime_r(&t, &tm) != &tm || strcmp(tm.tm_zone, "GMT")) return 1;
    switch (argc) {
    case 2: return localtime((time_t *)shortbuf) != 0;
    case 3: return gmtime_r(&t, (struct tm *)shortbuf) != 0;
    case 4: return *(char *)tm.tm_zone = 'x';
    case 5: return tm.tm_zone[4];
    case 6: tm.tm_zone = shortbuf; return strftime(buf, sizeof buf, "%Z", &tm);
    case 7: return strftime(shortbuf, 2, "x", &tm);
    case 8: return *lc->decimal_point = '!';
    case 9: return lc->negative_sign[1];
    case 10: return futimens(-1, &ts);
    case 11: return nanosleep(&ts, (struct timespec *)shortbuf);
    case 12: return gettimeofday((struct timeval *)shortbuf, 0);
    case 13: return setlocale(LC_ALL, shortbuf) != 0;
    case 14: return ctime((time_t *)shortbuf) != 0;
    case 15: setlocale(LC_CTYPE, "C.UTF-8"); return wcrtomb(shortbuf, 0x20ac, 0);
    case 16: return fnmatch("*", shortbuf, 0);
    case 17: setlocale(LC_CTYPE, "C.UTF-8"); return wctomb(shortbuf, 0x20ac);
    case 18: {
        setlocale(LC_CTYPE, "C.UTF-8");
        char trunc[1] = {'\xe2'};
        wchar_t wc;
        return mbtowc(&wc, trunc, 3);
    }
    case 19: setlocale(LC_CTYPE, "C.UTF-8"); return mbtowc((wchar_t *)shortbuf, "a", 1);
    case 20: {
        setlocale(LC_CTYPE, "C.UTF-8");
        char trunc[1] = {'\xe2'};
        return mblen(trunc, 3);
    }
    case 21: {
        regex_t re;
        if (regcomp(&re, "a(b+)c", REG_EXTENDED)) return 0;
        regfree(&re);
        return regexec(&re, "abbc", 0, 0, 0);
    }
    case 22: {
        regex_t re;
        regmatch_t m[1];
        if (regcomp(&re, "a(b+)c", REG_EXTENDED)) return 0;
        return regexec(&re, "abbc", 2, m, 0);
    }
    case 23: {
        return regcomp((regex_t *)shortbuf, "a", 0);
    }
    }
    if (!setlocale(LC_CTYPE, "C.UTF-8") || wcrtomb(buf, 0x20ac, 0) != 3 ||
        memcmp(buf, "\xe2\x82\xac", 3) || wcrtomb(shortbuf, 'a', 0) != 1 || shortbuf[0] != 'a' ||
        fnmatch("a?c", "abc", 0) || !fnmatch("a?c", "ac", 0)) return 8;
    // Regression: sub-8-byte memcpy from a pointer-bearing heap struct into a
    // 4-byte global or stack variable must not attach a GC heap aux to it, and
    // zero-length memset must preserve existing shadow slots.
    {
        struct small_copy_box *src = malloc(sizeof *src);
        src->p = strdup("hello");
        src->val = 1234;
        int sub8_local = 0;
        memcpy(&sub8_global_int, &src->val, sizeof(int));
        memcpy(&sub8_local, &src->val, sizeof(int));
        if (sub8_global_int != 1234 || sub8_local != 1234) return 15;
        __ftlc_collect();
        struct small_copy_box *peers[32];
        for (int i = 0; i < 32; ++i) {
            peers[i] = malloc(sizeof *peers[i]);
            peers[i]->p = strdup("world");
            peers[i]->val = i;
        }
        sub8_global_int = 99;
        sub8_local = 88;
        for (int i = 0; i < 32; ++i) {
            if (strcmp(peers[i]->p, "world") != 0) return 16;
            free(peers[i]->p);
            free(peers[i]);
        }
        memset(src, 0, 0);
        if (strcmp(src->p, "hello") != 0) return 17;
        free(src->p);
        free(src);
    }
    // GNU getcwd(NULL, 0) and getcwd(NULL, 1) (ERANGE), plus confstr(_CS_PATH).
    {
        char *cwd = getcwd(0, 0);
        if (!cwd || cwd[0] != '/') return 18;
        free(cwd);
        errno = 0;
        if (getcwd(0, 1) != 0 || errno != ERANGE) return 19;
        char cpath[128];
        size_t csz = confstr(_CS_PATH, cpath, sizeof cpath);
        if (csz < 2 || cpath[0] == '\0') return 20;
    }
    // Long double formatting (%Lf, %Lg, %Le, %La).
    {
        long double ld = 3.25L;
        char fbuf[64];
        snprintf(fbuf, sizeof fbuf, "%.2Lf %.2Lg %.1Le", ld, ld, ld);
        if (strcmp(fbuf, "3.25 3.2 3.2e+00") != 0) return 21;
        snprintf(fbuf, sizeof fbuf, "%La", ld);
        if (strstr(fbuf, "0x") == 0) return 22;
    }
    // POSIX regex wrappers.
    {
        regex_t re;
        regmatch_t m[3];
        if (regcomp(&re, "a(b+)c", REG_EXTENDED) != 0 || re.re_nsub != 1) return 23;
        if (regexec(&re, "xxabbbcyy", 3, m, 0) != 0 ||
            m[0].rm_so != 2 || m[0].rm_eo != 7 ||
            m[1].rm_so != 3 || m[1].rm_eo != 6 ||
            m[2].rm_so != -1 || m[2].rm_eo != -1) return 24;
        if (regexec(&re, "zzzz", 3, m, 0) != REG_NOMATCH) return 25;
        char ebuf[64];
        if (regerror(REG_NOMATCH, &re, ebuf, sizeof ebuf) < 2 || ebuf[0] == '\0') return 26;
        regfree(&re);
    }
    // Deferred signal delivery in a tight pure-C loop, including longjmp out
    // of a signal handler followed by a second delivered signal.
    {
        if (signal(SIGALRM, sig_alrm_handler) == SIG_ERR) return 27;
        struct itimerval it = {{0, 0}, {0, 10000}};
        sig_hits = 0;
        sig_do_jump = 0;
        if (setitimer(ITIMER_REAL, &it, 0) != 0) return 28;
        volatile unsigned long spins = 0;
        while (!sig_hits) ++spins;
        if (sig_hits != 1) return 29;

        sig_do_jump = 1;
        int jrc = setjmp(sig_jmp);
        if (jrc == 0) {
            if (setitimer(ITIMER_REAL, &it, 0) != 0) return 30;
            while (1) ++spins;
        }
        if (jrc != 42 || sig_hits != 2) return 31;
        // Verify signal delivery still works after longjmp out of a handler.
        sigset_t empty;
        sigemptyset(&empty);
        sigprocmask(SIG_SETMASK, &empty, 0);
        if (setitimer(ITIMER_REAL, &it, 0) != 0) return 32;
        while (sig_hits < 3) ++spins;
        signal(SIGALRM, SIG_DFL);
    }
    wchar_t single = 0;
    if (wctomb(0, 0) != 0 || wctomb(buf, 0x20ac) != 3 || memcmp(buf, "\xe2\x82\xac", 3) ||
        wctomb(shortbuf, 'b') != 1 || shortbuf[0] != 'b' ||
        mbtowc(0, 0, 0) != 0 || mbtowc(&single, buf, 3) != 3 || single != 0x20ac ||
        mbtowc(&single, "", 1) != 0 || single != 0 ||
        mblen(0, 0) != 0 || mblen(buf, 3) != 3 || mblen("", 1) != 0) return 11;
    errno = 0;
    if (mbtowc(&single, "\xff", 1) != -1 || errno != EILSEQ) return 12;
    errno = 0;
    if (mbtowc(&single, "\xe2\x82", 2) != -1 || errno != EILSEQ) return 13;
    if (mblen("\xff", 1) != -1) return 14;
    if (mbrlen(buf, 1, 0) != (size_t)-2 || mbrtowc(0, "A", 1, 0) != 1 ||
        mbrlen(buf + 1, 2, 0) != 2) return 9;
    const wchar_t *w = L"a\u20ac", *start = w;
    wchar_t decoded[3];
    const char *p = buf;
    if (wcsrtombs(0, &w, 0, 0) != 4 || w != start || wcsrtombs(buf, &w, 3, 0) != 1 ||
        w != start + 1 || wcsrtombs(buf + 1, &w, 4, 0) != 3 || w || strcmp(buf, "a\xe2\x82\xac") ||
        mbsrtowcs(0, &p, 0, 0) != 2 || p != buf || mbsrtowcs(decoded, &p, 2, 0) != 2 ||
        p != buf + 4 || mbsrtowcs(decoded + 2, &p, 1, 0) || p || wcscmp(decoded, start)) return 10;
    if (strcmp(ctime(&t), "Thu Feb 29 12:34:56 2024\n")) return 7;
    if (!strftime(buf, sizeof buf, "%F %T %Z", &tm) || strcmp(buf, "2024-02-29 12:34:56 GMT")) return 2;
    if (strcmp(strptime("2024-03-01!", "%F", &tm), "!") || strcmp(tm.tm_zone, "GMT") ||
        difftime(timegm(&tm), t) != 86400) return 3;
    if (!localtime_r(&t, &tm) || mktime(&tm) != t || gmtime(&t) != localtime(&t)) return 4;
    if (strcmp(setlocale(LC_ALL, "POSIX"), "C") || strcmp(setlocale(LC_ALL, 0), "C") ||
        strcmp(nl_langinfo(CODESET), "ANSI_X3.4-1968") || strcmp(lc->decimal_point, ".") || *lc->negative_sign) return 5;
    if (nanosleep(&ts, 0) || gettimeofday(&tv, 0) || tv.tv_sec <= 0) return 6;
    return 0;
}
