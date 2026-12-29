#include <errno.h>
#include <fnmatch.h>
#include <langinfo.h>
#include <locale.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <time.h>
#include <wchar.h>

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
    }
    if (!setlocale(LC_CTYPE, "C.UTF-8") || wcrtomb(buf, 0x20ac, 0) != 3 ||
        memcmp(buf, "\xe2\x82\xac", 3) || wcrtomb(shortbuf, 'a', 0) != 1 || shortbuf[0] != 'a' ||
        fnmatch("a?c", "abc", 0) || !fnmatch("a?c", "ac", 0)) return 8;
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
