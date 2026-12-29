#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static void handler(int sig) { abort(); }

int main(int argc, char **argv) {
    char shortbuf[1] = {'x'};
    char *value = getenv("PZ_TEST");
    if (!value || strcmp(value, "Abc") || getenv("PZ_ABSENT") ||
        strcasecmp(value, "abc") || strncasecmp(shortbuf, "Xy", 1)) return 1;
    // Choose an address whose low byte is already the link target '.'.
    // Only losing the capability can make the later dereference trap.
    char bytes[256];
    char *first = bytes + (unsigned char)('.' - (unsigned long)bytes);
    *first = 'A';
    char *pair[] = {first, value + 1};
    struct stat st;
    struct timespec ts;
    switch (argc) {
    case 2: return value[-1];
    case 3: return value[4];
    case 4: return value[0] = 'X';
    case 5: return getenv(shortbuf) != 0;
    case 6: return link("missing", shortbuf);
    case 7: return getcwd(shortbuf, 2) != 0;
    case 8: return stat(".", (struct stat *)shortbuf);
    case 9: return clock_gettime(0, (struct timespec *)"0123456789abcdef");
    case 10: return pipe((int *)shortbuf);
    case 11: return waitpid(-1, (int *)shortbuf, 0);
    case 12: return readlink("missing", shortbuf, 2);
    case 13: return fdopen(-1, shortbuf) != 0;
    case 14: return strncasecmp(shortbuf, "Xy", 2);
    case 15: return time((time_t *)shortbuf);
    case 17: return fcntl(0, F_SETFD);
    case 18: return mkstemp("read-only-XXXXXX");
    case 19: return mkdtemp(shortbuf) != 0;
    case 20: return fstatat(AT_FDCWD, ".", (struct stat *)shortbuf, 0);
    case 21: return symlinkat(".", AT_FDCWD, shortbuf);
    }

    if (readlink(".", (char *)pair, sizeof pair) != -1 || **pair != 'A') return 2;
    if (symlink(".", "sym") || lstat("sym", &st) || !S_ISLNK(st.st_mode) ||
        stat("sym", &st) || !S_ISDIR(st.st_mode)) return 3;
    if (readlink("sym", (char *)pair, sizeof pair) != 1 || unlink("sym") ||
        pair[0] != first || *pair[1] != 'b') return 4;
    if (argc == 16) return **pair;

    FILE *tmp = tmpfile();
    if (!tmp) return 11;
    int fd = fileno(tmp);
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) || fcntl(fd, F_GETFD) != FD_CLOEXEC ||
        fcntl(fd, F_GETLK, shortbuf) != -1 || errno != ENOTSUP || fclose(tmp)) return 12;

    time_t t;
    if (time(&t) <= 0 || !t || clock_gettime(CLOCK_MONOTONIC, &ts) || ts.tv_nsec >= 1000000000) return 5;
    if (signal(SIGUSR1, SIG_IGN) == SIG_ERR || signal(SIGUSR1, handler) != SIG_ERR ||
        errno != ENOTSUP || raise(SIGUSR1) || signal(SIGUSR1, SIG_DFL) != SIG_IGN) return 6;
    int fds[2], status;
    if (pipe(fds)) return 7;
    int pid = fork();
    if (pid < 0) return 8;
    if (!pid) {
        close(fds[0]);
        _exit(write(fds[1], value, 3) == 3 ? 42 : 1);
    }
    close(fds[1]);
    FILE *fp = fdopen(fds[0], "r");
    char data[4];
    if (!fp || !fgets(data, sizeof data, fp) || strcmp(data, value) || fclose(fp)) return 9;
    if (waitpid(pid, &status, 0) != pid || !WIFEXITED(status) || WEXITSTATUS(status) != 42) return 10;
    return 0;
}
