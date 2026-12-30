#include <arpa/inet.h>
#include <errno.h>
#include <fcntl.h>
#include <getopt.h>
#include <mntent.h>
#include <netdb.h>
#include <poll.h>
#include <signal.h>
#include <spawn.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/ioctl.h>
#include <sys/mman.h>
#include <sys/msg.h>
#include <sys/prctl.h>
#include <sys/select.h>
#include <sys/shm.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <sys/xattr.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>
#include <wchar.h>
#include <wctype.h>

unsigned long __ftlc_collect(void);

static int calls;
static char *message;
static void handler(int sig) {
    if (sig != SIGUSR1) abort();
    sigset_t current;
    if (sigprocmask(SIG_BLOCK, NULL, &current) || !sigismember(&current, sig) ||
        (!calls && !sigismember(&current, SIGUSR2))) abort();
    message = strdup("delivered");
    ++calls;
    errno = EINVAL;
}

extern char **environ;
extern int errno;

int main(int argc, char **argv, char **envp) {
    char *slash = strrchr(argv[0], '/');
    if (program_invocation_name != argv[0] ||
        strcmp(program_invocation_short_name, slash ? slash + 1 : argv[0])) return 1;
    wchar_t text[4], wc;
    wchar_t *word = wcsdup(L"a7");
    if (!word || wcswidth(word, 2) != 2 || !iswctype(word[1], wctype("digit")) ||
        iswctype(word[0], wctype("digit")) || wctype("unknown")) return 34;
    free(word);
    mbstate_t state = {0};
    if (wcslen(wcscat(wcscpy(text, L"a"), L"bc")) != 3 || text[2] != 'c' ||
        mbrtowc(&wc, "x", 6, &state) != 1 || wc != 'x') return 1;
    if (wmemcpy(text, L"efg", 2) != text || wcsnlen(text, 2) != 2 || wcscmp(text, L"efc")) return 1;
    if (envp != environ) return 1;
    char **entry = environ;
    while (*entry && strcmp(*entry, "PZ_TEST=Abc")) ++entry;
    if (!*entry) return 1;
    // Both the saved cluster and the arguments moved past the operand need bounds.
    char *args[] = {"tool", "operand", "-abfoo", "--test=bar", NULL};
    struct option options[] = {{"test", required_argument, NULL, 't'}, {0}};
    optind = 0;
    opterr = 0;
    if (getopt_long(4, args, "ab:", options, NULL) != 'a' ||
        getopt_long(4, args, "ab:", options, NULL) != 'b' || strcmp(optarg, "foo") ||
        getopt_long(4, args, "ab:", options, NULL) != 't' || strcmp(optarg, "bar") ||
        getopt_long(4, args, "ab:", options, NULL) != -1 || optind != 3 ||
        strcmp(args[3], "operand")) return 1;
    char shortbuf[1] = {'x'};
    char *value = getenv("PZ_TEST");
    if (!value || strcmp(value, "Abc") || getenv("PZ_ABSENT") ||
        strcasecmp(value, "abc") || strncasecmp(shortbuf, "Xy", 1)) return 1;
    if (setenv("PZ_TEST", "ignored", 0) || strcmp(getenv("PZ_TEST"), "Abc") ||
        setenv("PZ_TEST", "new", 1) || strcmp(getenv("PZ_TEST"), "new") ||
        strcmp(*entry, "PZ_TEST=Abc") || strcmp(value, "Abc") ||
        unsetenv("PZ_TEST") || getenv("PZ_TEST") || unsetenv("PZ_TEST") ||
        setenv("PZ_TEST", value, 0) || strcmp(getenv("PZ_TEST"), "Abc") ||
        unsetenv("bad=name") != -1 || errno != EINVAL) return 1;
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
    case 22:
        signal(SIGUSR1, (void (*)(int))(unsigned long)handler);
        return raise(SIGUSR1);
    case 23: return setvbuf(stdout, shortbuf, _IOFBF, 2);
    case 24: setbuf((FILE *)1025, NULL); return 1;
    case 25: return **entry = 'x';
    case 26: *entry = NULL; return 1;
    case 27: return tcgetattr(-1, (struct termios *)shortbuf);
    case 28: return tcsetattr(-1, TCSANOW, (struct termios *)shortbuf);
    case 29: arc4random_buf(shortbuf, 2); return 1;
    case 30: return sigemptyset((sigset_t *)shortbuf);
    case 31: return ioctl(-1, TIOCGWINSZ, shortbuf);
    case 32: return ioctl(-1, TIOCSWINSZ, shortbuf);
    case 33: return ioctl(-1, FIONREAD);
    case 34: return prctl(PR_GET_CHILD_SUBREAPER, shortbuf);
    case 35: return mbrtowc((wchar_t *)shortbuf, "x", 1, &state);
    case 36: return wcscat(text, L"d") != NULL;
    case 37: return bind(-1, (void *)shortbuf, 2);
    case 38: return recv(-1, shortbuf, 2, 0);
    case 39: return poll((void *)shortbuf, 1, 0);
    case 40: return getaddrinfo(shortbuf, NULL, NULL, NULL);
    case 41: return inet_pton(AF_INET, "127.0.0.1", shortbuf);
    case 42: return getentropy(shortbuf, 2);
    case 43: return syscall(SYS_landlock_create_ruleset, shortbuf, 8UL, 0);
    case 44: return sigfillset((void *)shortbuf);
    case 45: return syscall(SYS_getrandom, shortbuf, 2UL, 0);
    case 46: return syscall(SYS_getrandom, shortbuf, 1UL);
    case 47: return posix_spawn(NULL, "/missing", (void *)shortbuf, NULL, argv, environ);
    case 48: return msgsnd(-1, shortbuf, 0, 0);
    case 49: return msgrcv(-1, shortbuf, ~0UL, 0, 0);
    case 50: return gethostbyaddr(shortbuf, 4, AF_INET) != NULL;
    case 51: break;
    case 52: return syscall(SYS_landlock_add_rule, -1, 1, shortbuf, 0);
    case 53: return listxattr(shortbuf, NULL, 0);
    case 54: return lgetxattr(".", "user.a", shortbuf, 2);
    case 55: return fsetxattr(-1, "user.a", shortbuf, 2, 0);
    case 56: return fremovexattr(-1, shortbuf);
    case 57: shortbuf[0] = -1; return IN6_IS_ADDR_MC_LINKLOCAL((struct in6_addr *)shortbuf);
    case 58: return initgroups(shortbuf, 0);
    case 59: return if_nametoindex(shortbuf);
    case 60: return if_indextoname(1, shortbuf) != NULL;
    case 61: return sigwait((sigset_t *)shortbuf, &argc);
    }

    // The arena need not fill a page. Protect both ends and trace the
    // pointer stored between them without reading either guard page.
    size_t bytes_mapped = 8192 + 1024;
    int flags = MAP_ANONYMOUS | MAP_PRIVATE;
    char *map = mmap(NULL, bytes_mapped, PROT_READ | PROT_WRITE, flags, -1, 0);
    if (map == MAP_FAILED || mmap(map, 4096, PROT_READ | PROT_WRITE, flags | MAP_FIXED, -1, 0) != MAP_FAILED ||
        mprotect(map, 4096, PROT_NONE) || mprotect(map + 8192, 4096, PROT_NONE) ||
        mprotect(map, 4096, PROT_READ) != -1 || madvise(map + 4096, 1024, MADV_DONTDUMP) ||
        madvise(map + 8192, 4097, MADV_DONTDUMP) != -1 || munmap(map, 4096) != -1 ||
        munmap(map + 4096, bytes_mapped) != -1 || munmap(shortbuf, 1) != -1) return 26;
    char **slot = (void *)(map + 4096);
    if (mlock(slot, 1024) && errno != EPERM && errno != ENOMEM) return 27;
    *slot = strdup("mapped");
    __ftlc_collect();
    if (strcmp(*slot, "mapped") || munmap(map, bytes_mapped) || munmap(map, bytes_mapped) != -1) return 28;
    if (argc == 51) return map[4096];

    struct addrinfo hints = {.ai_flags = AI_CANONNAME, .ai_family = AF_INET}, *list;
    char host[64], service[16];
    struct in_addr address;
    if (getaddrinfo("127.0.0.1", "443", &hints, &list) || !list->ai_next ||
        strcmp(list->ai_canonname, "127.0.0.1") || list->ai_next->ai_socktype != SOCK_DGRAM ||
        getnameinfo(list->ai_addr, list->ai_addrlen, host, sizeof host, service, sizeof service,
                    NI_NUMERICHOST | NI_NUMERICSERV) || strcmp(host, "127.0.0.1") || strcmp(service, "443") ||
        inet_pton(AF_INET, host, &address) != 1 || !inet_ntop(AF_INET, &address, host, sizeof host) ||
        strcmp(host, "127.0.0.1") || !*gai_strerror(EAI_NONAME)) return 21;
    freeaddrinfo(list);
    if (!inet_aton("0x7f.2", &address) || strcmp(inet_ntoa(address), "127.0.0.2") ||
        inet_aton("256.1", &address) || !inet_aton(host, &address)) return 23;
    struct hostent *he = gethostbyname("127.0.0.1");
    struct servent *se = getservbyname("https", "tcp");
    if (!he || !se || strcmp(he->h_name, host) || memcmp(he->h_addr_list[0], &address, 4) ||
        strcmp(inet_ntoa(address), host) || ntohs(se->s_port) != 443 || strcmp(se->s_proto, "tcp")) return 22;
    struct servent *http = getservbyport(htons(80), "tcp");
    struct protoent *udp = getprotobyname("udp");
    if (!http || strcmp(http->s_name, "http") || ntohs(se->s_port) != 443 ||
        !udp || udp->p_proto != 17 || gethostbyaddr(&address, 3, AF_INET) || !*hstrerror(h_errno)) return 25;
    int fds[2], count = 0;
    if (shmget(0, 1, 0) != -1 || errno != ENOTSUP || shmat(0, NULL, 0) != (void *)-1 ||
        errno != ENOTSUP || shmdt(NULL) != -1 || errno != ENOTSUP) return 18;
    if (socketpair(AF_UNIX, SOCK_STREAM, 0, fds) || send(fds[1], "x", 1, 0) != 1) return 19;
    int protocol = -1;
    socklen_t size = sizeof protocol;
    if (getsockopt(fds[0], SOL_SOCKET, SO_PROTOCOL, &protocol, &size) ||
        size != sizeof protocol || protocol != 0) return 24;
    struct pollfd pfd = {fds[0], POLLIN, 0};
    socklen_t len = 1;
    struct timeval timeout = {0};
    fd_set ready;
    FD_ZERO(&ready);
    FD_SET(fds[0], &ready);
    if (poll(&pfd, 1, 0) != 1 || !(pfd.revents & POLLIN) || select(fds[0]+1, &ready, NULL, NULL, &timeout) != 1 ||
        !FD_ISSET(fds[0], &ready) ||
        getpeername(fds[0], (void *)shortbuf, &len) || len != 2 || shortbuf[0] != AF_UNIX ||
        recv(fds[0], shortbuf, 1, 0) != 1 || shortbuf[0] != 'x' || shutdown(fds[1], SHUT_WR) ||
        recv(fds[0], shortbuf, 1, 0) || close(fds[0]) || close(fds[1])) return 20;
    if (socketpair(AF_UNIX, SOCK_DGRAM, 0, fds) || sendto(fds[1], "abc", 3, 0, NULL, 0) != 3 ||
        recvfrom(fds[0], shortbuf, 1, MSG_TRUNC, NULL, NULL) != 3 || shortbuf[0] != 'a' ||
        close(fds[0]) || close(fds[1])) return 23;
    if (pipe(fds) || write(fds[1], "abc", 3) != 3 || ioctl(fds[0], FIONREAD, &count) || count != 3 ||
        ioctl(fds[0], FIONBIO, &count) || read(fds[0], host, 3) != 3 || read(fds[0], host, 1) != -1 || errno != EAGAIN ||
        ioctl(fds[0], 0, &count) != -1 || errno != ENOTSUP || close(fds[0]) || close(fds[1])) return 17;

    struct termios tty = {0};
    tty.c_cflag = B9600;
    if (tcgetattr(-1, &tty) != -1 || cfgetospeed(&tty) != B9600 ||
        cfgetispeed(&tty) != B9600 || tcsetattr(-1, TCSANOW, &tty) != -1) return 16;

    sigset_t set;
    unsigned char entropy[256];
    if (getentropy(entropy, sizeof entropy) || getentropy(NULL, 0) ||
        getentropy(entropy, sizeof entropy + 1) != -1 || errno != EIO) return 22;
    if (getgroups(0, NULL) < 0 || getrandom(entropy, sizeof entropy, 0) != sizeof entropy ||
        syscall(SYS_getrandom, entropy, sizeof entropy, 0) != sizeof entropy ||
        syscall(SYS_getrandom, NULL, 0UL, 0) != 0 ||
        syscall(SYS_getrandom, pair, sizeof pair, -1) != -1 || errno != EINVAL || **pair != 'A') return 25;
    arc4random_buf(&set, sizeof set);
    if (sigemptyset(&set) || memcmp(&set, &(sigset_t){0}, sizeof set)) return 17;
    if (readlink(".", (char *)pair, sizeof pair) != -1 || **pair != 'A') return 2;
    if (symlink(".", "sym") || lstat("sym", &st) || !S_ISLNK(st.st_mode) ||
        stat("sym", &st) || !S_ISDIR(st.st_mode)) return 3;
    if (readlink("sym", (char *)pair, sizeof pair) != 1 || unlink("sym") ||
        pair[0] != first || *pair[1] != 'b') return 4;
    if (argc == 16) return **pair;

    FILE *mounts = setmntent("test.mnt", "w+");
    struct mntent mount = {"dev", "/a b", "ext4", "rw,nodev", 2, 3};
    if (!mounts || addmntent(mounts, &mount) || fseek(mounts, 0, SEEK_SET)) return 31;
    struct mntent *m = getmntent(mounts);
    if (!m || strcmp(m->mnt_dir, "/a b") || strcmp(hasmntopt(m, "nodev"), "nodev") ||
        m->mnt_freq != 2 || m->mnt_passno != 3 || getmntent(mounts) || !endmntent(mounts) ||
        remove("test.mnt")) return 32;
    FILE *tmp = tmpfile();
    if (!tmp || setvbuf(tmp, shortbuf, _IOFBF, 1)) return 11;
    setbuf(tmp, NULL);
    int fd = fileno(tmp);
    struct flock lock = { .l_type = F_WRLCK, .l_whence = SEEK_SET, .l_len = 1 };
    if (fcntl(fd, F_SETFD, FD_CLOEXEC) || fcntl(fd, F_GETFD) != FD_CLOEXEC ||
        fcntl(fd, F_SETLK, &lock) || fcntl(fd, F_GETLK, &lock) || lock.l_type != F_UNLCK ||
        fcntl(fd, -1, shortbuf) != -1 || errno != ENOTSUP || fclose(tmp)) return 12;

    time_t t;
    if (time(&t) <= 0 || !t || clock_gettime(CLOCK_MONOTONIC, &ts) || ts.tv_nsec >= 1000000000) return 5;
    if (clock_getres(CLOCK_MONOTONIC, NULL) || clock_getres(CLOCK_MONOTONIC, &ts) ||
        (!ts.tv_sec && !ts.tv_nsec) || gettid() != getpid()) return 5;
    if (syscall(-1L) != -1 || errno != ENOSYS) return 24;
    sigset_t mask, prior;
    siginfo_t info;
    struct timespec zero = {0};
    int received;
    if (sigfillset(&mask) || sigdelset(&mask, SIGUSR2) || sigismember(&mask, SIGUSR2) ||
        sigemptyset(&mask) || sigaddset(&mask, SIGUSR2) || sigprocmask(SIG_BLOCK, &mask, &prior) ||
        kill(getpid(), SIGUSR2) || sigtimedwait(&mask, &info, &zero) != SIGUSR2 || info.si_signo != SIGUSR2 ||
        kill(getpid(), SIGUSR2) || sigwait(&mask, &received) || received != SIGUSR2 ||
        sigprocmask(SIG_SETMASK, &prior, NULL)) return 25;
    struct sigaction action = {0}, previous;
    action.sa_handler = handler;
    action.sa_mask = mask;
    if (signal(SIGSEGV, handler) != SIG_ERR || errno != ENOTSUP ||
        signal(SIGUSR1, SIG_IGN) == SIG_ERR || sigaction(SIGUSR1, &action, &previous) || previous.sa_handler != SIG_IGN ||
        sigaction(SIGUSR1, NULL, &previous) || previous.sa_handler != handler || !sigismember(&previous.sa_mask, SIGUSR2)) return 6;
    char *live = strdup("live");
    errno = EDOM;
    if (raise(SIGUSR1) || calls != 1 || errno != EDOM || strcmp(message, "delivered") || strcmp(live, "live")) return 13;
    void (*saved)(int) = signal(SIGUSR1, SIG_IGN);
    if (saved != handler || raise(SIGUSR1) || calls != 1 || signal(SIGUSR1, saved) != SIG_IGN ||
        kill(getpid(), SIGUSR1) || calls != 2) return 14;
    int status;
    if (pipe(fds)) return 7;
    int pid = fork();
    if (pid < 0) return 8;
    if (!pid) {
        close(fds[0]);
        if (kill(getppid(), SIGUSR1)) _exit(2);
        _exit(write(fds[1], value, 3) == 3 ? 42 : 1);
    }
    alarm(5);
    if (pause() != -1 || errno != EINTR || calls != 3) return 15;
    if (sigemptyset(&mask) || sigaddset(&mask, SIGUSR1) || sigprocmask(SIG_BLOCK, &mask, &prior) ||
        kill(getpid(), SIGUSR1) || calls != 3 || sigsuspend(&prior) != -1 || errno != EINTR || calls != 4 ||
        sigprocmask(SIG_SETMASK, &prior, &mask) || !sigismember(&mask, SIGUSR1) ||
        signal(SIGUSR1, SIG_DFL) != handler) return 33;
    alarm(0);
    close(fds[1]);
    FILE *fp = fdopen(fds[0], "r");
    char data[4];
    if (!fp || !fgets(data, sizeof data, fp) || strcmp(data, value) || fclose(fp)) return 9;
    if (waitpid(pid, &status, 0) != pid || !WIFEXITED(status) || WEXITSTATUS(status) != 42) return 10;
    fp = popen("printf abc; exit 7", "r");
    if (!fp || !fgets(data, sizeof data, fp) || strcmp(data, "abc") || pclose(fp) != 7 << 8) return 16;
    return 0;
}
