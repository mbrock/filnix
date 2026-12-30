#include <dirent.h>
#include <fcntl.h>
#include <glob.h>
#include <sys/inotify.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int main(int argc, char **argv) {
    DIR *dir = opendir(".");
    if (!dir) return 1;
    int fd = dirfd(dir);
    struct dirent *e = readdir(dir);
    if (!e || !*e->d_name) return 2;
    char buf[3], bad[1] = {'x'};
    char *args[] = {"unused", "missing", 0}, *env[] = {bad, 0};
    glob_t matches;
    switch (argc) {
    case 2: return *(char *)dir;
    case 3: return dirfd((DIR *)(unsigned long)dir);
    case 4: return closedir((DIR *)e);
    case 5: return *e->d_name = 'x';
    case 6: case 7:
        closedir(dir);
        if (!strdup("collect") || !opendir(".")) return 3;
        return argc == 6 ? *e->d_name : dirfd(dir);
    case 8: return pread(fd, buf, 4, 0);
    case 9: return pwrite(fd, buf, 4, 0);
    case 10: return openat(fd, "missing-mode", O_CREAT);
    case 11: args[2] = "extra"; return execv("", args + 1);
    case 12: args[1] = (char *)(unsigned long)args[1]; return execvp("", args + 1);
    case 13: return execve("", args, env);
    case 14: return telldir((DIR *)e);
    case 15: closedir(dir); seekdir(dir, 0); return 1;
    case 16: return fchownat(fd, bad, -1, -1, 0);
    case 17: return inotify_add_watch(-1, bad, 0);
    case 18: return execlp("", "test", bad, NULL);
    case 19: return glob(bad, 0, NULL, &matches);
    }
    long cookie = telldir(dir);
    e = readdir(dir);
    if (!e) return 7;
    char *next = strdup(e->d_name);
    seekdir(dir, cookie);
    if (!(e = readdir(dir)) || strcmp(next, e->d_name)) return 8;
    rewinddir(dir);
    if (!readdir(dir) || execv("", args + 1) != -1) return 4;
    int file = openat(fd, "positional", O_CREAT | O_RDWR | O_EXCL, 0600);
    if (glob("positiona?", 0, NULL, &matches) || matches.gl_pathc != 1 || strcmp(matches.gl_pathv[0], "positional")) return 9;
    globfree(&matches);
    if (file < 0 || unlinkat(fd, "positional", 0) || closedir(dir)) return 5;
    if (pwrite(file, "abcd", 4, 2) != 4 || pread(file, buf, 3, 3) != 3 ||
        memcmp(buf, "bcd", 3) || lseek(file, 0, SEEK_CUR) != 0) return 6;
    return close(file);
}
