/* e2e-launch.c -- one process, one monotonic elapsed-time observation.

   Usage: e2e-launch PROGRAM [ARG...]

   Forks, points the child's stdout at /dev/null, executes PROGRAM with the
   inherited environment, and measures CLOCK_MONOTONIC from just before the
   fork to just after wait4 returns.  The child's peak resident set size comes
   from wait4's rusage.  A child that exits nonzero, or dies from a signal, is
   a fault: the launcher prints a diagnostic on stderr and exits 4 rather than
   reporting a sample.

   The invocation is wrapped with `taskset -c 0` by the caller, so the pinned
   CPU is part of the measured region on both arms.  The launcher writes one
   tab-separated line:

     nsec=<n>	maxrss_kib=<n>	status=0

   Exit: 0 one sample; 2 launcher setup; 4 child fault.
*/
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/resource.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

static long long now_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_MONOTONIC, &ts) != 0) {
        perror("e2e-launch: clock_gettime");
        exit(2);
    }
    return (long long)ts.tv_sec * 1000000000LL + (long long)ts.tv_nsec;
}

int main(int argc, char **argv) {
    struct timespec t0, t1;
    struct rusage ru;
    int devnull, status;
    pid_t pid;
    long long ns;

    if (argc < 2) {
        fprintf(stderr, "usage: e2e-launch PROGRAM [ARG...]\n");
        return 2;
    }
    devnull = open("/dev/null", O_WRONLY);
    if (devnull < 0) {
        perror("e2e-launch: open /dev/null");
        return 2;
    }
    if (clock_gettime(CLOCK_MONOTONIC, &t0) != 0) {
        perror("e2e-launch: clock_gettime");
        return 2;
    }
    pid = fork();
    if (pid < 0) {
        perror("e2e-launch: fork");
        return 2;
    }
    if (pid == 0) {
        if (dup2(devnull, STDOUT_FILENO) < 0) {
            perror("e2e-launch: dup2");
            _exit(126);
        }
        close(devnull);
        execvp(argv[1], &argv[1]);
        fprintf(stderr, "e2e-launch: exec %s: %s\n", argv[1], strerror(errno));
        _exit(127);
    }
    close(devnull);
    if (wait4(pid, &status, 0, &ru) < 0) {
        perror("e2e-launch: wait4");
        return 2;
    }
    if (clock_gettime(CLOCK_MONOTONIC, &t1) != 0) {
        perror("e2e-launch: clock_gettime");
        return 2;
    }
    ns = ((long long)t1.tv_sec - (long long)t0.tv_sec) * 1000000000LL +
         ((long long)t1.tv_nsec - (long long)t0.tv_nsec);
    if (!WIFEXITED(status)) {
        fprintf(stderr, "e2e-launch: %s terminated by signal %d\n",
                argv[1], WIFSIGNALED(status) ? WTERMSIG(status) : -1);
        return 4;
    }
    if (WEXITSTATUS(status) != 0) {
        fprintf(stderr, "e2e-launch: %s exited %d\n", argv[1],
                WEXITSTATUS(status));
        return 4;
    }
    printf("nsec=%lld\tmaxrss_kib=%ld\tstatus=0\n", ns, ru.ru_maxrss);
    return 0;
}
