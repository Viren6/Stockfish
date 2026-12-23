// A sampler that is loaded into a program (Linux: LD_PRELOAD, macOS: DYLD_INSERT_LIBRARIES) and writes where the program stood: PROF_OUT = file, first line "bias HEX" (load address less link address of the main program), then one
// line "HEX count" for each address inside it and "x NAME count" for each function of a library. PROF_MODE=bias writes the bias only (the samples then come from perf). Used on machines of others to see where a chess program spends its time.
#define _GNU_SOURCE
#include <dlfcn.h>
#include <pthread.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/time.h>
#include <unistd.h>
#define CAP (1 << 21)
static uint64_t *buf; static volatile long n; static uint64_t bias, lo, hi; static const char *out, *mode;
#ifdef __APPLE__
#include <mach-o/dyld.h>
#include <mach-o/loader.h>
#include <mach/mach.h>
static pthread_t th; static volatile int stop; static volatile long ticks;
static void* loop(void* a) {
    (void) a; mach_port_t me = mach_thread_self();
    while (!stop) {
        usleep(200); ++ticks; thread_act_array_t l; mach_msg_type_number_t c = 0; if (task_threads(mach_task_self(), &l, &c)) continue;
        for (mach_msg_type_number_t i = 0; i < c; ++i) {
            if (l[i] != me) {
                thread_basic_info_data_t b; mach_msg_type_number_t k = THREAD_BASIC_INFO_COUNT;
                if (!thread_info(l[i], THREAD_BASIC_INFO, (thread_info_t) &b, &k) && b.run_state == TH_STATE_RUNNING && !thread_suspend(l[i])) {
                    arm_thread_state64_t s; k = ARM_THREAD_STATE64_COUNT; if (!thread_get_state(l[i], ARM_THREAD_STATE64, (thread_state_t) &s, &k) && n < CAP) buf[n++] = (uint64_t) arm_thread_state64_get_pc(s);
                    thread_resume(l[i]);
                }
            }
            mach_port_deallocate(mach_task_self(), l[i]);
        }
        vm_deallocate(mach_task_self(), (vm_address_t) l, c * sizeof(*l));
    }
    return 0;
}
static void where(void) {
    for (uint32_t i = 0; i < _dyld_image_count(); ++i) {
        const struct mach_header_64* h = (const struct mach_header_64*) _dyld_get_image_header(i); if (h->filetype != MH_EXECUTE) continue;
        bias = (uint64_t) _dyld_get_image_vmaddr_slide(i); const struct load_command* c = (const struct load_command*) (h + 1);
        for (uint32_t k = 0; k < h->ncmds; ++k, c = (const struct load_command*) ((const char*) c + c->cmdsize)) if (c->cmd == LC_SEGMENT_64) { const struct segment_command_64* s = (const struct segment_command_64*) c; if (!strcmp(s->segname, "__TEXT")) lo = s->vmaddr + bias, hi = lo + s->vmsize; }
    }
}
static void begin(void) { pthread_create(&th, 0, loop, 0); }
static void end(void) { stop = 1; pthread_join(th, 0); }
#else
#include <link.h>
#include <ucontext.h>
static void hit(int s, siginfo_t* i, void* v) {
    (void) s; (void) i; ucontext_t* u = (ucontext_t*) v; long k = __atomic_fetch_add(&n, 1, __ATOMIC_RELAXED); if (k >= CAP) return;
#if defined(__aarch64__)
    buf[k] = u->uc_mcontext.pc;
#else
    buf[k] = (uint64_t) u->uc_mcontext.gregs[REG_RIP];
#endif
}
static int first(struct dl_phdr_info* p, size_t s, void* a) { (void) s; (void) a; bias = p->dlpi_addr; for (int i = 0; i < p->dlpi_phnum; ++i) if (p->dlpi_phdr[i].p_type == PT_LOAD && (p->dlpi_phdr[i].p_flags & PF_X)) lo = bias + p->dlpi_phdr[i].p_vaddr, hi = lo + p->dlpi_phdr[i].p_memsz; return 1; }
static void where(void) { dl_iterate_phdr(first, 0); }
static void begin(void) { struct sigaction a; memset(&a, 0, sizeof a); a.sa_sigaction = hit; a.sa_flags = SA_SIGINFO | SA_RESTART; sigaction(SIGPROF, &a, 0); struct itimerval t = {{0, 1000}, {0, 1000}}; setitimer(ITIMER_PROF, &t, 0); }
static void end(void) { struct itimerval t; memset(&t, 0, sizeof t); setitimer(ITIMER_PROF, &t, 0); }
#endif
static int cmp(const void* a, const void* b) { uint64_t x = *(const uint64_t*) a, y = *(const uint64_t*) b; return x < y ? -1 : x > y; }
__attribute__((constructor)) static void start(void) { out = getenv("PROF_OUT"); mode = getenv("PROF_MODE"); if (!out) return; where(); if (mode && !strcmp(mode, "bias")) return; buf = (uint64_t*) malloc(CAP * 8); begin(); }
__attribute__((destructor)) static void finish(void) {
    if (!out) return; if (buf) end(); FILE* f = fopen(out, "w"); if (!f) return; fprintf(f, "bias %llx\n", (unsigned long long) bias); long m = n < CAP ? n : CAP; if (buf) qsort(buf, (size_t) m, 8, cmp);
    for (long i = 0, j; buf && i < m; i = j) { for (j = i; j < m && buf[j] == buf[i]; ++j) {} if (buf[i] >= lo && buf[i] < hi) fprintf(f, "%llx %ld\n", (unsigned long long) (buf[i] - bias), j - i); else { Dl_info d; memset(&d, 0, sizeof d); if (!dladdr((void*) (uintptr_t) buf[i], &d)) d.dli_sname = 0; fprintf(f, "x %s %ld\n", d.dli_sname ? d.dli_sname : "?", j - i); } }
    fclose(f);
}
