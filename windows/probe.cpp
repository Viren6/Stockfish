// What does a visit to a random page cost, for each way to ask Windows for memory? Every step reads the address of the next one.
#include <windows.h>
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <random>
#include <utility>
#include <vector>
#include <cpuid.h>

using Alloc2 = PVOID(WINAPI*)(HANDLE, PVOID, SIZE_T, ULONG, ULONG, void*, ULONG);
using Version = LONG(WINAPI*)(OSVERSIONINFOW*);

static char* volatile sink;

static double chase(char* m, size_t bytes) {
    const size_t n = bytes / 4096;
    std::vector<uint32_t> o(n);
    for (size_t i = 0; i < n; i++) { m[i * 4096] = 0; o[i] = uint32_t(i); }
    std::mt19937_64 r(1);
    std::shuffle(o.begin(), o.end(), r);
    auto at = [&](uint32_t i) { return m + size_t(i) * 4096 + (i * 37u & 63) * 64; };
    for (size_t i = 0; i < n; i++) { char* next = at(o[(i + 1) % n]); std::memcpy(at(o[i]), &next, 8); }
    char* p = at(o[0]);
    for (size_t i = 0; i < n; i++) std::memcpy(&p, p, 8);
    LARGE_INTEGER f, a, b;
    QueryPerformanceFrequency(&f);
    QueryPerformanceCounter(&a);
    for (size_t i = 0; i < 2000000; i++) std::memcpy(&p, p, 8);
    QueryPerformanceCounter(&b);
    sink = p;
    return 1e9 * double(b.QuadPart - a.QuadPart) / double(f.QuadPart) / 2000000;
}

static const char* kinds[] = {"pages of 4 KB", "blocks of 64 KB", "section, pages of 4 KB", "section, blocks of 64 KB"};

static double once(int kind, size_t bytes, DWORD* error) {
    char* m = nullptr; HANDLE h = nullptr;
    SetLastError(0);
    if (kind == 0) m = (char*) VirtualAlloc(nullptr, bytes, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
    if (kind == 1)
    {
        const auto f = Alloc2((void (*)()) GetProcAddress(GetModuleHandleA("kernelbase.dll"), "VirtualAlloc2"));
        if (f) m = (char*) f(GetCurrentProcess(), nullptr, bytes, MEM_RESERVE | MEM_COMMIT | 0x20400000, PAGE_READWRITE, nullptr, 0);
    }
    if (kind >= 2)
    {
        h = CreateFileMappingA(INVALID_HANDLE_VALUE, nullptr, PAGE_READWRITE | (kind == 3 ? SEC_COMMIT | 0x00080000 : 0), 0, DWORD(bytes), nullptr);
        if (h) m = (char*) MapViewOfFile(h, FILE_MAP_ALL_ACCESS, 0, 0, bytes);
    }
    *error = GetLastError();
    if (!m) { if (h) CloseHandle(h); return -1; }
    const double t = chase(m, bytes);
    if (kind < 2) VirtualFree(m, 0, MEM_RELEASE); else { UnmapViewOfFile(m); CloseHandle(h); }
    return t;
}

int main() {
    char name[49] = {};
    for (unsigned k = 0; k < 3; k++) __get_cpuid(0x80000002 + k, (unsigned*) (name + 16 * k), (unsigned*) (name + 16 * k + 4), (unsigned*) (name + 16 * k + 8), (unsigned*) (name + 16 * k + 12));
    OSVERSIONINFOW v = {}; v.dwOSVersionInfoSize = sizeof(v);
    if (const auto f = Version((void (*)()) GetProcAddress(GetModuleHandleA("ntdll.dll"), "RtlGetVersion"))) f(&v);
    std::printf("%s, Windows %lu.%lu build %lu\n", name, v.dwMajorVersion, v.dwMinorVersion, v.dwBuildNumber);
    for (size_t mb : {16, 64, 128, 512})
    {
        std::vector<double> t[4]; DWORD e[4] = {};
        for (int r = 0; r < 3; r++) for (int k = 0; k < 4; k++) if (double x = once(k, mb << 20, &e[k]); x > 0) t[k].push_back(x);
        std::printf("%4zu MB, ns a visit:", mb);
        for (int k = 0; k < 4; k++)
            if (t[k].empty()) std::printf(" %s refused (error %lu);", kinds[k], e[k]);
            else { std::sort(t[k].begin(), t[k].end()); std::printf(" %s %.1f (%.1f to %.1f);", kinds[k], t[k][t[k].size() / 2], t[k].front(), t[k].back()); }
        std::printf("\n");
    }
}
