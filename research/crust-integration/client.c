/* Offline fictional record count client. The calculations are provided by
 * the exact-IR-gated Crust host object, not reimplemented here. */
#include <stdint.h>
#include <inttypes.h>
#include <stdio.h>
#include <string.h>
#include <errno.h>
#include <stdlib.h>

extern uint64_t remaining_records(uint64_t, uint64_t);
extern uint64_t batch_complete(uint64_t, uint64_t);
extern uint64_t count_agrees(uint64_t, uint64_t, uint64_t);

static int parse(const char *s, uint64_t *out) {
    if (!*s) return 0;
    for (const char *p=s; *p; ++p)
        if (*p<'0' || *p>'9') return 0;
    errno=0;
    char *end;
    uintmax_t n=strtoumax(s,&end,10);
    if (errno || *end || n>UINT64_MAX) return 0;
    *out=(uint64_t)n;
    return 1;
}
int main(int argc, char **argv) {
    uint64_t a,b,c;
    if (argc==4 && !strcmp(argv[1],"summary") && parse(argv[2],&a) && parse(argv[3],&b)) {
        printf("{\"expected\":%" PRIu64 ",\"observed\":%" PRIu64 ",\"remaining\":%" PRIu64 ",\"complete\":%s}\n",
               a,b,remaining_records(a,b),batch_complete(a,b)?"true":"false");
        return 0;
    }
    if (argc==5 && !strcmp(argv[1],"counts") && parse(argv[2],&a) && parse(argv[3],&b) && parse(argv[4],&c)) {
        printf("{\"total\":%" PRIu64 ",\"left\":%" PRIu64 ",\"right\":%" PRIu64 ",\"agrees\":%s}\n",
               a,b,c,count_agrees(a,b,c)?"true":"false");
        return 0;
    }
    fputs("usage: crust-client summary EXPECTED OBSERVED | counts TOTAL LEFT RIGHT (fictional u64 counts)\n",stderr);
    return 2;
}
