// THROWAWAY comparison only (gcc allowed for debugging/comparison, never in product).
// Same algorithm as prog/pingpong.lean busy-poll mode.
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <sched.h>
#include <sys/mman.h>
#include <unistd.h>
#include <sys/wait.h>
#include <x86intrin.h>
#include <time.h>
#include <stdlib.h>
typedef struct { volatile uint64_t head; char p0[120]; volatile uint64_t tail; char p1[376]; volatile uint64_t s[1024]; } ring;
static void pin(int c){cpu_set_t m;CPU_ZERO(&m);CPU_SET(c,&m);sched_setaffinity(0,sizeof m,&m);}
static void push(ring*r,uint64_t v){uint64_t h=r->head;while(h-r->tail>=1024)_mm_pause();r->s[h&1023]=v;__asm__ volatile("":::"memory");r->head=h+1;}
static uint64_t pop(ring*r){uint64_t t=r->tail;while(r->head==t)_mm_pause();uint64_t v=r->s[t&1023];__asm__ volatile("":::"memory");r->tail=t+1;return v;}
static uint64_t ns(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1000000000ull+t.tv_nsec;}
static int cmp(const void*a,const void*b){uint64_t x=*(uint64_t*)a,y=*(uint64_t*)b;return x<y?-1:x>y;}
int main(){ int N=1000000; ring*a=mmap(0,1<<18,3,MAP_SHARED|MAP_ANONYMOUS,-1,0); ring*b=(ring*)((char*)a+65536);
 if(!fork()){pin(4);for(;;){uint64_t v=pop(a);if(v==~0ull)_exit(0);push(b,v);}}
 pin(2); uint64_t*d=malloc(8*N); for(int i=0;i<20000;i++){push(a,i);pop(b);}
 uint64_t n0=ns(),k0=__rdtsc(); for(int i=0;i<N;i++){_mm_lfence();uint64_t t0=__rdtsc();push(a,i);pop(b);_mm_lfence();d[i]=__rdtsc()-t0;}
 uint64_t k1=__rdtsc(),n1=ns(); push(a,~0ull); wait(0); qsort(d,N,8,cmp); double f=(double)(n1-n0)/(k1-k0);
 printf("C -O2 pingpong busy rtt_p50_ns=%.1f p99_ns=%.1f roundtrips_per_s=%.0f\n",d[N/2]*f,d[N*99/100]*f,N*1e9/(n1-n0));
 a->head=a->tail=b->head=b->tail=0; uint64_t M=10000000;
 if(!fork()){pin(4);uint64_t s=0;for(;;){uint64_t v=pop(a);if(v==~0ull){push(b,s);_exit(0);}s+=v;}}
 n0=ns(); for(uint64_t i=0;i<M;i++)push(a,i); push(a,~0ull); uint64_t s=pop(b); n1=ns(); wait(0);
 printf("C -O2 stream 10M busy msgs_per_s=%.0f ns_per_msg=%.1f checksum=%s\n",M*1e9/(n1-n0),(double)(n1-n0)/M,s==M*(M-1)/2?"ok":"BAD"); }
