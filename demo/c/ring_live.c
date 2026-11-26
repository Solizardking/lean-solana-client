// C BASELINE for the live demo (reference only; gcc -O2, never part of the lsc product path).
// Same SPSC ring protocol + output format as demo/prog/live_ring.lean so the dashboard can
// compare like for like. Flag `cached` = 0 reproduces evidence/c-baseline-throwaway/pp.c
// (no cached head/tail indices); 1 adds the same cached-index optimisation lsc uses.
// usage: ring_live kind spin fx n_per_batch n_batches cpuA cpuB cached
#define _GNU_SOURCE
#include <stdio.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sched.h>
#include <signal.h>
#include <unistd.h>
#include <time.h>
#include <linux/futex.h>
#include <sys/mman.h>
#include <sys/prctl.h>
#include <sys/syscall.h>
#include <sys/wait.h>
#include <x86intrin.h>

#define CAP 1024
#define MASK 1023
#define STOP (~0ull)
#define FB 262143
typedef struct {
  volatile uint64_t head; char p0[120];
  volatile uint64_t tail; char p1[120];
  volatile uint64_t wait; char p2[120];
  uint64_t pcache; char p3[120];
  uint64_t ccache; char p4[120];
  volatile uint64_t s[CAP];
} ring;
static int CACHED;
static void pin(int c){cpu_set_t m;CPU_ZERO(&m);CPU_SET(c,&m);sched_setaffinity(0,sizeof m,&m);}
static uint64_t ns(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1000000000ull+t.tv_nsec;}
static void fwake(volatile uint64_t*a){syscall(SYS_futex,(uint32_t*)a,FUTEX_WAKE,1,0,0,0);}
static void fwait(volatile uint64_t*a,uint32_t v){syscall(SYS_futex,(uint32_t*)a,FUTEX_WAIT,v,0,0,0);}
static void push(ring*r,uint64_t v,int fx){
  uint64_t h=r->head;
  if(CACHED){ if(h-r->pcache>=CAP){ while(h-r->tail>=CAP)_mm_pause(); r->pcache=r->tail; } }
  else while(h-r->tail>=CAP)_mm_pause();
  r->s[h&MASK]=v; __asm__ volatile("":::"memory"); r->head=h+1;
  if(fx){ _mm_mfence(); if(r->wait) fwake(&r->head); }
}
static uint64_t pop(ring*r,uint64_t spin,int fx){
  uint64_t t=r->tail,n=0;
  for(;;){
    uint64_t h;
    if(CACHED){ h=r->ccache; if(h==t){ h=r->head; r->ccache=h; } } else h=r->head;
    if(h!=t){ uint64_t v=r->s[t&MASK]; __asm__ volatile("":::"memory"); r->tail=t+1; return v; }
    if(!fx||n<spin){ _mm_pause(); n++; continue; }
    r->wait=1; _mm_mfence();
    if(r->head==t){ fwait(&r->head,(uint32_t)t); }
    r->wait=0; n=0;
  }
}
static void reset(ring*r){r->head=r->tail=r->wait=r->pcache=r->ccache=0;}
static pid_t spawn(int kind,ring*a,ring*b,uint64_t spin,int fx,int cb){
  pid_t p=fork(); if(p) return p;
  prctl(PR_SET_PDEATHSIG,SIGKILL); pin(cb);
  if(kind==0){ for(;;){uint64_t v=pop(a,spin,fx); if(v==STOP)_exit(0); push(b,v,fx);} }
  uint64_t s=0; for(;;){uint64_t v=pop(a,spin,fx); if(v==STOP){push(b,s,fx);_exit(0);} s+=v;}
}
static uint64_t fh[FB+1];
static char *buf;
int main(int argc,char**argv){
  if(argc<9){fprintf(stderr,"usage: kind spin fx n nb cpuA cpuB cached\n");return 2;}
  int kind=atoi(argv[1]); uint64_t spin=strtoull(argv[2],0,10); int fx=atoi(argv[3]);
  uint64_t n=strtoull(argv[4],0,10), nb=strtoull(argv[5],0,10); int ca=atoi(argv[6]), cb=atoi(argv[7]);
  CACHED=atoi(argv[8]);
  char*shm=mmap(0,1<<18,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0);
  ring*a=(ring*)shm,*b=(ring*)(shm+65536); buf=malloc(1<<21);
  if(kind==0){
    pid_t pid=spawn(0,a,b,spin,fx,cb); pin(ca);
    for(uint64_t i=0;i<20000;i++){push(a,i,fx);pop(b,spin,fx);}
    for(uint64_t k=0;k<nb;k++){
      uint64_t bad=0,mx=0; memset(fh,0,sizeof fh);
      uint64_t n0=ns(),k0=__rdtsc();
      for(uint64_t i=0;i<n;i++){
        uint64_t t0=__rdtsc(); push(a,i,fx); uint64_t v=pop(b,spin,fx); uint64_t d=__rdtsc()-t0;
        fh[d>FB?FB:d]++; if(d>mx)mx=d; if(v!=i)bad++;
      }
      uint64_t k1=__rdtsc(),n1=ns();
      int p=sprintf(buf,"PP %lu %lu %lu %lu %lu %lu",k,n,n1-n0,k1-k0,bad,mx);
      for(int i=0;i<=FB;i++) if(fh[i]) p+=sprintf(buf+p," %d:%lu",i,fh[i]);
      buf[p++]='\n'; if(write(1,buf,p)<0) return 1;
    }
    push(a,STOP,fx); waitpid(pid,0,0);
  } else {
    pin(ca);
    for(uint64_t k=0;k<nb;k++){
      reset(a); reset(b); pid_t pid=spawn(1,a,b,spin,fx,cb);
      uint64_t n0=ns(); for(uint64_t i=0;i<n;i++) push(a,i,fx); push(a,STOP,fx);
      uint64_t s=pop(b,spin,fx); uint64_t n1=ns(); waitpid(pid,0,0);
      int p=sprintf(buf,"ST %lu %lu %lu %d\n",k,n,n1-n0,s==n*(n-1)/2);
      if(write(1,buf,p)<0) return 1;
    }
  }
  return 0;
}
