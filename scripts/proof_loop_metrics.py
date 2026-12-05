import sys,re,os,statistics,glob
D=sys.argv[1]
# trimmed ELF bytes (strip trailing zero page padding)
tot=0
for line in open(f"{D}/elfs.txt"):
    sz,p=line.split(None,1); p=p.strip()
    fp=os.path.join(os.path.dirname(os.path.abspath(__file__)),"..",p)
    if os.path.exists(fp):
        b=open(fp,'rb').read(); tot+=len(b.rstrip(b'\0'))
print(f"elf_trimmed_bytes={tot}")
txt=open(f"{D}/bench.txt").read()
keys={}
for k,v in re.findall(r'([A-Za-z0-9_]+(?: 64MiB)? ?[A-Za-z_/]*)=([0-9.]+)',txt):
    keys.setdefault(k.strip(),[]).append(float(v))
for k,vs in keys.items():
    if k in('verified_ok','arena_bytes_per_verify','per_sign'): continue
    print(f"bench {k} median={statistics.median(vs)} n={len(vs)}")
