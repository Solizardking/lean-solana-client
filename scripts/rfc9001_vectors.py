#!/usr/bin/env python3
"""Extract RFC 9001 Appendix A.1-A.3 hex blocks from the RFC text (argv[1]) → stdin records for
tests/quic/rfc9001.lean; expected output lines → argv[2]."""
import re, sys, struct
t = open(sys.argv[1]).read()
a = t[t.rindex('A.1.  Keys'):t.rindex('A.4.  Retry')]
def block(after, until):
    s = a[a.index(after) + len(after):]; s = s[:s.index(until)]
    return bytes.fromhex(''.join(re.findall(r'^\s+([0-9a-f ]+)$', s, re.M)).replace(' ', ''))
def val(name):
    m = re.search(re.escape(name) + r'[^=]*=\s*((?:[0-9a-f]+\s*)+)', a); return m.group(1).split('\n\n')[0].replace(' ', '').replace('\n', '')
def after_eq(label, nth=0):
    idx = [m.start() for m in re.finditer(re.escape(label), a)][nth]
    s = a[idx:]; s = s[s.index('=', s.index('=') + 1) + 1 if label.endswith('secret') else s.index('=') + 1:]
    lines = []
    for ln in s.split('\n'):
        ln = ln.strip()
        if not ln: 
            if lines: break
            continue
        if not re.fullmatch(r'[0-9a-f]+', ln): break
        lines.append(ln)
    return ''.join(lines)
a2_frames = block('1162-byte payload:\n', 'The unprotected header')
a2_hdr = block('packet number of 2:\n', 'Protecting the payload')
a2_prot = block('The resulting protected packet is:\n', 'A.3.')
a3_payload = block('and no PADDING frames:\n', 'The header from the server')
a3_hdr = block('packet number of 1:\n', 'As a result')
a += 'END'
a3_prot = block('The final protected packet is then:\n', 'END')
out = sys.stdout.buffer
out.write(bytes.fromhex('8394c8f03e515708'))
for b in (a2_frames, a2_hdr, a2_prot, a3_payload, a3_hdr, a3_prot): out.write(struct.pack('<Q', len(b)) + b)
exp = []
for side in ('client', 'server'):
    sec = after_eq(f'{side}_initial_secret\n') if False else None
    s = a[a.index(f'{side}_initial_secret\n'):]
    hx = re.findall(r'=\s*([0-9a-f]{32})\s*\n\s*([0-9a-f]{32})', s)[0]; exp.append(f'{side}_secret=' + hx[0] + hx[1])
    for nm, lbl in (('key', 'quic key'), ('iv', 'quic iv'), ('hp', 'quic hp')):
        m = re.search(re.escape(f'"{lbl}"') + r'[^\n]*\n\s*=\s*([0-9a-f]+)', s); exp.append(f'{side}_{nm}=' + m.group(1))
assert len(a2_prot) == 1200 and len(a2_hdr) == 22, (len(a2_prot), len(a2_hdr))
exp += ['a2_protected=' + a2_prot.hex(), 'a2_open=ok', 'a2_pn=2', 'a2_payload=' + (a2_frames + bytes(1162 - len(a2_frames))).hex(),
        'a3_protected=' + a3_prot.hex(), 'a3_open=ok', 'a3_payload=' + a3_payload.hex(), 'a3_tamper=rejected']
open(sys.argv[2], 'w').write('\n'.join(exp) + '\n')
