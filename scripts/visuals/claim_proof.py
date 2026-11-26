"""Regenerate visuals/claim-proof.png (status of toly's thesis, phase by phase).
Run: python3 scripts/visuals/claim_proof.py"""
import os
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

BG, CARD, TXT, DIM = "#0b0e13", "#161b24", "#f2f4f8", "#9aa3b2"
OK, NEXT, ACC = "#2ed3c0", "#f0b429", "#ff6b35"

QUOTE = ("\u201cA lean Solana client would be easy to build if you build your own\n"
         "no-dependencies Lean \u21d2 machine compiler and just use a raw low-level futex for IPC.\u201d")
ROWS = [
    ("ok", "\u2713 PROVEN", "Own Lean \u21d2 machine compiler",
     "lsc: Lean IR \u2192 x86-64 encoder \u2192 ELF writer \u00b7 regalloc \u00b7 inlining \u00b7 closures \u00b7 Array/ByteArray"),
    ("ok", "\u2713 PROVEN", "No dependencies",
     "static ELF \u00b7 ldd: not dynamic \u00b7 no libc \u00b7 R-X / RW split, no RWX \u00b7 pingpong 28 KB"),
    ("ok", "\u2713 PROVEN", "Pure Lean, no asm",
     "syscall \u00b7 atomics \u00b7 futex are intrinsics \u00b7 effect checker blocks dropped/reordered syscalls"),
    ("ok", "\u2713 PROVEN", "Raw futex IPC",
     "1M round trips \u00b7 0 bad \u00b7 ping-pong p50 521\u2013552 ns \u00b7 1.65\u20131.78M rt/s"),
    ("ok", "\u2713 PROVEN", "Matches C (same machine, back to back)",
     "stream 17\u201329 ns/msg vs gcc -O2 18\u201342 \u00b7 ping-pong p50 level with C (532\u2013568 ns)"),
    ("ok", "\u2713 DONE", "Crypto in pure Lean (P1)",
     "SHA-256/512 FIPS 180-4 \u2713 \u00b7 ed25519 RFC 8032 \u2713 \u00b7 AVX2 intrinsics: 8-way SHA-256 2.6\u00d7 scalar"),
    ("next", "\u25f7 GAP", "Crypto speed vs tuned C",
     "SHA-256 130 vs 1,870 MB/s (SHA-NI) \u00b7 verify 3.0k vs 11k\u201324k/s \u00b7 sign 2.6k vs 31k\u201360k/s"),
    ("next", "\u25f7 PENDING", "QUIC + TLS 1.3 (P2)", "required to send any tx to the leader TPU"),
    ("next", "\u25f7 PENDING", "Gossip \u00b7 shreds \u00b7 replay \u00b7 accounts DB \u00b7 voting (P3\u2013P5)",
     "the full-node bulk; the true \u201ceasy?\u201d test"),
    ("next", "\u25f7 LIMITS", "Runtime gaps",
     "no RC/free yet (arena reset per crypto op) \u00b7 Nat > 2^62 traps \u00b7 panics trap"),
]
FOOT = ("Phase 1: correct crypto in pure Lean; IPC at C speed, crypto speed is the open gap.",
        "\u201cEasy\u201d for the whole client is still being tested phase by phase.")

def main(rows=ROWS, foot=FOOT, out=None):
    out = out or os.path.join(os.path.dirname(__file__), "..", "..", "visuals", "claim-proof.png")
    W, H = 9.45, 11.0
    fig = plt.figure(figsize=(W, H), dpi=100, facecolor=BG)
    ax = fig.add_axes([0, 0, 1, 1]); ax.set_xlim(0, W * 100); ax.set_ylim(H * 100, 0); ax.axis("off")
    ax.text(472, 38, "The claim", color=DIM, fontsize=11, ha="center", va="center")
    ax.text(472, 90, QUOTE, color=TXT, fontsize=12.5, ha="center", va="center", style="italic", linespacing=1.35)
    ax.text(472, 148, "\u2014 toly (@toly)", color=ACC, fontsize=11, ha="center", va="center")
    y = 185
    for kind, badge, title, sub in rows:
        col = OK if kind == "ok" else NEXT
        ax.add_patch(FancyBboxPatch((28, y), 888, 67, boxstyle="round,pad=0,rounding_size=4",
                                    fc=CARD, ec=col, lw=1.6))
        ax.text(52, y + 28, badge, color=col, fontsize=9.5, fontweight="bold", va="center")
        ax.text(216, y + 22, title, color=TXT, fontsize=11.5, fontweight="bold", va="center")
        ax.text(216, y + 48, sub, color=DIM, fontsize=8.2, va="center")
        y += 77
    y += 36
    ax.add_patch(FancyBboxPatch((28, y), 888, 86, boxstyle="round,pad=0,rounding_size=4",
                                fc="#1c1512", ec=ACC, lw=1.6))
    ax.text(472, y + 26, foot[0], color=TXT, fontsize=11, fontweight="bold", ha="center", va="center")
    ax.text(472, y + 57, foot[1], color=DIM, fontsize=9, ha="center", va="center")
    ax.text(472, H * 100 - 10, "built by @0rdlibrary as a response to toly's post \u00b7 lsc / lean-solana-client",
            color=DIM, fontsize=7.5, ha="center", va="bottom")
    fig.savefig(out, facecolor=BG)
    print("wrote", os.path.normpath(out))

if __name__ == "__main__":
    main()
