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
     "0 bad replies \u00b7 busy ping-pong p50 494 ns, 1.88M rt/s \u00b7 futex p50 7.0 \u00b5s \u00b7 W^X static ELF"),
    ("ok", "\u2713 CLOSE", "Near C on latency, ahead on futex streaming",
     "ping-pong p50 494 vs C 438 / cached-C 425 ns (1.1\u20131.3\u00d7) \u00b7 futex stream 353 vs 503 ns/msg"),
    ("next", "\u25f7 GAP", "Busy streaming vs cached-index C",
     "24.2 vs 9.2 ns/msg (~2.6\u00d7) \u00b7 vs C without cached idx 20.5 \u00b7 live-demo session; earlier 17\u201329 superseded"),
    ("ok", "\u2713 DONE", "Crypto in pure Lean (P1)",
     "SHA-256/512 FIPS 180-4 \u2713 \u00b7 ed25519 RFC 8032 \u2713 \u00b7 AVX2 intrinsics: 8-way SHA-256 2.6\u00d7 scalar"),
    ("next", "\u25f7 GAP", "Crypto speed vs tuned C",
     "SHA-256 134 vs 1,913 MB/s (SHA-NI) \u00b7 verify 3.1k vs 12k\u201325k/s \u00b7 sign 2.6k vs 38k\u201360k/s (live demo)"),
    ("ok", "\u2713 DONE", "QUIC + TLS 1.3 client, tx lands on a local TPU (P2)",
     "RFC 9001 A.1\u2013A.3 byte-exact \u00b7 interop aioquic + quinn \u00b7 Lean-signed SOL transfer \u2192 agave 4.3.1 TPU: 10/10 landed"),
    ("next", "\u25f7 GAP", "QUIC speed vs tuned Rust",
     "upload 178 vs quinn 1,393 MB/s (~7.8\u00d7) \u00b7 AES-GCM 438 vs openssl 5,778 MB/s \u00b7 X25519 0.14\u00d7 openssl"),
    ("next", "\u25f7 PENDING", "Gossip \u00b7 shreds \u00b7 replay \u00b7 accounts DB \u00b7 voting (P3\u2013P5)",
     "the full-node bulk; the true \u201ceasy?\u201d test"),
    ("next", "\u25f7 LIMITS", "Runtime gaps",
     "no RC/free yet (arena reset per crypto op; QUIC data path allocates 0 B, 1.5 MB per handshake) \u00b7 Nat > 2^62 traps"),
]
FOOT = ("IPC near C; QUIC/TLS works end to end against real servers; throughput and crypto trail tuned C/Rust.",
        "\u201cEasy\u201d for the whole client is still being tested phase by phase.")

def main(rows=ROWS, foot=FOOT, out=None):
    out = out or os.path.join(os.path.dirname(__file__), "..", "..", "visuals", "claim-proof.png")
    W, H = 9.45, 12.6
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
