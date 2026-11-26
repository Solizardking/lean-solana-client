"""visuals/p2-quic.png from evidence/p2/bench.json (medians, same session, loopback)."""
import json, os
import matplotlib; matplotlib.use("Agg"); import matplotlib.pyplot as plt
R = os.path.join(os.path.dirname(__file__), "..", "..")
b = json.load(open(os.path.join(R, "evidence/p2/bench.json")))
BG, CARD, TXT, DIM, LSC, REF, REF2 = "#0b0e13", "#161b24", "#f2f4f8", "#9aa3b2", "#2ed3c0", "#f0b429", "#8b95a7"
m = lambda k: b[k]["median"]
fig, axs = plt.subplots(1, 3, figsize=(15, 5.4), facecolor=BG)
def style(ax, title, unit):
    ax.set_facecolor(CARD); ax.set_title(title, color=TXT, fontsize=12, fontweight="bold", pad=10)
    ax.tick_params(colors=DIM); [s.set_color("#2a3140") for s in ax.spines.values()]; ax.set_ylabel(unit, color=DIM)
def bars(ax, labels, vals, cols, fmt):
    xs = range(len(vals)); r = ax.bar(xs, vals, color=cols)
    ax.set_xticks(list(xs)); ax.set_xticklabels(labels, color=TXT, fontsize=8.5)
    for x, v in zip(xs, vals): ax.text(x, v, fmt(v), ha="center", va="bottom", color=TXT, fontsize=9)
ax = axs[0]; style(ax, "Handshake latency (lower is better)", "ms, median")
bars(ax, ["lsc\n→aioquic", "aioquic\n→aioquic", "lsc\n→quinn", "aioquic\n→quinn", "lsc\n→agave", "aioquic\n→agave"],
     [m("lsc client → aioquic server"), m("aioquic client → aioquic server"), m("lsc client → quinn server"), m("aioquic client → quinn server"),
      m("lsc TPU client → agave TPU (handshake incl. client cert)"), m("aioquic client → agave TPU (handshake, client cert)")],
     [LSC, REF2, LSC, REF2, LSC, REF2], lambda v: f"{v:.1f}")
ax = axs[1]; style(ax, "Upload, one stream, loopback", "MB/s, median (log)"); ax.set_yscale("log")
bars(ax, ["lsc\n→quinn", "quinn-perf\n→quinn", "aioquic\n→quinn", "lsc\n→aioquic", "aioquic\n→aioquic"],
     [m("lsc client → quinn server, 50 MB upload"), m("quinn-perf client → quinn server, 50 MiB (P50)"), m("aioquic client → quinn server, 50 MB upload"),
      m("lsc client → aioquic server, 10 MB upload"), m("aioquic client → aioquic server, 10 MB upload")],
     [LSC, REF, REF2, LSC, REF2], lambda v: f"{v:,.0f}")
ax = axs[2]; style(ax, "P2 crypto, one core", "relative to openssl (=1.0)")
bars(ax, ["AES-128-GCM\nlsc", "AES-128-GCM\nopenssl", "X25519\nlsc", "X25519\nopenssl"],
     [m("lsc AES-128-GCM seal, 1200 B packets") / m("openssl 3.5 AES-128-GCM (AES-NI+PCLMUL/AVX), 1200 B"), 1.0,
      m("lsc X25519") / m("openssl 3.5 X25519"), 1.0], [LSC, REF, LSC, REF], lambda v: f"{v:.2f}×")
fig.suptitle(f"P2: pure-Lean QUIC + TLS 1.3 (lsc) vs references — same box, same session · Lean-signed transfers landed on local agave TPU: {b.get('tpu_landed','n/a')}",
             color=TXT, fontsize=12.5, y=0.99)
fig.text(0.5, 0.01, "teal = lsc (this repo) · gold = quinn (Rust) / openssl · grey = aioquic (Python). Loopback, 8-vCPU shared VM; raw numbers in evidence/p2/bench.txt",
         color=DIM, ha="center", fontsize=9)
fig.tight_layout(rect=(0, 0.04, 1, 0.95)); out = os.path.join(R, "visuals", "p2-quic.png"); fig.savefig(out, facecolor=BG, dpi=100); print("wrote", out)
