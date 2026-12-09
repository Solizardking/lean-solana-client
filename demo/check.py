#!/usr/bin/env python3
"""HABIT//CHECK — file-upload decision engine (additive module for server.py).

Upload a UvU Trades decision-log CSV export; the engine parses it, computes a
deterministic evidence pack per entry, then asks the Musebook AI gateway's
typed decision models (/v1/decisions, /v1/extractions) to grade the habits —
revenge trading, rapid re-entry, sizing up, chasing, herd entries, averaging
down, top-buying, bottom-selling, sizing discipline — every verdict carrying
the evidence numbers that were put to the model. Progress streams over SSE.

Gateway auth (first that is configured wins):
  GATEWAY_OPERATOR_KEY   -> Authorization: Bearer <key> (operator path)
  GATEWAY_HOLDER_KEYPAIR -> path to a Solana keypair JSON (64-byte array or
                            {"secret": [...]}) whose wallet holds $CLAWD;
                            requests carry the holder signature headers.
With neither configured the gateway answers 402 (x402 challenge) and the
report says so, verbatim — nothing is faked locally.

Stdlib only. State is in-memory (demo scale): uploads vanish on restart.
"""
import base64, csv, hashlib, io, json, os, re, time, urllib.request, urllib.error

GATEWAY_BASE = os.environ.get("GATEWAY_BASE", "https://gateway.clawdcompute.us").rstrip("/")
DECISIONS_MODEL = os.environ.get("GATEWAY_DECISIONS_MODEL", "antdigital/lingdt-decision-fast-1.0:free")
EXTRACTIONS_MODEL = os.environ.get("GATEWAY_EXTRACTIONS_MODEL", DECISIONS_MODEL)
START_CASH = 10_000.0
CLAWD_MINT = "8cHzQHUS2s2h8TzCmfqPKYiM4dSt4roa3n7MyRLApump"

UPLOADS = {}   # id -> {name, text, sha}
RUNS = {}      # id -> {events: [...], report: {...}|None, log: [...]}

# ── gateway ──────────────────────────────────────────────────────────────────

def _b58(b):
    alph = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
    n = int.from_bytes(b, "big"); s = ""
    while n:
        n, r = divmod(n, 58); s = alph[r] + s
    return "1" * (len(b) - len(b.lstrip(b"\0"))) + s

def _holder_headers():
    path = os.environ.get("GATEWAY_HOLDER_KEYPAIR")
    if not path or not os.path.exists(path):
        return {}
    try:
        from nacl.signing import SigningKey
        raw = json.load(open(path))
        secret = raw["secret"] if isinstance(raw, dict) else raw
        sk = SigningKey(bytes(secret[:32]))
        wallet = _b58(bytes(sk.verify_key))
        ts = str(int(time.time()))
        msg = f"MUSEBOOK AI GATEWAY\n{wallet}\n{ts}".encode()
        sig = _b58(sk.sign(msg).signature)
        return {"x-clawd-wallet": wallet, "x-clawd-signature": sig, "x-clawd-timestamp": ts}
    except Exception:
        return {}

def _auth_headers():
    key = os.environ.get("GATEWAY_OPERATOR_KEY")
    if key:
        return {"Authorization": "Bearer " + key}
    return _holder_headers()

def gw_post(route, payload, log, timeout=30):
    """One gateway call. Returns (status, parsed_json_or_text). Logs verbatim."""
    url = GATEWAY_BASE + route
    body = json.dumps(payload).encode()
    req = urllib.request.Request(url, data=body, method="POST")
    req.add_header("Content-Type", "application/json")
    # Cloudflare bans the default Python UA outright (error 1010) before the
    # request ever reaches the gateway's own gate — present a normal UA.
    req.add_header("User-Agent", "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0 Safari/537.36")
    for k, v in _auth_headers().items():
        req.add_header(k, v)
    started = time.time()
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            raw = r.read().decode("utf-8", "replace")
            status = r.status
    except urllib.error.HTTPError as e:
        raw = e.read().decode("utf-8", "replace")
        status = e.code
    except Exception as e:  # transport failure — recorded, not hidden
        raw = f"TRANSPORT ERROR: {e}"
        status = 0
    try:
        parsed = json.loads(raw)
    except Exception:
        parsed = raw
    log.append({"route": route, "model": payload.get("model"),
                "request": payload, "status": status,
                "ms": round((time.time() - started) * 1000),
                "response": parsed})
    return status, parsed

def gw_blocked(status, parsed):
    """A gate refusal (401/402/403) means: no credential accepted, no model ran.
    Status 0 is different — a transport failure; the verdict shows UNREACHABLE."""
    return status in (401, 402, 403)

# ── CSV parse + deterministic evidence ───────────────────────────────────────

FLAG_CATEGORIES = [
    ("revenge", "revenge"), ("rapid re-entry", "rapid-reentry"),
    ("chasing green", "chasing"), ("herd check", "herd"),
    ("sizing up", "sizing-up"), ("oversized", "oversized"),
    ("averaging down", "averaging-down"), ("bought the top", "top-buying"),
    ("sold the bottom", "bottom-selling"),
]

def categorize_flag(text):
    low = text.lower()
    for needle, cat in FLAG_CATEGORIES:
        if needle in low:
            return cat
    return "other"

def _num(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        return None

def parse_uvu_csv(text):
    rows = []
    rdr = csv.DictReader(io.StringIO(text))
    for r in rdr:
        if not r.get("timestamp"):
            continue
        flags = [f.strip() for f in (r.get("flags") or "").split("|") if f.strip()]
        rows.append({
            "timestamp": r["timestamp"], "type": (r.get("type") or "").strip(),
            "symbol": r.get("symbol") or "", "name": r.get("name") or "",
            "size_usd": _num(r.get("size_usd")), "price": _num(r.get("price")),
            "pnl_usd": _num(r.get("pnl_usd")), "sell_pct": _num(r.get("sell_pct")),
            "hold_seconds": _num(r.get("hold_seconds")),
            "plan_verdict": (r.get("plan_verdict") or "").strip(),
            "slot": (r.get("solana_slot_reading") or "").strip(),
            "reason": (r.get("reason") or "").strip(),
            "exit_plan": (r.get("exit_plan") or "").strip(),
            "target_pct": _num(r.get("target_pct")), "stop_pct": _num(r.get("stop_pct")),
            "uvu_flags": [{"category": categorize_flag(f), "text": f} for f in flags],
        })
    return rows

def build_evidence(rows):
    """Walk the log once, reconstructing cash/positions; attach per-entry evidence."""
    cash = START_CASH
    open_pos = {}          # symbol -> {entry_price_usd_weighted, size_usd, opened_ts}
    last_close_by_symbol = {}
    last_close = None
    out = []
    for i, r in enumerate(rows):
        ts = _ts(r["timestamp"])
        ev = {}
        equity = cash + sum(p["size_usd"] for p in open_pos.values())
        if r["type"] == "open":
            lc = last_close_by_symbol.get(r["symbol"])
            if lc and lc["pnl"] is not None and lc["pnl"] < 0 and ts - lc["ts"] < 30 * 60:
                ev["revenge"] = {"mins_after_losing_close": round((ts - lc["ts"]) / 60, 1),
                                 "losing_close_pnl_usd": lc["pnl"]}
            if lc and lc["pnl"] is not None and lc["pnl"] >= 0 and lc["full"] and ts - lc["ts"] < 10 * 60:
                ev["rapid_reentry"] = {"mins_after_close": round((ts - lc["ts"]) / 60, 1),
                                       "close_pnl_usd": lc["pnl"]}
            if last_close and ts - last_close["ts"] < 30 * 60 and last_close["entry_size"]:
                if r["size_usd"] and r["size_usd"] > last_close["entry_size"]:
                    ev["sizing_up"] = {"prev_close_pnl_usd": last_close["pnl"],
                                       "prev_entry_size_usd": last_close["entry_size"],
                                       "this_size_usd": r["size_usd"],
                                       "ratio": round(r["size_usd"] / last_close["entry_size"], 2),
                                       "mins_after_close": round((ts - last_close["ts"]) / 60, 1)}
            if equity > 0 and r["size_usd"]:
                ev["size_pct_of_account"] = round(100 * r["size_usd"] / equity, 1)
            held = open_pos.get(r["symbol"])
            if held and r["price"] and held["avg_price"] and r["price"] < held["avg_price"]:
                ev["averaging_down"] = {"position_avg_entry": held["avg_price"],
                                        "this_price": r["price"],
                                        "pct_under": round(100 * (held["avg_price"] - r["price"]) / held["avg_price"], 3)}
            ev["has_exit_plan"] = bool(r["exit_plan"])
            ev["has_reason"] = bool(r["reason"])
            # apply the open
            cash -= r["size_usd"] or 0
            if held:
                total = held["size_usd"] + (r["size_usd"] or 0)
                held["avg_price"] = (held["avg_price"] * held["size_usd"] + r["price"] * (r["size_usd"] or 0)) / total if total else r["price"]
                held["size_usd"] = total
            else:
                open_pos[r["symbol"]] = {"avg_price": r["price"], "size_usd": r["size_usd"] or 0, "opened_ts": ts}
        elif r["type"] == "close":
            ev["hold_seconds"] = r["hold_seconds"]
            ev["pnl_usd"] = r["pnl_usd"]
            ev["has_exit_plan"] = bool(r["exit_plan"])
            ev["plan_verdict"] = r["plan_verdict"]
            held = open_pos.get(r["symbol"])
            entry_size = held["size_usd"] if held else None
            proceeds = r["size_usd"] or 0
            cash += proceeds
            full = (r["sell_pct"] or 100) >= 100
            if full:
                open_pos.pop(r["symbol"], None)
            elif held:
                held["size_usd"] = max(0.0, held["size_usd"] - (entry_size or 0) * (r["sell_pct"] or 0) / 100)
            rec = {"ts": ts, "pnl": r["pnl_usd"], "entry_size": entry_size, "full": full}
            last_close_by_symbol[r["symbol"]] = rec
            last_close = rec
        r2 = dict(r)
        r2["n"] = i + 1
        r2["evidence"] = ev
        out.append(r2)
    return out

def _ts(iso):
    try:
        return time.mktime(time.strptime(iso[:19], "%Y-%m-%dT%H:%M:%S")) - time.timezone
    except Exception:
        return 0

# ── question design ──────────────────────────────────────────────────────────

def entry_questions(e):
    """Typed gateway questions for one entry. Returns {qid: (category, question)}."""
    qs = {}
    ev = e["evidence"]
    sym = e["symbol"].upper()
    if e["type"] == "open":
        if "revenge" in ev:
            r = ev["revenge"]
            qs["revenge"] = ("revenge", {"type": "noul", "instructions":
                f"A trader closed {sym} at a loss of ${abs(r['losing_close_pnl_usd']):.2f} and opened a new {sym} position "
                f"{r['mins_after_losing_close']} minutes later. Probability (0 to 1) that this new entry is a revenge trade "
                f"— an emotional attempt to win the loss back — rather than a planned trade?"})
        if "rapid_reentry" in ev:
            r = ev["rapid_reentry"]
            qs["rapid_reentry"] = ("rapid-reentry", {"type": "noul", "instructions":
                f"A trader fully closed {sym} (P&L ${r['close_pnl_usd']:.2f}) and re-entered the same token "
                f"{r['mins_after_close']} minutes later. Probability (0 to 1) that this re-entry is impulsive FOMO "
                f"rather than a planned trade?"})
        if "sizing_up" in ev:
            r = ev["sizing_up"]
            qs["sizing_up"] = ("sizing-up", {"type": "noul", "instructions":
                f"{r['mins_after_close']} minutes after closing a trade (P&L ${r['prev_close_pnl_usd']:.2f}), a trader opened "
                f"a ${r['this_size_usd']:.0f} position — {r['ratio']}x the ${r['prev_entry_size_usd']:.0f} size of the trade "
                f"just closed. Probability (0 to 1) that this size increase is emotional escalation (doubling down / "
                f"house-money effect) rather than planned sizing?"})
        if "averaging_down" in ev:
            r = ev["averaging_down"]
            qs["averaging_down"] = ("averaging-down", {"type": "noul", "instructions":
                f"A trader added to an open {sym} position at ${r['this_price']}, which is {r['pct_under']}% below their "
                f"average entry of ${r['position_avg_entry']}. Probability (0 to 1) that this add is averaging down "
                f"(refusing to be wrong) rather than a planned scale-in?"})
        for f in e["uvu_flags"]:
            if f["category"] in ("chasing", "herd", "top-buying"):
                qs["second_" + f["category"]] = (f["category"], {"type": "noul", "instructions":
                    f"A deterministic habit checker flagged this {sym} purchase: \"{f['text']}\" "
                    f"Probability (0 to 1) that this flag is warranted by the evidence it prints?"})
        pct = ev.get("size_pct_of_account")
        qs["discipline"] = ("sizing-discipline", {"type": "score", "min": 0, "max": 100, "instructions":
            f"Rate the sizing and planning discipline of this paper-trade entry from 0 (reckless) to 100 (fully "
            f"disciplined): token {sym}, size ${e['size_usd']:.0f}"
            + (f" = {pct}% of the whole account" if pct is not None else "")
            + f", exit plan stated: {'yes (' + e['exit_plan'] + ')' if ev.get('has_exit_plan') else 'no'}"
            + f", reason stated: {'yes' if ev.get('has_reason') else 'no'}."})
    else:  # close
        for f in e["uvu_flags"]:
            if f["category"] == "bottom-selling":
                qs["second_bottom_selling"] = ("bottom-selling", {"type": "noul", "instructions":
                    f"A deterministic habit checker flagged this {sym} sale: \"{f['text']}\" "
                    f"Probability (0 to 1) that this flag is warranted by the evidence it prints?"})
        hold = ev.get("hold_seconds")
        qs["exit_discipline"] = ("exit-discipline", {"type": "score", "min": 0, "max": 100, "instructions":
            f"Rate the exit discipline of this paper-trade close from 0 (panic/reckless) to 100 (fully disciplined): "
            f"token {sym}, held {hold} seconds, realized P&L ${e['pnl_usd'] if e['pnl_usd'] is not None else 0:.2f}, "
            f"exit plan on the position: {'yes (' + e['exit_plan'] + ')' if ev.get('has_exit_plan') else 'no'}"
            + (f", plan verdict recorded: {e['plan_verdict']}." if e['plan_verdict'] else ".")})
    return qs

def overall_questions(entries):
    opens = [e for e in entries if e["type"] == "open"]
    closes = [e for e in entries if e["type"] == "close"]
    flagged = sum(1 for e in entries if e["uvu_flags"])
    losses = [e for e in closes if (e["pnl_usd"] or 0) < 0]
    planned = sum(1 for e in opens if e["evidence"].get("has_exit_plan"))
    post_loss_opens = sum(1 for e in opens if "revenge" in e["evidence"] or "sizing_up" in e["evidence"])
    total_pnl = sum(e["pnl_usd"] or 0 for e in closes)
    facts = (f"Paper-trading decision log: {len(opens)} opens, {len(closes)} closes, realized P&L ${total_pnl:.2f}. "
             f"{flagged} of {len(entries)} entries were flagged by a deterministic habit checker. "
             f"{planned} of {len(opens)} opens stated an exit plan. {len(losses)} closes were losses. "
             f"{post_loss_opens} opens show post-loss timing/size escalation patterns.")
    return {
        "habit_grade": ("overall", {"type": "score", "min": 0, "max": 100, "instructions":
            f"Grade this trader's habits from 0 (worst) to 100 (best) — decisions only, profit is not scored. {facts}"}),
        "loss_driven": ("overall", {"type": "noul", "instructions":
            f"Probability (0 to 1) that this trader's behavior pattern is materially driven by losses "
            f"(revenge/escalation dynamics) rather than by plans. {facts}"}),
        "verdict_class": ("overall", {"type": "choice",
            "options": ["disciplined", "mostly disciplined", "mixed", "emotional", "reckless"], "instructions":
            f"Pick the one label that best describes this trader's decision-making across the whole log. {facts}"}),
    }

def _answer_value(ans):
    if isinstance(ans, (int, float)):
        return ans
    if isinstance(ans, dict):
        for k in ("noul", "score", "choice", "value", "answer", "result"):
            if k in ans:
                return ans[k]
    return ans

# ── pipeline (generator of SSE events) ───────────────────────────────────────

def run_check(upload_id):
    up = UPLOADS[upload_id]
    log = []
    run = RUNS[upload_id]
    run["log"] = log
    def emit(ev):
        run["events"].append(ev)
        return ev
    yield emit({"type": "stage", "stage": "parse", "message": f"parsing {up['name']} …"})
    rows = parse_uvu_csv(up["text"])
    entries = build_evidence(rows)
    yield emit({"type": "parsed", "entries": len(entries),
                "opens": sum(1 for e in entries if e["type"] == "open"),
                "closes": sum(1 for e in entries if e["type"] == "close"),
                "uvu_flagged": sum(1 for e in entries if e["uvu_flags"])})

    yield emit({"type": "stage", "stage": "extractions",
                "message": "gateway /v1/extractions — normalize the log …"})
    status, parsed = gw_post("/v1/extractions",
                             {"model": EXTRACTIONS_MODEL, "input": up["text"][:20000],
                              "schema": {"entries": "array of {timestamp, type, symbol, size_usd, price, pnl_usd, flags}"}},
                             log)
    gateway_blocked = gw_blocked(status, parsed)
    yield emit({"type": "gateway", "route": "/v1/extractions", "status": status,
                "blocked": gateway_blocked,
                "note": ("gateway refused the call (auth/payment gate) — see gateway log"
                         if gateway_blocked else "extraction call returned")})

    report_entries = []
    for e in entries:
        qs = entry_questions(e)
        verdicts = []
        if qs:
            payload = {"model": DECISIONS_MODEL,
                       "questions": {qid: q for qid, (cat, q) in qs.items()}}
            st, resp = gw_post("/v1/decisions", payload, log)
            answers = {}
            if isinstance(resp, dict):
                answers = resp.get("answers") or resp.get("results") or resp
            for qid, (cat, q) in qs.items():
                raw = answers.get(qid) if isinstance(answers, dict) else None
                verdicts.append({"qid": qid, "category": cat, "type": q["type"],
                                 "question": q["instructions"],
                                 "status": st, "blocked": gw_blocked(st, resp),
                                 "answer": _answer_value(raw) if raw is not None else None,
                                 "raw": raw})
            gateway_blocked = gateway_blocked or gw_blocked(st, resp)
        rep = {"n": e["n"], "timestamp": e["timestamp"], "type": e["type"],
               "symbol": e["symbol"], "name": e["name"], "size_usd": e["size_usd"],
               "price": e["price"], "pnl_usd": e["pnl_usd"],
               "hold_seconds": e["hold_seconds"], "reason": e["reason"],
               "exit_plan": e["exit_plan"], "uvu_flags": e["uvu_flags"],
               "evidence": e["evidence"], "gateway": verdicts,
               "agreement": _agreement(e, verdicts)}
        report_entries.append(rep)
        yield emit({"type": "verdict", "entry": rep})

    yield emit({"type": "stage", "stage": "overall", "message": "overall habit grade …"})
    oq = overall_questions(entries)
    st, resp = gw_post("/v1/decisions",
                       {"model": DECISIONS_MODEL, "questions": {k: q for k, (c, q) in oq.items()}}, log)
    answers = {}
    if isinstance(resp, dict):
        answers = resp.get("answers") or resp.get("results") or resp
    overall = {k: {"type": q["type"], "status": st, "blocked": gw_blocked(st, resp),
                   "answer": _answer_value(answers.get(k)) if isinstance(answers, dict) and answers.get(k) is not None else None}
               for k, (c, q) in oq.items()}
    gateway_blocked = gateway_blocked or gw_blocked(st, resp)

    cats = {}
    for rep in report_entries:
        for cat, verdict in rep["agreement"].items():
            cats.setdefault(cat, {"both-flag": 0, "uvu-only": 0, "gateway-only": 0, "both-clear": 0, "gateway-unavailable": 0})
            cats[cat][verdict] += 1
    report = {"file": up["name"], "sha256": up["sha"], "generated_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
              "gateway": {"base": GATEWAY_BASE, "decisions_model": DECISIONS_MODEL,
                          "blocked": gateway_blocked,
                          "auth_configured": bool(_auth_headers())},
              "entries": report_entries, "overall": overall,
              "comparison": cats, "gateway_log": log}
    run["report"] = report
    yield emit({"type": "report", "report": report})
    yield emit({"type": "done"})

def _agreement(e, verdicts):
    """Per habit category: how UvU's deterministic flags and the gateway compare."""
    cats = set(f["category"] for f in e["uvu_flags"]) | set(v["category"] for v in verdicts)
    out = {}
    for cat in cats:
        uvu = any(f["category"] == cat for f in e["uvu_flags"])
        gv = [v for v in verdicts if v["category"] == cat]
        if not gv:
            continue
        v = gv[0]
        if v["blocked"] or v["answer"] is None:
            out[cat] = "gateway-unavailable"
            continue
        if v["type"] == "noul":
            gw = float(v["answer"]) >= 0.5
            out[cat] = "both-flag" if (uvu and gw) else "uvu-only" if uvu else "gateway-only" if gw else "both-clear"
    return out

# ── HTTP handlers (called from server.py's H, duck-typed) ────────────────────

def _send_json(h, code, obj):
    h._send(code, json.dumps(obj))

def handle_get(h):
    path = h.path.split("?")[0]
    if path == "/check":
        h._send(200, PAGE_HTML, "text/html; charset=utf-8")
        return True
    if path == "/check/api/stream":
        from urllib.parse import urlparse, parse_qs
        uid = (parse_qs(urlparse(h.path).query).get("id") or [None])[0]
        if uid not in UPLOADS:
            _send_json(h, 404, {"error": "unknown upload id"})
            return True
        RUNS[uid] = {"events": [], "report": None, "log": []}
        h.send_response(200)
        h.send_header("Content-Type", "text/event-stream")
        h.send_header("Cache-Control", "no-store")
        h.send_header("Connection", "keep-alive")
        h.end_headers()
        try:
            for ev in run_check(uid):
                h.wfile.write(b"data: " + json.dumps(ev).encode() + b"\n\n")
                h.wfile.flush()
        except (BrokenPipeError, ConnectionResetError, OSError):
            pass
        return True
    if path == "/check/api/report":
        from urllib.parse import urlparse, parse_qs
        uid = (parse_qs(urlparse(h.path).query).get("id") or [None])[0]
        run = RUNS.get(uid or "")
        if not run or not run.get("report"):
            _send_json(h, 404, {"error": "no report for that id (run the check first)"})
            return True
        _send_json(h, 200, run["report"])
        return True
    return False

def handle_post(h):
    if h.path.split("?")[0] != "/check/api/upload":
        return False
    n = int(h.headers.get("Content-Length") or 0)
    body = h.rfile.read(min(n, 2_000_000))
    ctype = h.headers.get("Content-Type") or ""
    text, name = _extract_file(body, ctype)
    if text is None:
        _send_json(h, 400, {"error": "no file part found in multipart body"})
        return True
    uid = hashlib.sha256(body).hexdigest()[:16]
    UPLOADS[uid] = {"name": name or "upload.csv", "text": text,
                    "sha": hashlib.sha256(text.encode()).hexdigest()}
    _send_json(h, 200, {"id": uid, "name": UPLOADS[uid]["name"], "bytes": len(text)})
    return True

def _extract_file(body, ctype):
    m = re.search(r"boundary=([^;]+)", ctype)
    if not m:
        return None, None
    boundary = m.group(1).strip().strip('"').encode()
    for part in body.split(b"--" + boundary):
        if b"filename=" not in part:
            continue
        head, _, data = part.partition(b"\r\n\r\n")
        fm = re.search(rb'filename="([^"]*)"', head)
        name = fm.group(1).decode("utf-8", "replace") if fm else "upload.csv"
        data = data.rstrip(b"\r\n")
        if data.endswith(b"--"):
            data = data[:-2].rstrip(b"\r\n")
        return data.decode("utf-8", "replace"), name
    return None, None

# ── the page ─────────────────────────────────────────────────────────────────
# PAGE_HTML is defined in check_page.py (kept separate for readability) and
# imported lazily so a page edit never breaks the engine.
try:
    from check_page import PAGE_HTML  # noqa: E402
except Exception:  # pragma: no cover
    PAGE_HTML = "<h1>HABIT//CHECK</h1><p>page module missing</p>"
