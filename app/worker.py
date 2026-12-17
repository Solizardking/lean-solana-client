"""Isolated verification worker. Reads Lean source on stdin, prints {"verified": bool}.

Runs in a throwaway process with a scrubbed environment (see isolated.py): it never
sees the webhook secret, App private key, installation token or repo files.
"""
import json, os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "scripts"))
import prover_remote

MAX = 256 * 1024


def main():
    data = sys.stdin.buffer.read(MAX + 1)
    if len(data) > MAX:
        return 2
    base = prover_remote.check_url(os.environ.get("PROVER_URL", "https://prover.lean.trading"))
    res = prover_remote.verify_one(base, os.environ["PROVER_KEY"], os.environ.get("PROVER_PROJECT", "core"),
                                   data.decode("utf-8"), int(os.environ.get("PROVER_TIMEOUT", "600")))
    sys.stdout.write(json.dumps({"verified": res.get("verified") is True}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
