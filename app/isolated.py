"""Run the prover call in a disposable, resource-capped child with a minimal env."""
import json, os, resource, subprocess, sys, tempfile

WORKER = os.path.join(os.path.dirname(os.path.abspath(__file__)), "worker.py")
ALLOWED = ("PROVER_KEY", "PROVER_URL", "PROVER_PROJECT", "PROVER_TIMEOUT")
MAX = 256 * 1024


def child_env(parent):
    env = {k: parent[k] for k in ALLOWED if k in parent}
    env.update(PATH="/usr/bin:/bin", PYTHONDONTWRITEBYTECODE="1", LANG="C.UTF-8")
    return env


def _limits():
    resource.setrlimit(resource.RLIMIT_CPU, (120, 120))
    resource.setrlimit(resource.RLIMIT_AS, (1 << 30, 1 << 30))
    resource.setrlimit(resource.RLIMIT_FSIZE, (1 << 20, 1 << 20))
    resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    os.setsid()


def verify(source, parent_env=None, timeout=300, worker=WORKER):
    """True/False verdict, or raises. Any failure (timeout, crash, bad output) never passes."""
    data = source.encode("utf-8")
    if len(data) > MAX:
        raise ValueError("source too large")
    env = child_env(parent_env if parent_env is not None else os.environ)
    with tempfile.TemporaryDirectory() as cwd:
        p = subprocess.run([sys.executable, "-I", worker], input=data, env=env, cwd=cwd, capture_output=True,
                           timeout=timeout, preexec_fn=_limits)
    if p.returncode != 0 or len(p.stdout) > 4096:
        raise RuntimeError("worker failed (exit %d)" % p.returncode)
    out = json.loads(p.stdout)
    if not isinstance(out, dict) or not isinstance(out.get("verified"), bool):
        raise RuntimeError("worker returned malformed output")
    return out["verified"]
