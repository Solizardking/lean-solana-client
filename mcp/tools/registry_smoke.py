#!/usr/bin/env python3
"""Fail-closed smoke for the public shipped-theorem verifier. No source upload."""
import argparse
import json
import urllib.request


def smoke(url):
    seq = 0
    session = None
    protocol = "2025-06-18"

    def rpc(method, params=None, notify=False):
        nonlocal seq, session
        seq += 1
        headers = {"Content-Type": "application/json", "Accept": "application/json, text/event-stream"}
        if method != "initialize":
            headers["MCP-Protocol-Version"] = protocol
        if session:
            headers["Mcp-Session-Id"] = session
        data = {"jsonrpc":"2.0", "method": method, "params": params or {}}
        if not notify:
            data["id"] = seq
        req = urllib.request.Request(url, json.dumps(data).encode(), headers)
        with urllib.request.urlopen(req, timeout=30) as response:
            session = response.headers.get("Mcp-Session-Id", session)
            if notify:
                return None
            if response.headers.get_content_type() != "application/json":
                raise ValueError("expected the Lean Client JSON transport")
            obj = json.loads(response.read(1_000_001))
        if obj.get("jsonrpc") != "2.0" or obj.get("id") != seq or "result" not in obj or "error" in obj:
            raise ValueError(f"invalid MCP response for {method}")
        return obj["result"]

    ready = rpc("initialize", {"protocolVersion": protocol, "capabilities": {},
                               "clientInfo":{"name":"lean-client-registry-smoke", "version":"1.0.0"}})
    protocol = ready["protocolVersion"]
    rpc("notifications/initialized", notify=True)
    tools = {x["name"] for x in rpc("tools/list")["tools"]}
    required = {"lean_client_status", "lean_list_theorems", "lean_verify_proof"}
    if not required <= tools:
        raise ValueError("required tools are missing")
    def proof(theorem):
        return rpc("tools/call", {"name":"lean_verify_proof",
                                 "arguments":{"module":"Poc.Amm","theorem":theorem}})

    bad = proof("ClawdRegistrySmokeUnknownTheorem")
    if bad.get("isError") is not True or not any(
        "not a theorem declared in Poc.Amm" in x.get("text", "") for x in bad.get("content", [])
    ):
        raise ValueError("unknown-theorem negative control did not reject as expected")
    print("PASS: MCP tools and unknown-theorem negative control")
    good = proof("Poc.Amm.feeAfter_le")
    verdict = good.get("structuredContent")
    if not isinstance(verdict, dict):
        verdict = json.loads(good["content"][0]["text"])
    if (good.get("isError") or verdict.get("mode") != "shipped-module" or
        verdict.get("verified") is not True or verdict.get("lean_exit_code") != 0 or
        verdict.get("theorems_checked") != 1 or verdict.get("unresolved_names") or
        verdict.get("non_standard_axioms")):
        raise ValueError("shipped-theorem kernel check did not pass: " +
                         str(verdict.get("diagnostics", ""))[:600])
    print("PASS: shipped theorem re-imported and one axiom report checked")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("url")
    try:
        smoke(p.parse_args().url)
    except Exception as exc:
        p.exit(1, f"FAIL: {exc}\n")
