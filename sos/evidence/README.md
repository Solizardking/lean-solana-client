Evidence from the run that produced this PR (2026-12-04, box, Lean 4.36.0, LiteSVM 0.18.2).

* `sos-axioms.txt` (from `SosAxioms.lean`): `#print axioms` of the Sos theorems: three standard axioms each.
* `vault-axioms.txt`: the vault template's `entrypoint_ok` and `entrypoint_ok_sos`.
* `vault-litesvm.log`: `sos test` on templates/vault (build/vault.so, 5272 bytes, sha256 c31d9ebb…00b6) against the
  real SPL Token, SPL Memo v2 and System programs: 22/22 ok.
* `counter-prove-status.json`: `sos prove --json` on templates/program: bytecode PROVEN (counter.so sha256 c2ebdcef…912e).
* `vault-prove-status.json`: `sos prove --json` on templates/vault: bytecode NOT_PROVEN (refine_auto has no CPI
  support; the run was killed for memory, exit 137).
