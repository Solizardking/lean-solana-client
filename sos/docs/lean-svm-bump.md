# lean-svm bump evaluation (`0b534f9` → `f0de151`)

Evaluated 2026-12-06 against lean-svm `main` at
[`f0de151`](https://github.com/aeyakovenko/lean-svm/commit/f0de151ed2fea5da2008f1e67fd3383d6a499d3d)
(32 commits ahead of the kit pin
[`0b534f9`](https://github.com/aeyakovenko/lean-svm/commit/0b534f9df7dbb53c39579a1c89f827b26ae20e42),
2026-11-28). `lake update lean-svm` succeeded. **`lake build` in `sos/` failed**, so the pin was
left at `0b534f9`.

The failures are in unchanged upstream kit files (`Kit/`, `Spec/`), not in `Sos/`. They need a
port of MidTermDev/lean-solana-kit (or equivalent API adaptation) before a bump:

| File | What broke |
|---|---|
| `Spec/Cpi.lean` | `cpiAddrWritable` / `cpiAccountWritable` changed shape in lean-svm `Runtime.lean`. The kit still passes a `List CpiAccountInfo` (and a `Bool`); current lean-svm wants `(origMem proposedMem : UInt64 → UInt8) (inv : CpiInvocation)` and returns a function `UInt64 → Bool`. |
| `Kit/Pda.lean` | `sysInvokeSignedC` / privilege checking no longer matches the kit's rewrites. `cpiPrivilegesValid` now takes a `decodeCpiInvocation` that also receives `s.callerProgramId` and `s.txDataAllocated`. A `cpiHandler` success (`fst = 0`) is no longer the same goal the kit discharges. |
| `Kit/Checks.lean` | `requireKeysEq` (around line 21) leaves unsolved `SvmStep` goals of the form `(BEq.beq (s.readU64 (q + 24)) <$> rawLoadU64 (q + 24)) s = SvmStep.ok true s`. A bind/`readU64` lemma the kit relied on no longer applies as written. |

Re-evaluate after those kit proofs are adapted, or when MidTermDev/lean-solana-kit itself moves to a newer lean-svm.
