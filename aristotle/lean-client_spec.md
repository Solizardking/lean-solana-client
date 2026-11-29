# lean-solana-client — Aristotle property spec (DRAFT, prep only)

Project: Solizardking/lean-solana-client (public), master @ 109ea1c at survey
time. Pure Lean 4 (~12,841 LOC, 70 .lean files), compiled by its own
dependency-free Lean⇒x86-64 compiler `lsc`. No Rust, no Cargo project.

## The language blocker (read first)

Aristotle verifies **C, Rust, and Verilog only**. Harmonic's own FAQ:
"If you submit only Lean files, Aristotle does not perform any
verification and returns an unsupported-language notice… Lean support
will return in the coming months." (aristotle.harmonic.fun/docs/faq,
checked 2026-11-27.) Submitting this repo today would spend credits for
that notice. This spec is therefore written to be **submission-ready the
day Lean support returns**, and its tractable properties double as
statements for a local Lean-kernel proof track that costs no credits.

## Implementation shape — the scoping fact every property inherits

The client is written as workspace-memory procedures: most functions are
`partial def … (… w : UInt64) : …` operating on raw byte offsets in a
caller-supplied workspace, not as pure functions over algebraic types.
Any verification route — Aristotle's future Lean mode included — needs a
memory model of that workspace, or a refactor of the target function
behind a pure specification shim. This is the first scope question for
Harmonic when Lean support lands, and it is recorded here so it is never
silently assumed away.

External contracts stated up front (assumptions, never proved facts):
- The Lean kernel and the `lsc` code generator are trusted; nothing here
  says anything about generated x86-64. Compiler correctness is
  research-grade and explicitly out of scope.
- CPU feature dispatch (CPUID/XCR0) is trusted to select the mode the
  caller asked for; property L2 is about the modes agreeing, not about
  dispatch.
- Syscalls / socket effects (`prog/net/sys.lean`, `rt/`) are outside
  every property below.

## Properties

### SHA-2 — prog/crypto/sha2.lean, sha256ni.lean, sha256x8.lean
- **L1 (functional correctness).** For every byte string b, `sha256 b`
  equals the FIPS 180-4 SHA-256 of b, and `sha512 b` equals FIPS 180-4
  SHA-512 — including the padding and length encoding, for inputs of
  every length (empty, block-boundary, multi-block).
- **L2 (mode equivalence).** The three SHA-256 compression paths —
  scalar (`blocks256sc`), SHA-NI (`blocks256ni`), and the x8 batch path —
  produce identical state output on identical input blocks, so CPU
  dispatch can never change a digest.

### ed25519 — prog/crypto/ed25519.lean, ed25519_gen.lean
- **L3 (field arithmetic).** `feAdd`/`feSub`/`feMul` (including the
  AVX-512-IFMA multiply) compute (a op b) mod (2^255 − 19) whenever a, b
  are in the implementation's accepted representation range; `freeze`
  returns the unique canonical representative. (The fmulV ≡ fmulSc half
  of this is currently supported by 6,000 differential test ops — this
  property is the proof that replaces the test.)
- **L4 (verify correctness).** Signature verification accepts exactly
  the (key, message, signature) triples satisfying the RFC 8032
  verification equation the implementation claims to implement — the
  spec submission must name, from the code, whether that is the
  cofactored or cofactorless equation and which canonicality checks
  (small-order A, non-canonical S) are enforced, and prove accept/reject
  against exactly that statement.
- **L5 (encoding roundtrip).** `feOfWords ∘ feToWords` is the identity
  on canonical field encodings.

### X25519 / HKDF / AES-GCM — x25519.lean, hkdf.lean, aesgcm.lean
- **L6.** The Montgomery ladder computes RFC 7748 X25519, including the
  implemented clamping and the implemented handling of all-zero outputs
  (state from the code which contributory check, if any, is performed).
- **L7.** HKDF extract/expand equal RFC 5869 HKDF over SHA-256 (given L1).
- **L8 (auth soundness).** AES-GCM decryption outputs plaintext only
  when the tag verifies under the given key and nonce; encryption
  followed by decryption is the identity on the plaintext.

### QUIC / TLS wire — prog/quic/proto.lean, client.lean
- **L9.** QUIC variable-length integers (RFC 9000 §16): decode ∘ encode
  is the identity on 0 … 2^62−1, and encode always emits the shortest
  (canonical) form.
- **L10.** Packet-number encode/decode (RFC 9000 App. A) roundtrips for
  every largest-received value and window position.
- **L11.** The TLS 1.3 key schedule as implemented (HKDF-Expand-Label
  chain over L7) equals the RFC 8446 §7.1 derivation for arbitrary
  secrets/labels — the general form of the RFC 9001 vectors the test
  suite already matches byte-exactly.

### Solana transactions — prog/solana/tx.lean
- **L12 (no silent substitution).** `transfer` emits serialized bytes
  that decode to exactly one legacy transaction whose single instruction
  is a System transfer of the given lamports from the key derived from
  the given seed to the given recipient, with the given blockhash, and
  whose signature verifies for that key — every output field is bound to
  an input, none is defaulted or stale.
- **L13.** Shortvec (compact-u16) encoding roundtrips and is canonical
  (no trailing-zero overlong forms accepted by the decoder the client
  uses).

### Gossip wire — prog/gossip/wire.lean, gossip.lean (stretch)
- **L14.** For every gossip message value the client can build, parse ∘
  build is the identity; the parser rejects truncated input without
  reading past the buffer end.
- **L15 (stretch, only if the CRDS state functions isolate cleanly).**
  Upserts never regress a stored value's wallclock for the same origin.

### Explicitly excluded
- `lsc` compiler correctness (Lsc/Codegen/RegAlloc/Elf/X64) — no
  Aristotle route exists; a separate research programme.
- Termination/liveness of `liveLoop`, socket behaviour, timing.
- The generated C under `.lake/build/ir/` and the demo/evidence C —
  build output and benchmark baselines, not the artifact under
  verification; submitting them would prove things about Lean's codegen
  output, not about this client.

## Bundle plan (executes only when a route opens)

Hand-built file list in this folder, per the house pattern: the spec,
plus the named source files only (prog/crypto/*.lean, prog/quic/proto.lean,
prog/solana/tx.lean, prog/gossip/wire.lean for the scoped first run —
NOT the whole repo), secret-scanned (filenames + contents), then
`aristotle submit --dry-run` must print the identical list before any
real submission is proposed. First run should be scoped to ONE group
(L1+L2, or L9+L13 — the roundtrips are the cheapest credible wins) with
a hard credit cap set by the dev, following the pilot calibration:
~500 credits bought ~2 hours of model-building and zero closures on a
1,760-line Rust program; a Lean-mode run's burn rate is unknown and
must be measured on one small scope first.

## Funding note

The lean client is **not** in BUDGET-5000 (rows: Dark Protocol 2,000;
orderbook 1,200; credit-provider 700; zk-primitives 500; DecentraPredict
0 parked; reserve 600) and not in the harmonic-grant READINESS queue
(Dark continuation is Q1). Any Aristotle spend here needs the dev's own
allocation decision — the 600 reserve is the only uncommitted line, and
it is the reserve for the existing rows. Nothing in this prep spends,
submits, or reserves anything.
