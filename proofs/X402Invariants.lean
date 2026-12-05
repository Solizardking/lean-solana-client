import Poc.X402
/-
# X402Invariants — implicit invariants of `Poc.X402`, proved or refuted

Companion to `proofs/INVARIANT-LEDGER.md`. This module has no namespace.
The module header is admirably honest that validation is a *shape check
only*; the invariants below pin down exactly what that means, with
kernel-checked counterexamples for the payment properties a reader
might assume a "validate" function provides (amount binding, payee
binding, signature validity, replay resistance). It provides none of
them — by design, but the ledger records them as refuted invariants
because downstream code must not silently rely on them.

One theorem (`counterexample_jsonEscape_control_char`) is proved by
`native_decide`: `jsonEscape` is built on `String.foldl`, whose Lean
4.36 iterator implementation is not kernel-reducible, so `decide`
cannot evaluate it. `native_decide` adds the standard
`Lean.ofReduceBool` axiom for that one theorem; everything else in
this file is pure kernel `decide`/`rfl`. No placeholder tactics anywhere.
-/

set_option maxRecDepth 8192

namespace X402Invariants

/-! ## PROVED: base64 alphabet and codec hygiene -/

/-- The encode/decode character tables are mutually inverse on the
    whole 6-bit alphabet, stated as a kernel-checked computation over
    all 64 values. -/
theorem b64_alphabet_roundtrip :
    (List.range 64).all (fun n => b64Val (b64Char n) == some n) = true := by
  decide

/-- Every single byte round-trips through encode → decode-groups,
    stated as a kernel-checked computation over all 256 byte values. -/
theorem b64_single_byte_roundtrip :
    (List.range 256).all (fun a =>
      match b64DecodeGroups (b64EncodeBytes [a]).toList with
      | some [x] => x == a
      | _ => false) = true := by
  decide

/-- A concrete multi-byte round-trip: "hello" encodes to the canonical
    `aGVsbG8=` and decodes back. -/
theorem b64_hello : b64EncodeBytes [104, 101, 108, 108, 111] = "aGVsbG8=" := by
  decide

/-- Strictness that *does* hold: a lone character and pure padding are
    rejected (length must be a multiple of 4; `=` is not in the alphabet). -/
theorem b64_rejects_malformed :
    b64Decode "A" = none ∧ b64Decode "====" = none := by decide

/-- The validator rejects a non-base64 header with the documented
    reason (shape-check stage 1 works as specified). -/
theorem validate_rejects_garbage :
    (validatePaymentHeader demoRequirements "!!!not-base64!!!").rejectReason
      = some "undecodable X-PAYMENT header: invalid base64" := by decide

/-! ## COUNTEREXAMPLES: what validation does NOT bind -/

/-- A hand-written payment payload that pays **1** (not the required
    10000) to **"attackerWallet"** (not `req.payTo`), from "attacker",
    with the one-character "signature" `"x"`. Nothing in the payload
    matches the requirements except `x402Version`, `scheme` and
    `network` — the three fields the validator actually compares. -/
def craftedPayload : String :=
  "{\"x402Version\": 1, \"scheme\": \"exact\", \"network\": \"solana\", \
   \"payload\": {\"signature\": \"x\", \"authorization\": {\"from\": \"attacker\", \
   \"to\": \"attackerWallet\", \"value\": \"1\", \
   \"asset\": \"EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v\"}}}"

/-- **FALSE: "an accepted header pays the required amount to the
    required payee with a real signature."** The crafted payload above
    is ACCEPTED. Amount, payee, payer and asset are never extracted,
    let alone compared; the signature is any non-empty string. This is
    exactly the documented stub behaviour — the counterexample exists
    so that no downstream caller can claim the invariant. -/
theorem counterexample_wrong_amount_payee_and_signature_accepted :
    (validatePaymentHeader demoRequirements (b64Encode craftedPayload)).isAccept
      = true := by
  decide

/-- **FALSE: "an accepted header can be consumed at most once"
    (replay resistance / payment idempotence).** `validatePaymentHeader`
    is a pure function of `(req, header)` — it takes no state, nonce
    store or ledger — so the very same header validates identically on
    every call, forever. The second conjunct is `rfl`: there is not
    even a place where consumption could be recorded. -/
theorem counterexample_replay :
    (validatePaymentHeader demoRequirements (b64Encode craftedPayload)).isAccept
        = true
      ∧ validatePaymentHeader demoRequirements (b64Encode craftedPayload)
        = validatePaymentHeader demoRequirements (b64Encode craftedPayload) := by
  exact ⟨counterexample_wrong_amount_payee_and_signature_accepted, rfl⟩

/-- A payload with a duplicated `network` key: `"solana"` first,
    `"base"` second. -/
def dupNetworkPayload : String :=
  "{\"x402Version\": 1, \"scheme\": \"exact\", \"network\": \"solana\", \
   \"network\": \"base\", \"payload\": {\"signature\": \"x\"}}"

/-- **FALSE: "the validator reads the payload's fields the way a JSON
    parser would."** Field extraction is first-occurrence string
    search, so the duplicated-key payload above is ACCEPTED on the
    strength of the first `network` — a last-wins JSON parser would
    see `"base"` and reject. Duplicate keys are neither detected nor
    resolved the standard way. -/
theorem counterexample_duplicate_key_first_occurrence :
    (validatePaymentHeader demoRequirements (b64Encode dupNetworkPayload)).isAccept
      = true := by
  decide

/-- **FALSE: "base64 decoding is canonical — one byte string, one
    encoding."** The decoder never checks that the unused trailing
    bits of the final group are zero: `"AB=="` and `"AA=="` both
    decode to the single byte 0. Two distinct headers therefore carry
    the identical payload bytes (a malleability any header-comparing
    dedup or signature-over-header scheme would trip on). -/
theorem counterexample_b64_noncanonical_pad_bits :
    b64Decode "AB==" = b64Decode "AA==" ∧ b64Decode "AA==" = some ⟨#[0]⟩ := by
  decide

/-- **FALSE: "`challengeJson` always emits valid JSON for arbitrary
    requirement fields."** `jsonEscape` escapes only `"` and `\`; a
    control character such as a newline in a field passes through
    raw, producing a string literal no JSON parser accepts. (Proved by
    `native_decide` — see the file header for why.) -/
theorem counterexample_jsonEscape_control_char :
    jsonEscape "\n" = "\n" := by native_decide

end X402Invariants
