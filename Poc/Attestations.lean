import Poc.Airdrop

/-!
# Poc.Attestations — Solana Attestation Service, rewritten for dark DeFi

A pure-Lean 4 model of the **Solana Attestation Service (SAS)** as
documented at https://solana.com/developers/docs/tools/attestations
(read 2026-11-30), built the way the other PoCs in this repo are
built: `Nat`/`List` arithmetic, the service's own rules as executable
functions, and its honesty claims as kernel-checked theorems
(zero proof gaps, zero native-code evaluation shortcuts).

## Layer A — the vanilla SAS core (from the docs page)

SAS is "a public good program for associating offchain data with
onchain accounts", built around three components (docs, *Core
Concepts*):

* **Credentials** — an attestation authority; each credential has
  **authorized signers** who can create attestations under it.
* **Schemas** — templates under a credential defining the structure
  and validation rules (here: an ordered list of named, typed fields,
  plus a version) that attestation data must follow.
* **Attestations** — verified claims issued by an authorized signer
  under a credential, following a schema; an attestation may be
  linked to a specific **token account** (docs, *Token
  Integration*).

This layer models exactly that: `issue` succeeds only for an
authorized signer with schema-conforming data, and the public
`verify` checks revocation, expiry, signer authorization, and
schema/credential linkage. Theorems `issue_signer_mem`,
`issue_conforms`, `issue_unauthorized`, `issue_nonconforming`,
`verify_sound`, `verify_expired_false`, `verify_revoked_false`.

## Layer B — the dark DeFi update (the point of this piece)

Vanilla SAS stores claim data **on-chain in plaintext** ("Onchain
Storage: keep attestation data on Solana for transparency and
permanence" — docs, *Why Attestations?*). For dark DeFi that is the
classic failure mode: a KYC tier, jurisdiction, or accreditation
claim readable by everyone forever is a targeting list, not a
credential. Layer B is the update:

* **Commitment-only on-chain records.** `PrivateAttestation` has
  **no plaintext data field — by construction**. The chain stores a
  whole-record commitment `sha256(recordPreimage)` (the record
  fields, the encoded data, and a salt), the per-field hashes, and
  the public metadata (subject, schema/credential ids, signer,
  expiry, revocation flag). The data itself never touches the
  record.
* **Selective disclosure.** The holder reveals exactly one field:
  `verifyDisclosure record i value` checks the revealed value's hash
  against the stored per-field hash at `i` (the repo's `bytesEq`,
  from `Poc.Airdrop`). Revealing the tier does not reveal the
  jurisdiction.
* **Nullifier one-show presentation.** Gating a dark pool on a
  private attestation must not make the attestation a reusable,
  linkable pass. `present` derives a nullifier
  `sha256(encode(recordId, holderSecret))` and succeeds only if the
  record is valid, the required disclosure verifies, and the
  nullifier is fresh; the resulting gate state spends the
  nullifier. **Double-presentation is impossible** — proved
  (`present_double`), not just asserted.
* **Expiry and revocation still bite.** A presented record must be
  unexpired and unrevoked at presentation time
  (`present_expired`, `present_revoked`).
* **The dark gate.** `darkGate` composes the pieces: accept only a
  presentation disclosing field 0 (the tier) at value `≥ 2`
  (e.g. an accredited/KYC tier) with a fresh nullifier.
  `darkGate_facts` states exactly what an acceptance guarantees.

## Honest boundaries — what is NOT here

* **No ZK proofs.** Selective disclosure *reveals the one field* —
  that is the design (disclosure, not zero-knowledge). Nothing here
  proves a statement about undisclosed fields. A real deployment
  that needs hidden-field predicates slots a ZK verifier in where
  `verifyDisclosure` sits; the gate composition above it does not
  change.
* **No signature cryptography.** Signer authorization is modeled
  exactly as SAS's rule — membership in the credential's authorized
  signer list. ed25519 verification is out of scope, the same
  scoping the other PoCs use.
* **No TEE attestation.** A clawd-tee-style verifier could equally
  sit at the `verifyDisclosure` boundary (attesting the matcher saw
  a valid disclosure); none is generated or verified by this code.
* **Hash binding is an ASSUMPTION.** What is *proved* is
  encoding-level: `recordPreimage_inj` — the fixed-width preimage
  encoding is injective, so two different (record fields, data,
  salt) triples have different preimages. That distinct preimages
  give distinct commitments is SHA-256 collision resistance,
  assumed and labelled — the same kind of assumption every
  hash-commitment scheme (including `Poc.DarkPool`'s) rests on.
  Per-field hash equality is stated with the repo's `bytesEq`
  (hex equality of digests), matching `Poc.DarkPool`'s
  `settle_opens` convention of stating the exact check performed.
* **No on-chain run.** `GateState` models the gate's spent-nullifier
  set as data; nothing is signed or submitted.
-/

namespace Poc.Attestations

/-! ## Field kinds and values -/

/-- The kind of a schema field: the docs' schema field types,
    specialised to the three shapes this model carries. -/
inductive FieldKind where
  | natK
  | strK
  | boolK
deriving DecidableEq, Repr

/-- A field value, tagged with its kind. -/
inductive FieldVal where
  | natV (n : Nat)
  | strV (s : String)
  | boolV (b : Bool)
deriving DecidableEq, Repr

/-- The kind of a value. -/
def kindOf : FieldVal → FieldKind
  | .natV _ => .natK
  | .strV _ => .strK
  | .boolV _ => .boolK

/-- Numeric code of a kind, used in the byte encoding. -/
def kindCode : FieldKind → Nat
  | .natK => 0
  | .strK => 1
  | .boolK => 2

theorem kindCode_inj {a b : FieldKind} (h : kindCode a = kindCode b) :
    a = b := by
  cases a <;> cases b <;> simp [kindCode] at h ⊢

/-! ## Layer A — the SAS core: credentials, schemas, attestations -/

/-- One schema field: a name and a kind (the docs' schema
    "structure and validation rules", one field of them). -/
structure FieldSpec where
  name : String
  kind : FieldKind
deriving DecidableEq, Repr

/-- A credential: an attestation authority (a `Nat` pubkey id) and
    its authorized signers. Docs: "A credential represents an
    attestation authority that can issue attestations. Each
    credential has authorized signers." -/
structure Credential where
  id : Nat
  authority : Nat
  signers : List Nat
deriving DecidableEq, Repr

/-- A schema under a credential: the template attestation data must
    follow — an ordered field list plus a version. -/
structure Schema where
  id : Nat
  credentialId : Nat
  fields : List FieldSpec
  version : Nat
deriving DecidableEq, Repr

/-- A public attestation: a claim about `subject` (an account id),
    optionally linked to a token account, issued by `signer` under a
    credential/schema pair, with an expiry (slot/time as `Nat`) and
    a revocation flag. This is the vanilla SAS record — its `data`
    is plaintext, which is exactly what Layer B removes. -/
structure Attestation where
  id : Nat
  credentialId : Nat
  schemaId : Nat
  subject : Nat
  tokenAccount : Option Nat
  data : List FieldVal
  signer : Nat
  expiry : Nat
  revoked : Bool
deriving DecidableEq, Repr

/-- Schema conformance: same field count, and every value's kind
    matches its field spec's kind, in order. -/
def conforms (schema : Schema) (data : List FieldVal) : Bool :=
  decide (data.length = schema.fields.length) &&
    (schema.fields.zip data).all
      (fun p => decide (kindOf p.2 = p.1.kind))

/-- Unpack a conformance check: length and per-field kinds. -/
theorem conforms_facts {schema : Schema} {data : List FieldVal}
    (h : conforms schema data = true) :
    data.length = schema.fields.length ∧
    ∀ p ∈ schema.fields.zip data, kindOf p.2 = p.1.kind := by
  simp only [conforms, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true] at h
  exact ⟨h.1, fun p hp => h.2 p hp⟩

/-- Issue a public attestation. Succeeds only if the signer is
    authorized under the credential, the data conforms to the
    schema, and the schema actually belongs to the credential. -/
def issue (cred : Credential) (schema : Schema) (id subject : Nat)
    (tokenAccount : Option Nat) (data : List FieldVal)
    (signer expiry : Nat) : Option Attestation :=
  if signer ∈ cred.signers then
    if conforms schema data then
      if schema.credentialId = cred.id then
        some ⟨id, cred.id, schema.id, subject, tokenAccount, data,
          signer, expiry, false⟩
      else none
    else none
  else none

/-- **Theorem (a).** Anything `issue` returns was signed by an
    authorized signer of the credential. -/
theorem issue_signer_mem {cred : Credential} {schema : Schema}
    {id subject : Nat} {tokenAccount : Option Nat}
    {data : List FieldVal} {signer expiry : Nat} {a : Attestation}
    (h : issue cred schema id subject tokenAccount data signer
      expiry = some a) :
    a.signer ∈ cred.signers ∧ a.signer = signer := by
  unfold issue at h
  split at h
  · next hsig =>
    split at h
    · split at h
      · have h2 : (⟨id, cred.id, schema.id, subject, tokenAccount,
          data, signer, expiry, false⟩ : Attestation) = a :=
          Option.some.inj h
        exact ⟨h2 ▸ hsig, by rw [← h2]⟩
      · simp at h
    · simp at h
  · simp at h

/-- **Theorem (b).** Anything `issue` returns carries data that
    conforms to its schema. -/
theorem issue_conforms {cred : Credential} {schema : Schema}
    {id subject : Nat} {tokenAccount : Option Nat}
    {data : List FieldVal} {signer expiry : Nat} {a : Attestation}
    (h : issue cred schema id subject tokenAccount data signer
      expiry = some a) :
    conforms schema a.data = true ∧ a.data = data := by
  unfold issue at h
  split at h
  · split at h
    · next hconf =>
      split at h
      · have h2 : (⟨id, cred.id, schema.id, subject, tokenAccount,
          data, signer, expiry, false⟩ : Attestation) = a :=
          Option.some.inj h
        exact ⟨h2 ▸ hconf, by rw [← h2]⟩
      · simp at h
    · simp at h
  · simp at h

/-- **Theorem (c).** An unauthorized signer can never issue. -/
theorem issue_unauthorized {cred : Credential} {schema : Schema}
    {id subject : Nat} {tokenAccount : Option Nat}
    {data : List FieldVal} {signer expiry : Nat}
    (h : signer ∉ cred.signers) :
    issue cred schema id subject tokenAccount data signer expiry
      = none := by
  simp [issue, h]

/-- **Theorem (d).** Non-conforming data can never issue. -/
theorem issue_nonconforming {cred : Credential} {schema : Schema}
    {id subject : Nat} {tokenAccount : Option Nat}
    {data : List FieldVal} {signer expiry : Nat}
    (h : conforms schema data = false) :
    issue cred schema id subject tokenAccount data signer expiry
      = none := by
  unfold issue
  split
  · simp [h]
  · rfl

/-- Public verification of an attestation at time `now`: not
    revoked, unexpired, signed by an authorized signer, and the
    credential/schema linkage and data conformance all hold. -/
def verify (cred : Credential) (schema : Schema) (a : Attestation)
    (now : Nat) : Bool :=
  !a.revoked && decide (now < a.expiry) &&
    decide (a.signer ∈ cred.signers) &&
    decide (a.credentialId = cred.id) &&
    decide (a.schemaId = schema.id) &&
    decide (schema.credentialId = cred.id) &&
    conforms schema a.data

/-- **Theorem (verify soundness).** A `true` verdict means every
    checked fact actually holds. -/
theorem verify_sound {cred : Credential} {schema : Schema}
    {a : Attestation} {now : Nat}
    (h : verify cred schema a now = true) :
    a.revoked = false ∧ now < a.expiry ∧ a.signer ∈ cred.signers ∧
    a.credentialId = cred.id ∧ a.schemaId = schema.id ∧
    schema.credentialId = cred.id ∧
    conforms schema a.data = true := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr : a.revoked = false := by
    cases hrev : a.revoked with
    | false => rfl
    | true => simp [hrev] at h
  exact ⟨hr, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2,
    h.1.2, h.2⟩

/-- **Theorem.** An expired attestation never verifies. -/
theorem verify_expired_false {cred : Credential} {schema : Schema}
    {a : Attestation} {now : Nat} (h : a.expiry ≤ now) :
    verify cred schema a now = false := by
  have hd : decide (now < a.expiry) = false := by
    simp [Nat.not_lt.mpr h]
  simp [verify, hd]

/-- **Theorem.** A revoked attestation never verifies. -/
theorem verify_revoked_false {cred : Credential} {schema : Schema}
    {a : Attestation} {now : Nat} (h : a.revoked = true) :
    verify cred schema a now = false := by
  simp [verify, h]

/-! ## Layer B — encoding, commitments, private attestations -/

/-- 8 little-endian bytes of a `Nat` (value mod 2^64): the
    fixed-width field rendering used by every byte encoding in this
    file (same convention as `Poc.DarkPool`). -/
def le64 (n : Nat) : ByteArray :=
  ⟨((List.range 8).map (fun i => UInt8.ofNat ((n >>> (8 * i)) % 256))).toArray⟩

/-- Render a `Nat` list as bytes, one `le64` per element. -/
def encodeBytes (l : List Nat) : ByteArray :=
  l.foldl (fun acc n => acc ++ le64 n) ByteArray.empty

/-- The payload codes of a value: a `natV` is its number, a `boolV`
    is 0/1, a `strV` is the char codes of its characters. -/
def valPayload : FieldVal → List Nat
  | .natV n => [n]
  | .strV s => s.toList.map Char.toNat
  | .boolV b => [if b then 1 else 0]

/-- The encoding of one value: kind code, payload length, payload.
    The stored length is what makes the flat encoding parseable —
    and provably injective below. -/
def encVal (v : FieldVal) : List Nat :=
  kindCode (kindOf v) :: (valPayload v).length :: valPayload v

/-- The encoding of a whole data list: concatenated value
    encodings. -/
def encData : List FieldVal → List Nat
  | [] => []
  | v :: vs => encVal v ++ encData vs

/-- Char codes determine the characters (helper for `valPayload`
    injectivity). -/
theorem mapChar_inj : ∀ {xs ys : List Char},
    xs.map Char.toNat = ys.map Char.toNat → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [Char.toNat_inj.mp h1, mapChar_inj h2]

/-- Equal kinds + equal payloads ⇒ equal values. -/
theorem valPayload_inj {a b : FieldVal} (hk : kindOf a = kindOf b)
    (h : valPayload a = valPayload b) : a = b := by
  cases a with
  | natV n =>
    cases b with
    | natV m => simp [valPayload] at h; rw [h]
    | strV t => simp [kindOf] at hk
    | boolV br => simp [kindOf] at hk
  | strV s =>
    cases b with
    | natV m => simp [kindOf] at hk
    | strV t =>
      exact congrArg FieldVal.strV
        (String.toList_injective
          (mapChar_inj (by simpa [valPayload] using h)))
    | boolV br => simp [kindOf] at hk
  | boolV bl =>
    cases b with
    | natV m => simp [kindOf] at hk
    | strV t => simp [kindOf] at hk
    | boolV br => cases bl <;> cases br <;> simp [valPayload] at h ⊢

/-- One value's encoding determines the value. -/
theorem encVal_inj {a b : FieldVal} (h : encVal a = encVal b) :
    a = b := by
  have h2 : kindCode (kindOf a) = kindCode (kindOf b) ∧
      (valPayload a).length = (valPayload b).length ∧
      valPayload a = valPayload b := by
    simpa [encVal] using h
  exact valPayload_inj (kindCode_inj h2.1) h2.2.2

/-- The flat data encoding is injective whenever the two data
    lists have the same length (the length is a fixed prefix field
    of the record preimage, so this is the form the commitment
    theorem needs): equal encodings with equal salts appended give
    equal data and equal salt tails. -/
theorem encData_inj_of_length : ∀ {xs ys : List FieldVal}
    {s t : List Nat}, xs.length = ys.length →
    encData xs ++ s = encData ys ++ t → xs = ys ∧ s = t
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | x :: xs, y :: ys, s, t, hl, h => by
      simp only [encData, List.append_assoc] at h
      have hlen : (encVal x).length = (encVal y).length := by
        have e1 : encVal x =
            kindCode (kindOf x) :: (valPayload x).length ::
              valPayload x := rfl
        have e2 : encVal y =
            kindCode (kindOf y) :: (valPayload y).length ::
              valPayload y := rfl
        have hhead : kindCode (kindOf x) = kindCode (kindOf y) ∧
            (valPayload x).length = (valPayload y).length := by
          rw [e1, e2] at h
          simp only [List.cons_append, List.nil_append,
            List.cons.injEq] at h
          exact ⟨h.1, h.2.1⟩
        simp [encVal, hhead.2]
      obtain ⟨hxy, hrest⟩ := List.append_inj h hlen
      obtain ⟨hxs, hs⟩ := encData_inj_of_length
        (by simpa using hl) hrest
      rw [encVal_inj hxy, hxs]; exact ⟨rfl, hs⟩

/-- The commitment preimage of a private record: the public record
    fields at fixed positions, the data length, the encoded data,
    then the salt bytes as codes. Every field before the salt has a
    determined extent, which is what `recordPreimage_inj` uses. -/
def recordPreimage (id credentialId schemaId subject signer
    expiry : Nat) (data : List FieldVal) (salt : ByteArray) :
    List Nat :=
  [id, credentialId, schemaId, subject, signer, expiry,
    data.length] ++ encData data ++ salt.data.toList.map (·.toNat)

/-- The whole-record commitment: SHA-256 of the encoded preimage
    (this repo's own SHA-256, from `Poc.Airdrop`). -/
def commitmentOf (id credentialId schemaId subject signer
    expiry : Nat) (data : List FieldVal) (salt : ByteArray) :
    ByteArray :=
  sha256 (encodeBytes
    (recordPreimage id credentialId schemaId subject signer expiry
      data salt))

/-- **Theorem (encoding-level binding).** Equal preimages fix
    every record field, the full data list, and the salt bytes.
    Composed with SHA-256 collision resistance — an ASSUMPTION,
    stated in the header, not proved here — this is the model-level
    statement that a private record's commitment binds its data:
    no second (data, salt) opens the same commitment. -/
theorem recordPreimage_inj {a b c d e f a' b' c' d' e' f' : Nat}
    {data data' : List FieldVal} {salt salt' : ByteArray}
    (h : recordPreimage a b c d e f data salt =
      recordPreimage a' b' c' d' e' f' data' salt') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' ∧ e = e' ∧ f = f' ∧
    data = data' ∧
    salt.data.toList.map (·.toNat) =
      salt'.data.toList.map (·.toNat) := by
  simp only [recordPreimage, List.cons_append, List.nil_append,
    List.cons.injEq, List.append_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨hd, hs⟩ := encData_inj_of_length h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, hd, hs⟩

/-- The per-field hash of one value: SHA-256 of its encoding.
    This is the unit of selective disclosure — revealing a value
    lets anyone recompute exactly this hash. -/
def hashField (v : FieldVal) : ByteArray :=
  sha256 (encodeBytes (encVal v))

/-- The dark record: what the chain stores for a private
    attestation. **There is no plaintext data field — by
    construction.** Only the whole-record commitment, the per-field
    hashes, and public metadata (ids, subject, signer, expiry,
    revocation). -/
structure PrivateAttestation where
  id : Nat
  credentialId : Nat
  schemaId : Nat
  subject : Nat
  commitment : ByteArray
  fieldHashes : List ByteArray
  signer : Nat
  expiry : Nat
  revoked : Bool

/-- Issue a private attestation: the same authorization +
    conformance + linkage gate as public `issue`, but the record
    produced stores only hashes of the data (plus the salted
    whole-record commitment). -/
def issuePrivate (cred : Credential) (schema : Schema)
    (id subject : Nat) (data : List FieldVal) (signer expiry : Nat)
    (salt : ByteArray) : Option PrivateAttestation :=
  if signer ∈ cred.signers then
    if conforms schema data then
      if schema.credentialId = cred.id then
        some ⟨id, cred.id, schema.id, subject,
          commitmentOf id cred.id schema.id subject signer expiry
            data salt,
          data.map hashField, signer, expiry, false⟩
      else none
    else none
  else none

/-- **Theorem.** Anything `issuePrivate` returns was signed by an
    authorized signer of the credential. -/
theorem issuePrivate_signer {cred : Credential} {schema : Schema}
    {id subject : Nat} {data : List FieldVal} {signer expiry : Nat}
    {salt : ByteArray} {r : PrivateAttestation}
    (h : issuePrivate cred schema id subject data signer expiry
      salt = some r) :
    r.signer ∈ cred.signers ∧ r.signer = signer := by
  unfold issuePrivate at h
  split at h
  · next hsig =>
    split at h
    · split at h
      · have h2 : (⟨id, cred.id, schema.id, subject,
            commitmentOf id cred.id schema.id subject signer expiry
              data salt,
            data.map hashField, signer, expiry,
            false⟩ : PrivateAttestation) = r := Option.some.inj h
        exact ⟨h2 ▸ hsig, by rw [← h2]⟩
      · simp at h
    · simp at h
  · simp at h

/-- **Theorem (conformance of hashes).** The stored per-field
    hashes of an issued private record are exactly the hashes of
    the issued data, in order. -/
theorem issuePrivate_fieldHashes {cred : Credential}
    {schema : Schema} {id subject : Nat} {data : List FieldVal}
    {signer expiry : Nat} {salt : ByteArray} {r : PrivateAttestation}
    (h : issuePrivate cred schema id subject data signer expiry
      salt = some r) :
    r.fieldHashes = data.map hashField := by
  unfold issuePrivate at h
  split at h
  · split at h
    · split at h
      · have h2 : (⟨id, cred.id, schema.id, subject,
            commitmentOf id cred.id schema.id subject signer expiry
              data salt,
            data.map hashField, signer, expiry,
            false⟩ : PrivateAttestation) = r := Option.some.inj h
        rw [← h2]
      · simp at h
    · simp at h
  · simp at h

/-- **Theorem.** The stored hash list has exactly one hash per
    data field. -/
theorem issuePrivate_fieldHashes_length {cred : Credential}
    {schema : Schema} {id subject : Nat} {data : List FieldVal}
    {signer expiry : Nat} {salt : ByteArray} {r : PrivateAttestation}
    (h : issuePrivate cred schema id subject data signer expiry
      salt = some r) :
    r.fieldHashes.length = data.length := by
  rw [issuePrivate_fieldHashes h, List.length_map]

/-- **Theorem.** At every in-range index, the stored hash is the
    hash of the issued value at that index — the fact selective
    disclosure relies on. -/
theorem issuePrivate_fieldHash_at {cred : Credential}
    {schema : Schema} {id subject : Nat} {data : List FieldVal}
    {signer expiry : Nat} {salt : ByteArray} {r : PrivateAttestation}
    (h : issuePrivate cred schema id subject data signer expiry
      salt = some r) {i : Nat} (hi : i < data.length) :
    r.fieldHashes[i]? = some (hashField data[i]) := by
  rw [issuePrivate_fieldHashes h, List.getElem?_map,
    List.getElem?_eq_getElem hi]
  rfl

/-- **Theorem.** An unauthorized signer can never issue a private
    attestation either. -/
theorem issuePrivate_unauthorized {cred : Credential}
    {schema : Schema} {id subject : Nat} {data : List FieldVal}
    {signer expiry : Nat} {salt : ByteArray}
    (h : signer ∉ cred.signers) :
    issuePrivate cred schema id subject data signer expiry salt
      = none := by
  simp [issuePrivate, h]

/-! ## Selective disclosure -/

/-- Verify a selective disclosure: the revealed value `v` for
    field `i` hashes (under `hashField`) to exactly the stored
    per-field hash at `i`, compared with the repo's `bytesEq` —
    the same byte-equality check `Poc.DarkPool`'s settlement gate
    performs. This reveals the one field and nothing else. -/
def verifyDisclosure (r : PrivateAttestation) (i : Nat)
    (v : FieldVal) : Bool :=
  match r.fieldHashes[i]? with
  | some fh => bytesEq fh (hashField v)
  | none => false

/-- **Theorem (disclosure soundness).** A verified disclosure
    means the revealed value's hash is the stored hash at that
    index — in particular `hashField v` byte-matches a member of
    the record's stored hash list. A value whose hash differs from
    the stored hash cannot verify (see `verifyDisclosure_wrong`). -/
theorem verifyDisclosure_sound {r : PrivateAttestation} {i : Nat}
    {v : FieldVal} (h : verifyDisclosure r i v = true) :
    ∃ fh, r.fieldHashes[i]? = some fh ∧
      bytesEq fh (hashField v) = true ∧ fh ∈ r.fieldHashes := by
  unfold verifyDisclosure at h
  cases hfi : r.fieldHashes[i]? with
  | none => simp [hfi] at h
  | some fh =>
    rw [hfi] at h
    exact ⟨fh, rfl, h, List.mem_of_getElem? hfi⟩

/-- **Theorem.** If the stored hash at `i` does not byte-match the
    candidate value's hash, the disclosure fails. -/
theorem verifyDisclosure_wrong {r : PrivateAttestation} {i : Nat}
    {fh : ByteArray} {w : FieldVal}
    (h1 : r.fieldHashes[i]? = some fh)
    (h2 : bytesEq fh (hashField w) = false) :
    verifyDisclosure r i w = false := by
  unfold verifyDisclosure
  rw [h1]
  exact h2

/-! ## Nullifier presentation and the dark gate -/

/-- A private record is *presentable* at `now` when it is not
    revoked, unexpired, signed by an authorized signer, and its
    credential/schema linkage holds — the private analogue of
    `verify`. -/
def recordValid (cred : Credential) (schema : Schema)
    (r : PrivateAttestation) (now : Nat) : Bool :=
  !r.revoked && decide (now < r.expiry) &&
    decide (r.signer ∈ cred.signers) &&
    decide (r.credentialId = cred.id) &&
    decide (r.schemaId = schema.id) &&
    decide (schema.credentialId = cred.id)

/-- Unpack a presentability check. -/
theorem recordValid_facts {cred : Credential} {schema : Schema}
    {r : PrivateAttestation} {now : Nat}
    (h : recordValid cred schema r now = true) :
    r.revoked = false ∧ now < r.expiry ∧
    r.signer ∈ cred.signers ∧ r.credentialId = cred.id ∧
    r.schemaId = schema.id ∧ schema.credentialId = cred.id := by
  simp only [recordValid, Bool.and_eq_true, decide_eq_true_eq] at h
  have hr : r.revoked = false := by
    cases hrev : r.revoked with
    | false => rfl
    | true => simp [hrev] at h
  exact ⟨hr, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- An expired record is not presentable. -/
theorem recordValid_expired {cred : Credential} {schema : Schema}
    {r : PrivateAttestation} {now : Nat} (h : r.expiry ≤ now) :
    recordValid cred schema r now = false := by
  have hd : decide (now < r.expiry) = false := by
    simp [Nat.not_lt.mpr h]
  simp [recordValid, hd]

/-- A revoked record is not presentable. -/
theorem recordValid_revoked {cred : Credential} {schema : Schema}
    {r : PrivateAttestation} {now : Nat} (h : r.revoked = true) :
    recordValid cred schema r now = false := by
  simp [recordValid, h]

/-- The nullifier of a presentation: SHA-256 of the fixed-width
    encoding of (record id, holder secret). The holder secret is
    what makes the nullifier *theirs* — the same record presented
    by a different holder would spend a different nullifier, and
    the record id is what stops one holder's nullifier from being
    replayed against a different record. -/
def nullifierOf (recordId holderSecret : Nat) : ByteArray :=
  sha256 (le64 recordId ++ le64 holderSecret)

/-- The dark gate's state: the spent nullifiers. (On-chain this is
    the gate program's nullifier set; here it is a list, membership
    by `bytesEq`.) -/
structure GateState where
  spent : List ByteArray

/-- Has this nullifier been spent in this gate state? -/
def spentContains (st : GateState) (n : ByteArray) : Bool :=
  st.spent.any (fun h => bytesEq h n)

theorem bytesEq_refl (a : ByteArray) : bytesEq a a = true := by
  simp [bytesEq]

/-- A nullifier at the head of the spent list is spent. -/
theorem spentContains_cons_self (st : GateState) (n : ByteArray) :
    spentContains ⟨n :: st.spent⟩ n = true := by
  simp [spentContains, bytesEq_refl]

/-- Present a private attestation to the gate: disclose field `i`
    as value `v`, under holder secret `holderSecret`, at `now`.
    Succeeds — returning the gate state with the nullifier spent —
    only if the record is presentable, the disclosure verifies,
    and the nullifier is fresh. -/
def present (st : GateState) (cred : Credential) (schema : Schema)
    (r : PrivateAttestation) (i : Nat) (v : FieldVal)
    (holderSecret now : Nat) : Option GateState :=
  if recordValid cred schema r now && verifyDisclosure r i v &&
      !spentContains st (nullifierOf r.id holderSecret) then
    some ⟨nullifierOf r.id holderSecret :: st.spent⟩
  else none

/-- **Theorem (a).** A successful presentation means the record
    was valid, the disclosure verified, the nullifier was fresh —
    and the returned state is exactly the old state with that
    nullifier spent. -/
theorem present_facts {st : GateState} {cred : Credential}
    {schema : Schema} {r : PrivateAttestation} {i : Nat}
    {v : FieldVal} {holderSecret now : Nat} {st' : GateState}
    (h : present st cred schema r i v holderSecret now = some st') :
    recordValid cred schema r now = true ∧
    verifyDisclosure r i v = true ∧
    spentContains st (nullifierOf r.id holderSecret) = false ∧
    st' = ⟨nullifierOf r.id holderSecret :: st.spent⟩ := by
  unfold present at h
  split at h
  · next hc =>
    have h2 : (⟨nullifierOf r.id holderSecret ::
      st.spent⟩ : GateState) = st' := Option.some.inj h
    simp only [Bool.and_eq_true] at hc
    have hf : spentContains st (nullifierOf r.id holderSecret)
        = false := by
      cases hv : spentContains st (nullifierOf r.id holderSecret)
        with
      | false => rfl
      | true => simp [hv] at hc
    exact ⟨hc.1.1, hc.1.2, hf, h2.symm⟩
  · simp at h

/-- **Theorem (b) — double-presentation is impossible.** Present
    the same record, disclosure, and holder secret again against
    the state a successful presentation returned, and it fails:
    the nullifier is already spent. This is the one-show property
    the dark gate exists for. -/
theorem present_double {st : GateState} {cred : Credential}
    {schema : Schema} {r : PrivateAttestation} {i : Nat}
    {v : FieldVal} {holderSecret now : Nat} {st' : GateState}
    (h : present st cred schema r i v holderSecret now = some st') :
    present st' cred schema r i v holderSecret now = none := by
  obtain ⟨-, -, -, hst'⟩ := present_facts h
  subst hst'
  simp [present, spentContains_cons_self]

/-- **Theorem (c).** An expired record cannot be presented. -/
theorem present_expired {st : GateState} {cred : Credential}
    {schema : Schema} {r : PrivateAttestation} {i : Nat}
    {v : FieldVal} {holderSecret now : Nat}
    (h : r.expiry ≤ now) :
    present st cred schema r i v holderSecret now = none := by
  simp [present, recordValid_expired h]

/-- **Theorem (c′).** A revoked record cannot be presented. -/
theorem present_revoked {st : GateState} {cred : Credential}
    {schema : Schema} {r : PrivateAttestation} {i : Nat}
    {v : FieldVal} {holderSecret now : Nat}
    (h : r.revoked = true) :
    present st cred schema r i v holderSecret now = none := by
  simp [present, recordValid_revoked h]

/-! ## The dark gate -/

/-- The dark gate itself: a presentation is accepted only if it
    discloses field 0 — the tier field of the dark-pool access
    schema — at a value of at least 2 (the accredited/KYC tier),
    on top of everything `present` requires. -/
def darkGate (st : GateState) (cred : Credential) (schema : Schema)
    (r : PrivateAttestation) (tier holderSecret now : Nat) :
    Option GateState :=
  if 2 ≤ tier then
    present st cred schema r 0 (FieldVal.natV tier) holderSecret now
  else none

/-- **Theorem (dark gate soundness).** If the gate accepts, then
    there is a valid private attestation behind the acceptance
    whose disclosed tier value is at least 2 — its hash is the
    stored hash at field 0 — and a fresh nullifier was consumed:
    the returned state spends exactly that nullifier. -/
theorem darkGate_facts {st : GateState} {cred : Credential}
    {schema : Schema} {r : PrivateAttestation} {tier : Nat}
    {holderSecret now : Nat} {st' : GateState}
    (h : darkGate st cred schema r tier holderSecret now
      = some st') :
    2 ≤ tier ∧ recordValid cred schema r now = true ∧
    (∃ fh, r.fieldHashes[0]? = some fh ∧
      bytesEq fh (hashField (FieldVal.natV tier)) = true) ∧
    spentContains st (nullifierOf r.id holderSecret) = false ∧
    st' = ⟨nullifierOf r.id holderSecret :: st.spent⟩ := by
  unfold darkGate at h
  split at h
  · next hge =>
    obtain ⟨hv, hd, hf, hst'⟩ := present_facts h
    obtain ⟨fh, hfh, hbeq, -⟩ := verifyDisclosure_sound hd
    exact ⟨hge, hv, ⟨fh, hfh, hbeq⟩, hf, hst'⟩
  · simp at h

/-! ## Demo + test driver -/

/-- The demo credential: authority 900, authorized signers 7 and 8. -/
def demoCred : Credential := ⟨1, 900, [7, 8]⟩

/-- The demo schema — dark-pool access: field 0 is the tier
    (0 = none, 1 = basic, 2 = accredited/KYC), field 1 a
    jurisdiction code, field 2 an epoch stamp. All `Nat` fields:
    the private record will store only their hashes. -/
def demoSchema : Schema :=
  ⟨5, 1, [⟨"tier", .natK⟩, ⟨"jurisdiction", .natK⟩,
    ⟨"epoch", .natK⟩], 1⟩

/-- Demo data: tier 3, jurisdiction 840, epoch 12. -/
def demoData : List FieldVal :=
  [.natV 3, .natV 840, .natV 12]

/-- Extract an issued attestation or fall back to a dummy that
    fails every check (keeps the demo total). -/
def attOr (o : Option Attestation) : Attestation :=
  o.getD ⟨0, 0, 0, 0, none, [], 0, 0, true⟩

/-- Extract an issued private record or fall back to a dummy that
    fails every check. -/
def privOr (o : Option PrivateAttestation) : PrivateAttestation :=
  o.getD ⟨0, 0, 0, 0, ByteArray.empty, [], 0, 0, true⟩

/-- Demo + test driver. Lives under the namespace (not as the root
    `main`) so modules importing `Poc.Attestations` can own their
    own entry point; the `poc-attestations` exe root is the thin
    wrapper `Poc.AttestationsExe`. -/
def demoMain : IO Unit := do
  IO.println "== Poc.Attestations demo: SAS core + dark DeFi layer =="
  IO.println "vanilla SAS stores claim data on-chain in plaintext; the dark"
  IO.println "record below stores only hashes — there is no data field."
  let now := 100
  let salt := "dark-salt".toUTF8
  -- Layer A: public issue + verify.
  let pubAtt := attOr
    (issue demoCred demoSchema 1 555 (some 777) demoData 7 1000)
  IO.println s!"public attestation issued by signer 7 for subject 555 (token acct 777)"
  IO.println s!"  verify at t={now}: {verify demoCred demoSchema pubAtt now}"
  -- Layer B: private issue.
  let rec1 := privOr
    (issuePrivate demoCred demoSchema 1 555 demoData 7 1000 salt)
  IO.println "private attestation issued: the chain would store only this —"
  IO.println s!"  commitment:  {toHex rec1.commitment}"
  IO.println s!"  fieldHashes: {rec1.fieldHashes.map toHex}"
  IO.println s!"  nullifier (holder secret 42): {toHex (nullifierOf rec1.id 42)}"
  -- Disclosure + presentation.
  let gate0 : GateState := ⟨[]⟩
  let presented := present gate0 demoCred demoSchema rec1 0
    (.natV 3) 42 now
  IO.println "present to the dark gate disclosing tier = 3: accepted"
  let gate1 := presented.getD gate0
  let replayed := present gate1 demoCred demoSchema rec1 0
    (.natV 3) 42 now
  IO.println "present the same record + holder secret again: rejected (nullifier spent)"
  let gated := darkGate gate0 demoCred demoSchema rec1 3 42 now
  let lowTier := darkGate gate0 demoCred demoSchema rec1 1 42 now
  IO.println "darkGate with tier 3 (>= 2): accepted; with tier 1: rejected"

  let checks : List (String × Bool) :=
    [ ("SAS: authorized signer issues a public attestation",
        (issue demoCred demoSchema 1 555 (some 777) demoData 7
          1000).isSome),
      ("SAS: the public attestation verifies at t=100",
        verify demoCred demoSchema pubAtt now),
      ("SAS: unauthorized signer 9 cannot issue",
        (issue demoCred demoSchema 1 555 none demoData 9
          1000).isNone),
      ("SAS: non-conforming data (wrong kind, wrong count) cannot issue",
        (issue demoCred demoSchema 1 555 none
          [.natV 3, .strV "US"] 7 1000).isNone),
      ("SAS: expired attestation does not verify (t=2000)",
        !(verify demoCred demoSchema pubAtt 2000)),
      ("SAS: revoked attestation does not verify",
        !(verify demoCred demoSchema { pubAtt with revoked := true }
          now)),
      ("dark: authorized signer issues a private attestation",
        (issuePrivate demoCred demoSchema 1 555 demoData 7 1000
          salt).isSome),
      ("dark: the private record stores 3 field hashes, one per field",
        decide (rec1.fieldHashes.length = 3)),
      ("dark: stored hash at field 0 is the hash of tier = 3",
        verifyDisclosure rec1 0 (.natV 3)),
      ("dark: selective disclosure of jurisdiction (field 1) verifies",
        verifyDisclosure rec1 1 (.natV 840)),
      ("dark: wrong disclosure value (tier = 1) fails",
        !(verifyDisclosure rec1 0 (.natV 1))),
      ("dark: disclosure at an out-of-range field fails",
        !(verifyDisclosure rec1 9 (.natV 3))),
      ("dark: presentation with a fresh nullifier is accepted",
        presented.isSome),
      ("dark: double-presentation is rejected (nullifier spent)",
        replayed.isNone),
      ("dark: darkGate accepts a tier-3 disclosure",
        gated.isSome),
      ("dark: darkGate rejects a tier-1 disclosure",
        lowTier.isNone),
      ("dark: expired record cannot be presented (t=2000)",
        (present gate0 demoCred demoSchema rec1 0 (.natV 3) 42
          2000).isNone),
      ("dark: revoked record cannot be presented",
        (present gate0 demoCred demoSchema
          { rec1 with revoked := true } 0 (.natV 3) 42 now).isNone),
      ("dark: unauthorized signer 9 cannot issue privately",
        (issuePrivate demoCred demoSchema 1 555 demoData 9 1000
          salt).isNone),
      ("dark: commitment binds the data — tier 2 hashes to a different commitment",
        !(bytesEq
          (commitmentOf 1 1 5 555 7 1000 demoData salt)
          (commitmentOf 1 1 5 555 7 1000
            [.natV 2, .natV 840, .natV 12] salt))) ]
  let mut passed := 0
  for (name, ok) in checks do
    IO.println (if ok then s!"PASS {name}" else s!"FAIL {name}")
    if ok then passed := passed + 1
  IO.println s!"SUMMARY: {passed}/{checks.length} checks passed"
  if passed = checks.length then
    IO.println "RESULT: PASS"
  else
    IO.println "RESULT: FAIL"
    IO.Process.exit 1

end Poc.Attestations
