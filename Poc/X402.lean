/-!
# x402 pay-per-call — pure Lean 4 PoC

A pure-Lean model of the x402 protocol core, mirroring the working Python
PoC in `~/workspace/poc-apps/x402-api/` (`server.py`, `client.py`,
`README.md`): a resource server answers HTTP 402 with machine-readable
payment requirements, the client retries with an `X-PAYMENT` header
(base64-encoded payment payload), and the server serves the paid content.

This file implements the protocol core as pure functions — payment
requirements, the 402 challenge JSON, base64 encode/decode (needed for the
`X-PAYMENT` header), payment-payload construction, and payload validation —
plus a small CLI driver (`challenge` / `pay` / `verify` / `demo`). There is
no HTTP server and no network I/O: the CLI models the exact messages the
Python server and client exchange.

## Honest boundaries — settlement is a STUB

Validation here is a *shape check only*, exactly like the Python PoC's
`validate_payment_header`: it decodes the base64 header and checks
`x402Version`, `scheme`, `network`, and the presence/shape of the
`payload.signature` field. It does **NOT** verify any ed25519 signature,
and it checks **nothing on-chain**. The client's "signature" is a
placeholder string. Anyone can pass this shape check; it must never be
mistaken for a real settlement.

The production path is a facilitator: POST the payload + requirements to
`/verify`, serve content only after `/settle` succeeds, and put the real
transaction signature in `X-PAYMENT-RESPONSE`.

Wiring gap (documented, deliberate): this repo's real ed25519
implementation lives in the lsc-compiled `prog/` stack (compiled to native
code by the Lsc compiler) and is **not importable from standard Lean**, so
this PoC cannot call it. Closing that gap means either exposing the
`prog/` crypto through an FFI surface usable from a normal Lake exe, or —
the recommended production route — delegating verification/settlement to
a facilitator as above.

Field extraction note: payload fields are pulled out of the decoded JSON
with a deliberately simple string-based extractor (find `"key"`, skip to
`:`, read the value). It assumes the flat, well-formed JSON shapes this
PoC itself produces (and that the Python client produces); it is not a
general JSON parser and makes no attempt to handle escapes, nesting
ambiguity, or duplicate keys.
-/

/-! ## Payment requirements (mirror `server.py`) -/

/-- The x402 v1 payment requirements for the paid resource. Field names and
    values match the Python PoC's `PAYMENT_REQUIREMENTS` exactly. -/
structure PaymentRequirements where
  scheme : String
  network : String
  maxAmountRequired : String
  resource : String
  description : String
  mimeType : String
  payTo : String
  maxTimeoutSeconds : Nat
  asset : String
  extraName : String
  deriving Repr

/-- USDC mint on Solana mainnet (real mint, as in the Python PoC). -/
def usdcMint : String := "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"

/-- DEMO payTo: the same clearly-labeled placeholder the Python PoC uses.
    NOT a real wallet anyone controls — never send funds to it. -/
def demoPayTo : String := "DemoWa11et111111111111111111111111111111"

/-- The demo client's placeholder address (from the Python `client.py`). -/
def pocClientAddress : String := "PocClient1111111111111111111111111111111"

/-- The placeholder "signature" the Python client sends. NOT a signature. -/
def placeholderSignature : String := "poc-placeholder-not-a-real-signature"

/-- The requirements this PoC issues in its 402 challenge. -/
def demoRequirements : PaymentRequirements where
  scheme := "exact"
  network := "solana"           -- x402 v1 name; CAIP-2: solana:5eykt4UsFv8P8NJdTREpY1vzqKqZKvdp
  maxAmountRequired := "10000"  -- 0.01 USDC (USDC has 6 decimals)
  resource := "http://127.0.0.1:8402/paid/report"
  description := "Clawd demo market report (PoC)"
  mimeType := "application/json"
  payTo := demoPayTo
  maxTimeoutSeconds := 60
  asset := usdcMint
  extraName := "USD Coin"

/-! ## Minimal JSON rendering (only the shapes this PoC emits) -/

/-- Escape the two characters that can appear in our string values and
    would break JSON string syntax. Our values contain no control
    characters, so this is sufficient here (not a general JSON escaper). -/
def jsonEscape (s : String) : String :=
  s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else acc.push c) ""

/-- The HTTP 402 response body, x402 v1 shape, structurally identical to
    the Python server's `payment_challenge()` (2-space indent, same key
    order, same values). -/
def challengeJson (req : PaymentRequirements) : String :=
  "{\n" ++
  "  \"x402Version\": 1,\n" ++
  "  \"error\": \"X-PAYMENT header is required\",\n" ++
  "  \"accepts\": [\n" ++
  "    {\n" ++
  "      \"scheme\": \"" ++ jsonEscape req.scheme ++ "\",\n" ++
  "      \"network\": \"" ++ jsonEscape req.network ++ "\",\n" ++
  "      \"maxAmountRequired\": \"" ++ jsonEscape req.maxAmountRequired ++ "\",\n" ++
  "      \"resource\": \"" ++ jsonEscape req.resource ++ "\",\n" ++
  "      \"description\": \"" ++ jsonEscape req.description ++ "\",\n" ++
  "      \"mimeType\": \"" ++ jsonEscape req.mimeType ++ "\",\n" ++
  "      \"payTo\": \"" ++ jsonEscape req.payTo ++ "\",\n" ++
  "      \"maxTimeoutSeconds\": " ++ toString req.maxTimeoutSeconds ++ ",\n" ++
  "      \"asset\": \"" ++ jsonEscape req.asset ++ "\",\n" ++
  "      \"extra\": {\n" ++
  "        \"name\": \"" ++ jsonEscape req.extraName ++ "\",\n" ++
  "        \"demo\": true\n" ++
  "      }\n" ++
  "    }\n" ++
  "  ]\n" ++
  "}"

/-- The paid content, identical to the Python server's `market_report()`. -/
def paidContentJson : String :=
  "{\n" ++
  "  \"report\": \"Clawd demo market report\",\n" ++
  "  \"generated_by\": \"x402-api PoC\",\n" ++
  "  \"markets\": [\n" ++
  "    {\n" ++
  "      \"symbol\": \"SOL\",\n" ++
  "      \"note\": \"demo data — not a live price\"\n" ++
  "    },\n" ++
  "    {\n" ++
  "      \"symbol\": \"BTC\",\n" ++
  "      \"note\": \"demo data — not a live price\"\n" ++
  "    },\n" ++
  "    {\n" ++
  "      \"symbol\": \"ETH\",\n" ++
  "      \"note\": \"demo data — not a live price\"\n" ++
  "    }\n" ++
  "  ],\n" ++
  "  \"disclaimer\": \"Proof-of-concept output. Prices intentionally omitted; this PoC is about the payment flow, not market data.\"\n" ++
  "}"

/-- The stub `X-PAYMENT-RESPONSE` body (before base64), mirroring the
    Python server: it openly states nothing was verified or settled. -/
def paymentResponseJson (req : PaymentRequirements) : String :=
  "{\"success\": true, \"transaction\": \"STUB-NO-ONCHAIN-TX\", \"network\": \"" ++
  jsonEscape req.network ++ "\", \"payer\": \"poc-client\", " ++
  "\"note\": \"PoC stub — payment was NOT verified or settled on-chain\"}"

/-! ## Base64 (pure Lean, RFC 4648, standard alphabet, strict decode) -/

/-- The character for a 6-bit base64 value. -/
def b64Char (n : Nat) : Char :=
  if n < 26 then Char.ofNat (65 + n)            -- A-Z
  else if n < 52 then Char.ofNat (97 + n - 26)  -- a-z
  else if n < 62 then Char.ofNat (48 + n - 52)  -- 0-9
  else if n == 62 then '+'
  else '/'

/-- The 6-bit value of a base64 character, or `none` for anything outside
    the alphabet (including `=`; padding is handled structurally). -/
def b64Val (c : Char) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n ∧ n ≤ 90 then some (n - 65)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 97 + 26)
  else if 48 ≤ n ∧ n ≤ 57 then some (n - 48 + 52)
  else if c == '+' then some 62
  else if c == '/' then some 63
  else none

def charsToString (cs : List Char) : String :=
  cs.foldl (fun acc c => acc.push c) ""

/-- Encode bytes (as a list of byte values) to base64. -/
def b64EncodeBytes : List Nat → String
  | [] => ""
  | [a] =>
      charsToString [b64Char (a >>> 2), b64Char ((a &&& 3) <<< 4), '=', '=']
  | [a, b] =>
      charsToString [b64Char (a >>> 2),
                     b64Char (((a &&& 3) <<< 4) + (b >>> 4)),
                     b64Char ((b &&& 15) <<< 2), '=']
  | a :: b :: c :: rest =>
      charsToString [b64Char (a >>> 2),
                     b64Char (((a &&& 3) <<< 4) + (b >>> 4)),
                     b64Char (((b &&& 15) <<< 2) + (c >>> 6)),
                     b64Char (c &&& 63)] ++ b64EncodeBytes rest

/-- Decode base64 character groups to bytes. Strict, like Python's
    `b64decode(..., validate=True)`: the length must be a multiple of 4,
    every character must be in the alphabet, and `=` padding may only
    appear as the final one or two characters. -/
def b64DecodeGroups : List Char → Option (List Nat)
  | [] => some []
  | a :: b :: '=' :: '=' :: [] => do
      let x ← b64Val a
      let y ← b64Val b
      return [(x <<< 2) + (y >>> 4)]
  | a :: b :: c :: '=' :: [] => do
      let x ← b64Val a
      let y ← b64Val b
      let z ← b64Val c
      return [(x <<< 2) + (y >>> 4), ((y &&& 15) <<< 4) + (z >>> 2)]
  | a :: b :: c :: d :: rest => do
      let x ← b64Val a
      let y ← b64Val b
      let z ← b64Val c
      let w ← b64Val d
      let tail ← b64DecodeGroups rest
      return [(x <<< 2) + (y >>> 4),
              ((y &&& 15) <<< 4) + (z >>> 2),
              ((z &&& 3) <<< 6) + w] ++ tail
  | _ => none

/-- Base64-encode a string (its UTF-8 bytes). -/
def b64Encode (s : String) : String :=
  b64EncodeBytes (s.toUTF8.data.toList.map (fun b => b.toNat))

/-- Base64-decode to raw bytes; `none` on any malformed input. -/
def b64Decode (s : String) : Option ByteArray :=
  match b64DecodeGroups s.toList with
  | some bytes => some (ByteArray.mk (bytes.map (fun n => UInt8.ofNat n)).toArray)
  | none => none

/-- Base64-decode directly to a string; `none` on malformed base64 or
    bytes that are not valid UTF-8. -/
def b64DecodeString (s : String) : Option String :=
  (b64Decode s).bind String.fromUTF8?

/-! ## Simple string-based field extraction

Deliberately not a JSON parser: find `"key"`, skip whitespace, expect
`:`, skip whitespace, then read a string or number value. Sufficient for
the flat payload shapes this PoC and the Python client produce. -/

def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

def isPrefixOf : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, x :: xs => p == x && isPrefixOf ps xs

/-- If `pat` occurs in the list, return everything after its first
    occurrence; otherwise `none`. -/
def afterSubstr (pat : List Char) : List Char → Option (List Char)
  | [] => none
  | x :: rest =>
      if isPrefixOf pat (x :: rest) then some ((x :: rest).drop pat.length)
      else afterSubstr pat rest

/-- The raw characters of a field's value: everything after `"key":`,
    with surrounding whitespace skipped. -/
def rawAfterKey (chars : List Char) (key : String) : Option (List Char) :=
  let pat := ("\"" ++ key ++ "\"").toList
  match afterSubstr pat chars with
  | none => none
  | some rest =>
      match rest.dropWhile isWs with
      | ':' :: rest' => some (rest'.dropWhile isWs)
      | _ => none

/-- Extract a string field's value (first occurrence of the key). -/
def stringField (chars : List Char) (key : String) : Option String :=
  match rawAfterKey chars key with
  | some ('"' :: rest) => some (charsToString (rest.takeWhile (fun c => c != '"')))
  | _ => none

/-- Extract a natural-number field's value (first occurrence of the key). -/
def natField (chars : List Char) (key : String) : Option Nat :=
  match rawAfterKey chars key with
  | some rest =>
      let digits := rest.takeWhile Char.isDigit
      match digits with
      | [] => none
      | _ => some (digits.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)
  | none => none

/-- Extract `payload.signature`: the `payload` field must be a JSON object
    and contain a `signature` string. This is the *shape* check only — the
    signature is never cryptographically verified (see module doc). -/
def payloadSignature (chars : List Char) : Option String :=
  match rawAfterKey chars "payload" with
  | some rest =>
      match rest.dropWhile isWs with
      | '{' :: inner => stringField inner "signature"
      | _ => none
  | none => none

/-! ## Payment payload construction (mirror `client.py`) -/

/-- Build the payment payload JSON the client sends, in the same shape and
    key order as the Python client (`json.dumps` default separators).
    `signature = none` omits the signature field (negative-test use). -/
def buildPaymentPayload (req : PaymentRequirements) (version : Nat)
    (network : String) (signature : Option String) : String :=
  let sigField := match signature with
    | some sig => "\"signature\": \"" ++ jsonEscape sig ++ "\", "
    | none => ""
  "{\"x402Version\": " ++ toString version ++
  ", \"scheme\": \"" ++ jsonEscape req.scheme ++
  "\", \"network\": \"" ++ jsonEscape network ++
  "\", \"payload\": {" ++ sigField ++
  "\"authorization\": {\"from\": \"" ++ pocClientAddress ++
  "\", \"to\": \"" ++ jsonEscape req.payTo ++
  "\", \"value\": \"" ++ jsonEscape req.maxAmountRequired ++
  "\", \"asset\": \"" ++ jsonEscape req.asset ++
  "\"}}}"

/-! ## Payload validation (mirror `server.py`'s `validate_payment_header`) -/

/-- The outcome of validating an `X-PAYMENT` header. -/
inductive Verdict where
  | accept (detail : String)
  | reject (reason : String)
  deriving Repr

def Verdict.isAccept : Verdict → Bool
  | .accept _ => true
  | .reject _ => false

def Verdict.rejectReason : Verdict → Option String
  | .reject r => some r
  | .accept _ => none

/-- POC STUB: shape-check only, mirroring the Python server check for
    check, in the same order, with the same reason strings (the Python
    undecodable-case reason embeds the decoder's exception text; here it
    is a fixed string per failure stage). A real server would POST this
    payload to a facilitator `/verify` endpoint and only serve content
    after `/settle` succeeds. The signature is NOT verified. -/
def validatePaymentHeader (req : PaymentRequirements) (header : String) : Verdict :=
  match b64Decode header with
  | none => .reject "undecodable X-PAYMENT header: invalid base64"
  | some bytes =>
    match String.fromUTF8? bytes with
    | none => .reject "undecodable X-PAYMENT header: payload is not valid UTF-8"
    | some payload =>
      let chars := payload.toList
      match chars.dropWhile isWs with
      | '{' :: _ =>
        if natField chars "x402Version" != some 1 then
          .reject "unsupported x402Version"
        else if stringField chars "scheme" != some req.scheme then
          .reject "scheme mismatch"
        else if stringField chars "network" != some req.network then
          .reject "network mismatch"
        else
          match payloadSignature chars with
          | some sig =>
              if sig.isEmpty then .reject "payload.signature missing"
              else .accept "shape ok (STUB: not verified on-chain)"
          | none => .reject "payload.signature missing"
      | _ => .reject "undecodable X-PAYMENT header: payload is not a JSON object"

/-! ## CLI driver -/

/-- Trim leading/trailing whitespace (for CLI arguments). -/
def trimWs (s : String) : String :=
  charsToString ((s.toList.dropWhile isWs).reverse.dropWhile isWs |>.reverse)

def usage : String :=
  "x402 pay-per-call PoC (pure Lean 4) — settlement is a STUB (shape-check only)\n" ++
  "usage:\n" ++
  "  poc-x402 challenge        print the HTTP 402 challenge JSON\n" ++
  "  poc-x402 pay              build a payment payload and print its base64 X-PAYMENT header\n" ++
  "  poc-x402 verify <b64>     validate an X-PAYMENT header: ACCEPT or REJECT + reason\n" ++
  "  poc-x402 demo             full round trip + negative tests (PASS/FAIL lines)\n" ++
  "  poc-x402                  same as `demo`"

structure Check where
  name : String
  ok : Bool
  detail : String := ""

def runDemo : IO Unit := do
  let req := demoRequirements
  IO.println "== x402 PoC demo (Lean) — 402 challenge → payment header → paid content =="
  IO.println ""
  IO.println "-- 1. challenge (HTTP 402 body) --"
  IO.println (challengeJson req)
  IO.println ""
  let payloadJson := buildPaymentPayload req 1 req.network (some placeholderSignature)
  let header := b64Encode payloadJson
  IO.println "-- 2. payment payload built by the client --"
  IO.println payloadJson
  IO.println s!"X-PAYMENT header (base64, {header.length} chars): {header}"
  IO.println ""
  IO.println "-- 3. verify --"
  match validatePaymentHeader req header with
  | .accept detail => IO.println s!"ACCEPT: {detail}"
  | .reject reason => IO.println s!"REJECT: {reason}"
  IO.println ""
  IO.println "-- 4. paid content (HTTP 200 body) --"
  IO.println paidContentJson
  IO.println ""
  IO.println s!"X-PAYMENT-RESPONSE header (base64): {b64Encode (paymentResponseJson req)}"
  IO.println s!"X-PAYMENT-RESPONSE (decoded): {paymentResponseJson req}"
  IO.println ""
  IO.println "-- checks --"
  let challenge := challengeJson req
  let challengeChars := challenge.toList
  let garbageVerdict := validatePaymentHeader req "!!!not-base64!!!"
  let wrongNetVerdict := validatePaymentHeader req
    (b64Encode (buildPaymentPayload req 1 "base" (some placeholderSignature)))
  let noSigVerdict := validatePaymentHeader req
    (b64Encode (buildPaymentPayload req 1 req.network none))
  let wrongVerVerdict := validatePaymentHeader req
    (b64Encode (buildPaymentPayload req 2 req.network (some placeholderSignature)))
  let checks : List Check := [
    { name := "base64: encode \"hello\" is \"aGVsbG8=\"",
      ok := b64Encode "hello" == "aGVsbG8=" },
    { name := "base64: payload round-trips through encode/decode",
      ok := b64DecodeString header == some payloadJson },
    { name := "challenge: x402Version is 1",
      ok := natField challengeChars "x402Version" == some 1 },
    { name := "challenge: scheme is \"exact\"",
      ok := stringField challengeChars "scheme" == some "exact" },
    { name := "challenge: network is \"solana\"",
      ok := stringField challengeChars "network" == some "solana" },
    { name := "challenge: maxAmountRequired is \"10000\" (0.01 USDC)",
      ok := stringField challengeChars "maxAmountRequired" == some "10000" },
    { name := "challenge: asset is the USDC mint",
      ok := stringField challengeChars "asset" == some usdcMint },
    { name := "challenge: payTo is the labeled demo placeholder",
      ok := stringField challengeChars "payTo" == some demoPayTo },
    { name := "round trip: own payment header is ACCEPTed (shape check)",
      ok := (validatePaymentHeader req header).isAccept },
    { name := "negative: garbage header is REJECTed as undecodable",
      ok := garbageVerdict.rejectReason ==
              some "undecodable X-PAYMENT header: invalid base64",
      detail := s!"got: {repr garbageVerdict}" },
    { name := "negative: wrong network is REJECTed (network mismatch)",
      ok := wrongNetVerdict.rejectReason == some "network mismatch",
      detail := s!"got: {repr wrongNetVerdict}" },
    { name := "negative: missing signature is REJECTed (payload.signature missing)",
      ok := noSigVerdict.rejectReason == some "payload.signature missing",
      detail := s!"got: {repr noSigVerdict}" },
    { name := "negative: x402Version 2 is REJECTed (unsupported x402Version)",
      ok := wrongVerVerdict.rejectReason == some "unsupported x402Version",
      detail := s!"got: {repr wrongVerVerdict}" },
    { name := "paid content: served body is the demo market report",
      ok := stringField paidContentJson.toList "report" ==
              some "Clawd demo market report" },
  ]
  let mut passed := 0
  for c in checks do
    if c.ok then
      passed := passed + 1
      IO.println s!"PASS {c.name}"
    else
      IO.println s!"FAIL {c.name} — {c.detail}"
  IO.println s!"SUMMARY: {passed}/{checks.length} checks passed"
  if passed != checks.length then
    IO.Process.exit 1

def main (args : List String) : IO Unit := do
  let req := demoRequirements
  match args with
  | [] => runDemo
  | ["demo"] => runDemo
  | ["challenge"] => IO.println (challengeJson req)
  | ["pay"] =>
      IO.println (b64Encode (buildPaymentPayload req 1 req.network (some placeholderSignature)))
  | ["verify", header] =>
      match validatePaymentHeader req (trimWs header) with
      | .accept detail => IO.println s!"ACCEPT: {detail}"
      | .reject reason => IO.println s!"REJECT: {reason}"
  | _ =>
      IO.println usage
      IO.Process.exit 1
