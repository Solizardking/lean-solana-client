# Read-only bank hash replay parity

**Status: an offline comparison tool, tested with synthetic data.** There is no
captured candidate-vs-Agave replay result in this change. The checker does not
replay a ledger, contact a cluster, sign, or authorize a vote. Receiving shreds,
matching RPC blockhashes, and passing vote-encoding vectors are not replay parity.

## Collect evidence

1. Choose a bounded interval on a named cluster and a known finalized fork.
   Preserve the capture, the snapshot chain used to start at the anchor slot, the
   effective cluster feature configuration, and a manifest with exact SHA-256
   digests and the genesis/anchor bank hashes. Use a deterministic archive or
   canonical manifest for a multi-file input and document the convention.
2. Replay those same pinned inputs using the candidate and a separately built,
   version-pinned Agave reference appropriate for that cluster and feature set.
   Independently record the bank hash emitted at freeze on the chosen fork,
   including anchor confirmation. Preserve build commands and output, precise
   source revisions, binaries, raw capture logs, and normalization commands.
   Never derive the candidate transcript from the reference transcript.
3. Normalize one row per slot per producer, using a bank hash, not an RPC
   blockhash. Mark a slot skipped only when evidence positively establishes no
   bank on that fork. Missing input, errors, and ambiguous fork selection are
   not skips; resolve them first. Publish the transcript digests in a reviewed
   artifact manifest independent of the comparison command.
4. Run the comparator with the trusted digests:

       python3 scripts/check_bank_hash_parity.py candidate.json reference.json \
         --candidate-sha256 "$CANDIDATE_SHA256" --reference-sha256 "$REFERENCE_SHA256"

Exit 0 reports matching declared bank hashes and slot outcomes; exit 1 reports
the first rejected input or divergence. CLI usage errors return 2. A match does
not authenticate the producer or artifacts referenced within the JSON, establish
independence, prove correctness outside the interval, or approve any launch.
Review actual collection and provenance separately. Record the exact artifact
bundle and result for reproduction by someone other than the producer.

## Transcript format: lsc.bank-hash.v1

Each UTF-8 JSON object has exactly four fields: `schema` (literal
`lsc.bank-hash.v1`), `inputs`, `producer`, and `slots`.

| Object | Fields |
| --- | --- |
| `inputs` (identical across transcripts) | `cluster`, `genesis_hash`, `anchor_slot`, `anchor_bank_hash`, `first_slot`, `last_slot`, `ledger_sha256`, `snapshot_sha256`, `feature_set_sha256` |
| `producer` (every field distinct between producers) | `implementation`, `source_revision`, `binary_sha256`, `raw_capture_sha256` |
| `slots` (ordered array) | One object for each slot in `first_slot..last_slot` inclusive. Frozen: `{"slot": 10, "status": "frozen", "bank_hash": "<base58>"}`. Skipped: `{"slot": 11, "status": "skipped"}`. |

Hashes for genesis and banks are base58 encodings of 32 bytes. SHA-256 digests
are nonzero lowercase 64-character hex values; source revisions are nonzero
full Git object IDs (40 or 64 lowercase hex characters). Names use lowercase
letter-led alphanumeric slugs with optional hyphens. Slots are unsigned 64-bit
integers. The anchor is immediately before the first compared slot; at least
one bank must have frozen. Split larger intervals at a confirmed frozen anchor.
The checker caps reads at 16 MiB per transcript and intervals at 100,000 slots.

Run synthetic CLI regression tests (Python 3.9+):

    python3 -m unittest discover -s tests -p test_bank_hash_parity.py -v

## Before any opt-in testnet voting

- [ ] Find candidate replay coverage across representative captures: ordinary
  execution, skipped slots, epoch/feature transitions, forks/reorgs, corrupt or
  incomplete input, restart and recovery. Verify repeated runs against pinned
  Agave evidence, not simply two normalizations of one log.
- [ ] Implement and exercise cluster-appropriate fork choice, authoritative
  bank selection, persisted consensus state, restart/rollback, and safety
  checks for equivocation and stale votes. Verify the active feature set and
  vote instruction against the pinned target release and cluster; the historical
  `UpdateVoteState` encoder and its vectors are not a supported voting path
  by default. Do not enable that historical path based on this parity result.
- [ ] Rehearse on an isolated network, validate behavior with voting and signing
  disabled first, and document a kill switch and response to divergent banks,
  lag, forks, or lost consensus state.
- [ ] Get explicit operator approval for any real testnet authority, signer,
  funding or deployment, and independently review the runbook. Keep mainnet
  voting out of scope; no key generation, signing, funding, vote submission or
  deployment is performed or implied by this work.
