# lean-shred-verify: offline Solana shred verifier

Run it next to an Agave node. Give it captured shreds and a leader schedule
you trust; it returns one JSON receipt with, per slot and FEC set, the signed
Merkle root, the leader-signature result, every input it rejected and why,
and the checks it did not perform. It reads files only: no network, no keys,
no wallet, no stake. It never votes, signs or sends anything.

Every shred is checked by a static Lean-compiled backend against the Agave
v4.4.2 Merkle shred layout: exact payload length, supported variant, header
sanity, the Merkle root rebuilt from the proof inside the shred, and a strict
ed25519 signature over that root by the leader your schedule names for the
shred's own slot.

## Run it

From a release (Linux x86-64, Python 3.8+, nothing else):

```sh
sha256sum -c SHA256SUMS
tar -xzf lean-shred-verify-0.1.0-linux-x86_64.tar.gz
cd lean-shred-verify-0.1.0-linux-x86_64
bin/lean-shred-verify --self-test          # 64 Agave fixtures, one known root
solana leader-schedule --epoch 1070 --output json > schedule.json
bin/lean-shred-verify --leader-schedule schedule.json --port 8002 \
  --expected-shred-version 50093 --pretty turbine.pcap > receipt.json
```

From a checkout (needs the pinned Lean toolchain to build the backend):

```sh
lake build
bash scripts/build_shred_receipt.sh
python3 scripts/lean_shred_verify.py --self-test
```

The epoch, port and shred version above are placeholders: use your node's
TVU port and the shred version `solana gossip` or your node's log reports.

## Inputs

**Captures** (any mix, any number):

| Form | How it is read |
|---|---|
| Raw file | One shred payload. A trailing 4-byte repair nonce is stripped and counted. Anything else that isn't shred-sized is rejected with a reason, never skipped. |
| Directory | Every regular file in name order, or only those matching `--glob` (e.g. `'*.bin'`). |
| pcap | Classic libpcap (`tcpdump -w`): Ethernet with VLAN tags, Linux cooked v1/v2 (`-i any`), raw IP, loopback; IPv4 and plain IPv6 UDP. `--port` keeps one destination port (repeatable). Fragments and non-shred-sized datagrams are counted under `inputs.skipped_packets`. pcapng is refused: convert with `editcap -F pcap in.pcapng out.pcap`. A truncated capture exits 2. |

Identical payloads are verified once and counted as `duplicates`.

**Leader schedule** (`--leader-schedule FILE`, keys as base58 or 64 hex):

| Format | Example | Extra flag |
|---|---|---|
| `solana leader-schedule --output json` | `{"epoch":N,"leaderScheduleEntries":[{"slot":S,"leader":K}]}` | |
| Slot map | `{"slots":{"S":K}}` | |
| Slot list | `[{"slot":S,"leader":K}]` | |
| RPC `getLeaderSchedule` result | `{K:[0,1,2,3]}` (offsets within the epoch) | `--epoch-first-slot` |
| RPC `getSlotLeaders` result | `[K, K, ...]` | `--first-slot` |

A JSON-RPC response (`{"jsonrpc":..., "result":...}`) is unwrapped. Two
different leaders for one slot is an error. The schedule is operator input:
the tool hashes it into the receipt but cannot tell whether it is the
cluster's real schedule. Take it from a node you run.

## The receipt

Schema `lsc.shred-batch-receipt.v1`. Top level:

| Field | Meaning |
|---|---|
| `status` | `verified` (every shred verified), `partial` (some verified, something else rejected, unverified or conflicting), `rejected` (none verified), `empty` (no shreds found) |
| `tool` | name, shred layout, backend path and sha256, and `BUILDINFO.json` in a release |
| `inputs` | each capture's sha256 and format, skipped packet counts, glob, ports, expected shred version, and the schedule's path, sha256, format and slot range |
| `totals` | inputs, duplicates, unique, verified, rejected, unverified, repair nonces stripped, counts by reason, FEC sets with conflicting roots |
| `slots[]` | slot, scheduled leader, `fec_sets[]`, whether the last shred in the slot was seen, the last data index, and `slot_complete_without_recovery` |
| `slots[].fec_sets[]` | `merkle_root` (null if none or several), `conflicting_merkle_roots`, `leader_signature` (`verified`, `failed`, `mixed`, `no_trusted_leader`), shred counts, num data/coding from the coding header, `completeness` |
| `rejected[]` | source, sha256 and reason for each rejected or unverified input (first 1000; `rejected_truncated` counts the rest) |
| `not_checked[]` | what this run did not establish (below) |
| `shreds[]` | with `--per-shred`: one single-shred receipt per input |

Two shreds that both verify under the slot leader's key but carry different
roots for the same slot and FEC set are reported as
`conflicting_merkle_roots`: two validly signed versions of that FEC set.

Rejection reasons: `short_input`, `oversize_input`, `wrong_payload_length`,
`unsupported_variant`, `malformed_header`, `invalid_merkle_proof`,
`invalid_leader_signature`, `shred_version_mismatch`. A shred whose slot is
not in the schedule cannot be checked against anyone; it is `unverified` with
`slot_not_in_leader_schedule` (unless it fails earlier checks).

`completeness` per FEC set: `all_data_shreds_present`,
`recoverable_but_recovery_not_implemented` (enough shards for Reed-Solomon,
which this tool does not run), `insufficient_shreds`, or
`unknown_without_coding_header` (no coding shred seen, so the set size is
unknown).

Exit codes: **0** every shred verified and no conflicting roots; **1**
anything rejected, unverified or conflicting, or no shreds found; **2** usage
or operational error (bad schedule, unreadable or truncated capture, missing
backend).

## What it does not verify

Every receipt lists these under `not_checked`:

- `leader_schedule_authenticity`: the stake-weighted schedule is not recomputed.
- `expected_shred_version`: listed unless you pass `--expected-shred-version`.
- `retransmitter_signature`: resigned shreds (variants 0x7?, 0xB?) carry a
  second signature from the node that retransmitted them. It is not checked:
  that needs the Turbine retransmit tree and the retransmitter's identity.
  The receipt counts how many verified shreds carried one.
- `chained_merkle_root_linkage`: the previous FEC set's root embedded in each
  shred is not compared across sets.
- `erasure_recovery_and_entry_reassembly`: no Reed-Solomon recovery, no
  entries, no transactions.
- `full_agave_sanitization`: per-slot index caps and parent-offset rules.
- `transaction_execution_and_consensus`: no replay, bank hash, fork choice or
  finality.

A `verified` receipt means: these bytes are a well-formed Agave v4.4.2 Merkle
shred, and the key your schedule named for that slot signed the Merkle root
they prove into. Nothing more.

## Build a pinned release

```sh
bash scripts/release_shred_verifier.sh 0.1.0
```

Linux x86-64 only, the toolchain in `lean-toolchain`, GNU tar, and a clean
worktree. It builds the backend twice and stops unless both builds are
byte-identical, runs `tests/shred/receipt_test.py` and
`tests/shred/batch_test.py`, writes `out/release/` with a deterministic
tarball (sorted entries, commit-time mtimes, uid 0, `gzip -n`) and
`SHA256SUMS`, then unpacks the tarball elsewhere and runs `--self-test` from
it. `BUILDINFO.json` records the commit, Lean version and backend sha256.
Nothing is uploaded or signed.

## Tested against

- 64 shreds Agave v4.4.2's own `Shredder` wrote (`tests/shred/fixtures`):
  all verify under Agave's root `2691da43…a615`.
- `tests/shred/batch_test.py` (13 tests): every schedule format and its
  errors; wrong leader; slot missing from the schedule; short, oversize,
  wrong-length, unsupported-variant and tampered shreds mixed with good ones;
  a flipped retransmitter signature (still verifies, reported as not
  checked); duplicates; repair nonces; synthesized Ethernet, VLAN, IPv6 and
  cooked pcaps with other-port, non-UDP and non-shred packets; pcapng and
  truncated pcaps; two validly signed FEC sets with different roots; a
  partial FEC set; `--per-shred`; `--self-test`.

Not yet tested against captured mainnet shreds: that needs an authorized raw
shred feed. Until then, every result here comes from Agave-generated fixtures
or synthesized sets, not live traffic.
