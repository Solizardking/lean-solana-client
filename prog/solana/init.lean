/-! Vote account creation: one legacy transaction carrying a System Program
    `create_account` (space = VoteState::size_of() = 3762, owner = vote
    program) and a vote program `InitializeAccount`, exactly as Agave's
    `create_account_with_config` builds it (solana-program
    `src/vote/instruction.rs`; layouts in PHASE5-VOTING.md).

    Signers: the payer (identity — also the node pubkey, authorized voter
    and authorized withdrawer) and the new vote account keypair.
    Message: [2][sig 64][sig 64][msg]; header (2, 0, 4); 6 keys:
      [0] payer (signer, writable)   [1] vote account (signer, writable)
      [2] system program             [3] vote program
      [4] Rent sysvar                [5] Clock sysvar
    Ix 1: system create_account, accts [0, 1],
          data = u32 0 ‖ u64 lamports ‖ u64 3762 ‖ vote program id (52 B).
    Ix 2: vote InitializeAccount, accts [1, 4, 5, 0] (vote, Rent, Clock,
          node pubkey), data = u32 0 ‖ VoteInit { node_pubkey,
          authorized_voter, authorized_withdrawer, commission } (101 B).
    `buf` is scratch and must be at least 16384 bytes: pubkeys at buf+0
    (payer) and buf+2048 (vote), signing scratch above that. -/
namespace SolVoteInit
open LSC QC

def VOTE_STATE_SPACE : UInt64 := 3762

/-- writes the complete two-signature create+initialize transaction at
    `out`; returns its length. `payerSeed` / `voteSeed` are the ed25519
    seeds of the identity and the vote account; node pubkey, authorized
    voter and authorized withdrawer are all the payer's pubkey.
    `lamports` is the vote account's initial balance (rent-exempt
    minimum for 3762 bytes); `commission` is the VoteInit commission -/
def initTx (payerSeed voteSeed voteProg rentSv clockSv blockhash lamports
    commission out buf w : UInt64) : UInt64 :=
  let payerPk := buf
  let votePk := buf + 2048
  let w := Ed.publicKey payerSeed payerPk w
  let w := Ed.publicKey voteSeed votePk w
  let m := out + 129
  let p := w8 (after w m) 2
  let p := w8 p 0
  let p := w8 p 4
  let p := w8 p 6
  let p := wcp p payerPk 32
  let p := wcp p votePk 32
  let p := after (CU.zero p 32 p) (p + 32)        -- system program id = 0*32
  let p := wcp p voteProg 32
  let p := wcp p rentSv 32
  let p := wcp p clockSv 32
  let p := wcp p blockhash 32
  -- instruction 1: system create_account
  let p := w8 p 2                                  -- instruction count
  let p := w8 p 2                                  -- program_id_index (system)
  let p := w8 p 2                                  -- 2 accounts
  let p := w8 p 0                                  -- payer
  let p := w8 p 1                                  -- vote account
  let p := w8 p 52                                 -- data length (shortvec)
  let p := after (store32 p 0 p) (p + 4)           -- CreateAccount discriminant
  let p := after (store64 p lamports p) (p + 8)
  let p := after (store64 p VOTE_STATE_SPACE p) (p + 8)
  let p := wcp p voteProg 32                       -- owner = vote program
  -- instruction 2: vote InitializeAccount
  let p := w8 p 3                                  -- program_id_index (vote)
  let p := w8 p 4                                  -- 4 accounts
  let p := w8 p 1                                  -- vote account
  let p := w8 p 4                                  -- Rent sysvar
  let p := w8 p 5                                  -- Clock sysvar
  let p := w8 p 0                                  -- node pubkey
  let p := w8 p 101                                -- data length (shortvec)
  let p := after (store32 p 0 p) (p + 4)           -- InitializeAccount disc.
  let p := wcp p payerPk 32                        -- node_pubkey
  let p := wcp p payerPk 32                        -- authorized_voter
  let p := wcp p payerPk 32                        -- authorized_withdrawer
  let p := w8 p commission
  let mlen := p - m
  let w := store8 out 2 p
  let w := Ed.sign payerSeed payerPk m mlen (out + 1) (buf + 4096) w
  let w := Ed.sign voteSeed votePk m mlen (out + 65) (buf + 8192) w
  after w (129 + mlen)
end SolVoteInit
