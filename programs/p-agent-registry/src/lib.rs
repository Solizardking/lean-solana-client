//! Pinocchio p-agent registry.
//!
//! Account image (66 bytes), shared with `Metaplex/Vectors.lean`:
//! * byte 0: discriminator, 0 empty, 1 agent
//! * bytes 1..33: asset
//! * byte 33: token tag, 0 empty, 1 set
//! * bytes 34..66: token mint, zeros while the tag is empty
//!
//! Instruction 0 registers an agent and leaves the token slot empty.
//! Instruction 1 binds a mint once. A second bind returns custom error 1.
//! The p-token agent path never sends instruction 1.
//!
//! `ID` defaults to this deployment's program address on devnet
//! (`Agy1j3o23rcW8JDcDt2ZJWXKSGLziukwK4Ch33eJ1iy7`). The secret key is not
//! in the repository. `build.rs` reads `P_AGENT_REGISTRY_ID` (base58) to build
//! the same program for another address, such as a 0tx.io/draft lease.

#![cfg_attr(target_os = "solana", no_std)]

use pinocchio::account_info::AccountInfo;
use pinocchio::program_error::ProgramError;
use pinocchio::pubkey::Pubkey;
use pinocchio::ProgramResult;

// Fully `no_std` on Solana: `entrypoint!` only installs a panic hook that
// needs `std`. The SBF target needs its own `#[panic_handler]`.
#[cfg(target_os = "solana")]
pinocchio::program_entrypoint!(process_instruction);
#[cfg(target_os = "solana")]
pinocchio::default_allocator!();
#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();

include!(concat!(env!("OUT_DIR"), "/program_id.rs"));

pub const ACCOUNT_LEN: usize = 66;
pub const DISC_EMPTY: u8 = 0;
pub const DISC_AGENT: u8 = 1;
pub const TOKEN_EMPTY: u8 = 0;
pub const TOKEN_SET: u8 = 1;
pub const TOKEN_TAG_OFFSET: usize = 33;
pub const ASSET_OFFSET: usize = 1;
pub const TOKEN_OFFSET: usize = 34;
pub const IX_REGISTER: u8 = 0;
pub const IX_BIND: u8 = 1;
pub const ERR_TOKEN_ALREADY_SET: u32 = 1;

pub fn process_instruction(
    program_id: &Pubkey,
    accounts: &[AccountInfo],
    instruction_data: &[u8],
) -> ProgramResult {
    if program_id != &ID {
        return Err(ProgramError::IncorrectProgramId);
    }
    let account = accounts
        .first()
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    if !account.is_owned_by(program_id) {
        return Err(ProgramError::IncorrectProgramId);
    }
    if !account.is_writable() {
        return Err(ProgramError::InvalidAccountData);
    }

    let (tag, rest) = instruction_data
        .split_first()
        .ok_or(ProgramError::InvalidInstructionData)?;
    if rest.len() != 32 {
        return Err(ProgramError::InvalidInstructionData);
    }

    let mut data = account.try_borrow_mut_data()?;
    if data.len() < ACCOUNT_LEN {
        return Err(ProgramError::AccountDataTooSmall);
    }
    let body = &mut data[..ACCOUNT_LEN];

    match *tag {
        IX_REGISTER => register_agent(body, rest),
        IX_BIND => bind_token(body, rest),
        _ => Err(ProgramError::InvalidInstructionData),
    }
}

fn register_agent(body: &mut [u8], asset: &[u8]) -> ProgramResult {
    if body[0] != DISC_EMPTY {
        return Err(ProgramError::AccountAlreadyInitialized);
    }
    body[0] = DISC_AGENT;
    body[ASSET_OFFSET..TOKEN_TAG_OFFSET].copy_from_slice(asset);
    body[TOKEN_TAG_OFFSET] = TOKEN_EMPTY;
    body[TOKEN_OFFSET..ACCOUNT_LEN].fill(0);
    Ok(())
}

fn bind_token(body: &mut [u8], mint: &[u8]) -> ProgramResult {
    if body[0] != DISC_AGENT {
        return Err(ProgramError::UninitializedAccount);
    }
    if body[TOKEN_TAG_OFFSET] != TOKEN_EMPTY {
        return Err(ProgramError::Custom(ERR_TOKEN_ALREADY_SET));
    }
    body[TOKEN_TAG_OFFSET] = TOKEN_SET;
    body[TOKEN_OFFSET..ACCOUNT_LEN].copy_from_slice(mint);
    Ok(())
}
