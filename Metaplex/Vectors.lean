/-
# Shared vectors for the Pinocchio p-agent registry

The p-token agent is registered with an empty token. Bind is a different
account, used only to show that a second bind is rejected. Layout matches
the zero-copy account in `programs/p-agent-registry`.
-/

import Metaplex.Registry

namespace Metaplex.Vectors

open Metaplex.Registry

def ixRegister : Nat := 0
def ixBind : Nat := 1
def accountLen : Nat := 66
def tokenTagOffset : Nat := 33
def tokenOffset : Nat := 34
def errTokenAlreadySet : Nat := 1

/-- Account image after register: disc = 1, asset, token tag = 0, mint zeros. -/
def registeredAccount (asset : Addr) : List Nat :=
  [1] ++ asset ++ [0] ++ List.replicate 32 0

def jsonNums (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

def vectorsJson : String :=
  "{\n" ++
  "  \"register_tag\": " ++ toString ixRegister ++ ",\n" ++
  "  \"bind_tag\": " ++ toString ixBind ++ ",\n" ++
  "  \"account_len\": " ++ toString accountLen ++ ",\n" ++
  "  \"token_tag_offset\": " ++ toString tokenTagOffset ++ ",\n" ++
  "  \"token_offset\": " ++ toString tokenOffset ++ ",\n" ++
  "  \"token_already_set\": " ++ toString errTokenAlreadySet ++ ",\n" ++
  "  \"p_token_agent\": {\n" ++
  "    \"name\": \"p-token-agent\",\n" ++
  "    \"steps\": [\"register\"],\n" ++
  "    \"asset\": " ++ jsonNums pTokenAsset ++ ",\n" ++
  "    \"token\": null,\n" ++
  "    \"expect_account\": " ++ jsonNums (registeredAccount pTokenAsset) ++ "\n" ++
  "  },\n" ++
  "  \"second_bind\": {\n" ++
  "    \"steps\": [\"register\", \"bind\", \"bind\"],\n" ++
  "    \"asset\": " ++ jsonNums bindDemoAsset ++ ",\n" ++
  "    \"mint\": " ++ jsonNums bindDemoMint ++ ",\n" ++
  "    \"reject_second\": true\n" ++
  "  }\n" ++
  "}\n"

/-- Unsigned devnet registration. Not a signature, not a mainnet payload. -/
def devnetUnsignedJson : String :=
  "{\n" ++
  "  \"cluster\": \"devnet\",\n" ++
  "  \"signed\": false,\n" ++
  "  \"broadcast\": false,\n" ++
  "  \"instruction\": \"register-agent\",\n" ++
  "  \"agent\": \"p-token-agent\",\n" ++
  "  \"asset\": " ++ jsonNums pTokenAsset ++ ",\n" ++
  "  \"token\": null,\n" ++
  "  \"setToken\": false,\n" ++
  "  \"expect_account\": " ++ jsonNums (registeredAccount pTokenAsset) ++ "\n" ++
  "}\n"

end Metaplex.Vectors
