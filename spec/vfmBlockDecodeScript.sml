Theory vfmBlockDecode
Ancestors
  byte recursiveLengthPrefix
  vfmExecution vfmTransaction
Libs
  cv_transLib wordsLib

(* Typed RLP field contracts:
   Access lists: https://eips.ethereum.org/EIPS/eip-2930#specification
   Blobs and header counters:
     https://eips.ethereum.org/EIPS/eip-4844#specification
   Withdrawals: https://eips.ethereum.org/EIPS/eip-4895#specification
   Authorizations: https://eips.ethereum.org/EIPS/eip-7702#specification
   Minimal integer encoding:
     https://ethereum.org/en/developers/docs/data-structures-and-encoding/rlp/
   RLP byte strings may start with zero; unsigned INTEGER fields may not.
   Bounds are in bytes, and are used only for U8/U64/U256, never Uint. *)
Definition minimal_be_bytes_def:
  minimal_be_bytes (bs : word8 list) ⇔
    case bs of [] => T | b::rest => b ≠ 0w
End
val () = cv_auto_trans minimal_be_bytes_def;

Definition rlp_bytes_width_def:
  rlp_bytes_width width rlp ⇔
    is_RLPB rlp ∧ LENGTH (dest_RLPB rlp) = width
End
val () = cv_auto_trans rlp_bytes_width_def;

Definition rlp_uint_def:
  rlp_uint rlp ⇔ is_RLPB rlp ∧ minimal_be_bytes (dest_RLPB rlp)
End
val () = cv_auto_trans rlp_uint_def;

Definition rlp_uint_bounded_def:
  rlp_uint_bounded width rlp ⇔
    rlp_uint rlp ∧ LENGTH (dest_RLPB rlp) ≤ width
End
val () = cv_auto_trans rlp_uint_bounded_def;

Definition rlp_destination_def:
  rlp_destination rlp ⇔ rlp_bytes_width 0 rlp ∨ rlp_bytes_width 20 rlp
End
val () = cv_auto_trans rlp_destination_def;

(* EELS EMPTY_OMMER_HASH *)
Definition empty_ommer_hash_def:
  empty_ommer_hash : bytes32 =
    0x1dcc4de8dec75d7aab85b567b6ccd41ad312451b948a7413f0a142fd40d49347w
End

val () = cv_trans empty_ommer_hash_def;

Theorem empty_ommer_hash_keccak:
  word_to_bytes empty_ommer_hash T = Keccak_256_w64 (rlp_encode (RLPL []))
Proof
  CONV_TAC (RAND_CONV cv_eval)
  \\ rw[empty_ommer_hash_def]
  \\ EVAL_TAC
QED

Definition block_header_from_rlp_def:
  block_header_from_rlp rlp =
  if ¬is_RLPL rlp then NONE else
  let ls = dest_RLPL rlp in
  if ¬(LENGTH ls = 23 ∧ EVERY is_RLPB ls) then NONE else
  (* Include fields discarded by the execution record: their wire types still
     constrain block validity (parent/transaction/receipt roots and bloom). *)
  if ¬EVERY (rlp_bytes_width 32)
    [EL 0 ls; EL 1 ls; EL 3 ls; EL 4 ls; EL 5 ls; EL 13 ls;
     EL 16 ls; EL 19 ls; EL 20 ls] then NONE else
  if ¬rlp_bytes_width 20 (EL 2 ls) then NONE else
  if ¬rlp_bytes_width 256 (EL 6 ls) then NONE else
  if ¬EVERY rlp_uint [EL 8 ls; EL 9 ls; EL 10 ls; EL 15 ls]
    then NONE else
  if ¬rlp_uint_bounded 32 (EL 11 ls) then NONE else
  if ¬(rlp_uint_bounded 8 (EL 17 ls) ∧
       rlp_uint_bounded 8 (EL 18 ls)) then NONE else
  let ommersHash = dest_RLPB (EL  1 ls) in
  let difficulty = dest_RLPB (EL  7 ls) in
  let extraData  = dest_RLPB (EL 12 ls) in
  let nonce      = dest_RLPB (EL 14 ls) in
  (* post-merge header fields with fixed values (EELS validate_header);
     the only canonical RLP encoding of the integer 0 is the empty string *)
  if ommersHash ≠ word_to_bytes empty_ommer_hash T then NONE else
  if difficulty ≠ [] then NONE else
  if LENGTH extraData > 32 then NONE else
  if nonce ≠ REPLICATE 8 0w then NONE else
  let coinbase   = dest_RLPB (EL  2 ls) in
  let stateRoot  = dest_RLPB (EL  3 ls) in
  let number     = dest_RLPB (EL  8 ls) in
  let gasLimit   = dest_RLPB (EL  9 ls) in
  let gasUsed    = dest_RLPB (EL 10 ls) in
  let timestamp  = dest_RLPB (EL 11 ls) in
  let prevRandao = dest_RLPB (EL 13 ls) in
  let baseFeePerGas = dest_RLPB (EL 15 ls) in
  let withdrawalsRoot = dest_RLPB (EL 16 ls) in
  let blobGasUsed   = dest_RLPB (EL 17 ls) in
  let excessBlobGas = dest_RLPB (EL 18 ls) in
  let parentBeaconBlockRoot = dest_RLPB (EL 19 ls) in
  let requestsHash = dest_RLPB (EL 20 ls) in
  let blockAccessListHash = dest_RLPB (EL 21 ls) in
  let slotNumber = dest_RLPB (EL 22 ls) in
  (*
     parentHash;
     ommersHash;
     coinbase;
     stateRoot;
     transactionsRoot;
     receiptRoot;
     bloom;
     difficulty;
     number;
     gasLimit;
     gasUsed;
     timestamp;
     extraData;
     prevRandao;
     nonce;
     baseFeePerGas;
     withdrawalsRoot;
     blobGasUsed;
     excessBlobGas;
     parentBeaconBlockRoot;
     requestsHash;
     blockAccessListHash;
     slotNumber
   *)
    SOME
    <| baseFeePerGas := num_of_be_bytes baseFeePerGas
     ; excessBlobGas := num_of_be_bytes excessBlobGas
     ; gasUsed       := num_of_be_bytes gasUsed
     ; blobGasUsed   := num_of_be_bytes blobGasUsed
     ; number        := num_of_be_bytes number
     ; timeStamp     := num_of_be_bytes timestamp
     ; coinBase      := word_of_bytes T 0w coinbase
     ; gasLimit      := num_of_be_bytes gasLimit
     ; prevRandao    := word_of_bytes T 0w prevRandao
     ; parentBeaconBlockRoot := word_of_bytes T 0w parentBeaconBlockRoot
     ; requestsHash  := word_of_bytes T 0w requestsHash
     ; blockAccessListHash := word_of_bytes T 0w blockAccessListHash
     ; slotNumber    := num_of_be_bytes slotNumber
     ; stateRoot     := word_of_bytes T 0w stateRoot
     ; withdrawalsRoot := word_of_bytes T 0w withdrawalsRoot
     (* not in header *)
     ; hash          := 0w
     ; rlpSize       := 0
     ; transactions  := []
     ; withdrawals   := []
     |>
End

val block_header_from_rlp_pre_def =
  cv_auto_trans_pre "block_header_from_rlp_pre"
  $ REWRITE_RULE[GSYM word_of_bytes_be_def, GSYM word_to_bytes_be_def]
    block_header_from_rlp_def;

Theorem block_header_from_rlp_pre[cv_pre]:
  block_header_from_rlp_pre x
Proof
  rw[block_header_from_rlp_pre_def]
  \\ Cases_on`x` \\ gvs[]
  \\ strip_tac \\ gvs[]
QED

Definition withdrawal_from_rlp_def:
  withdrawal_from_rlp rlp =
  if ¬is_RLPL rlp then NONE else
  let ls = dest_RLPL rlp in
  if ¬(LENGTH ls = 4 ∧ EVERY is_RLPB ls) then NONE else
  let index = EL 0 ls in
  let validatorIndex = EL 1 ls in
  let address = EL 2 ls in
  let amount = EL 3 ls in
  if ¬(rlp_uint_bounded 8 index ∧ rlp_uint_bounded 8 validatorIndex ∧
       rlp_bytes_width 20 address ∧ rlp_uint_bounded 8 amount)
    then NONE else
  SOME <|
    withdrawalIndex := num_of_be_bytes (dest_RLPB index)
  ; validatorIndex := num_of_be_bytes (dest_RLPB validatorIndex)
  ; withdrawalAddress := word_of_bytes T 0w (dest_RLPB address)
  ; withdrawalAmount := num_of_be_bytes (dest_RLPB amount)
  |>
End

val withdrawal_from_rlp_pre_def = cv_auto_trans_pre "withdrawal_from_rlp_pre"
  $ REWRITE_RULE[GSYM word_of_bytes_be_def] withdrawal_from_rlp_def;

Theorem withdrawal_from_rlp_pre[cv_pre]:
  withdrawal_from_rlp_pre x
Proof
  rw[withdrawal_from_rlp_pre_def]
  \\ strip_tac \\ gvs[]
QED

Definition access_list_entry_from_rlp_def:
  access_list_entry_from_rlp rlp =
  if ¬is_RLPL rlp then NONE else
  let ls = dest_RLPL rlp in
  if LENGTH ls ≠ 2 then NONE else
  let account = EL 0 ls in
  if ¬is_RLPB account then NONE else
  if ¬rlp_bytes_width 20 account then NONE else
  let account = word_of_bytes T 0w $ dest_RLPB account in
  let slots = EL 1 ls in
  if ¬is_RLPL slots then NONE else
  let ls = dest_RLPL slots in
  if ¬(EVERY is_RLPB ls) then NONE else
  if ¬EVERY (rlp_bytes_width 32) ls then NONE else
  let slots = MAP (word_of_bytes T 0w o dest_RLPB) ls in
  SOME <| account := account; keys := slots |>
End

val access_list_entry_from_rlp_pre_def =
  cv_auto_trans_pre "access_list_entry_from_rlp_pre"
  $ REWRITE_RULE[GSYM word_of_bytes_be_def] access_list_entry_from_rlp_def;

Theorem access_list_entry_from_rlp_pre[cv_pre]:
  access_list_entry_from_rlp_pre x
Proof
  rw[access_list_entry_from_rlp_pre_def]
  \\ strip_tac \\ gvs[]
QED

Definition OPT_MMAP_access_list_entry_from_rlp_def:
  OPT_MMAP_access_list_entry_from_rlp [] = SOME [] ∧
  OPT_MMAP_access_list_entry_from_rlp (x::xs) =
  case access_list_entry_from_rlp x of NONE => NONE
     | SOME h =>
         case OPT_MMAP_access_list_entry_from_rlp xs of NONE => NONE
            | SOME t => SOME (h::t)
End

val () = cv_auto_trans OPT_MMAP_access_list_entry_from_rlp_def;

Theorem OPT_MMAP_access_list_entry_from_rlp_eq:
  OPT_MMAP_access_list_entry_from_rlp ls =
  OPT_MMAP access_list_entry_from_rlp ls
Proof
  Induct_on`ls` \\ rw[OPT_MMAP_access_list_entry_from_rlp_def]
  \\ CASE_TAC \\ gvs[]
  \\ CASE_TAC \\ gvs[]
QED

Definition valid_transaction_s_def:
  valid_transaction_s s ⇔ 0 < s ∧ s ≤ secp256k1N DIV 2
End

val () = cv_auto_trans valid_transaction_s_def;

Definition verify_tx_signature_def:
  verify_tx_signature (prefix_byte:word8) txLs yParityRlp rRlp sRlp =
  if ¬rlp_uint_bounded 32 yParityRlp then NONE else
  let yParity = num_of_be_bytes $ dest_RLPB yParityRlp in
  if ¬rlp_uint_bounded 32 rRlp then NONE else
  let r = num_of_be_bytes $ dest_RLPB rRlp in
  if ¬rlp_uint_bounded 32 sRlp then NONE else
  let s = num_of_be_bytes $ dest_RLPB sRlp in
  if ¬valid_transaction_s s then NONE else
  let hash = word_of_bytes T 0w $ Keccak_256_w64 $
    prefix_byte :: rlp_encode (RLPL txLs) in
  ecrecover hash (yParity + 27) r s
End

val () = cv_auto_trans 
  $ REWRITE_RULE[GSYM word_of_bytes_be_def] verify_tx_signature_def;

Definition decode_eip1559_core_def:
  decode_eip1559_core ls =
  if LENGTH ls < 9 then NONE else
  let nonceRlp = EL 1 ls in
  if ¬rlp_uint_bounded 32 nonceRlp then NONE else
  let nonce = num_of_be_bytes $ dest_RLPB nonceRlp in
  let maxPrioRlp = EL 2 ls in
  if ¬rlp_uint maxPrioRlp then NONE else
  let maxPrio = num_of_be_bytes $ dest_RLPB maxPrioRlp in
  let maxFeeRlp = EL 3 ls in
  if ¬rlp_uint maxFeeRlp then NONE else
  let maxFee = num_of_be_bytes $ dest_RLPB maxFeeRlp in
  if maxFee < maxPrio then NONE else
  let gasRlp = EL 4 ls in
  if ¬rlp_uint gasRlp then NONE else
  let gas = num_of_be_bytes $ dest_RLPB gasRlp in
  let toRlp = EL 5 ls in
  if ¬rlp_destination toRlp then NONE else
  let to = dest_RLPB toRlp in
  let to = if LENGTH to = 0 then NONE
           else SOME $ word_of_bytes T (0w:address) to in
  let valueRlp = EL 6 ls in
  if ¬rlp_uint_bounded 32 valueRlp then NONE else
  let value = num_of_be_bytes $ dest_RLPB valueRlp in
  let dataRlp = EL 7 ls in
  if ¬is_RLPB dataRlp then NONE else
  let data = dest_RLPB dataRlp in
  let accessListRlp = EL 8 ls in
  if ¬is_RLPL accessListRlp then NONE else
  case OPT_MMAP access_list_entry_from_rlp (dest_RLPL accessListRlp)
  of NONE => NONE |
  SOME accessList =>
  SOME (nonce, maxPrio, maxFee, gas, to, value, data, accessList)
End

val decode_eip1559_core_pre_def = decode_eip1559_core_def
  |> SRULE [GSYM OPT_MMAP_access_list_entry_from_rlp_eq,
            GSYM word_of_bytes_be_def]
  |> cv_auto_trans_pre "decode_eip1559_core_pre";

Theorem decode_eip1559_core_pre[cv_pre]:
  decode_eip1559_core_pre ls
Proof
  rw[decode_eip1559_core_pre_def]
QED

Definition transaction1_from_rlp_def:
  transaction1_from_rlp chainId rlp =
  if ¬is_RLPL rlp then NONE else
  let ls = dest_RLPL rlp in
  if LENGTH ls ≠ 11 then NONE else
  let chainIdRlp = EL 0 ls in
  if ¬rlp_uint_bounded 8 chainIdRlp then NONE else
  if chainIdRlp ≠ rlp_number chainId then NONE else
  let nonceRlp = EL 1 ls in
  if ¬rlp_uint_bounded 32 nonceRlp then NONE else
  let nonce = num_of_be_bytes $ dest_RLPB nonceRlp in
  let gasPriceRlp = EL 2 ls in
  if ¬rlp_uint gasPriceRlp then NONE else
  let gasPrice = num_of_be_bytes $ dest_RLPB gasPriceRlp in
  let gasRlp = EL 3 ls in
  if ¬rlp_uint gasRlp then NONE else
  let gas = num_of_be_bytes $ dest_RLPB gasRlp in
  let toRlp = EL 4 ls in
  if ¬rlp_destination toRlp then NONE else
  let to = dest_RLPB toRlp in
  let to = if LENGTH to = 0 then NONE
           else SOME $ word_of_bytes T 0w to in
  let valueRlp = EL 5 ls in
  if ¬rlp_uint_bounded 32 valueRlp then NONE else
  let value = num_of_be_bytes $ dest_RLPB valueRlp in
  let dataRlp = EL 6 ls in
  if ¬is_RLPB dataRlp then NONE else
  let data = dest_RLPB dataRlp in
  let accessListRlp = EL 7 ls in
  if ¬is_RLPL accessListRlp then NONE else
  case OPT_MMAP access_list_entry_from_rlp (dest_RLPL accessListRlp)
  of NONE => NONE |
  SOME accessList =>
  let txLs = [
    chainIdRlp; nonceRlp; gasPriceRlp; gasRlp; toRlp;
    valueRlp; dataRlp; accessListRlp ] in
  case verify_tx_signature 1w txLs (EL 8 ls) (EL 9 ls) (EL 10 ls)
  of NONE => NONE |
  SOME addr =>
  SOME <|
      from := addr
    ; to := to
    ; data := data
    ; nonce := nonce
    ; value := value
    ; gasLimit := gas
    ; gasPrice := gasPrice
    ; accessList := accessList
    ; blobVersionedHashes := []
    ; maxFeePerBlobGas := NONE
    ; maxFeePerGas := NONE
    ; authorizationList := []
  |>
End

val transaction1_from_rlp_pre_def = transaction1_from_rlp_def
  |> SRULE [GSYM OPT_MMAP_access_list_entry_from_rlp_eq,
            GSYM word_of_bytes_be_def]
  |> cv_auto_trans_pre "transaction1_from_rlp_pre";

Theorem transaction1_from_rlp_pre[cv_pre]:
  transaction1_from_rlp_pre c x
Proof
  rw[transaction1_from_rlp_pre_def]
  >> strip_tac >> gvs[]
QED

Definition transaction2_from_rlp_def:
  transaction2_from_rlp chainId baseFee rlp =
  if ¬is_RLPL rlp then NONE else
  let ls = dest_RLPL rlp in
  if LENGTH ls ≠ 12 then NONE else
  let chainIdRlp = EL 0 ls in
  if ¬rlp_uint_bounded 8 chainIdRlp then NONE else
  if chainIdRlp ≠ rlp_number chainId then NONE else
  case decode_eip1559_core ls of NONE => NONE |
  SOME (nonce, maxPrio, maxFee, gas, to, value, data, accessList) =>
  let txLs = [
    chainIdRlp; EL 1 ls; EL 2 ls; EL 3 ls; EL 4 ls;
    EL 5 ls; EL 6 ls; EL 7 ls; EL 8 ls ] in
  case verify_tx_signature 2w txLs (EL 9 ls) (EL 10 ls) (EL 11 ls)
  of NONE => NONE |
  SOME addr =>
  SOME <|
      from := addr
    ; to := to
    ; data := data
    ; nonce := nonce
    ; value := value
    ; gasLimit := gas
    ; gasPrice := effective_gas_price baseFee maxFee maxPrio
    ; accessList := accessList
    ; blobVersionedHashes := []
    ; maxFeePerBlobGas := NONE
    ; maxFeePerGas := SOME maxFee
    ; authorizationList := []
  |>
End

val transaction2_from_rlp_pre_def =
  cv_auto_trans_pre "transaction2_from_rlp_pre"
  transaction2_from_rlp_def;

Theorem transaction2_from_rlp_pre[cv_pre]:
  transaction2_from_rlp_pre c bf x
Proof
  rw[transaction2_from_rlp_pre_def]
  >> strip_tac >> gvs[]
QED

Definition transaction3_from_rlp_def:
  transaction3_from_rlp chainId baseFee rlp =
  if ¬is_RLPL rlp then NONE else
  let ls = dest_RLPL rlp in
  if LENGTH ls ≠ 14 then NONE else
  let chainIdRlp = EL 0 ls in
  if ¬rlp_uint_bounded 8 chainIdRlp then NONE else
  if chainIdRlp ≠ rlp_number chainId then NONE else
  case decode_eip1559_core ls of NONE => NONE |
  SOME (nonce, maxPrio, maxFee, gas, to, value, data, accessList) =>
  let maxBlobFeeRlp = EL 9 ls in
  if ¬rlp_uint_bounded 32 maxBlobFeeRlp then NONE else
  let maxBlobFee = num_of_be_bytes $ dest_RLPB maxBlobFeeRlp in
  let blobHashesRlp = EL 10 ls in
  if ¬is_RLPL blobHashesRlp then NONE else
  let blobHashes = dest_RLPL blobHashesRlp in
  (* BlobTransaction.to is Address, even when the blob list is empty. *)
  if IS_NONE to then NONE else
  if ¬(EVERY is_RLPB blobHashes) then NONE else
  if ¬EVERY (rlp_bytes_width 32) blobHashes then NONE else
  let blobHashes = MAP (word_of_bytes T 0w o dest_RLPB) blobHashes in
  let txLs = [
    chainIdRlp; EL 1 ls; EL 2 ls; EL 3 ls; EL 4 ls;
    EL 5 ls; EL 6 ls; EL 7 ls; EL 8 ls;
    maxBlobFeeRlp; blobHashesRlp ] in
  case verify_tx_signature 3w txLs (EL 11 ls) (EL 12 ls) (EL 13 ls)
  of NONE => NONE |
  SOME addr =>
  SOME <|
      from := addr
    ; to := to
    ; data := data
    ; nonce := nonce
    ; value := value
    ; gasLimit := gas
    ; gasPrice := effective_gas_price baseFee maxFee maxPrio
    ; accessList := accessList
    ; blobVersionedHashes := blobHashes
    ; maxFeePerBlobGas := SOME maxBlobFee
    ; maxFeePerGas := SOME maxFee
    ; authorizationList := []
  |>
End

val transaction3_from_rlp_pre_def = transaction3_from_rlp_def
  |> SRULE [GSYM word_of_bytes_be_def]
  |> cv_auto_trans_pre "transaction3_from_rlp_pre";

Theorem transaction3_from_rlp_pre[cv_pre]:
  transaction3_from_rlp_pre c bf x
Proof
  rw[transaction3_from_rlp_pre_def]
  >> strip_tac >> gvs[]
QED

Definition authorization_from_rlp_def:
  authorization_from_rlp rlp =
  if ¬is_RLPL rlp then NONE else
  let ls = dest_RLPL rlp in
  if LENGTH ls ≠ 6 then NONE else
  if ¬(EVERY is_RLPB ls) then NONE else
  (* Structural type bounds only: in-range invalid signatures are still
     decoded and skipped by authorization processing, as required by EIP-7702. *)
  if ¬(rlp_uint_bounded 32 (EL 0 ls) ∧
       rlp_bytes_width 20 (EL 1 ls) ∧
       rlp_uint_bounded 8 (EL 2 ls) ∧
       rlp_uint_bounded 1 (EL 3 ls) ∧
       rlp_uint_bounded 32 (EL 4 ls) ∧
       rlp_uint_bounded 32 (EL 5 ls)) then NONE else
  let chainIdRlp = EL 0 ls in
  let chainId = num_of_be_bytes $ dest_RLPB chainIdRlp in
  let addressRlp = EL 1 ls in
  if LENGTH (dest_RLPB addressRlp) ≠ 20 then NONE else
  let address : address = word_of_bytes T 0w $ dest_RLPB addressRlp in
  let nonceRlp = EL 2 ls in
  let nonce = num_of_be_bytes $ dest_RLPB nonceRlp in
  let yParity = num_of_be_bytes $ dest_RLPB $ EL 3 ls in
  let r = num_of_be_bytes $ dest_RLPB $ EL 4 ls in
  let s = num_of_be_bytes $ dest_RLPB $ EL 5 ls in
  (* Field bounds invalidate the transaction; recovery failures only skip
     this authorization during processing. *)
  if chainId ≥ 2 ** 256 ∨ nonce ≥ 2 ** 64 ∨ yParity ≥ 2 ** 8 ∨
     r ≥ 2 ** 256 ∨ s ≥ 2 ** 256 then NONE else
  let authLs = [chainIdRlp; addressRlp; nonceRlp] in
  let hash = word_of_bytes T 0w $ Keccak_256_w64 $
    5w :: rlp_encode (RLPL authLs) in
  let authority = case ecrecover hash (yParity + 27) r s of
                    NONE => 0w | SOME a => a in
  SOME <| authority := authority
        ; delegate := address
        ; authChainId := chainId
        ; authNonce := nonce
        ; authS := s
        |>
End

val authorization_from_rlp_pre_def =
  cv_auto_trans_pre "authorization_from_rlp_pre"
  $ REWRITE_RULE[GSYM word_of_bytes_be_def] authorization_from_rlp_def;

Theorem authorization_from_rlp_pre[cv_pre]:
  authorization_from_rlp_pre x
Proof
  rw[authorization_from_rlp_pre_def]
  \\ strip_tac \\ gvs[]
QED

Definition OPT_MMAP_authorization_from_rlp_def:
  OPT_MMAP_authorization_from_rlp [] = SOME [] ∧
  OPT_MMAP_authorization_from_rlp (x::xs) =
  case authorization_from_rlp x of NONE => NONE
     | SOME h =>
         case OPT_MMAP_authorization_from_rlp xs of NONE => NONE
            | SOME t => SOME (h::t)
End

val () = cv_auto_trans OPT_MMAP_authorization_from_rlp_def;

Theorem OPT_MMAP_authorization_from_rlp_eq:
  OPT_MMAP_authorization_from_rlp ls =
  OPT_MMAP authorization_from_rlp ls
Proof
  Induct_on`ls` \\ rw[OPT_MMAP_authorization_from_rlp_def]
  \\ CASE_TAC \\ gvs[]
  \\ CASE_TAC \\ gvs[]
QED

Definition transaction4_from_rlp_def:
  transaction4_from_rlp chainId baseFee rlp =
  if ¬is_RLPL rlp then NONE else
  let ls = dest_RLPL rlp in
  if LENGTH ls ≠ 13 then NONE else
  let chainIdRlp = EL 0 ls in
  if ¬rlp_uint_bounded 8 chainIdRlp then NONE else
  if chainIdRlp ≠ rlp_number chainId then NONE else
  case decode_eip1559_core ls of NONE => NONE |
  SOME (nonce, maxPrio, maxFee, gas, to, value, data, accessList) =>
  (* SetCodeTransaction narrows the shared core's U256 nonce to U64. *)
  if ¬rlp_uint_bounded 8 (EL 1 ls) then NONE else
  (* destination cannot be null in type 4 *)
  if IS_NONE to then NONE else
  let authListRlp = EL 9 ls in
  if ¬is_RLPL authListRlp then NONE else
  (* authorization_list cannot be empty *)
  if NULL (dest_RLPL authListRlp) then NONE else
  case OPT_MMAP authorization_from_rlp (dest_RLPL authListRlp)
  of NONE => NONE |
  SOME authList =>
  let txLs = [
    chainIdRlp; EL 1 ls; EL 2 ls; EL 3 ls; EL 4 ls;
    EL 5 ls; EL 6 ls; EL 7 ls; EL 8 ls; authListRlp ] in
  case verify_tx_signature 4w txLs (EL 10 ls) (EL 11 ls) (EL 12 ls)
  of NONE => NONE |
  SOME addr =>
  SOME <|
      from := addr
    ; to := to
    ; data := data
    ; nonce := nonce
    ; value := value
    ; gasLimit := gas
    ; gasPrice := effective_gas_price baseFee maxFee maxPrio
    ; accessList := accessList
    ; blobVersionedHashes := []
    ; maxFeePerBlobGas := NONE
    ; maxFeePerGas := SOME maxFee
    ; authorizationList := authList
  |>
End

val transaction4_from_rlp_pre_def = transaction4_from_rlp_def
  |> SRULE [GSYM OPT_MMAP_authorization_from_rlp_eq]
  |> cv_auto_trans_pre "transaction4_from_rlp_pre";

Theorem transaction4_from_rlp_pre[cv_pre]:
  transaction4_from_rlp_pre c bf x
Proof
  rw[transaction4_from_rlp_pre_def]
  >> strip_tac >> gvs[]
QED

Definition transaction_from_rlp_def:
  transaction_from_rlp chainId baseFee rlp =
  if is_RLPL rlp then
    let ls = dest_RLPL rlp in
    if ¬(LENGTH ls = 9 ∧ EVERY is_RLPB ls) then NONE else
    let nonce = EL 0 ls in
    let gasPrice = EL 1 ls in
    let gas = EL 2 ls in
    let toRlp = EL 3 ls in
    let to = dest_RLPB $ toRlp in
    let value = EL 4 ls in
    let data = EL 5 ls in
    if ¬(rlp_uint_bounded 32 nonce ∧ rlp_uint gasPrice ∧ rlp_uint gas ∧
         rlp_destination toRlp ∧ rlp_uint_bounded 32 value ∧
         rlp_uint_bounded 32 (EL 6 ls) ∧
         rlp_uint_bounded 32 (EL 7 ls) ∧
         rlp_uint_bounded 32 (EL 8 ls)) then NONE else
    let v = num_of_be_bytes $ dest_RLPB $ EL 6 ls in
    let r = num_of_be_bytes $ dest_RLPB $ EL 7 ls in
    let s = num_of_be_bytes $ dest_RLPB $ EL 8 ls in
    if ¬valid_transaction_s s then NONE else
    let txLs = [nonce; gasPrice; gas; toRlp; value; data] in
    (* pre-EIP-155 v is 27 or 28; EIP-155 v is 35 + 2 * chainId + parity *)
    if ¬(v = 27 ∨ v = 28 ∨ 35 ≤ v ∧ (v - 35) DIV 2 = chainId) then NONE else
    let (txLs, v) = if v = 27 ∨ v = 28 then (txLs, v)
                    else (txLs ++ (MAP rlp_number [chainId; 0; 0]),
                          27 + (v - 35) MOD 2) in
    let hash = word_of_bytes T 0w $ Keccak_256_w64 $ rlp_encode $ RLPL txLs in
    case ecrecover hash v r s of NONE => NONE |
      SOME addr =>
      SOME <|
        from := addr
      ; to := if LENGTH to = 0 then NONE
              else SOME $ word_of_bytes T 0w to
      ; data := dest_RLPB data
      ; nonce := num_of_be_bytes $ dest_RLPB nonce
      ; value := num_of_be_bytes $ dest_RLPB value
      ; gasLimit := num_of_be_bytes $ dest_RLPB gas
      ; gasPrice := num_of_be_bytes $ dest_RLPB gasPrice
      ; accessList := []
      ; blobVersionedHashes := []
      ; maxFeePerBlobGas := NONE
      ; maxFeePerGas := NONE
      ; authorizationList := []
      |>
  else let bs = dest_RLPB rlp in
  if NULL bs then NONE else
  if HD bs = 1w then
    case rlp_decode_chunks [TL bs] of NONE => NONE |
    SOME rlp => transaction1_from_rlp chainId rlp
  else if HD bs = 2w then
    case rlp_decode_chunks [TL bs] of NONE => NONE |
    SOME rlp => transaction2_from_rlp chainId baseFee rlp
  else if HD bs = 3w then
    case rlp_decode_chunks [TL bs] of NONE => NONE |
    SOME rlp => transaction3_from_rlp chainId baseFee rlp
  else if HD bs = 4w then
    case rlp_decode_chunks [TL bs] of NONE => NONE |
    SOME rlp => transaction4_from_rlp chainId baseFee rlp
  else NONE
End

val transaction_from_rlp_pre_def = cv_auto_trans_pre "transaction_from_rlp_pre"
  $ REWRITE_RULE[GSYM word_of_bytes_be_def] transaction_from_rlp_def;

Theorem transaction_from_rlp_pre[cv_pre]:
  transaction_from_rlp_pre c bf x
Proof
  rw[transaction_from_rlp_pre_def]
  \\ strip_tac \\ gvs[]
QED

Definition OPT_MMAP_transaction_from_rlp_def:
  OPT_MMAP_transaction_from_rlp c bf [] = SOME [] ∧
  OPT_MMAP_transaction_from_rlp c bf (x::xs) =
  case transaction_from_rlp c bf x of NONE => NONE
     | SOME h =>
         case OPT_MMAP_transaction_from_rlp c bf xs of NONE => NONE
            | SOME t => SOME (h::t)
End

val () = cv_auto_trans OPT_MMAP_transaction_from_rlp_def;

Theorem OPT_MMAP_transaction_from_rlp_eq:
  OPT_MMAP_transaction_from_rlp c bf ls =
  OPT_MMAP (transaction_from_rlp c bf) ls
Proof
  Induct_on`ls` \\ rw[OPT_MMAP_transaction_from_rlp_def]
  \\ CASE_TAC \\ gvs[]
  \\ CASE_TAC \\ gvs[]
QED

Definition OPT_MMAP_withdrawal_from_rlp_def:
  OPT_MMAP_withdrawal_from_rlp [] = SOME [] ∧
  OPT_MMAP_withdrawal_from_rlp (x::xs) =
  case withdrawal_from_rlp x of NONE => NONE
     | SOME h =>
         case OPT_MMAP_withdrawal_from_rlp xs of NONE => NONE
            | SOME t => SOME (h::t)
End

val () = cv_auto_trans OPT_MMAP_withdrawal_from_rlp_def;

Theorem OPT_MMAP_withdrawal_from_rlp_eq:
  OPT_MMAP_withdrawal_from_rlp ls =
  OPT_MMAP withdrawal_from_rlp ls
Proof
  Induct_on`ls` \\ rw[OPT_MMAP_withdrawal_from_rlp_def]
  \\ CASE_TAC \\ gvs[]
  \\ CASE_TAC \\ gvs[]
QED

Definition block_from_rlp_def:
  block_from_rlp chainId rlp =
  if ¬is_RLPL rlp then NONE else
  let ls = dest_RLPL rlp in
  if LENGTH ls ≠ 4 then NONE else
  let header = EL 0 ls in
  let transactions = EL 1 ls in
  let ommers = EL 2 ls in
  let withdrawals = EL 3 ls in
  if ommers ≠ RLPL [] then NONE else
  case block_header_from_rlp header of NONE => NONE |
  SOME blk =>
  if ¬is_RLPL transactions then NONE else
  let ls = dest_RLPL transactions in
  case OPT_MMAP (transaction_from_rlp chainId blk.baseFeePerGas) ls of NONE => NONE |
  SOME transactions =>
  if ¬is_RLPL withdrawals then NONE else
  let ls = dest_RLPL withdrawals in
  case OPT_MMAP withdrawal_from_rlp ls of NONE => NONE |
  SOME withdrawals =>
  SOME $
    blk with <|
      transactions := transactions
    ; withdrawals := withdrawals
    ; rlpSize := LENGTH (rlp_encode rlp)
    |>
End

val block_from_rlp_pre_def = block_from_rlp_def
  |> SRULE [GSYM OPT_MMAP_withdrawal_from_rlp_eq,
               GSYM OPT_MMAP_transaction_from_rlp_eq,
               GSYM (CONJUNCT1 rlp_encode_length_thm)]
  |> cv_auto_trans_pre "block_from_rlp_pre";

Theorem block_from_rlp_pre[cv_pre]:
  block_from_rlp_pre c x
Proof
  rw[block_from_rlp_pre_def]
  \\ strip_tac \\ gvs[]
QED
