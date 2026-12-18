(* Dummy theory that depends on all the targets in the project,
   for ease of "building everything" *)
open HolKernel
  contractABITheory contractABIPropsTheory contractABISyntax
  vfmDomainCollectionTheory vfmTotalBalanceTheory vfmCalldataBoundTheory
  vfmReturndataBoundTheory vfmToDeleteTheory vfmDeletionQueueTheory
  vfmTestRunTheory vfmTestDefLib vfmTestResultLib vfmChainIdTheory
  recursiveLengthPrefixCanonicalTheory vfmTypedDecodeTheory
  vfmSettlementTheory vfmAccountingTheory vfmHistoryRingTheory
  vfmCreateCollisionTheory vfmDepositLogTheory vfmSystemTransactionTheory
  vfmAuthorizationDecodeTheory vfmAuthorizationTransactionTheory
  vfmSystemContractsTheory vfmBlockRunTheory vfmCodeFrameTheory
  vfmOriginalStateTheory vfmOriginalAccountsTheory
  vfmRunFrameTheory vfmContextLengthTheory vfmAccountFrameTheory vfmAccountDeletionTheory
  vfmProgTheory vfmProgCallTheory vfmTransactionFrameTheory vfmBlockFrameTheory
  cryptoBn254G2BoundaryTheory cryptoHashInterfaceTheory vfmEcrecoverCorrectnessTheory
  vfmP256CorrectnessTheory vfmCryptoGasTheory bn254G2GroupCorrectnessTheory
  vfmCryptoContractTheory bls12381CompressedCorrectnessTheory
  vfmBlsMapG1CorrectnessTheory vfmBlsMapG2CorrectnessTheory
  cryptoDegree12InverseTheory cryptoFrobeniusCorrectnessTheory

val () = new_theory "verifereum";

val () = export_theory();
