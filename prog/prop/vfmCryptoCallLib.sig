(* Kernel theorem specialization for concrete crypto CALL clients.
   Rewrites are supplied explicitly by each client; the witness premise is
   retained as an implication, not as a hidden theorem hypothesis. *)
signature vfmCryptoCallLib = sig

  val call_rule :
    Thm.thm list -> Thm.thm ->
    (Q.tmquote, Q.tmquote) Lib.subst -> Thm.thm -> Thm.thm

end
