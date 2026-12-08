Theory primeField
Ancestors arithmetic cv_std
Libs cv_transLib

Definition field_mul_def:
  field_mul modulus x y = (x * y) MOD modulus
End

Definition field_add_def:
  field_add modulus x y = (x + y) MOD modulus
End

Definition field_sub_def:
  field_sub modulus x y =
    if x < y then x + modulus - y else (x - y) MOD modulus
End

Definition field_neg_def:
  field_neg (modulus:num) x = if x = 0 then 0 else modulus - x
End

(* Extended Euclidean algorithm for modular inverse. *)
Definition field_inv_loop_def:
  field_inv_loop modulus a b x y u v =
    if a = 0 then x else let
      q = b DIV a;
      r = b MOD a;
      m = field_sub modulus x (field_mul modulus u q);
      n = field_sub modulus y (field_mul modulus v q)
    in field_inv_loop modulus r a u v m n
Termination
  WF_REL_TAC ‘measure (FST o SND)’
End

val field_inv_loop_pre_def =
  cv_trans_pre "field_inv_loop_pre" $
    REWRITE_RULE[field_sub_def, field_mul_def] field_inv_loop_def;

Theorem field_inv_loop_pre[cv_pre]:
  ∀modulus a b x y u v. field_inv_loop_pre modulus a b x y u v
Proof
  ho_match_mp_tac field_inv_loop_ind
  \\ rw[]
  \\ rw[Once field_inv_loop_pre_def]
  \\ gvs[field_sub_def, field_mul_def]
QED

Definition field_inv_def:
  field_inv modulus n = field_inv_loop modulus n modulus 0 1 1 0
End

val () = cv_trans field_inv_def;
