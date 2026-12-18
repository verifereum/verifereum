(* Concrete degree-12 field representation and inverse regressions.
   degree12_bn_linear_inverse_boundary checks a fixed inverse and product;
   degree12_bn_sparse_modulus_boundary and
   degree12_bls_sparse_modulus_boundary check the respective w^12 reductions.
   degree12_bls_w_inverse_boundary and
   degree12_bls_linear_inverse_boundary fix expected BLS inverse coordinates.
   These are executable fixture equalities, not general field-law proofs. *)

Theory cryptoDegree12Boundary
Ancestors
  bn254 bls12381 cryptoDegree12Multiplication namedPrimes arithmetic
Libs
  cv_transLib

Definition degree12_boundary_w_def:
  degree12_boundary_w = (0n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n)
End

Definition degree12_boundary_linear_def:
  degree12_boundary_linear = (1n,1n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n)
End

(* For M=X^12-18*X^6+82, division by X+1 has remainder65.
   The expected coefficients are -Q/65, not obtained from poly12_inv.
   This input also exercises the BN rounded-quotient loop's long path. *)
Definition degree12_boundary_bn_linear_inverse_def:
  degree12_boundary_bn_linear_inverse =
   (1346968792113186167522855738169678466996696071218327610011633101208936997451n,
    20541274079726089054723550007087596621699615086079496052677404793436289211132n,
    1346968792113186167522855738169678466996696071218327610011633101208936997451n,
    20541274079726089054723550007087596621699615086079496052677404793436289211132n,
    1346968792113186167522855738169678466996696071218327610011633101208936997451n,
    20541274079726089054723550007087596621699615086079496052677404793436289211132n,
    12796203525075268591467129512611945436468612676574112295110514461484901475787n,
    9092039346764006630779276232645329652227698480723711367578523433160324732796n,
    12796203525075268591467129512611945436468612676574112295110514461484901475787n,
    9092039346764006630779276232645329652227698480723711367578523433160324732796n,
    12796203525075268591467129512611945436468612676574112295110514461484901475787n,
    9092039346764006630779276232645329652227698480723711367578523433160324732796n)
End

Theorem degree12_bn_linear_inverse_boundary:
  bn254$poly12_inv degree12_boundary_linear =
    degree12_boundary_bn_linear_inverse /\
  bn254$poly12_mul degree12_boundary_linear
    degree12_boundary_bn_linear_inverse = bn254$poly12_one
Proof
  simp[degree12_boundary_linear_def, degree12_boundary_bn_linear_inverse_def] >>
  CONV_TAC cv_eval
QED

Theorem degree12_bn_sparse_modulus_boundary:
  bn254$poly12_exp_loop degree12_boundary_w bn254$poly12_one 12 =
    (bn254_p-82,0,0,0,0,0,18,0,0,0,0,0)
Proof
  simp[degree12_boundary_w_def, bn254_p_def] >> CONV_TAC cv_eval
QED

Theorem degree12_bls_sparse_modulus_boundary:
  bls12381$poly12_exp degree12_boundary_w 12 =
    (bls12381_p-2,0,0,0,0,0,2,0,0,0,0,0)
Proof
  simp[degree12_boundary_w_def, bls12381_p_def] >> CONV_TAC cv_eval
QED

Theorem degree12_bls_w_inverse_boundary:
  bls12381$poly12_inv degree12_boundary_w =
    (0,0,0,0,0,1,0,0,0,0,0,(bls12381_p-1) DIV 2)
Proof
  simp[degree12_boundary_w_def, bls12381_p_def] >> CONV_TAC cv_eval
QED

Theorem degree12_bls_linear_inverse_boundary:
  bls12381$poly12_inv degree12_boundary_linear =
    (bls12381_p-1,1,bls12381_p-1,1,bls12381_p-1,1,
     1,bls12381_p-1,1,bls12381_p-1,1,bls12381_p-1)
Proof
  simp[degree12_boundary_linear_def, bls12381_p_def] >> CONV_TAC cv_eval
QED
