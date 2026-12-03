module StructureTypes.Props.Invertible

open StructureTypes.Vector
open StructureTypes.Matrix

val invertible (#n: nat) (m: mat n) : prop

val invertible_intro (#n: nat) (m r: mat n)
  : Lemma (requires mat_is_inverse m r) (ensures invertible m)

val invertible_inverse (#n: nat) (m: mat n)
  : Lemma (requires invertible m) (ensures exists (r: mat n). mat_is_inverse m r)

val invertible_mat_mul (#n: nat) (m1 m2: mat n)
  : Lemma (requires invertible m1 /\ invertible m2) (ensures invertible (mat_mul m1 m2))
          [SMTPat (invertible (mat_mul m1 m2))]

val invertible_mat_schur (#n: pos) (#k: nat{k == n - 1}) (m: mat n)
  : Lemma (requires invertible m /\ top_left_nnz m) (ensures invertible #k (mat_schur m))
          [SMTPat (invertible #k (mat_schur m))]

val mat_vec_mul_cancel_l (#n: nat) (m: mat n) (x y: cvec n)
  : Lemma (requires invertible m /\ mat_vec_mul m x == mat_vec_mul m y) (ensures x == y)
          [SMTPat (mat_vec_mul m x); SMTPat (mat_vec_mul m y)]

val mat_vec_mul_mat_mul_cancel_l (#n: nat) (m1 m2: mat n) (x c: cvec n)
  : Lemma (requires invertible m1 /\ mat_vec_mul (mat_mul m1 m2) x == mat_vec_mul m1 c)
          (ensures mat_vec_mul m2 x == c)
          [SMTPat (mat_vec_mul (mat_mul m1 m2) x); SMTPat (mat_vec_mul m1 c)]

val mat_is_inverse_mat_transpose (#n: nat) (a ai: mat n)
  : Lemma (requires mat_is_inverse a ai) (ensures mat_is_inverse (mat_transpose a) (mat_transpose ai))

val mat_is_inverse_mat_mul (#n: nat) (a ai b bi: mat n)
  : Lemma (requires mat_is_inverse a ai /\ mat_is_inverse b bi)
          (ensures mat_is_inverse (mat_mul a b) (mat_mul bi ai))
