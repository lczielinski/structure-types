module StructureTypes.Props.Invertible

open StructureTypes.Vector
open StructureTypes.Matrix

val invertible (#n: nat) (m: mat n) : prop

val invertible_intro (#n: nat) (m r: mat n)
  : Lemma (requires mat_is_inverse m r) (ensures invertible m)

val invertible_mat_schur (#n: pos) (#k: nat{k == n - 1}) (m: mat n)
  : Lemma (requires invertible m /\ top_left_nnz m) (ensures invertible #k (mat_schur m))
          [SMTPat (invertible #k (mat_schur m))]

val invertible_mat_vec_mul_cancel (#n: nat) (m1 m2: mat n) (x c: cvec n)
  : Lemma (requires invertible m1 /\ mat_vec_mul (mat_mul m1 m2) x == mat_vec_mul m1 c)
          (ensures mat_vec_mul m2 x == c)
          [SMTPat (mat_vec_mul (mat_mul m1 m2) x); SMTPat (mat_vec_mul m1 c)]
