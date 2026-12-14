module StructureTypes.Props.LinIndep

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Matrix
open StructureTypes.Block

(* columns of m are linearly independent *)
let rec lin_indep (#n #k: nat) (m: gmat n k) : prop =
  if k = 0 then True
  else
    let (|v, m'|) = mat_col_split #n #(k - 1) m in
    lin_indep m' /\ (forall (x: cvec (k - 1)). ~(mat_vec_mul m' x == v))

let injective (#n #k: nat) (m: gmat n k) : prop =
  forall (x: cvec k). vec_is_zero (mat_vec_mul m x) ==> vec_is_zero x

val lin_indep_col_cons (#n #k: nat) (#k1: pos{k1 == k + 1}) (v: cvec n) (m: gmat n k)
  : Lemma (lin_indep #n #k1 (mat_col_cons v m) <==>
           ~(vec_is_zero v) /\ lin_indep m /\ (forall (x: cvec k). ~(mat_vec_mul m x == v)))
          [SMTPat (lin_indep #n #k1 (mat_col_cons v m))]

val lin_indep_col_cons_scalar_div (#n #k: nat) (#k1: pos{k1 == k + 1}) (v: cvec n) (m: gmat n k) (a: num{scalar_is_nnz a})
  : Lemma (requires lin_indep (mat_col_cons v m)) (ensures lin_indep #n #k1 (mat_col_cons (vec_scalar_div v a) m))
          [SMTPat (lin_indep #n #k1 (mat_col_cons (vec_scalar_div v a) m))]

val lin_indep_injective (#n #k: nat) (m: gmat n k) : Lemma (lin_indep m <==> injective m)

(* subtracting multiples of c from the other cols keeps them independent *)
val lin_indep_mat_sub (#n #k: nat) (c: cvec n) (m: gmat n k) (r: rvec k)
  : Lemma (requires lin_indep (mat_col_cons c m)) (ensures lin_indep (mat_sub m (vec_outer c r)))
          [SMTPat (lin_indep (mat_sub m (vec_outer c r)))]
