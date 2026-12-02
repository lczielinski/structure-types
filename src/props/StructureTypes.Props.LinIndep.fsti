module StructureTypes.Props.LinIndep

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Rect

(* columns of a rectangular matrix are linearly independent *)
let rec lin_indep (#n #k: nat) (m: rect n k) : prop =
  match m with
  | RNil -> True
  | RCons #_ #j v m' -> lin_indep m' /\ (forall (x: cvec j). ~(rect_vec_mul m' x == v))

let injective (#n #k: nat) (m: rect n k) : prop =
  forall (x: cvec k). vec_is_zero (rect_vec_mul m x) ==> vec_is_zero x

val lin_indep_injective (#n #k: nat) (m: rect n k) : Lemma (lin_indep m <==> injective m)

val lin_indep_cons (#n #k: nat) (#j: pos{j == k + 1}) (v: cvec n) (m: rect n k)
  : Lemma (requires lin_indep #n #j (RCons v m)) (ensures ~(vec_is_zero v))
          [SMTPat (lin_indep #n #j (RCons v m))]

val lin_indep_cons_scalar_div (#n #k: nat) (#j: pos{j == k + 1}) (v: cvec n) (m: rect n k) (a: num{scalar_is_nnz a})
  : Lemma (requires lin_indep (RCons v m)) (ensures lin_indep #n #j (RCons (vec_scalar_div v a) m))
          [SMTPat (lin_indep #n #j (RCons (vec_scalar_div v a) m))]

(* subtracting multiples of c from the other cols keeps them independent *)
val lin_indep_rect_sub (#n #k: nat) (c: cvec n) (m: rect n k) (r: rvec k)
  : Lemma (requires lin_indep (RCons c m)) (ensures lin_indep (rect_sub m (vec_rect_outer c r)))
          [SMTPat (lin_indep (rect_sub m (vec_rect_outer c r)))]
