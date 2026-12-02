module StructureTypes.Props.LinIndep

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Rect

(* columns of a rectangular matrix are linearly independent *)
val lin_indep (#n #k: nat) (m: rect n k) : prop

val lin_indep_cons (#n #k: nat) (#j: pos{j == k + 1}) (v: cvec n) (m: rect n k)
  : Lemma (requires lin_indep #n #j (RCons v m)) (ensures ~(vec_is_zero v))
          [SMTPat (lin_indep #n #j (RCons v m))]

val lin_indep_rect_sub (#n #k: nat) (v: cvec n) (m: rect n k) (a: num{scalar_is_nnz a}) (r: rvec k)
  : Lemma (requires lin_indep (RCons v m))
          (ensures lin_indep (rect_sub m (vec_rect_outer (vec_scalar_div v a) r)))
          [SMTPat (lin_indep (rect_sub m (vec_rect_outer (vec_scalar_div v a) r)))]
