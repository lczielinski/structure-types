module StructureTypes.Props.LinIndep

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Lemmas
open StructureTypes.Rect
open StructureTypes.Rect.Lemmas

(* inductive way?  *)
let lin_indep #n #k m = forall (x: cvec k). ~(vec_is_zero x) ==> ~(vec_is_zero (rect_vec_mul m x))

let lin_indep_at (#n #k: nat) (m: rect n k) (x: cvec k)
  : Lemma (requires lin_indep m /\ ~(vec_is_zero x)) (ensures ~(vec_is_zero (rect_vec_mul m x))) = ()

let lin_indep_cons #n #k #j v m =
  scalar_one_pos scalar_one;
  lin_indep_at #n #j (RCons v m) (VCons scalar_one (vec_zero #k))

let lin_indep_rect_sub #n #k v m a r =
  let c = vec_scalar_div v a in
  let aux (x: cvec k)
    : Lemma (requires ~(vec_is_zero x)) (ensures ~(vec_is_zero (rect_vec_mul (rect_sub m (vec_rect_outer c r)) x))) =
    let t = vec_dot r x in
    let s = scalar_div t a in
    lin_indep_at (RCons v m) (VCons (scalar_neg s) x);
    rect_vec_mul_add_l m (rect_neg (vec_rect_outer c r)) x;
    rect_vec_mul_neg_l (vec_rect_outer c r) x;
    rect_vec_mul_vec_rect_outer_l c r x;
    vec_scalar_mul_div_comm v t a;
    vec_add_comm (vec_neg (vec_scalar_mul v s)) (rect_vec_mul m x)
  in
  FStar.Classical.forall_intro (FStar.Classical.move_requires aux)
