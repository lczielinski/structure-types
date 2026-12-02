module StructureTypes.Props.LinIndep

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Rect
open StructureTypes.Rect.Apply

let injective_at (#n #k: nat) (m: rect n k) (x: cvec k)
  : Lemma (requires injective m /\ vec_is_zero (rect_vec_mul m x)) (ensures vec_is_zero x) = ()

let rec lin_indep_injective #n #k m =
  match m with
  | RNil -> ()
  | RCons #_ #j v m' ->
    lin_indep_injective m';
    let fwd (y: cvec k)
      : Lemma (requires lin_indep m /\ vec_is_zero (rect_vec_mul m y)) (ensures vec_is_zero y) =
      let VCons t x = y in
      if scalar_is_zero t then injective_at m' x
      else begin
        let s = scalar_div (scalar_neg scalar_one) t in
        vec_neg_unique (vec_scalar_mul v t) (rect_vec_mul m' x);
        rect_vec_mul_scalar_mul_r m' x s;
        vec_scalar_mul_neg_l (vec_scalar_mul v t) s;
        vec_scalar_mul_assoc v t s;
        scalar_mul_comm t s;
        assert (~(rect_vec_mul m' (vec_scalar_mul x s) == v))
      end
    in
    let bwd (x: cvec j)
      : Lemma (requires injective m) (ensures (~(vec_is_zero x) ==> ~(vec_is_zero (rect_vec_mul m' x))) /\
                                              ~(rect_vec_mul m' x == v)) =
      if vec_is_zero (rect_vec_mul m' x) then injective_at m (VCons scalar_zero x);
      if rect_vec_mul m' x == v then injective_at m (VCons (scalar_neg scalar_one) x)
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires fwd);
    FStar.Classical.forall_intro (FStar.Classical.move_requires bwd)

let lin_indep_cons #n #k #j v m =
  assert (vec_is_zero (rect_vec_mul m (vec_zero #k)))

let lin_indep_cons_scalar_div #n #k #j v m a =
  let aux (x: cvec k) : Lemma (~(rect_vec_mul m x == vec_scalar_div v a)) =
    rect_vec_mul_scalar_mul_r m x a
  in
  FStar.Classical.forall_intro aux

let lin_indep_rect_sub #n #k c m r =
  let m2 = rect_sub m (vec_rect_outer c r) in
  lin_indep_injective (RCons c m);
  lin_indep_injective m2;
  let aux (x: cvec k) : Lemma (requires vec_is_zero (rect_vec_mul m2 x)) (ensures vec_is_zero x) =
    let t = vec_dot r x in
    rect_vec_mul_add_l m (rect_neg (vec_rect_outer c r)) x;
    rect_vec_mul_neg_l (vec_rect_outer c r) x;
    rect_vec_mul_vec_rect_outer_l c r x;
    vec_add_comm (vec_neg (vec_scalar_mul c t)) (rect_vec_mul m x);
    injective_at (RCons c m) (VCons (scalar_neg t) x)
  in
  FStar.Classical.forall_intro (FStar.Classical.move_requires aux)
