module StructureTypes.Props.LinIndep

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Block

let injective_at (#n #k: nat) (m: gmat n k) (x: cvec k)
  : Lemma (requires injective m /\ vec_is_zero (mat_vec_mul m x)) (ensures vec_is_zero x) = ()

let lin_indep_col_cons #n #k #k1 v m =
  let (|v', m'|) = mat_col_split #n #k (mat_col_cons v m) in
  mat_col_cons_inj v v' m m';
  assert (vec_is_zero (mat_vec_mul m (vec_zero #k)))

let lin_indep_col_cons_scalar_div #n #k #k1 v m a =
  let aux (x: cvec k) : Lemma (~(mat_vec_mul m x == vec_scalar_div v a)) =
    mat_vec_mul_scalar_mul_r m x a
  in
  FStar.Classical.forall_intro aux

let rec lin_indep_injective #n #k m =
  if k = 0 then ()
  else begin
    let j = k - 1 in
    let (|v, m'|) = mat_col_split #n #j m in
    lin_indep_col_cons #n #j #k v m';
    lin_indep_injective m';
    let fwd (y: cvec k)
      : Lemma (requires lin_indep m /\ vec_is_zero (mat_vec_mul m y)) (ensures vec_is_zero y) =
      let VCons t x = y in
      if scalar_is_zero t then injective_at m' x
      else begin
        let s = scalar_div (scalar_neg scalar_one) t in
        vec_neg_unique (vec_scalar_mul v t) (mat_vec_mul m' x);
        mat_vec_mul_scalar_mul_r m' x s;
        vec_scalar_mul_neg_l (vec_scalar_mul v t) s;
        vec_scalar_mul_assoc v t s;
        scalar_mul_comm t s;
        assert (~(mat_vec_mul m' (vec_scalar_mul x s) == v))
      end
    in
    let bwd (x: cvec j)
      : Lemma (requires injective m) (ensures (~(vec_is_zero x) ==> ~(vec_is_zero (mat_vec_mul m' x))) /\
                                              ~(mat_vec_mul m' x == v)) =
      if vec_is_zero (mat_vec_mul m' x) then injective_at m (VCons scalar_zero x);
      if mat_vec_mul m' x == v then injective_at m (VCons (scalar_neg scalar_one) x)
    in
    FStar.Classical.forall_intro (FStar.Classical.move_requires fwd);
    FStar.Classical.forall_intro (FStar.Classical.move_requires bwd)
  end

let lin_indep_mat_sub #n #k c m r =
  let m2 = mat_sub m (vec_outer c r) in
  lin_indep_injective (mat_col_cons c m);
  lin_indep_injective m2;
  let aux (x: cvec k) : Lemma (requires vec_is_zero (mat_vec_mul m2 x)) (ensures vec_is_zero x) =
    let t = vec_dot r x in
    mat_vec_mul_add_l m (mat_neg (vec_outer c r)) x;
    mat_vec_mul_neg_l (vec_outer c r) x;
    mat_vec_mul_vec_outer_l c r x;
    vec_add_comm (vec_neg (vec_scalar_mul c t)) (mat_vec_mul m x);
    injective_at (mat_col_cons c m) (VCons (scalar_neg t) x)
  in
  FStar.Classical.forall_intro (FStar.Classical.move_requires aux)
