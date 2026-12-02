module StructureTypes.Matrix.Schur

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Matrix
open StructureTypes.Matrix.Add
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Outer
open StructureTypes.Matrix.Mul

(* the schur complement's inverse is the bottom-right block of the inverse *)
let mat_schur_inverse (#n: nat) (#k: pos{k == n + 1})
    (a: num{scalar_is_nnz a}) (b: rvec n) (c: cvec n) (d: mat n)
    (alpha: num) (beta: rvec n) (gamma: cvec n) (delta: mat n)
  : Lemma (requires mat_is_inverse #k (MCons a b c d) (MCons alpha beta gamma delta))
          (ensures mat_is_inverse #n (mat_schur #k (MCons a b c d)) delta) =
  mat_mul_cons #n #k a b c d alpha beta gamma delta;
  mat_mul_cons #n #k alpha beta gamma delta a b c d;
  let ca = vec_scalar_div c a in
  vec_neg_unique (vec_scalar_mul beta a) (vec_mat_mul b delta);
  vec_scalar_mul_div_cancel beta a;
  vec_outer_div_comm c (vec_scalar_mul beta a) a;
  vec_outer_neg_r ca (vec_scalar_mul beta a);
  vec_outer_vec_mat_mul_r ca b delta;
  mat_mul_sub_l d (vec_outer ca b) delta;
  mat_add_comm (mat_mul d delta) (vec_outer c beta);
  mat_mul_sub_r delta d (vec_outer ca b);
  mat_mul_vec_outer_r delta ca b;
  mat_vec_mul_scalar_div_r delta c a;
  vec_neg_unique (vec_scalar_mul gamma a) (mat_vec_mul delta c);
  vec_outer_div_comm (mat_vec_mul delta c) b a;
  vec_outer_neg_l (vec_scalar_mul gamma a) (vec_scalar_div b a);
  vec_outer_div_comm (vec_scalar_mul gamma a) b a;
  vec_scalar_mul_div_cancel gamma a;
  mat_add_comm (mat_mul delta d) (vec_outer gamma b)
