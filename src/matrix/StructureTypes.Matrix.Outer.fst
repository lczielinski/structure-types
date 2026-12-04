module StructureTypes.Matrix.Outer

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply

let rec vec_outer_div_comm (#n #k: nat) (c: cvec n) (b: rvec k) (l: num{scalar_is_nnz l})
  : Lemma (vec_outer c (vec_scalar_div b l) == vec_outer (vec_scalar_div c l) b)
          [SMTPat (vec_outer c (vec_scalar_div b l))] =
  match c with
  | VNil -> ()
  | VCons x c' ->
    match b with
    | VNil -> ()
    | VCons y b' ->
      vec_outer_div_comm c' b' l;
      scalar_mul_div_comm x y l;
      vec_scalar_mul_div_comm b' x l;
      vec_scalar_mul_div_comm c' y l

let vec_outer_neg_r (#n #k: nat) (c: cvec n) (r: rvec k)
  : Lemma (vec_outer c (vec_neg r) == mat_neg (vec_outer c r)) =
  let lhs = vec_outer c (vec_neg r) in
  let rhs = mat_neg (vec_outer c r) in
  let aux (x: cvec k) : Lemma (mat_vec_mul lhs x == mat_vec_mul rhs x) =
    mat_vec_mul_vec_outer_l c (vec_neg r) x;
    vec_dot_neg_l r x;
    mat_vec_mul_neg_l (vec_outer c r) x;
    mat_vec_mul_vec_outer_l c r x
  in
  FStar.Classical.forall_intro aux;
  mat_ext lhs rhs

let vec_outer_neg_l (#n #k: nat) (c: cvec n) (r: rvec k)
  : Lemma (vec_outer (vec_neg c) r == mat_neg (vec_outer c r)) =
  let lhs = vec_outer (vec_neg c) r in
  let rhs = mat_neg (vec_outer c r) in
  let aux (x: cvec k) : Lemma (mat_vec_mul lhs x == mat_vec_mul rhs x) =
    mat_vec_mul_vec_outer_l (vec_neg c) r x;
    vec_scalar_mul_neg_l c (vec_dot r x);
    mat_vec_mul_neg_l (vec_outer c r) x;
    mat_vec_mul_vec_outer_l c r x
  in
  FStar.Classical.forall_intro aux;
  mat_ext lhs rhs
