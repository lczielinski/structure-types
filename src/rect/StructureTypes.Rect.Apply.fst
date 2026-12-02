module StructureTypes.Rect.Apply

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Rect

let rec rect_vec_mul_add_l (#n #k: nat) (m1 m2: rect n k) (x: cvec k)
  : Lemma (rect_vec_mul (rect_add m1 m2) x == vec_add (rect_vec_mul m1 x) (rect_vec_mul m2 x)) =
  match m1 with
  | RNil -> ()
  | RCons v1 m1' ->
    let RCons v2 m2' = m2 in
    let VCons x1 x' = x in
    rect_vec_mul_add_l m1' m2' x';
    vec_add_middle_swap (vec_scalar_mul v1 x1) (vec_scalar_mul v2 x1) (rect_vec_mul m1' x') (rect_vec_mul m2' x')

let rec rect_vec_mul_neg_l (#n #k: nat) (m: rect n k) (x: cvec k)
  : Lemma (rect_vec_mul (rect_neg m) x == vec_neg (rect_vec_mul m x)) =
  match m with
  | RNil -> ()
  | RCons v m' ->
    let VCons x1 x' = x in
    rect_vec_mul_neg_l m' x';
    vec_scalar_mul_neg_l v x1

let rec rect_vec_mul_scalar_mul_r (#n #k: nat) (m: rect n k) (x: cvec k) (s: num)
  : Lemma (rect_vec_mul m (vec_scalar_mul x s) == vec_scalar_mul (rect_vec_mul m x) s) =
  match m with
  | RNil -> ()
  | RCons v m' ->
    let VCons x1 x' = x in
    rect_vec_mul_scalar_mul_r m' x' s;
    vec_scalar_mul_assoc v x1 s

let rec rect_vec_mul_vec_rect_outer_l (#n #k: nat) (c: cvec n) (r: rvec k) (x: cvec k)
  : Lemma (rect_vec_mul (vec_rect_outer c r) x == vec_scalar_mul c (vec_dot r x)) =
  match r with
  | VNil -> ()
  | VCons y r' ->
    let VCons x1 x' = x in
    rect_vec_mul_vec_rect_outer_l c r' x';
    vec_scalar_mul_assoc c y x1;
    vec_scalar_mul_add_r c (scalar_mul y x1) (vec_dot r' x')
