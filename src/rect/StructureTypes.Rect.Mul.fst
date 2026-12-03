module StructureTypes.Rect.Mul

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Rect
open StructureTypes.Rect.Apply

let rec rect_vec_mul_mat_rect_mul (#n #k: nat) (m: mat n) (q: rect n k) (x: cvec k)
  : Lemma (rect_vec_mul (mat_rect_mul m q) x == mat_vec_mul m (rect_vec_mul q x)) =
  match q with
  | RNil -> ()
  | RCons v q' ->
    let VCons x1 x' = x in
    rect_vec_mul_mat_rect_mul m q' x';
    mat_vec_mul_add_r m (vec_scalar_mul v x1) (rect_vec_mul q' x');
    mat_vec_mul_scalar_mul_r m v x1

let rec rect_vec_mul_rect_mat_mul (#n #k: nat) (q: rect n k) (r: mat k) (x: cvec k)
  : Lemma (rect_vec_mul (rect_mat_mul q r) x == rect_vec_mul q (mat_vec_mul r x)) =
  match q with
  | RNil -> ()
  | RCons q1 qs ->
    let MCons a b c r' = r in
    let VCons x0 x' = x in
    rect_vec_mul_rect_mat_mul qs r' x';
    rect_vec_mul_add_l (vec_rect_outer q1 b) (rect_mat_mul qs r') x';
    rect_vec_mul_vec_rect_outer_l q1 b x';
    rect_vec_mul_add_r qs (vec_scalar_mul c x0) (mat_vec_mul r' x');
    rect_vec_mul_scalar_mul_r qs c x0;
    vec_scalar_mul_add_l (vec_scalar_mul q1 a) (rect_vec_mul qs c) x0;
    vec_scalar_mul_assoc q1 a x0;
    vec_scalar_mul_add_r q1 (scalar_mul a x0) (vec_dot b x');
    vec_add_middle_swap (vec_scalar_mul q1 (scalar_mul a x0)) (vec_scalar_mul (rect_vec_mul qs c) x0)
                        (vec_scalar_mul q1 (vec_dot b x')) (rect_vec_mul qs (mat_vec_mul r' x'))

let rec vec_rect_mul_mat_rect_mul (#n #k: nat) (v: rvec n) (m: mat n) (q: rect n k)
  : Lemma (vec_rect_mul v (mat_rect_mul m q) == vec_rect_mul (vec_mat_mul v m) q) =
  match q with
  | RNil -> ()
  | RCons q1 q' -> vec_rect_mul_mat_rect_mul v m q'; vec_dot_vec_mat_mul_l v m q1

let rec vec_rect_mul_rect_mat_mul (#n #k: nat) (v: rvec n) (q: rect n k) (r: mat k)
  : Lemma (vec_rect_mul v (rect_mat_mul q r) == vec_mat_mul (vec_rect_mul v q) r) =
  match q with
  | RNil -> ()
  | RCons q1 qs ->
    let MCons a b c r' = r in
    vec_rect_mul_rect_mat_mul v qs r';
    vec_rect_mul_add_r v (vec_rect_outer q1 b) (rect_mat_mul qs r');
    vec_rect_mul_vec_rect_outer v q1 b;
    vec_dot_add_r v (vec_scalar_mul q1 a) (rect_vec_mul qs c);
    vec_dot_rect_vec_mul v qs c

let rec mat_vec_mul_rect_rect_mul (#n #k: nat) (x y: rect n k) (v: cvec k)
  : Lemma (mat_vec_mul (rect_rect_mul x y) v == vec_rect_mul (rect_vec_mul y v) x) =
  match x with
  | RNil -> ()
  | RCons x0 x' ->
    let RCons y0 y' = y in
    let VCons v0 v' = v in
    mat_vec_mul_rect_rect_mul x' y' v';
    vec_dot_rect_vec_mul x0 y' v';
    vec_dot_add_l (vec_scalar_mul y0 v0) (rect_vec_mul y' v') x0;
    vec_dot_scalar_mul_l y0 x0 v0;
    vec_dot_comm y0 x0;
    vec_dot_comm (rect_vec_mul y' v') x0;
    scalar_mul_comm (vec_dot x0 y0) v0;
    vec_rect_mul_add_l (vec_scalar_mul y0 v0) (rect_vec_mul y' v') x';
    vec_rect_mul_scalar_mul_l y0 x' v0

let rec mat_vec_mul_rect_outer (#n #k: nat) (x y: rect n k) (v: cvec n)
  : Lemma (mat_vec_mul (rect_outer x y) v == rect_vec_mul x (vec_rect_mul v y)) =
  match x with
  | RNil -> ()
  | RCons x0 x' ->
    let RCons y0 y' = y in
    mat_vec_mul_rect_outer x' y' v;
    mat_vec_mul_add_l (vec_outer x0 y0) (rect_outer x' y') v;
    mat_vec_mul_vec_outer_l x0 y0 v;
    vec_dot_comm y0 v
