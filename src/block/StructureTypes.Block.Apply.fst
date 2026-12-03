module StructureTypes.Block.Apply

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Dot
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Rect
open StructureTypes.Block

let rec mat_vec_mul_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (bt c: rect n2 n1) (d: mat n2) (x: cvec n1) (y: cvec n2)
  : Lemma (mat_vec_mul #k (mat_block a bt c d) (vec_append x y)
           == vec_append (vec_add (mat_vec_mul a x) (vec_rect_mul y bt))
                         (vec_add (rect_vec_mul c x) (mat_vec_mul d y)))
          [SMTPat (mat_vec_mul #k (mat_block a bt c d) (vec_append x y))] =
  match a with
  | MNil -> ()
  | MCons #j a0 ab ac a' ->
    let RCons b0 bt' = bt in
    let RCons c0 c' = c in
    let VCons x0 x' = x in
    mat_vec_mul_block #j #n2 #(j + n2) a' bt' c' d x' y;
    vec_dot_comm y b0;
    scalar_add_assoc (scalar_mul a0 x0) (vec_dot ab x') (vec_dot b0 y);
    vec_add_assoc (vec_scalar_mul ac x0) (mat_vec_mul a' x') (vec_rect_mul y bt');
    vec_add_assoc (vec_scalar_mul c0 x0) (rect_vec_mul c' x') (mat_vec_mul d y)

let rec vec_mat_mul_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (x: rvec n1) (y: rvec n2) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (vec_mat_mul #k (vec_append x y) (mat_block a bt c d)
           == vec_append (vec_add (vec_mat_mul x a) (vec_rect_mul y c))
                         (vec_add (rect_vec_mul bt x) (vec_mat_mul y d)))
          [SMTPat (vec_mat_mul #k (vec_append x y) (mat_block a bt c d))] =
  match a with
  | MNil -> ()
  | MCons #j a0 ab ac a' ->
    let RCons b0 bt' = bt in
    let RCons c0 c' = c in
    let VCons x0 x' = x in
    vec_mat_mul_block #j #n2 #(j + n2) x' y a' bt' c' d;
    scalar_add_assoc (scalar_mul x0 a0) (vec_dot x' ac) (vec_dot y c0);
    vec_add_assoc (vec_scalar_mul ab x0) (vec_mat_mul x' a') (vec_rect_mul y c');
    vec_add_assoc (vec_scalar_mul b0 x0) (rect_vec_mul bt' x') (vec_mat_mul y d)
