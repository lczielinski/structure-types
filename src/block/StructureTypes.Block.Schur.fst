module StructureTypes.Block.Schur

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Mul
open StructureTypes.Matrix.Transpose
open StructureTypes.Rect
open StructureTypes.Rect.Apply
open StructureTypes.Rect.Mul
open StructureTypes.Block
open StructureTypes.Block.Apply

(* d - c a^-1 b, where ai is the inverse of a *)
let mat_block_schur (#n1 #n2: nat) (ai: mat n1) (bt c: rect n2 n1) (d: mat n2) : mat n2 =
  mat_sub d (rect_outer c (rect_mat_mul bt (mat_transpose ai)))

let mat_vec_mul_mat_block_schur (#n1 #n2: nat) (ai: mat n1) (bt c: rect n2 n1) (d: mat n2) (y: cvec n2)
  : Lemma (mat_vec_mul (mat_block_schur ai bt c d) y
           == vec_sub (mat_vec_mul d y) (rect_vec_mul c (mat_vec_mul ai (vec_rect_mul y bt))))
          [SMTPat (mat_vec_mul (mat_block_schur ai bt c d) y)] =
  let x = rect_outer c (rect_mat_mul bt (mat_transpose ai)) in
  mat_vec_mul_add_l d (mat_neg x) y;
  mat_vec_mul_neg_l x y;
  mat_vec_mul_rect_outer c (rect_mat_mul bt (mat_transpose ai)) y;
  vec_rect_mul_rect_mat_mul y bt (mat_transpose ai);
  vec_mat_mul_mat_transpose (vec_rect_mul y bt) ai

(* [[a, b], [c, d]] = [[1, 0], [c a^-1, 1]] [[a, b], [0, s]] *)
let mat_block_lu (#n1 #n2: nat) (a ai: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (requires mat_is_inverse a ai)
          (ensures mat_block #n1 #n2 a bt c d
                   == mat_mul #(n1 + n2) (mat_block mat_id rect_zero (rect_mat_mul c ai) mat_id)
                                 (mat_block a bt rect_zero (mat_block_schur ai bt c d)))
          [SMTPat (mat_block #n1 #n2 a bt c d); SMTPat (mat_block_schur ai bt c d)] =
  let s = mat_block_schur ai bt c d in
  let k = n1 + n2 in
  let l : mat k = mat_block mat_id rect_zero (rect_mat_mul c ai) mat_id in
  let u : mat k = mat_block a bt rect_zero s in
  let m : mat k = mat_block a bt c d in
  let aux (v: cvec k) : Lemma (mat_vec_mul m v == mat_vec_mul (mat_mul l u) v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let yb = vec_rect_mul y bt in
    let p = vec_add (mat_vec_mul a x) yb in
    let q = rect_vec_mul c (mat_vec_mul ai yb) in
    mat_vec_mul_assoc l u v;
    mat_vec_mul_block #n1 #n2 #k a bt c d x y;
    mat_vec_mul_block #n1 #n2 #k a bt rect_zero s x y;
    mat_vec_mul_block #n1 #n2 #k mat_id rect_zero (rect_mat_mul c ai) mat_id p (mat_vec_mul s y);
    rect_vec_mul_rect_mat_mul c ai p;
    mat_vec_mul_add_r ai (mat_vec_mul a x) yb;
    mat_vec_mul_assoc ai a x;
    rect_vec_mul_add_r c x (mat_vec_mul ai yb);
    vec_add_middle_swap (rect_vec_mul c x) q (mat_vec_mul d y) (vec_neg q)
  in
  FStar.Classical.forall_intro aux;
  mat_ext m (mat_mul l u)
