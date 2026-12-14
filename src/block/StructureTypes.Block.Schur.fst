module StructureTypes.Block.Schur

open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Mul
open StructureTypes.Block
open StructureTypes.Block.Apply

(* d - c a^-1 b, where ai is the inverse of a *)
let mat_block_schur (#n1 #n2: nat) (ai: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2) : mat n2 =
  mat_sub d (mat_mul c (mat_mul ai b))

let mat_vec_mul_mat_block_schur (#n1 #n2: nat) (ai: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2) (y: cvec n2)
  : Lemma (mat_vec_mul (mat_block_schur ai b c d) y
           == vec_sub (mat_vec_mul d y) (mat_vec_mul c (mat_vec_mul ai (mat_vec_mul b y))))
          [SMTPat (mat_vec_mul (mat_block_schur ai b c d) y)] =
  let x = mat_mul c (mat_mul ai b) in
  mat_vec_mul_add_l d (mat_neg x) y;
  mat_vec_mul_neg_l x y;
  mat_vec_mul_assoc c (mat_mul ai b) y;
  mat_vec_mul_assoc ai b y

(* [[a, b], [c, d]] = [[1, 0], [c a^-1, 1]] [[a, b], [0, s]] *)
let mat_block_lu (#n1 #n2: nat) (a ai: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (requires mat_is_inverse a ai)
          (ensures mat_block #n1 #n2 a b c d
                   == mat_mul #(n1 + n2) #(n1 + n2) #(n1 + n2) (mat_block mat_id mat_zero (mat_mul c ai) mat_id)
                                 (mat_block a b mat_zero (mat_block_schur ai b c d)))
          [SMTPat (mat_block #n1 #n2 a b c d); SMTPat (mat_block_schur ai b c d)] =
  let s = mat_block_schur ai b c d in
  let k = n1 + n2 in
  let l : mat k = mat_block mat_id mat_zero (mat_mul c ai) mat_id in
  let u : mat k = mat_block a b mat_zero s in
  let m : mat k = mat_block a b c d in
  let aux (v: cvec k) : Lemma (mat_vec_mul m v == mat_vec_mul (mat_mul l u) v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let yb = mat_vec_mul b y in
    let p = vec_add (mat_vec_mul a x) yb in
    let q = mat_vec_mul c (mat_vec_mul ai yb) in
    mat_vec_mul_assoc l u v;
    mat_vec_mul_block #n1 #n2 #k a b c d x y;
    mat_vec_mul_block #n1 #n2 #k a b mat_zero s x y;
    mat_vec_mul_block #n1 #n2 #k mat_id mat_zero (mat_mul c ai) mat_id p (mat_vec_mul s y);
    mat_vec_mul_assoc c ai p;
    mat_vec_mul_add_r ai (mat_vec_mul a x) yb;
    mat_vec_mul_assoc ai a x;
    mat_vec_mul_add_r c x (mat_vec_mul ai yb);
    vec_add_middle_swap (mat_vec_mul c x) q (mat_vec_mul d y) (vec_neg q)
  in
  FStar.Classical.forall_intro aux;
  mat_ext m (mat_mul l u)

(* [[a, b], [c, d]] [y - w x; x] = [a y; c y + (d - c w) x] when a w = b *)
let mat_vec_mul_block_elim (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2) (w: gmat n1 n2) (y: cvec n1) (x: cvec n2)
  : Lemma (requires mat_mul a w == b)
          (ensures mat_vec_mul #k #k (mat_block a b c d) (vec_append (vec_sub y (mat_vec_mul w x)) x)
                   == vec_append (mat_vec_mul a y)
                                 (vec_add (mat_vec_mul c y) (mat_vec_mul (mat_sub d (mat_mul c w)) x)))
          [SMTPat (mat_vec_mul #k #k (mat_block a b c d) (vec_append (vec_sub y (mat_vec_mul w x)) x))] =
  let wx = mat_vec_mul w x in
  let cwx = mat_vec_mul c wx in
  mat_vec_mul_block #n1 #n2 #k a b c d (vec_sub y wx) x;
  mat_vec_mul_add_r a y (vec_neg wx);
  mat_vec_mul_assoc a w x;
  mat_vec_mul_add_r c y (vec_neg wx);
  mat_vec_mul_add_l d (mat_neg (mat_mul c w)) x;
  mat_vec_mul_neg_l (mat_mul c w) x;
  mat_vec_mul_assoc c w x;
  vec_add_assoc (mat_vec_mul c y) (vec_neg cwx) (mat_vec_mul d x);
  vec_add_comm (vec_neg cwx) (mat_vec_mul d x)
