module StructureTypes.Block.Add

open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Block
open StructureTypes.Block.Apply

let mat_add_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a1: mat n1) (b1: gmat n1 n2) (c1: gmat n2 n1) (d1: mat n2)
    (a2: mat n1) (b2: gmat n1 n2) (c2: gmat n2 n1) (d2: mat n2)
  : Lemma (mat_add #k #k (mat_block a1 b1 c1 d1) (mat_block a2 b2 c2 d2)
           == mat_block (mat_add a1 a2) (mat_add b1 b2) (mat_add c1 c2) (mat_add d1 d2))
          [SMTPat (mat_add #k #k (mat_block a1 b1 c1 d1) (mat_block a2 b2 c2 d2))] =
  let m1 : mat k = mat_block a1 b1 c1 d1 in
  let m2 : mat k = mat_block a2 b2 c2 d2 in
  let m : mat k = mat_block (mat_add a1 a2) (mat_add b1 b2) (mat_add c1 c2) (mat_add d1 d2) in
  let aux (v: cvec k) : Lemma (mat_vec_mul (mat_add m1 m2) v == mat_vec_mul m v) =
    let (|x, y|) = vec_split n1 #n2 v in
    mat_vec_mul_add_l m1 m2 v;
    mat_vec_mul_add_l a1 a2 x;
    mat_vec_mul_add_l b1 b2 y;
    mat_vec_mul_add_l c1 c2 x;
    mat_vec_mul_add_l d1 d2 y;
    vec_add_middle_swap (mat_vec_mul a1 x) (mat_vec_mul b1 y) (mat_vec_mul a2 x) (mat_vec_mul b2 y);
    vec_add_middle_swap (mat_vec_mul c1 x) (mat_vec_mul d1 y) (mat_vec_mul c2 x) (mat_vec_mul d2 y)
  in
  FStar.Classical.forall_intro aux;
  mat_ext (mat_add m1 m2) m

let mat_neg_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (mat_neg #k #k (mat_block a b c d) == mat_block (mat_neg a) (mat_neg b) (mat_neg c) (mat_neg d))
          [SMTPat (mat_neg #k #k (mat_block a b c d))] =
  let m1 : mat k = mat_block a b c d in
  let m : mat k = mat_block (mat_neg a) (mat_neg b) (mat_neg c) (mat_neg d) in
  let aux (v: cvec k) : Lemma (mat_vec_mul (mat_neg m1) v == mat_vec_mul m v) =
    let (|x, y|) = vec_split n1 #n2 v in
    mat_vec_mul_neg_l m1 v;
    mat_vec_mul_neg_l a x;
    mat_vec_mul_neg_l b y;
    mat_vec_mul_neg_l c x;
    mat_vec_mul_neg_l d y
  in
  FStar.Classical.forall_intro aux;
  mat_ext (mat_neg m1) m
