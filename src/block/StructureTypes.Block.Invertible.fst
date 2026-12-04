module StructureTypes.Block.Invertible

open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Mul
open StructureTypes.Block
open StructureTypes.Block.Apply
open StructureTypes.Block.Schur
open StructureTypes.Props.Invertible

let mat_block_lower_inverse (#n1 #n2: nat) (l: gmat n2 n1)
  : Lemma (mat_is_inverse #(n1 + n2) (mat_block mat_id mat_zero l mat_id)
                                     (mat_block mat_id mat_zero (mat_neg l) mat_id)) =
  let k = n1 + n2 in
  let m : mat k = mat_block mat_id mat_zero l mat_id in
  let r : mat k = mat_block mat_id mat_zero (mat_neg l) mat_id in
  let aux1 (v: cvec k) : Lemma (mat_vec_mul m (mat_vec_mul r v) == v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let lx = mat_vec_mul l x in
    mat_vec_mul_neg_l l x;
    mat_vec_mul_block #n1 #n2 #k mat_id mat_zero (mat_neg l) mat_id x y;
    mat_vec_mul_block #n1 #n2 #k mat_id mat_zero l mat_id x (vec_add (vec_neg lx) y);
    vec_add_assoc lx (vec_neg lx) y
  in
  let aux2 (v: cvec k) : Lemma (mat_vec_mul r (mat_vec_mul m v) == v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let lx = mat_vec_mul l x in
    mat_vec_mul_neg_l l x;
    mat_vec_mul_block #n1 #n2 #k mat_id mat_zero l mat_id x y;
    mat_vec_mul_block #n1 #n2 #k mat_id mat_zero (mat_neg l) mat_id x (vec_add lx y);
    vec_add_assoc (vec_neg lx) lx y
  in
  FStar.Classical.forall_intro aux1;
  FStar.Classical.forall_intro aux2;
  mat_mul_id_ext m r;
  mat_mul_id_ext r m

let mat_block_upper_inverse (#n1 #n2: nat) (a ai: mat n1) (b: gmat n1 n2) (s si: mat n2)
  : Lemma (requires mat_is_inverse a ai /\ mat_is_inverse s si)
          (ensures mat_is_inverse #(n1 + n2) (mat_block a b mat_zero s)
                     (mat_block ai (mat_neg (mat_mul ai (mat_mul b si))) mat_zero si)) =
  let k = n1 + n2 in
  let xb = mat_neg (mat_mul ai (mat_mul b si)) in
  let m : mat k = mat_block a b mat_zero s in
  let r : mat k = mat_block ai xb mat_zero si in
  let xb_mul (y: cvec n2) : Lemma (mat_vec_mul xb y == vec_neg (mat_vec_mul ai (mat_vec_mul b (mat_vec_mul si y)))) =
    mat_vec_mul_neg_l (mat_mul ai (mat_mul b si)) y;
    mat_vec_mul_assoc ai (mat_mul b si) y;
    mat_vec_mul_assoc b si y
  in
  let aux1 (v: cvec k) : Lemma (mat_vec_mul m (mat_vec_mul r v) == v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let y' = mat_vec_mul si y in
    let q = mat_vec_mul ai (mat_vec_mul b y') in
    let p = vec_add (mat_vec_mul ai x) (vec_neg q) in
    xb_mul y;
    mat_vec_mul_block #n1 #n2 #k ai xb mat_zero si x y;
    mat_vec_mul_block #n1 #n2 #k a b mat_zero s p y';
    mat_vec_mul_add_r a (mat_vec_mul ai x) (vec_neg q);
    mat_vec_mul_assoc a ai x;
    mat_vec_mul_assoc a ai (mat_vec_mul b y');
    mat_vec_mul_assoc s si y
  in
  let aux2 (v: cvec k) : Lemma (mat_vec_mul r (mat_vec_mul m v) == v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let w = mat_vec_mul b y in
    let p = vec_add (mat_vec_mul a x) w in
    xb_mul (mat_vec_mul s y);
    mat_vec_mul_assoc si s y;
    mat_vec_mul_block #n1 #n2 #k a b mat_zero s x y;
    mat_vec_mul_block #n1 #n2 #k ai xb mat_zero si p (mat_vec_mul s y);
    mat_vec_mul_add_r ai (mat_vec_mul a x) w;
    mat_vec_mul_assoc ai a x;
    vec_add_assoc x (mat_vec_mul ai w) (vec_neg (mat_vec_mul ai w))
  in
  FStar.Classical.forall_intro aux1;
  FStar.Classical.forall_intro aux2;
  mat_mul_id_ext m r;
  mat_mul_id_ext r m

(* inverse of [[a, b], [c, d]] from ai and the inverse si of its schur complement *)
let mat_block_inverse (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (ai: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (si: mat n2)
  : mat k =
  mat_mul (mat_block ai (mat_neg (mat_mul ai (mat_mul b si))) mat_zero si)
          (mat_block mat_id mat_zero (mat_neg (mat_mul c ai)) mat_id)

let mat_is_inverse_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a ai: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d si: mat n2)
  : Lemma (requires mat_is_inverse a ai /\ mat_is_inverse (mat_block_schur ai b c d) si)
          (ensures mat_is_inverse #k (mat_block a b c d) (mat_block_inverse #n1 #n2 #k ai b c si))
          [SMTPat (mat_block_inverse #n1 #n2 #k ai b c si); SMTPat (mat_block a b c d)] =
  let s = mat_block_schur ai b c d in
  let l = mat_mul c ai in
  let lm = mat_block mat_id mat_zero l mat_id in
  let um = mat_block a b mat_zero s in
  let li = mat_block mat_id mat_zero (mat_neg l) mat_id in
  let ui = mat_block ai (mat_neg (mat_mul ai (mat_mul b si))) mat_zero si in
  mat_block_lu a ai b c d;
  mat_block_lower_inverse #n1 #n2 l;
  mat_block_upper_inverse a ai b s si;
  mat_mul_inverse_cancel ui li lm um;
  mat_mul_inverse_cancel lm um ui li

let invertible_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a ai: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (requires mat_is_inverse a ai /\ invertible (mat_block_schur ai b c d))
          (ensures invertible #k (mat_block a b c d))
          [SMTPat (invertible #k (mat_block a b c d)); SMTPat (mat_block_schur ai b c d)] =
  let aux (si: mat n2)
    : Lemma (requires mat_is_inverse (mat_block_schur ai b c d) si) (ensures invertible #k (mat_block a b c d)) =
    mat_is_inverse_mat_block #n1 #n2 #k a ai b c d si;
    invertible_intro #k (mat_block a b c d) (mat_block_inverse #n1 #n2 #k ai b c si)
  in
  invertible_inverse (mat_block_schur ai b c d);
  FStar.Classical.forall_intro (FStar.Classical.move_requires aux)
