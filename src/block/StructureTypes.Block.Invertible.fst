module StructureTypes.Block.Invertible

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
open StructureTypes.Block.Schur
open StructureTypes.Props.Invertible

let mat_block_lower_inverse (#n1 #n2: nat) (l: rect n2 n1)
  : Lemma (mat_is_inverse #(n1 + n2) (mat_block mat_id rect_zero l mat_id)
                                     (mat_block mat_id rect_zero (rect_neg l) mat_id)) =
  let k = n1 + n2 in
  let m : mat k = mat_block mat_id rect_zero l mat_id in
  let r : mat k = mat_block mat_id rect_zero (rect_neg l) mat_id in
  let aux1 (v: cvec k) : Lemma (mat_vec_mul m (mat_vec_mul r v) == v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let lx = rect_vec_mul l x in
    rect_vec_mul_neg_l l x;
    mat_vec_mul_block #n1 #n2 #k mat_id rect_zero (rect_neg l) mat_id x y;
    mat_vec_mul_block #n1 #n2 #k mat_id rect_zero l mat_id x (vec_add (vec_neg lx) y);
    vec_add_assoc lx (vec_neg lx) y
  in
  let aux2 (v: cvec k) : Lemma (mat_vec_mul r (mat_vec_mul m v) == v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let lx = rect_vec_mul l x in
    rect_vec_mul_neg_l l x;
    mat_vec_mul_block #n1 #n2 #k mat_id rect_zero l mat_id x y;
    mat_vec_mul_block #n1 #n2 #k mat_id rect_zero (rect_neg l) mat_id x (vec_add lx y);
    vec_add_assoc (vec_neg lx) lx y
  in
  FStar.Classical.forall_intro aux1;
  FStar.Classical.forall_intro aux2;
  mat_mul_id_ext m r;
  mat_mul_id_ext r m

let mat_block_upper_inverse (#n1 #n2: nat) (a ai: mat n1) (bt: rect n2 n1) (s si: mat n2)
  : Lemma (requires mat_is_inverse a ai /\ mat_is_inverse s si)
          (ensures mat_is_inverse #(n1 + n2) (mat_block a bt rect_zero s)
                     (mat_block ai (rect_neg (mat_rect_mul (mat_transpose si) (rect_mat_mul bt (mat_transpose ai))))
                                rect_zero si)) =
  let k = n1 + n2 in
  let xt = rect_neg (mat_rect_mul (mat_transpose si) (rect_mat_mul bt (mat_transpose ai))) in
  let m : mat k = mat_block a bt rect_zero s in
  let r : mat k = mat_block ai xt rect_zero si in
  let xt_mul (y: cvec n2)
    : Lemma (vec_rect_mul y xt == vec_neg (mat_vec_mul ai (vec_rect_mul (mat_vec_mul si y) bt))) =
    vec_rect_mul_neg_r y (mat_rect_mul (mat_transpose si) (rect_mat_mul bt (mat_transpose ai)));
    vec_rect_mul_mat_rect_mul y (mat_transpose si) (rect_mat_mul bt (mat_transpose ai));
    vec_mat_mul_mat_transpose y si;
    vec_rect_mul_rect_mat_mul (mat_vec_mul si y) bt (mat_transpose ai);
    vec_mat_mul_mat_transpose (vec_rect_mul (mat_vec_mul si y) bt) ai
  in
  let aux1 (v: cvec k) : Lemma (mat_vec_mul m (mat_vec_mul r v) == v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let y' = mat_vec_mul si y in
    let q = mat_vec_mul ai (vec_rect_mul y' bt) in
    let p = vec_add (mat_vec_mul ai x) (vec_neg q) in
    xt_mul y;
    mat_vec_mul_block #n1 #n2 #k ai xt rect_zero si x y;
    mat_vec_mul_block #n1 #n2 #k a bt rect_zero s p y';
    mat_vec_mul_add_r a (mat_vec_mul ai x) (vec_neg q);
    mat_vec_mul_assoc a ai x;
    mat_vec_mul_assoc a ai (vec_rect_mul y' bt);
    mat_vec_mul_assoc s si y
  in
  let aux2 (v: cvec k) : Lemma (mat_vec_mul r (mat_vec_mul m v) == v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let w = vec_rect_mul y bt in
    let p = vec_add (mat_vec_mul a x) w in
    xt_mul (mat_vec_mul s y);
    mat_vec_mul_assoc si s y;
    mat_vec_mul_block #n1 #n2 #k a bt rect_zero s x y;
    mat_vec_mul_block #n1 #n2 #k ai xt rect_zero si p (mat_vec_mul s y);
    mat_vec_mul_add_r ai (mat_vec_mul a x) w;
    mat_vec_mul_assoc ai a x;
    vec_add_assoc x (mat_vec_mul ai w) (vec_neg (mat_vec_mul ai w))
  in
  FStar.Classical.forall_intro aux1;
  FStar.Classical.forall_intro aux2;
  mat_mul_id_ext m r;
  mat_mul_id_ext r m

let invertible_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a ai: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (requires mat_is_inverse a ai /\ invertible (mat_block_schur ai bt c d))
          (ensures invertible #k (mat_block a bt c d))
          [SMTPat (invertible #k (mat_block a bt c d)); SMTPat (mat_block_schur ai bt c d)] =
  let s = mat_block_schur ai bt c d in
  let l = rect_mat_mul c ai in
  let aux (si: mat n2) : Lemma (requires mat_is_inverse s si) (ensures invertible #k (mat_block a bt c d)) =
    let lm : mat k = mat_block mat_id rect_zero l mat_id in
    let um : mat k = mat_block a bt rect_zero s in
    mat_block_lower_inverse #n1 #n2 l;
    mat_block_upper_inverse a ai bt s si;
    invertible_intro lm (mat_block mat_id rect_zero (rect_neg l) mat_id);
    invertible_intro um (mat_block ai (rect_neg (mat_rect_mul (mat_transpose si) (rect_mat_mul bt (mat_transpose ai))))
                                   rect_zero si);
    mat_block_lu a ai bt c d;
    invertible_mat_mul lm um
  in
  invertible_inverse s;
  FStar.Classical.forall_intro (FStar.Classical.move_requires aux)

(* inverse of [[a, b], [c, d]] from ai and the inverse si of its schur complement *)
let mat_block_inverse (#n1 #n2: nat) (ai: mat n1) (bt c: rect n2 n1) (si: mat n2) : mat (n1 + n2) =
  mat_mul (mat_block ai (rect_neg (mat_rect_mul (mat_transpose si) (rect_mat_mul bt (mat_transpose ai)))) rect_zero si)
          (mat_block mat_id rect_zero (rect_neg (rect_mat_mul c ai)) mat_id)

let mat_block_inverse_facts (#n1 #n2: nat) (a ai: mat n1) (bt c: rect n2 n1) (d si: mat n2)
  : Lemma (requires mat_is_inverse a ai /\ mat_is_inverse (mat_block_schur ai bt c d) si)
          (ensures mat_is_inverse #(n1 + n2) (mat_block a bt c d) (mat_block_inverse ai bt c si)) =
  let s = mat_block_schur ai bt c d in
  let l = rect_mat_mul c ai in
  let lm = mat_block mat_id rect_zero l mat_id in
  let um = mat_block a bt rect_zero s in
  let li = mat_block mat_id rect_zero (rect_neg l) mat_id in
  let ui = mat_block ai (rect_neg (mat_rect_mul (mat_transpose si) (rect_mat_mul bt (mat_transpose ai)))) rect_zero si in
  mat_block_lu a ai bt c d;
  mat_block_lower_inverse #n1 #n2 l;
  mat_block_upper_inverse a ai bt s si;
  mat_mul_inverse_cancel ui li lm um;
  mat_mul_inverse_cancel lm um ui li

let mat_block_inverse_l (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a ai: mat n1) (bt c: rect n2 n1) (d si: mat n2)
  : Lemma (requires mat_is_inverse a ai /\ mat_is_inverse (mat_block_schur ai bt c d) si)
          (ensures mat_mul #k (mat_block_inverse ai bt c si) (mat_block a bt c d) == mat_id)
          [SMTPat (mat_mul #k (mat_block_inverse ai bt c si) (mat_block a bt c d))] =
  mat_block_inverse_facts a ai bt c d si

let mat_block_inverse_r (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a ai: mat n1) (bt c: rect n2 n1) (d si: mat n2)
  : Lemma (requires mat_is_inverse a ai /\ mat_is_inverse (mat_block_schur ai bt c d) si)
          (ensures mat_mul #k (mat_block a bt c d) (mat_block_inverse ai bt c si) == mat_id)
          [SMTPat (mat_mul #k (mat_block a bt c d) (mat_block_inverse ai bt c si))] =
  mat_block_inverse_facts a ai bt c d si
