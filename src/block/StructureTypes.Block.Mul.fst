module StructureTypes.Block.Mul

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

let mat_mul_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a1: mat n1) (bt1 c1: rect n2 n1) (d1: mat n2) (a2: mat n1) (bt2 c2: rect n2 n1) (d2: mat n2)
  : Lemma (mat_mul #k (mat_block a1 bt1 c1 d1) (mat_block a2 bt2 c2 d2)
           == mat_block (mat_add (mat_mul a1 a2) (rect_rect_mul bt1 c2))
                        (rect_add (rect_mat_mul bt2 (mat_transpose a1)) (mat_rect_mul (mat_transpose d2) bt1))
                        (rect_add (rect_mat_mul c1 a2) (mat_rect_mul d1 c2))
                        (mat_add (rect_outer c1 bt2) (mat_mul d1 d2)))
          [SMTPat (mat_mul #k (mat_block a1 bt1 c1 d1) (mat_block a2 bt2 c2 d2))] =
  let m1 : mat k = mat_block a1 bt1 c1 d1 in
  let m2 : mat k = mat_block a2 bt2 c2 d2 in
  let p = mat_add (mat_mul a1 a2) (rect_rect_mul bt1 c2) in
  let q = rect_add (rect_mat_mul bt2 (mat_transpose a1)) (mat_rect_mul (mat_transpose d2) bt1) in
  let r = rect_add (rect_mat_mul c1 a2) (mat_rect_mul d1 c2) in
  let s = mat_add (rect_outer c1 bt2) (mat_mul d1 d2) in
  let m : mat k = mat_block p q r s in
  let aux (v: cvec k) : Lemma (mat_vec_mul (mat_mul m1 m2) v == mat_vec_mul m v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let b2y = vec_rect_mul y bt2 in
    let c2x = rect_vec_mul c2 x in
    let u = vec_add (mat_vec_mul a2 x) b2y in
    let w = vec_add c2x (mat_vec_mul d2 y) in
    mat_vec_mul_assoc m1 m2 v;
    mat_vec_mul_block #n1 #n2 #k a2 bt2 c2 d2 x y;
    mat_vec_mul_block #n1 #n2 #k a1 bt1 c1 d1 u w;
    mat_vec_mul_block #n1 #n2 #k p q r s x y;
    mat_vec_mul_add_r a1 (mat_vec_mul a2 x) b2y;
    vec_rect_mul_add_l c2x (mat_vec_mul d2 y) bt1;
    rect_vec_mul_add_r c1 (mat_vec_mul a2 x) b2y;
    mat_vec_mul_add_r d1 c2x (mat_vec_mul d2 y);
    mat_vec_mul_add_l (mat_mul a1 a2) (rect_rect_mul bt1 c2) x;
    mat_vec_mul_assoc a1 a2 x;
    mat_vec_mul_rect_rect_mul bt1 c2 x;
    vec_rect_mul_add_r y (rect_mat_mul bt2 (mat_transpose a1)) (mat_rect_mul (mat_transpose d2) bt1);
    vec_rect_mul_rect_mat_mul y bt2 (mat_transpose a1);
    vec_mat_mul_mat_transpose b2y a1;
    vec_rect_mul_mat_rect_mul y (mat_transpose d2) bt1;
    vec_mat_mul_mat_transpose y d2;
    rect_vec_mul_add_l (rect_mat_mul c1 a2) (mat_rect_mul d1 c2) x;
    rect_vec_mul_rect_mat_mul c1 a2 x;
    rect_vec_mul_mat_rect_mul d1 c2 x;
    mat_vec_mul_add_l (rect_outer c1 bt2) (mat_mul d1 d2) y;
    mat_vec_mul_rect_outer c1 bt2 y;
    mat_vec_mul_assoc d1 d2 y;
    vec_add_middle_swap (mat_vec_mul a1 (mat_vec_mul a2 x)) (mat_vec_mul a1 b2y)
                        (vec_rect_mul c2x bt1) (vec_rect_mul (mat_vec_mul d2 y) bt1);
    vec_add_middle_swap (rect_vec_mul c1 (mat_vec_mul a2 x)) (rect_vec_mul c1 b2y)
                        (mat_vec_mul d1 c2x) (mat_vec_mul d1 (mat_vec_mul d2 y))
  in
  FStar.Classical.forall_intro aux;
  mat_ext (mat_mul m1 m2) m
