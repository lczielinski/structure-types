module StructureTypes.Block.Spd

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Dot
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Mul
open StructureTypes.Rect
open StructureTypes.Rect.Apply
open StructureTypes.Block
open StructureTypes.Block.Apply
open StructureTypes.Block.Schur
open StructureTypes.Block.Props
open StructureTypes.Props.Symmetric
open StructureTypes.Props.Spd

let spd_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (requires spd #k (mat_block a bt c d)) (ensures spd a /\ spd d /\ bt == c)
          [SMTPat (spd #k (mat_block a bt c d))] =
  let m : mat k = mat_block a bt c d in
  spd_symmetric m;
  symmetric_mat_block #n1 #n2 #k a bt c d;
  let top (x: cvec n1) : Lemma (requires ~(vec_is_zero x)) (ensures scalar_is_pos (quad a x)) =
    vec_is_zero_append x (vec_zero #n2);
    spd_at m (vec_append x (vec_zero #n2));
    mat_vec_mul_block #n1 #n2 #k a bt c d x vec_zero;
    vec_dot_append x (vec_zero #n2) (mat_vec_mul a x) (rect_vec_mul c x)
  in
  let bot (y: cvec n2) : Lemma (requires ~(vec_is_zero y)) (ensures scalar_is_pos (quad d y)) =
    vec_is_zero_append (vec_zero #n1) y;
    spd_at m (vec_append (vec_zero #n1) y);
    mat_vec_mul_block #n1 #n2 #k a bt c d vec_zero y;
    vec_dot_append (vec_zero #n1) y (vec_rect_mul y bt) (mat_vec_mul d y)
  in
  FStar.Classical.forall_intro (FStar.Classical.move_requires top);
  FStar.Classical.forall_intro (FStar.Classical.move_requires bot);
  spd_intro a;
  spd_intro d

let spd_mat_block_schur (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a ai: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (requires spd #k (mat_block a bt c d) /\ mat_is_inverse a ai)
          (ensures spd (mat_block_schur ai bt c d))
          [SMTPat (spd (mat_block_schur ai bt c d)); SMTPat (spd #k (mat_block a bt c d))] =
  let m : mat k = mat_block a bt c d in
  let s = mat_block_schur ai bt c d in
  spd_mat_block #n1 #n2 #k a bt c d;
  symmetric_inverse a ai;
  let q (y: cvec n2) : cvec n2 = rect_vec_mul c (mat_vec_mul ai (vec_rect_mul y bt)) in
  let sym (x y: cvec n2) : Lemma (vec_dot x (mat_vec_mul s y) == vec_dot y (mat_vec_mul s x)) =
    vec_dot_add_r x (mat_vec_mul d y) (vec_neg (q y));
    vec_dot_add_r y (mat_vec_mul d x) (vec_neg (q x));
    symmetric_vec_dot d x y;
    vec_dot_rect_vec_mul x c (mat_vec_mul ai (vec_rect_mul y bt));
    vec_dot_rect_vec_mul y c (mat_vec_mul ai (vec_rect_mul x bt));
    symmetric_vec_dot ai (vec_rect_mul x bt) (vec_rect_mul y bt)
  in
  let pos (y: cvec n2) : Lemma (requires ~(vec_is_zero y)) (ensures scalar_is_pos (quad s y)) =
    let w = vec_rect_mul y bt in
    let x = vec_neg (mat_vec_mul ai w) in
    vec_is_zero_append x y;
    spd_at m (vec_append x y);
    mat_vec_mul_block #n1 #n2 #k a bt c d x y;
    mat_vec_mul_assoc a ai w;
    rect_vec_mul_neg_r c (mat_vec_mul ai w);
    vec_add_comm (vec_neg (q y)) (mat_vec_mul d y);
    vec_dot_append x y (vec_zero #n1) (mat_vec_mul s y)
  in
  FStar.Classical.forall_intro_2 sym;
  symmetric_intro s;
  FStar.Classical.forall_intro (FStar.Classical.move_requires pos);
  spd_intro s
