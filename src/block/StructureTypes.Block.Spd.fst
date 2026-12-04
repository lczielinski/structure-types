module StructureTypes.Block.Spd

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Dot
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Mul
open StructureTypes.Matrix.Transpose
open StructureTypes.Block
open StructureTypes.Block.Apply
open StructureTypes.Block.Schur
open StructureTypes.Block.Props
open StructureTypes.Props.Symmetric
open StructureTypes.Props.Spd

let spd_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (requires spd #k (mat_block a b c d)) (ensures spd a /\ spd d /\ b == mat_transpose c)
          [SMTPat (spd #k (mat_block a b c d))] =
  let m : mat k = mat_block a b c d in
  spd_symmetric m;
  symmetric_mat_block #n1 #n2 #k a b c d;
  let top (x: cvec n1) : Lemma (requires ~(vec_is_zero x)) (ensures scalar_is_pos (quad a x)) =
    vec_is_zero_append x (vec_zero #n2);
    spd_at m (vec_append x (vec_zero #n2));
    mat_vec_mul_block #n1 #n2 #k a b c d x vec_zero;
    vec_dot_append x (vec_zero #n2) (mat_vec_mul a x) (mat_vec_mul c x)
  in
  let bot (y: cvec n2) : Lemma (requires ~(vec_is_zero y)) (ensures scalar_is_pos (quad d y)) =
    vec_is_zero_append (vec_zero #n1) y;
    spd_at m (vec_append (vec_zero #n1) y);
    mat_vec_mul_block #n1 #n2 #k a b c d vec_zero y;
    vec_dot_append (vec_zero #n1) y (mat_vec_mul b y) (mat_vec_mul d y)
  in
  FStar.Classical.forall_intro (FStar.Classical.move_requires top);
  FStar.Classical.forall_intro (FStar.Classical.move_requires bot);
  spd_intro a;
  spd_intro d

let spd_mat_block_schur (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a ai: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (requires spd #k (mat_block a b c d) /\ mat_is_inverse a ai)
          (ensures spd (mat_block_schur ai b c d))
          [SMTPat (spd (mat_block_schur ai b c d)); SMTPat (spd #k (mat_block a b c d))] =
  let m : mat k = mat_block a b c d in
  let s = mat_block_schur ai b c d in
  spd_mat_block #n1 #n2 #k a b c d;
  symmetric_inverse a ai;
  let q (y: cvec n2) : cvec n2 = mat_vec_mul c (mat_vec_mul ai (mat_vec_mul b y)) in
  let ct (x: cvec n2) : Lemma (vec_mat_mul x c == mat_vec_mul b x) =
    vec_mat_mul_mat_transpose x b
  in
  let sym (x y: cvec n2) : Lemma (vec_dot x (mat_vec_mul s y) == vec_dot y (mat_vec_mul s x)) =
    vec_dot_add_r x (mat_vec_mul d y) (vec_neg (q y));
    vec_dot_add_r y (mat_vec_mul d x) (vec_neg (q x));
    symmetric_vec_dot d x y;
    vec_dot_vec_mat_mul_l x c (mat_vec_mul ai (mat_vec_mul b y));
    vec_dot_vec_mat_mul_l y c (mat_vec_mul ai (mat_vec_mul b x));
    ct x;
    ct y;
    symmetric_vec_dot ai (mat_vec_mul b x) (mat_vec_mul b y)
  in
  let pos (y: cvec n2) : Lemma (requires ~(vec_is_zero y)) (ensures scalar_is_pos (quad s y)) =
    let w = mat_vec_mul b y in
    let x = vec_neg (mat_vec_mul ai w) in
    vec_is_zero_append x y;
    spd_at m (vec_append x y);
    mat_vec_mul_block #n1 #n2 #k a b c d x y;
    mat_vec_mul_assoc a ai w;
    vec_add_comm (vec_neg (q y)) (mat_vec_mul d y);
    vec_dot_append x y (vec_zero #n1) (mat_vec_mul s y)
  in
  FStar.Classical.forall_intro_2 sym;
  symmetric_intro s;
  FStar.Classical.forall_intro (FStar.Classical.move_requires pos);
  spd_intro s
