module StructureTypes.Block.Mul

open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Mul
open StructureTypes.Block
open StructureTypes.Block.Apply

let mat_mul_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a1: mat n1) (b1: gmat n1 n2) (c1: gmat n2 n1) (d1: mat n2)
    (a2: mat n1) (b2: gmat n1 n2) (c2: gmat n2 n1) (d2: mat n2)
  : Lemma (mat_mul #k #k #k (mat_block a1 b1 c1 d1) (mat_block a2 b2 c2 d2)
           == mat_block (mat_add (mat_mul a1 a2) (mat_mul b1 c2))
                        (mat_add (mat_mul a1 b2) (mat_mul b1 d2))
                        (mat_add (mat_mul c1 a2) (mat_mul d1 c2))
                        (mat_add (mat_mul c1 b2) (mat_mul d1 d2)))
          [SMTPat (mat_mul #k #k #k (mat_block a1 b1 c1 d1) (mat_block a2 b2 c2 d2))] =
  let m1 : mat k = mat_block a1 b1 c1 d1 in
  let m2 : mat k = mat_block a2 b2 c2 d2 in
  let m : mat k = mat_block (mat_add (mat_mul a1 a2) (mat_mul b1 c2)) (mat_add (mat_mul a1 b2) (mat_mul b1 d2))
                            (mat_add (mat_mul c1 a2) (mat_mul d1 c2)) (mat_add (mat_mul c1 b2) (mat_mul d1 d2)) in
  let aux (v: cvec k) : Lemma (mat_vec_mul (mat_mul m1 m2) v == mat_vec_mul m v) =
    let (|x, y|) = vec_split n1 #n2 v in
    let ax = mat_vec_mul a2 x in
    let by_ = mat_vec_mul b2 y in
    let cx = mat_vec_mul c2 x in
    let dy = mat_vec_mul d2 y in
    mat_vec_mul_assoc m1 m2 v;
    mat_vec_mul_block #n1 #n2 #k a2 b2 c2 d2 x y;
    mat_vec_mul_block #n1 #n2 #k a1 b1 c1 d1 (vec_add ax by_) (vec_add cx dy);
    mat_vec_mul_add_r a1 ax by_;
    mat_vec_mul_add_r b1 cx dy;
    mat_vec_mul_add_r c1 ax by_;
    mat_vec_mul_add_r d1 cx dy;
    mat_vec_mul_add_l (mat_mul a1 a2) (mat_mul b1 c2) x;
    mat_vec_mul_add_l (mat_mul a1 b2) (mat_mul b1 d2) y;
    mat_vec_mul_add_l (mat_mul c1 a2) (mat_mul d1 c2) x;
    mat_vec_mul_add_l (mat_mul c1 b2) (mat_mul d1 d2) y;
    mat_vec_mul_assoc a1 a2 x;
    mat_vec_mul_assoc b1 c2 x;
    mat_vec_mul_assoc a1 b2 y;
    mat_vec_mul_assoc b1 d2 y;
    mat_vec_mul_assoc c1 a2 x;
    mat_vec_mul_assoc d1 c2 x;
    mat_vec_mul_assoc c1 b2 y;
    mat_vec_mul_assoc d1 d2 y;
    vec_add_middle_swap (mat_vec_mul a1 ax) (mat_vec_mul a1 by_) (mat_vec_mul b1 cx) (mat_vec_mul b1 dy);
    vec_add_middle_swap (mat_vec_mul c1 ax) (mat_vec_mul c1 by_) (mat_vec_mul d1 cx) (mat_vec_mul d1 dy)
  in
  FStar.Classical.forall_intro aux;
  mat_ext (mat_mul m1 m2) m
