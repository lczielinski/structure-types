module StructureTypes.Block.Transpose

open StructureTypes.Vector
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Transpose
open StructureTypes.Block
open StructureTypes.Block.Apply

let mat_transpose_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (mat_transpose #k #k (mat_block a b c d)
           == mat_block (mat_transpose a) (mat_transpose c) (mat_transpose b) (mat_transpose d))
          [SMTPat (mat_transpose #k #k (mat_block a b c d))] =
  let m : mat k = mat_block a b c d in
  let t : mat k = mat_block (mat_transpose a) (mat_transpose c) (mat_transpose b) (mat_transpose d) in
  let aux (v: cvec k) : Lemma (mat_vec_mul (mat_transpose m) v == mat_vec_mul t v) =
    let (|x, y|) = vec_split n1 #n2 v in
    vec_mat_mul_mat_transpose v (mat_transpose m);
    vec_mat_mul_mat_transpose x (mat_transpose a);
    vec_mat_mul_mat_transpose y (mat_transpose c);
    vec_mat_mul_mat_transpose x (mat_transpose b);
    vec_mat_mul_mat_transpose y (mat_transpose d)
  in
  FStar.Classical.forall_intro aux;
  mat_ext (mat_transpose m) t
