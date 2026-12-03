module StructureTypes.Props.Invertible

open StructureTypes.Vector
open StructureTypes.Matrix
open StructureTypes.Matrix.Mul
open StructureTypes.Matrix.Transpose
open StructureTypes.Matrix.Schur

let invertible #n m = exists (r: mat n). mat_is_inverse m r

let invertible_intro #n m r =
  FStar.Classical.exists_intro (fun (r': mat n) -> mat_is_inverse m r') r

let invertible_inverse #n m = ()

let invertible_mat_mul #n m1 m2 =
  let aux (r1 r2: mat n)
    : Lemma (requires mat_is_inverse m1 r1 /\ mat_is_inverse m2 r2) (ensures invertible (mat_mul m1 m2)) =
    mat_mul_inverse_cancel m1 m2 r2 r1;
    mat_mul_inverse_cancel r2 r1 m1 m2;
    invertible_intro (mat_mul m1 m2) (mat_mul r2 r1)
  in
  FStar.Classical.forall_intro_2 (FStar.Classical.move_requires_2 aux)

let invertible_mat_schur #n #k m =
  let MCons #j a b c d = m in
  let aux (r: mat n)
    : Lemma (requires mat_is_inverse m r) (ensures invertible #k (mat_schur m)) =
    let MCons alpha beta gamma delta = r in
    mat_schur_inverse #j #n a b c d alpha beta gamma delta;
    invertible_intro (mat_schur m) delta
  in
  FStar.Classical.forall_intro (FStar.Classical.move_requires aux)

let mat_vec_mul_cancel_l #n m x y =
  let aux (r: mat n) : Lemma (requires mat_is_inverse m r) (ensures x == y) =
    mat_vec_mul_assoc r m x;
    mat_vec_mul_assoc r m y
  in
  FStar.Classical.forall_intro (FStar.Classical.move_requires aux)

let mat_vec_mul_mat_mul_cancel_l #n m1 m2 x c =
  mat_vec_mul_assoc m1 m2 x;
  mat_vec_mul_cancel_l m1 (mat_vec_mul m2 x) c

let mat_is_inverse_mat_transpose #n a ai =
  mat_transpose_mat_mul ai a;
  mat_transpose_mat_mul a ai

let mat_is_inverse_mat_mul #n a ai b bi =
  mat_mul_inverse_cancel a b bi ai;
  mat_mul_inverse_cancel bi ai a b
