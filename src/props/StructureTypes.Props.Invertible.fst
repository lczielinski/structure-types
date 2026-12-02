module StructureTypes.Props.Invertible

open StructureTypes.Vector
open StructureTypes.Matrix
open StructureTypes.Matrix.Mul
open StructureTypes.Matrix.Schur

let invertible #n m = exists (r: mat n). mat_is_inverse m r

let invertible_intro #n m r =
  FStar.Classical.exists_intro (fun (r': mat n) -> mat_is_inverse m r') r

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
