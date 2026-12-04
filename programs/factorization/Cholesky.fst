module Cholesky

open StructureTypes.All

let rec cholesky (#n: nat) (m: mat n{spd m})
  : l: mat n{lower l /\ pos_diag l /\ (forall (p: nat). lower_band p m ==> lower_band p l) /\
             mat_mul l (mat_transpose l) == m} =
  match m with
  | MNoRows -> MNoRows
  | MCons a _ c _ ->
    let l11 = scalar_sqrt a in
    let l21 = vec_scalar_div c l11 in
    let s = mat_schur m in
    let l = cholesky s in
    MCons l11 vec_zero l21 l
