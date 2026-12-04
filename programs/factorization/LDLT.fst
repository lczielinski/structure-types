module LDLT

open StructureTypes.All

let rec ldlt (#n: nat) (m: mat n{spd m})
  : l: mat n{unit_lower l /\ (forall (p: nat). lower_band p m ==> lower_band p l)} &
    dg: mat n{diagonal dg /\ pos_diag dg /\ mat_mul l (mat_mul dg (mat_transpose l)) == m} =
  match m with
  | MNoRows -> (|MNoRows, MNoRows|)
  | MCons a _ c _ ->
    let (|l, dg|) = ldlt (mat_schur m) in
    (|MCons scalar_one vec_zero (vec_scalar_div c a) l, MCons a vec_zero vec_zero dg|)
