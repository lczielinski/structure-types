module LU

open StructureTypes.All

let rec lu (#n: nat) (m: mat n{row_sdd m \/ spd m})
  : l: mat n{unit_lower l /\ (forall (p: nat). lower_band p m ==> lower_band p l)} &
    u: mat n{upper u /\ nnz_diag u /\ (forall (q: nat). upper_band q m ==> upper_band q u) /\ mat_mul l u == m} =
  match m with
  | MNoRows -> (|MNoRows, MNoRows|)
  | MCons a b c _ ->
    let s = mat_schur m in
    let (|l, u|) = lu s in
    let lc = vec_scalar_div c a in
    let l' = MCons scalar_one vec_zero lc l in
    let u' = MCons a b vec_zero u in
    (|l', u'|)
