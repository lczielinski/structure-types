module SpdInv

open StructureTypes.All
open Cholesky
open LDLT
open TriInv

let rec spd_inv_schur (#n: nat) (m: mat n{spd m})
  : r: mat n{mat_is_inverse m r} =
  if n = 0 then MNil
  else if n = 1 then
    let MCons a _ _ _ = m in
    MCons (scalar_div scalar_one a) VNil VNil MNil
  else
    let n1 = n / 2 in
    let n2 = n - n1 in
    let (|a, bt, c, d|) = mat_split n1 #n2 m in
    let ai = spd_inv_schur a in
    let si = spd_inv_schur (mat_block_schur ai bt c d) in
    mat_block_inverse ai bt c si

let spd_inv_cholesky (#n: nat) (m: mat n{spd m})
  : r: mat n{mat_is_inverse m r} =
  let l = cholesky m in
  let li = lower_inv l in
  mat_mul (mat_transpose li) li

let spd_inv_ldlt (#n: nat) (m: mat n{spd m})
  : r: mat n{mat_is_inverse m r} =
  let (|l, dg|) = ldlt m in
  let li = tri_inv l in
  let di = lower_inv dg in
  mat_mul (mat_mul (mat_transpose li) di) li
