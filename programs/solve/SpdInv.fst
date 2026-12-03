module SpdInv

open StructureTypes.All

let rec spd_inv (#n: nat) (m: mat n{spd m})
  : r: mat n{mat_is_inverse m r} =
  if n = 0 then MNil
  else if n = 1 then
    let MCons a _ _ _ = m in
    MCons (scalar_div scalar_one a) VNil VNil MNil
  else
    let n1 = n / 2 in
    let n2 = n - n1 in
    let (|a, bt, c, d|) = mat_split n1 #n2 m in
    let ai = spd_inv a in
    let si = spd_inv (mat_block_schur ai bt c d) in
    mat_block_inverse ai bt c si
