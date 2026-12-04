module TriInv

open StructureTypes.All

(* triangular inverse function *)
let rec tri_inv (#n: nat) (l: mat n{lower l /\ nnz_diag l})
  : r: mat n{lower r /\ nnz_diag r /\ (unit_diag l ==> unit_diag r) /\ mat_is_inverse l r} =
  match l with
  | MNoRows -> MNoRows
  | MCons a _ c l' ->
    let r' = tri_inv l' in
    let c' = vec_scalar_div (vec_neg (mat_vec_mul r' c)) a in
    MCons (scalar_div scalar_one a) vec_zero c' r'
