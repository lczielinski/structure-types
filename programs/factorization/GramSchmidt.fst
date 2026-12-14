module GramSchmidt

open StructureTypes.All

let rec gram_schmidt (#n #k: nat) (m: gmat n k{lin_indep m})
                                 (* span(q) subset span(m) *)
  : q: gmat n k{orthonormal q /\ (forall (w: cvec n). ortho m w ==> ortho q w)} &
    r: mat k{upper r /\ pos_diag r /\ mat_mul q r == m} = (* span(m) subset span(q) *)
  if k = 0 then (|m, mat_id|)
  else
    let (|v, m'|) = mat_col_split #n #(k - 1) m in
    let q1 = vec_normalize v in
    let (|q, r|) = gram_schmidt (mat_reject m' q1) in
    (|mat_col_cons q1 q, MCons (vec_norm v) (vec_mat_mul q1 m') vec_zero r|)
