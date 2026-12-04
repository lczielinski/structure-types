module GramSchmidt

open StructureTypes.All

let rec gram_schmidt (#n #k: nat) (m: rect n k{lin_indep m})
                                 (* span(q) subset span(m) *)
  : q: rect n k{orthonormal q /\ (forall (w: cvec n). ortho m w ==> ortho q w)} &
    r: mat k{upper r /\ pos_diag r /\ rect_mat_mul q r == m} = (* span(m) subset span(q) *)
  match m with
  | RNil -> (|RNil, MNoRows|)
  | RCons v m' ->
    let q1 = vec_normalize v in
    let (|q, r|) = gram_schmidt (rect_reject m' q1) in
    (|RCons q1 q, MCons (vec_norm v) (vec_rect_mul q1 m') vec_zero r|)
