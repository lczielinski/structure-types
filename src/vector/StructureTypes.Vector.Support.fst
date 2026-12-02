module StructureTypes.Vector.Support

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Scale

let rec vec_is_zero_vec_is_zero_from (#n: nat) (k: nat) (v: vec n)
  : Lemma (requires vec_is_zero v) (ensures vec_is_zero_from k v) [SMTPat (vec_is_zero_from k v)] =
  match v with
  | VNil -> ()
  | VCons _ v' -> if k = 0 then () else vec_is_zero_vec_is_zero_from (k - 1) v'

let rec vec_is_zero_from_len (#n: nat) (k: nat) (v: vec n)
  : Lemma (requires n <= k) (ensures vec_is_zero_from k v) [SMTPat (vec_is_zero_from k v)] =
  match v with
  | VNil -> ()
  | VCons _ v' -> vec_is_zero_from_len (k - 1) v'

let rec vec_is_zero_from_mono (#n: nat) (k j: nat) (v: vec n)
  : Lemma (requires vec_is_zero_from k v /\ k <= j) (ensures vec_is_zero_from j v)
          [SMTPat (vec_is_zero_from k v); SMTPat (vec_is_zero_from j v)] =
  match v with
  | VNil -> ()
  | VCons _ v' -> if k = 0 then () else vec_is_zero_from_mono (k - 1) (j - 1) v'

let rec vec_is_zero_from_add (#n: nat) (k: nat) (v1 v2: vec n)
  : Lemma (requires vec_is_zero_from k v1 /\ vec_is_zero_from k v2)
          (ensures vec_is_zero_from k (vec_add v1 v2))
          [SMTPat (vec_is_zero_from k (vec_add v1 v2))] =
  match v1 with
  | VNil -> ()
  | VCons _ v1' -> if k = 0 then () else let VCons _ v2' = v2 in vec_is_zero_from_add (k - 1) v1' v2'

let rec vec_is_zero_from_neg (#n: nat) (k: nat) (v: vec n)
  : Lemma (requires vec_is_zero_from k v) (ensures vec_is_zero_from k (vec_neg v))
          [SMTPat (vec_is_zero_from k (vec_neg v))] =
  match v with
  | VNil -> ()
  | VCons _ v' -> if k = 0 then () else vec_is_zero_from_neg (k - 1) v'

let rec vec_is_zero_from_scalar_mul (#n: nat) (k: nat) (v: vec n) (a: num)
  : Lemma (requires vec_is_zero_from k v) (ensures vec_is_zero_from k (vec_scalar_mul v a))
          [SMTPat (vec_is_zero_from k (vec_scalar_mul v a))] =
  match v with
  | VNil -> ()
  | VCons _ v' -> if k = 0 then () else vec_is_zero_from_scalar_mul (k - 1) v' a

let rec vec_is_zero_from_scalar_div (#n: nat) (k: nat) (v: vec n) (a: num{scalar_is_nnz a})
  : Lemma (requires vec_is_zero_from k v) (ensures vec_is_zero_from k (vec_scalar_div v a))
          [SMTPat (vec_is_zero_from k (vec_scalar_div v a))] =
  match v with
  | VNil -> ()
  | VCons _ v' ->
    if k = 0 then vec_scalar_mul_div_cancel v a
    else vec_is_zero_from_scalar_div (k - 1) v' a
