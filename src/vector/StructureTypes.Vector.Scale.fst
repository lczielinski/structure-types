module StructureTypes.Vector.Scale

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add

let rec vec_scalar_mul_neg_r (#n: nat) (v: vec n) (a: num)
  : Lemma (vec_scalar_mul v (scalar_neg a) == vec_neg (vec_scalar_mul v a))
          [SMTPat (vec_scalar_mul v (scalar_neg a))] =
  match v with
  | VNil -> ()
  | VCons _ v' -> vec_scalar_mul_neg_r v' a

let rec vec_scalar_mul_neg_l (#n: nat) (v: vec n) (a: num)
  : Lemma (vec_scalar_mul (vec_neg v) a == vec_neg (vec_scalar_mul v a)) =
  match v with
  | VNil -> ()
  | VCons x v' -> vec_scalar_mul_neg_l v' a; scalar_mul_neg_l x a

let rec vec_scalar_mul_assoc (#n: nat) (v: vec n) (a1 a2: num)
  : Lemma (vec_scalar_mul (vec_scalar_mul v a1) a2 == vec_scalar_mul v (scalar_mul a1 a2)) =
  match v with
  | VNil -> ()
  | VCons x v' -> vec_scalar_mul_assoc v' a1 a2; scalar_mul_assoc x a1 a2

let rec vec_scalar_mul_add_l (#n: nat) (v1 v2: vec n) (a: num)
  : Lemma (vec_scalar_mul (vec_add v1 v2) a == vec_add (vec_scalar_mul v1 a) (vec_scalar_mul v2 a))
          [SMTPat (vec_scalar_mul (vec_add v1 v2) a)] =
  match v1 with
  | VNil -> ()
  | VCons _ v1' -> let VCons _ v2' = v2 in vec_scalar_mul_add_l v1' v2' a

let rec vec_scalar_mul_add_r (#n: nat) (v: vec n) (a b: num)
  : Lemma (vec_scalar_mul v (scalar_add a b) == vec_add (vec_scalar_mul v a) (vec_scalar_mul v b)) =
  match v with
  | VNil -> ()
  | VCons x v' -> vec_scalar_mul_add_r v' a b; scalar_mul_add_r x a b

let rec vec_scalar_mul_div_comm (#n: nat) (v: vec n) (a: num) (l: num{scalar_is_nnz l})
  : Lemma (vec_scalar_mul v (scalar_div a l) == vec_scalar_mul (vec_scalar_div v l) a) =
  match v with
  | VNil -> ()
  | VCons x v' -> vec_scalar_mul_div_comm v' a l; scalar_mul_div_comm x a l

let rec vec_scalar_mul_div_cancel (#n: nat) (v: vec n) (a: num{scalar_is_nnz a})
  : Lemma (vec_scalar_div (vec_scalar_mul v a) a == v) =
  match v with
  | VNil -> ()
  | VCons x v' ->
    vec_scalar_mul_div_cancel v' a;
    scalar_mul_cancel_r (scalar_div (scalar_mul x a) a) x a

let rec vec_scalar_div_assoc (#n: nat) (v: vec n) (a1: num{scalar_is_nnz a1}) (a2: num{scalar_is_nnz a2})
  : Lemma (vec_scalar_div (vec_scalar_div v a1) a2 == vec_scalar_div v (scalar_mul a1 a2))
          [SMTPat (vec_scalar_div (vec_scalar_div v a1) a2)] =
  match v with
  | VNil -> ()
  | VCons _ v' -> vec_scalar_div_assoc v' a1 a2

let rec vec_scalar_mul_recip (#n: nat) (v: vec n) (a: num{scalar_is_nnz a})
  : Lemma (vec_scalar_mul v (scalar_div scalar_one a) == vec_scalar_div v a)
          [SMTPat (vec_scalar_mul v (scalar_div scalar_one a))] =
  match v with
  | VNil -> ()
  | VCons x v' -> vec_scalar_mul_recip v' a; scalar_mul_div_comm x scalar_one a

let rec vec_scalar_div_neg_l (#n: nat) (v: vec n) (a: num{scalar_is_nnz a})
  : Lemma (vec_scalar_div (vec_neg v) a == vec_neg (vec_scalar_div v a))
          [SMTPat (vec_scalar_div (vec_neg v) a)] =
  match v with
  | VNil -> ()
  | VCons x v' ->
    vec_scalar_div_neg_l v' a;
    scalar_mul_neg_l (scalar_div x a) a;
    scalar_mul_cancel_r (scalar_div (scalar_neg x) a) (scalar_neg (scalar_div x a)) a
