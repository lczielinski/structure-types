module StructureTypes.Vector

open StructureTypes.Scalar

noeq type vec : nat -> Type =
  | VNil : vec 0
  | VCons : #n: nat -> num -> vec n -> vec (n + 1)

let rvec (n: nat) : Type = vec n
let cvec (n: nat) : Type = vec n

let rec vec_zero (#n: nat) : vec n =
  if n = 0 then VNil else VCons scalar_zero (vec_zero #(n - 1))

let vec_is_zero (#n: nat) (v: vec n) : prop = v == vec_zero #n

(* entries k, k+1, ... of v are zero *)
let rec vec_is_zero_from (#n: nat) (k: nat) (v: vec n) : prop =
  if k = 0 then vec_is_zero v
  else match v with
    | VNil -> True
    | VCons _ v' -> vec_is_zero_from (k - 1) v'

val vec_add (#n: nat) (v1 v2: vec n) : v3: vec n
  {(vec_is_zero v1 ==> v3 == v2) /\ (vec_is_zero v2 ==> v3 == v1)}

val vec_neg (#n: nat) (v1: vec n) : v2: vec n {vec_is_zero v1 ==> vec_is_zero v2}

let vec_sub (#n: nat) (v1 v2: vec n) : vec n = vec_add v1 (vec_neg v2)

val vec_scalar_mul (#n: nat) (v1: vec n) (a: num) : v2: vec n
  {(scalar_is_one a ==> v2 == v1) /\ (vec_is_zero v1 ==> vec_is_zero v2) /\ (scalar_is_zero a ==> vec_is_zero v2)}

val vec_scalar_div (#n: nat) (v1: vec n) (a: num{scalar_is_nnz a}) : v2: vec n
  {vec_scalar_mul v2 a == v1}

val vec_dot (#n: nat) (r: rvec n) (c: cvec n) : a: num
  {(vec_is_zero r \/ vec_is_zero c) ==> scalar_is_zero a}

val vec_append (#n1 #n2: nat) (v: vec n1) (w: vec n2) : vec (n1 + n2)

val vec_add_cons (#n: nat) (#k: pos{k == n + 1}) (x: num) (v: vec n) (y: num) (w: vec n)
  : Lemma (vec_add #k (VCons x v) (VCons y w) == VCons (scalar_add x y) (vec_add v w))
          [SMTPat (vec_add #k (VCons x v) (VCons y w))]

val vec_neg_cons (#n: nat) (#k: pos{k == n + 1}) (x: num) (v: vec n)
  : Lemma (vec_neg #k (VCons x v) == VCons (scalar_neg x) (vec_neg v))
          [SMTPat (vec_neg #k (VCons x v))]

val vec_scalar_mul_cons (#n: nat) (#k: pos{k == n + 1}) (x: num) (v: vec n) (a: num)
  : Lemma (vec_scalar_mul #k (VCons x v) a == VCons (scalar_mul x a) (vec_scalar_mul v a))
          [SMTPat (vec_scalar_mul #k (VCons x v) a)]

val vec_scalar_div_cons (#n: nat) (#k: pos{k == n + 1}) (x: num) (v: vec n) (a: num{scalar_is_nnz a})
  : Lemma (vec_scalar_div #k (VCons x v) a == VCons (scalar_div x a) (vec_scalar_div v a))
          [SMTPat (vec_scalar_div #k (VCons x v) a)]

val vec_dot_cons (#n: nat) (#k: pos{k == n + 1}) (x: num) (r: rvec n) (y: num) (c: cvec n)
  : Lemma (vec_dot #k (VCons x r) (VCons y c) == scalar_add (scalar_mul x y) (vec_dot r c))
          [SMTPat (vec_dot #k (VCons x r) (VCons y c))]

val vec_append_nil (#n2: nat) (v: vec 0) (w: vec n2)
  : Lemma (vec_append v w == w) [SMTPat (vec_append #0 #n2 v w)]

val vec_append_cons (#n1 #n2: nat) (#k: pos{k == n1 + 1}) (x: num) (v: vec n1) (w: vec n2)
  : Lemma (vec_append #k #n2 (VCons x v) w == VCons x (vec_append v w))
          [SMTPat (vec_append #k #n2 (VCons x v) w)]
