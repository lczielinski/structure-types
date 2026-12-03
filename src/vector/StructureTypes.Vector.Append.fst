module StructureTypes.Vector.Append

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector

let rec vec_split (n1: nat) (#n2: nat) (v: vec (n1 + n2)) : x: vec n1 & y: vec n2{vec_append x y == v} =
  if n1 = 0 then (|VNil, v|)
  else
    let VCons h v' = v in
    let (|x, y|) = vec_split (n1 - 1) v' in
    (|VCons h x, y|)

let rec vec_append_inj (#n1 #n2: nat) (v1 w1: vec n1) (v2 w2: vec n2)
  : Lemma (requires vec_append v1 v2 == vec_append w1 w2) (ensures v1 == w1 /\ v2 == w2)
          [SMTPat (vec_append v1 v2); SMTPat (vec_append w1 w2)] =
  match v1 with
  | VNil -> ()
  | VCons _ v1' -> let VCons _ w1' = w1 in vec_append_inj v1' w1' v2 w2

let rec vec_zero_append (#n1 #n2: nat)
  : Lemma (vec_append (vec_zero #n1) (vec_zero #n2) == vec_zero)
          [SMTPat (vec_append (vec_zero #n1) (vec_zero #n2))] =
  if n1 = 0 then () else vec_zero_append #(n1 - 1) #n2

let rec vec_add_append (#n1 #n2: nat) (v1 w1: vec n1) (v2 w2: vec n2)
  : Lemma (vec_add (vec_append v1 v2) (vec_append w1 w2) == vec_append (vec_add v1 w1) (vec_add v2 w2))
          [SMTPat (vec_add (vec_append v1 v2) (vec_append w1 w2))] =
  match v1 with
  | VNil -> ()
  | VCons _ v1' -> let VCons _ w1' = w1 in vec_add_append v1' w1' v2 w2

let rec vec_neg_append (#n1 #n2: nat) (v1: vec n1) (v2: vec n2)
  : Lemma (vec_neg (vec_append v1 v2) == vec_append (vec_neg v1) (vec_neg v2))
          [SMTPat (vec_neg (vec_append v1 v2))] =
  match v1 with
  | VNil -> ()
  | VCons _ v1' -> vec_neg_append v1' v2

let rec vec_scalar_mul_append (#n1 #n2: nat) (v1: vec n1) (v2: vec n2) (a: num)
  : Lemma (vec_scalar_mul (vec_append v1 v2) a == vec_append (vec_scalar_mul v1 a) (vec_scalar_mul v2 a))
          [SMTPat (vec_scalar_mul (vec_append v1 v2) a)] =
  match v1 with
  | VNil -> ()
  | VCons _ v1' -> vec_scalar_mul_append v1' v2 a

let rec vec_scalar_div_append (#n1 #n2: nat) (v1: vec n1) (v2: vec n2) (a: num{scalar_is_nnz a})
  : Lemma (vec_scalar_div (vec_append v1 v2) a == vec_append (vec_scalar_div v1 a) (vec_scalar_div v2 a))
          [SMTPat (vec_scalar_div (vec_append v1 v2) a)] =
  match v1 with
  | VNil -> ()
  | VCons _ v1' -> vec_scalar_div_append v1' v2 a

let rec vec_dot_append (#n1 #n2: nat) (r1: rvec n1) (r2: rvec n2) (c1: cvec n1) (c2: cvec n2)
  : Lemma (vec_dot (vec_append r1 r2) (vec_append c1 c2) == scalar_add (vec_dot r1 c1) (vec_dot r2 c2))
          [SMTPat (vec_dot (vec_append r1 r2) (vec_append c1 c2))] =
  match r1 with
  | VNil -> ()
  | VCons x r1' ->
    let VCons y c1' = c1 in
    vec_dot_append r1' r2 c1' c2;
    scalar_add_assoc (scalar_mul x y) (vec_dot r1' c1') (vec_dot r2 c2)

let vec_is_zero_append (#n1 #n2: nat) (v: vec n1) (w: vec n2)
  : Lemma (vec_is_zero (vec_append v w) <==> vec_is_zero v /\ vec_is_zero w) =
  vec_zero_append #n1 #n2;
  FStar.Classical.move_requires (vec_append_inj v vec_zero w) vec_zero
