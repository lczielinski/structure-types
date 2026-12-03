module StructureTypes.Vector.Add

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector

let rec vec_add_comm (#n: nat) (v1 v2: vec n)
  : Lemma (vec_add v1 v2 == vec_add v2 v1) =
  match v1 with
  | VNil -> ()
  | VCons x v1' -> let VCons y v2' = v2 in vec_add_comm v1' v2'; scalar_add_comm x y

let rec vec_add_assoc (#n: nat) (v1 v2 v3: vec n)
  : Lemma (vec_add (vec_add v1 v2) v3 == vec_add v1 (vec_add v2 v3)) =
  match v1 with
  | VNil -> ()
  | VCons x v1' ->
    let VCons y v2' = v2 in
    let VCons z v3' = v3 in
    vec_add_assoc v1' v2' v3';
    scalar_add_assoc x y z

let rec vec_add_middle_swap (#n: nat) (a b c d: vec n)
  : Lemma (vec_add (vec_add a b) (vec_add c d) == vec_add (vec_add a c) (vec_add b d)) =
  match a with
  | VNil -> ()
  | VCons x a' ->
    let VCons y b' = b in
    let VCons z c' = c in
    let VCons w d' = d in
    vec_add_middle_swap a' b' c' d';
    scalar_add_middle_swap x y z w

let rec vec_add_inv_r (#n: nat) (v: vec n)
  : Lemma (vec_is_zero (vec_add v (vec_neg v))) [SMTPat (vec_add v (vec_neg v))] =
  match v with
  | VNil -> ()
  | VCons _ v' -> vec_add_inv_r v'

let rec vec_add_inv_l (#n: nat) (v: vec n)
  : Lemma (vec_is_zero (vec_add (vec_neg v) v)) [SMTPat (vec_add (vec_neg v) v)] =
  match v with
  | VNil -> ()
  | VCons _ v' -> vec_add_inv_l v'

(* too specific? *)

let rec vec_add_sub_cancel (#n: nat) (v1 v2: vec n)
  : Lemma (vec_add v2 (vec_add v1 (vec_neg v2)) == v1)
          [SMTPat (vec_add v2 (vec_add v1 (vec_neg v2)))] =
  match v1 with
  | VNil -> ()
  | VCons x v1' ->
    let VCons y v2' = v2 in
    vec_add_sub_cancel v1' v2';
    scalar_add_comm x (scalar_neg y);
    scalar_add_assoc y (scalar_neg y) x

let rec vec_sub_add_cancel (#n: nat) (v w: vec n)
  : Lemma (vec_add (vec_add v (vec_neg w)) w == v) [SMTPat (vec_add (vec_add v (vec_neg w)) w)] =
  match v with
  | VNil -> ()
  | VCons x v' ->
    let VCons y w' = w in
    vec_sub_add_cancel v' w';
    scalar_add_assoc x (scalar_neg y) y;
    scalar_add_comm (scalar_neg y) y

let rec vec_neg_involutive (#n: nat) (v: vec n)
  : Lemma (vec_neg (vec_neg v) == v) [SMTPat (vec_neg (vec_neg v))] =
  match v with
  | VNil -> ()
  | VCons _ v' -> vec_neg_involutive v'

let rec vec_neg_add (#n: nat) (v1 v2: vec n)
  : Lemma (vec_neg (vec_add v1 v2) == vec_add (vec_neg v1) (vec_neg v2))
          [SMTPat (vec_neg (vec_add v1 v2))] =
  match v1 with
  | VNil -> ()
  | VCons _ v1' -> let VCons _ v2' = v2 in vec_neg_add v1' v2'

let rec vec_neg_unique (#n: nat) (v w: vec n)
  : Lemma (requires vec_add v w == vec_zero) (ensures w == vec_neg v) =
  match v with
  | VNil -> ()
  | VCons x v' -> let VCons y w' = w in vec_neg_unique v' w'; scalar_neg_unique x y
