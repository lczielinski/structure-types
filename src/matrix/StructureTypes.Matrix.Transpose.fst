module StructureTypes.Matrix.Transpose

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Dot
open StructureTypes.Matrix

let rec mat_transpose_involutive (#n: nat) (m: mat n)
  : Lemma (mat_transpose (mat_transpose m) == m) [SMTPat (mat_transpose (mat_transpose m))] =
  match m with
  | MNil -> ()
  | MCons _ _ _ m' -> mat_transpose_involutive m'

let rec mat_transpose_add (#n: nat) (m1 m2: mat n)
  : Lemma (mat_transpose (mat_add m1 m2) == mat_add (mat_transpose m1) (mat_transpose m2)) =
  match m1 with
  | MNil -> ()
  | MCons _ _ _ m1' -> let MCons _ _ _ m2' = m2 in mat_transpose_add m1' m2'

let rec mat_transpose_neg (#n: nat) (m: mat n)
  : Lemma (mat_transpose (mat_neg m) == mat_neg (mat_transpose m)) =
  match m with
  | MNil -> ()
  | MCons _ _ _ m' -> mat_transpose_neg m'

let rec mat_transpose_vec_outer (#n: nat) (c: cvec n) (r: rvec n)
  : Lemma (mat_transpose (vec_outer c r) == vec_outer r c) =
  match c with
  | VNil -> ()
  | VCons x c' -> let VCons y r' = r in mat_transpose_vec_outer c' r'; scalar_mul_comm x y

let rec vec_mat_mul_mat_transpose (#n: nat) (v: rvec n) (m: mat n)
  : Lemma (vec_mat_mul v (mat_transpose m) == mat_vec_mul m v) =
  match m with
  | MNil -> ()
  | MCons a b _ m' ->
    let VCons x v' = v in
    vec_mat_mul_mat_transpose v' m';
    scalar_mul_comm x a;
    vec_dot_comm v' b

let rec mat_transpose_mat_id (#n: nat)
  : Lemma (mat_transpose (mat_id #n) == mat_id) [SMTPat (mat_transpose (mat_id #n))] =
  if n = 0 then () else mat_transpose_mat_id #(n - 1)

let rec mat_transpose_mat_mul (#n: nat) (m1 m2: mat n)
  : Lemma (mat_transpose (mat_mul m1 m2) == mat_mul (mat_transpose m2) (mat_transpose m1)) =
  match m1 with
  | MNil -> ()
  | MCons a1 b1 c1 m1' ->
    let MCons a2 b2 c2 m2' = m2 in
    mat_transpose_mat_mul m1' m2';
    scalar_mul_comm a1 a2;
    vec_dot_comm b1 c2;
    vec_mat_mul_mat_transpose c2 m1';
    vec_mat_mul_mat_transpose b1 (mat_transpose m2');
    mat_transpose_add (vec_outer c1 b2) (mat_mul m1' m2');
    mat_transpose_vec_outer c1 b2

let mat_mul_mat_transpose_id (#n: nat) (a b: mat n)
  : Lemma (requires mat_mul a b == mat_id) (ensures mat_mul (mat_transpose b) (mat_transpose a) == mat_id)
          [SMTPat (mat_mul (mat_transpose b) (mat_transpose a))] =
  mat_transpose_mat_mul a b
