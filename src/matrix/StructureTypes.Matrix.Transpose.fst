module StructureTypes.Matrix.Transpose

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Dot
open StructureTypes.Matrix

let rec mat_transpose_involutive (#n #k: nat) (m: gmat n k)
  : Lemma (mat_transpose (mat_transpose m) == m) [SMTPat (mat_transpose (mat_transpose m))] =
  match m with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons _ _ _ m' -> mat_transpose_involutive m'

let rec mat_transpose_add (#n #k: nat) (m1 m2: gmat n k)
  : Lemma (mat_transpose (mat_add m1 m2) == mat_add (mat_transpose m1) (mat_transpose m2)) =
  match m1 with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons _ _ _ m1' -> let MCons _ _ _ m2' = m2 in mat_transpose_add m1' m2'

let rec mat_transpose_neg (#n #k: nat) (m: gmat n k)
  : Lemma (mat_transpose (mat_neg m) == mat_neg (mat_transpose m)) =
  match m with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons _ _ _ m' -> mat_transpose_neg m'

let rec mat_transpose_vec_outer (#n #k: nat) (c: cvec n) (r: rvec k)
  : Lemma (mat_transpose (vec_outer c r) == vec_outer r c) =
  match c with
  | VNil -> ()
  | VCons x c' ->
    match r with
    | VNil -> ()
    | VCons y r' -> mat_transpose_vec_outer c' r'; scalar_mul_comm x y

let rec vec_mat_mul_mat_transpose (#n #k: nat) (v: rvec k) (m: gmat n k)
  : Lemma (vec_mat_mul v (mat_transpose m) == mat_vec_mul m v) =
  match m with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a b _ m' ->
    let VCons x v' = v in
    vec_mat_mul_mat_transpose v' m';
    scalar_mul_comm x a;
    vec_dot_comm v' b

let rec mat_transpose_zero (#n #k: nat)
  : Lemma (mat_transpose (mat_zero #n #k) == mat_zero) =
  if n = 0 || k = 0 then () else mat_transpose_zero #(n - 1) #(k - 1)

let rec mat_transpose_mat_id (#n: nat)
  : Lemma (mat_transpose (mat_id #n) == mat_id) [SMTPat (mat_transpose (mat_id #n))] =
  if n = 0 then () else mat_transpose_mat_id #(n - 1)

let rec mat_transpose_mat_mul (#n #k #j: nat) (m1: gmat n k) (m2: gmat k j)
  : Lemma (mat_transpose (mat_mul m1 m2) == mat_mul (mat_transpose m2) (mat_transpose m1)) =
  match m1 with
  | MNoRows -> ()
  | MNoCols -> mat_transpose_zero #n #j
  | MCons a1 b1 c1 m1' ->
    match m2 with
    | MNoCols -> ()
    | MCons a2 b2 c2 m2' ->
      mat_transpose_mat_mul m1' m2';
      scalar_mul_comm a1 a2;
      vec_dot_comm b1 c2;
      vec_mat_mul_mat_transpose c2 m1';
      vec_mat_mul_mat_transpose b1 (mat_transpose m2');
      mat_transpose_add (vec_outer c1 b2) (mat_mul m1' m2');
      mat_transpose_vec_outer c1 b2

let mat_mul_mat_transpose_id (#n #k: nat) (a: gmat n k) (b: gmat k n)
  : Lemma (requires mat_mul a b == mat_id) (ensures mat_mul (mat_transpose b) (mat_transpose a) == mat_id)
          [SMTPat (mat_mul (mat_transpose b) (mat_transpose a))] =
  mat_transpose_mat_mul a b
