module StructureTypes.Matrix.Add

open StructureTypes.Scalar
open StructureTypes.Vector.Add
open StructureTypes.Matrix

let rec mat_add_comm (#n #k: nat) (m1 m2: gmat n k) : Lemma (mat_add m1 m2 == mat_add m2 m1) =
  match m1 with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a1 b1 c1 m1' ->
    let MCons a2 b2 c2 m2' = m2 in
    mat_add_comm m1' m2';
    scalar_add_comm a1 a2;
    vec_add_comm b1 b2;
    vec_add_comm c1 c2

let rec mat_add_sub_cancel (#n #k: nat) (m1 m2: gmat n k)
  : Lemma (mat_add m2 (mat_sub m1 m2) == m1) [SMTPat (mat_add m2 (mat_sub m1 m2))] =
  match m1 with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a1 b1 c1 m1' ->
    let MCons a2 b2 c2 m2' = m2 in
    mat_add_sub_cancel m1' m2';
    scalar_add_comm a1 (scalar_neg a2);
    scalar_add_assoc a2 (scalar_neg a2) a1;
    vec_add_sub_cancel b1 b2;
    vec_add_sub_cancel c1 c2

let rec mat_neg_involutive (#n #k: nat) (m: gmat n k)
  : Lemma (mat_neg (mat_neg m) == m) [SMTPat (mat_neg (mat_neg m))] =
  match m with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons _ _ _ m' -> mat_neg_involutive m'

let rec mat_add_assoc (#n #k: nat) (m1 m2 m3: gmat n k)
  : Lemma (mat_add (mat_add m1 m2) m3 == mat_add m1 (mat_add m2 m3)) =
  match m1 with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a1 b1 c1 m1' ->
    let MCons a2 b2 c2 m2' = m2 in
    let MCons a3 b3 c3 m3' = m3 in
    mat_add_assoc m1' m2' m3';
    scalar_add_assoc a1 a2 a3;
    vec_add_assoc b1 b2 b3;
    vec_add_assoc c1 c2 c3

let rec mat_neg_add (#n #k: nat) (m1 m2: gmat n k)
  : Lemma (mat_neg (mat_add m1 m2) == mat_add (mat_neg m1) (mat_neg m2)) =
  match m1 with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons _ _ _ m1' -> let MCons _ _ _ m2' = m2 in mat_neg_add m1' m2'

let rec mat_neg_zero (#n #k: nat) : Lemma (mat_neg (mat_zero #n #k) == mat_zero) =
  if n = 0 || k = 0 then () else mat_neg_zero #(n - 1) #(k - 1)
