module StructureTypes.Props.Diag

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Matrix

let rec unit_diag (#n: nat) (m: mat n) : prop =
  match m with
  | MNil -> True
  | MCons a _ _ m' -> scalar_is_one a /\ unit_diag m'

let rec pos_diag (#n: nat) (m: mat n) : prop =
  match m with
  | MNil -> True
  | MCons a _ _ m' -> scalar_is_pos a /\ pos_diag m'

let rec nnz_diag (#n: nat) (m: mat n) : prop =
  match m with
  | MNil -> True
  | MCons a _ _ m' -> scalar_is_nnz a /\ nnz_diag m'

let rec unit_diag_pos_diag (#n: nat) (m: mat n)
  : Lemma (requires unit_diag m) (ensures pos_diag m) [SMTPat (pos_diag m)] =
  match m with
  | MNil -> ()
  | MCons _ _ _ m' -> unit_diag_pos_diag m'

let rec pos_diag_nnz_diag (#n: nat) (m: mat n)
  : Lemma (requires pos_diag m) (ensures nnz_diag m) [SMTPat (nnz_diag m)] =
  match m with
  | MNil -> ()
  | MCons _ _ _ m' -> pos_diag_nnz_diag m'

let nnz_diag_top_left_nnz (#n: pos) (m: mat n)
  : Lemma (requires nnz_diag m) (ensures top_left_nnz m) [SMTPat (top_left_nnz m)] = ()

let rec unit_diag_mat_id (#n: nat) : Lemma (unit_diag (mat_id #n)) [SMTPat (unit_diag (mat_id #n))] =
  if n = 0 then () else unit_diag_mat_id #(n - 1)

let rec unit_diag_mat_transpose (#n: nat) (m: mat n)
  : Lemma (requires unit_diag m) (ensures unit_diag (mat_transpose m)) [SMTPat (unit_diag (mat_transpose m))] =
  match m with
  | MNil -> ()
  | MCons _ _ _ m' -> unit_diag_mat_transpose m'

let rec pos_diag_mat_transpose (#n: nat) (m: mat n)
  : Lemma (requires pos_diag m) (ensures pos_diag (mat_transpose m)) [SMTPat (pos_diag (mat_transpose m))] =
  match m with
  | MNil -> ()
  | MCons _ _ _ m' -> pos_diag_mat_transpose m'

let rec nnz_diag_mat_transpose (#n: nat) (m: mat n)
  : Lemma (requires nnz_diag m) (ensures nnz_diag (mat_transpose m)) [SMTPat (nnz_diag (mat_transpose m))] =
  match m with
  | MNil -> ()
  | MCons _ _ _ m' -> nnz_diag_mat_transpose m'
