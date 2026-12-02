module StructureTypes.Props.Triangular

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Matrix
open StructureTypes.Props.Diag
open StructureTypes.Props.Band

(* zero above the diagonal *)
let lower (#n: nat) (m: mat n) : prop = upper_band 0 m

(* zero below the diagonal *)
let upper (#n: nat) (m: mat n) : prop = lower_band 0 m

let unit_lower (#n: nat) (m: mat n) : prop = lower m /\ unit_diag m

(* both lower or both upper *)
let triangular_compat (#n: nat) (m1 m2: mat n) : prop =
  (lower m1 /\ lower m2) \/ (upper m1 /\ upper m2)

let rec unit_diag_mat_mul (#n: nat) (m1 m2: mat n)
  : Lemma (requires triangular_compat m1 m2 /\ unit_diag m1 /\ unit_diag m2)
          (ensures unit_diag (mat_mul m1 m2))
          [SMTPat (unit_diag (mat_mul m1 m2))] =
  match m1 with
  | MNil -> ()
  | MCons _ _ _ m1' -> let MCons _ _ _ m2' = m2 in unit_diag_mat_mul m1' m2'

let rec pos_diag_mat_mul (#n: nat) (m1 m2: mat n)
  : Lemma (requires triangular_compat m1 m2 /\ pos_diag m1 /\ pos_diag m2)
          (ensures pos_diag (mat_mul m1 m2))
          [SMTPat (pos_diag (mat_mul m1 m2))] =
  match m1 with
  | MNil -> ()
  | MCons _ _ _ m1' -> let MCons _ _ _ m2' = m2 in pos_diag_mat_mul m1' m2'

let rec nnz_diag_mat_mul (#n: nat) (m1 m2: mat n)
  : Lemma (requires triangular_compat m1 m2 /\ nnz_diag m1 /\ nnz_diag m2)
          (ensures nnz_diag (mat_mul m1 m2))
          [SMTPat (nnz_diag (mat_mul m1 m2))] =
  match m1 with
  | MNil -> ()
  | MCons _ _ _ m1' -> let MCons _ _ _ m2' = m2 in nnz_diag_mat_mul m1' m2'
