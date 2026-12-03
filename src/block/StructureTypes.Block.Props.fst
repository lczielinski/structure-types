module StructureTypes.Block.Props

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Rect
open StructureTypes.Block
open StructureTypes.Props.Diag
open StructureTypes.Props.Band
open StructureTypes.Props.Triangular
open StructureTypes.Props.Symmetric

let vec_is_zero_append (#n1 #n2: nat) (v: vec n1) (w: vec n2)
  : Lemma (vec_is_zero (vec_append v w) <==> vec_is_zero v /\ vec_is_zero w) =
  vec_zero_append #n1 #n2;
  FStar.Classical.move_requires (vec_append_inj v vec_zero w) vec_zero

let rec symmetric_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (symmetric #k (mat_block a bt c d) <==> symmetric a /\ symmetric d /\ bt == c)
          [SMTPat (symmetric #k (mat_block a bt c d))] =
  match a with
  | MNil -> ()
  | MCons #j _ ab ac a' ->
    let RCons b0 bt' = bt in
    let RCons c0 c' = c in
    FStar.Classical.move_requires (vec_append_inj ab ac b0) c0;
    symmetric_mat_block #j #n2 #(j + n2) a' bt' c' d

let rec lower_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (lower #k (mat_block a bt c d) <==> lower a /\ lower d /\ rect_is_zero bt)
          [SMTPat (lower #k (mat_block a bt c d))] =
  match a with
  | MNil -> ()
  | MCons #j _ ab _ a' ->
    let RCons b0 bt' = bt in
    let RCons _ c' = c in
    vec_is_zero_append ab b0;
    lower_mat_block #j #n2 #(j + n2) a' bt' c' d

let rec upper_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (upper #k (mat_block a bt c d) <==> upper a /\ upper d /\ rect_is_zero c)
          [SMTPat (upper #k (mat_block a bt c d))] =
  match a with
  | MNil -> ()
  | MCons #j _ _ ac a' ->
    let RCons _ bt' = bt in
    let RCons c0 c' = c in
    vec_is_zero_append ac c0;
    upper_mat_block #j #n2 #(j + n2) a' bt' c' d

let rec unit_diag_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (unit_diag #k (mat_block a bt c d) <==> unit_diag a /\ unit_diag d)
          [SMTPat (unit_diag #k (mat_block a bt c d))] =
  match a with
  | MNil -> ()
  | MCons #j _ _ _ a' ->
    let RCons _ bt' = bt in
    let RCons _ c' = c in
    unit_diag_mat_block #j #n2 #(j + n2) a' bt' c' d

let rec pos_diag_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (pos_diag #k (mat_block a bt c d) <==> pos_diag a /\ pos_diag d)
          [SMTPat (pos_diag #k (mat_block a bt c d))] =
  match a with
  | MNil -> ()
  | MCons #j _ _ _ a' ->
    let RCons _ bt' = bt in
    let RCons _ c' = c in
    pos_diag_mat_block #j #n2 #(j + n2) a' bt' c' d

let rec nnz_diag_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (nnz_diag #k (mat_block a bt c d) <==> nnz_diag a /\ nnz_diag d)
          [SMTPat (nnz_diag #k (mat_block a bt c d))] =
  match a with
  | MNil -> ()
  | MCons #j _ _ _ a' ->
    let RCons _ bt' = bt in
    let RCons _ c' = c in
    nnz_diag_mat_block #j #n2 #(j + n2) a' bt' c' d
