module StructureTypes.Block.Props

open StructureTypes.Vector
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Transpose
open StructureTypes.Block
open StructureTypes.Block.Transpose
open StructureTypes.Props.Diag
open StructureTypes.Props.Triangular
open StructureTypes.Props.Symmetric

let symmetric_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (symmetric #k (mat_block a b c d) <==> symmetric a /\ symmetric d /\ b == mat_transpose c)
          [SMTPat (symmetric #k (mat_block a b c d))] =
  symmetric_eq_transpose #k (mat_block a b c d);
  symmetric_eq_transpose a;
  symmetric_eq_transpose d;
  mat_transpose_block #n1 #n2 #k a b c d

let rec lower_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (lower #k (mat_block a b c d) <==> lower a /\ lower d /\ mat_is_zero b)
          [SMTPat (lower #k (mat_block a b c d))] =
  match a with
  | MNoRows -> ()
  | MCons #j _ ab _ a' ->
    let (|b0, b'|) = mat_row_split b in
    let (|_, c'|) = mat_col_split c in
    vec_is_zero_append ab b0;
    mat_row_cons_zero #j #n2;
    lower_mat_block #j #n2 #(j + n2) a' b' c' d

let rec upper_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (upper #k (mat_block a b c d) <==> upper a /\ upper d /\ mat_is_zero c)
          [SMTPat (upper #k (mat_block a b c d))] =
  match a with
  | MNoRows -> ()
  | MCons #j _ _ ac a' ->
    let (|_, b'|) = mat_row_split b in
    let (|c0, c'|) = mat_col_split c in
    vec_is_zero_append ac c0;
    mat_col_cons_zero #n2 #j;
    upper_mat_block #j #n2 #(j + n2) a' b' c' d

let rec unit_diag_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (unit_diag #k (mat_block a b c d) <==> unit_diag a /\ unit_diag d)
          [SMTPat (unit_diag #k (mat_block a b c d))] =
  match a with
  | MNoRows -> ()
  | MCons #j _ _ _ a' ->
    let (|_, b'|) = mat_row_split b in
    let (|_, c'|) = mat_col_split c in
    unit_diag_mat_block #j #n2 #(j + n2) a' b' c' d

let rec pos_diag_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (pos_diag #k (mat_block a b c d) <==> pos_diag a /\ pos_diag d)
          [SMTPat (pos_diag #k (mat_block a b c d))] =
  match a with
  | MNoRows -> ()
  | MCons #j _ _ _ a' ->
    let (|_, b'|) = mat_row_split b in
    let (|_, c'|) = mat_col_split c in
    pos_diag_mat_block #j #n2 #(j + n2) a' b' c' d

let rec nnz_diag_mat_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (nnz_diag #k (mat_block a b c d) <==> nnz_diag a /\ nnz_diag d)
          [SMTPat (nnz_diag #k (mat_block a b c d))] =
  match a with
  | MNoRows -> ()
  | MCons #j _ _ _ a' ->
    let (|_, b'|) = mat_row_split b in
    let (|_, c'|) = mat_col_split c in
    nnz_diag_mat_block #j #n2 #(j + n2) a' b' c' d
