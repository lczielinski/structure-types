module StructureTypes.Block.Transpose

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Matrix
open StructureTypes.Rect
open StructureTypes.Block

let rec mat_transpose_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (mat_transpose #k (mat_block a bt c d) == mat_block (mat_transpose a) c bt (mat_transpose d))
          [SMTPat (mat_transpose #k (mat_block a bt c d))] =
  match a with
  | MNil -> ()
  | MCons #j _ _ _ a' ->
    let RCons _ bt' = bt in
    let RCons _ c' = c in
    mat_transpose_block #j #n2 #(j + n2) a' bt' c' d
