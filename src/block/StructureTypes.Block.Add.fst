module StructureTypes.Block.Add

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Rect
open StructureTypes.Block

let rec mat_add_block (#n1 #n2: nat) (#k: nat{k == n1 + n2})
    (a1: mat n1) (bt1 c1: rect n2 n1) (d1: mat n2) (a2: mat n1) (bt2 c2: rect n2 n1) (d2: mat n2)
  : Lemma (mat_add #k (mat_block a1 bt1 c1 d1) (mat_block a2 bt2 c2 d2)
           == mat_block (mat_add a1 a2) (rect_add bt1 bt2) (rect_add c1 c2) (mat_add d1 d2))
          [SMTPat (mat_add #k (mat_block a1 bt1 c1 d1) (mat_block a2 bt2 c2 d2))] =
  match a1 with
  | MNil -> ()
  | MCons #j _ _ _ a1' ->
    let MCons _ _ _ a2' = a2 in
    let RCons _ bt1' = bt1 in
    let RCons _ bt2' = bt2 in
    let RCons _ c1' = c1 in
    let RCons _ c2' = c2 in
    mat_add_block #j #n2 #(j + n2) a1' bt1' c1' d1 a2' bt2' c2' d2

let rec mat_neg_block (#n1 #n2: nat) (#k: nat{k == n1 + n2}) (a: mat n1) (bt c: rect n2 n1) (d: mat n2)
  : Lemma (mat_neg #k (mat_block a bt c d) == mat_block (mat_neg a) (rect_neg bt) (rect_neg c) (mat_neg d))
          [SMTPat (mat_neg #k (mat_block a bt c d))] =
  match a with
  | MNil -> ()
  | MCons #j _ _ _ a' ->
    let RCons _ bt' = bt in
    let RCons _ c' = c in
    mat_neg_block #j #n2 #(j + n2) a' bt' c' d
