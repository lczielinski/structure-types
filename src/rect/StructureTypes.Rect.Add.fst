module StructureTypes.Rect.Add

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Rect

let rec rect_add_sub_cancel (#n #k: nat) (m1 m2: rect n k)
  : Lemma (rect_add m2 (rect_sub m1 m2) == m1) [SMTPat (rect_add m2 (rect_sub m1 m2))] =
  match m1 with
  | RNil -> ()
  | RCons _ m1' -> let RCons _ m2' = m2 in rect_add_sub_cancel m1' m2'
