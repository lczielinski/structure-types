module StructureTypes.Block

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Rect

let rec mat_block #n1 #n2 a bt c d =
  match a with
  | MNil -> d
  | MCons a0 ab ac a' ->
    let RCons b0 bt' = bt in
    let RCons c0 c' = c in
    MCons a0 (vec_append ab b0) (vec_append ac c0) (mat_block a' bt' c' d)

let rec mat_split n1 #n2 m =
  if n1 = 0 then (|MNil, RNil, RNil, m|)
  else
    let MCons a0 b c m' = m in
    let (|ab, b0|) = vec_split (n1 - 1) b in
    let (|ac, c0|) = vec_split (n1 - 1) c in
    let (|a, bt, c', d|) = mat_split (n1 - 1) m' in
    (|MCons a0 ab ac a, RCons b0 bt, RCons c0 c', d|)

let mat_block_nil #n2 a bt c d = ()

let mat_block_cons #n1 #n2 #k a0 ab ac a b0 bt c0 c d = ()

let rec mat_block_inj #n1 #n2 a1 bt1 c1 d1 a2 bt2 c2 d2 =
  match a1 with
  | MNil -> ()
  | MCons _ ab1 ac1 a1' ->
    let MCons _ ab2 ac2 a2' = a2 in
    let RCons b1 bt1' = bt1 in
    let RCons b2 bt2' = bt2 in
    let RCons x1 c1' = c1 in
    let RCons x2 c2' = c2 in
    vec_append_inj ab1 ab2 b1 b2;
    vec_append_inj ac1 ac2 x1 x2;
    mat_block_inj a1' bt1' c1' d1 a2' bt2' c2' d2

let mat_block_mcons #n a b c d = ()

let rec mat_id_block #n1 #n2 =
  if n1 = 0 then () else mat_id_block #(n1 - 1) #n2

let rec mat_zero_block #n1 #n2 =
  if n1 = 0 then () else mat_zero_block #(n1 - 1) #n2
