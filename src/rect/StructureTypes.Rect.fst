module StructureTypes.Rect

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Matrix

let rec rect_vec_mul #n #k m x =
  match m with
  | RNil -> vec_zero
  | RCons v m' -> let VCons x1 x' = x in vec_add (vec_scalar_mul v x1) (rect_vec_mul m' x')

let rec vec_rect_mul #n #k r m =
  match m with
  | RNil -> VNil
  | RCons v m' -> VCons (vec_dot r v) (vec_rect_mul r m')

let rec vec_rect_outer #n #k c r =
  match r with
  | VNil -> RNil
  | VCons y r' -> RCons (vec_scalar_mul c y) (vec_rect_outer c r')

let rec rect_add #n #k m1 m2 =
  match m1 with
  | RNil -> RNil
  | RCons v1 m1' -> let RCons v2 m2' = m2 in RCons (vec_add v1 v2) (rect_add m1' m2')

let rec rect_neg #n #k m =
  match m with
  | RNil -> RNil
  | RCons v m' -> RCons (vec_neg v) (rect_neg m')

let rec rect_mat_mul #n #k q r =
  match q with
  | RNil -> RNil
  | RCons q1 qs ->
    let MCons a b c r' = r in
    RCons (vec_add (vec_scalar_mul q1 a) (rect_vec_mul qs c))
          (rect_add (vec_rect_outer q1 b) (rect_mat_mul qs r'))

let rect_vec_mul_cons #n #k #j v m x y = ()
let vec_rect_mul_cons #n #k #j r v m = ()
let vec_rect_outer_cons #n #k #j c y r = ()
let rect_add_cons #n #k #j v1 m1 v2 m2 = ()
let rect_neg_cons #n #k #j v m = ()
let rect_mat_mul_cons #n #k #j q qs a b c r = ()
