module StructureTypes.Vector.Norm

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot

let rec vec_dot_self_pos (#n: nat) (v: vec n)
  : Lemma (scalar_is_nneg (vec_dot v v) /\ (~(vec_is_zero v) ==> scalar_is_pos (vec_dot v v))) =
  match v with
  | VNil -> ()
  | VCons x v' ->
    vec_dot_self_pos v';
    if scalar_is_zero x then () else scalar_mul_self_pos x

let vec_norm (#n: nat) (v: vec n)
  : a: num{scalar_is_nneg a /\ (~(vec_is_zero v) ==> scalar_is_pos a) /\ scalar_mul a a == vec_dot v v} =
  vec_dot_self_pos v;
  scalar_sqrt (vec_dot v v)

let vec_is_unit (#n: nat) (v: vec n) : prop = scalar_is_one (vec_dot v v)

let vec_normalize (#n: nat) (v: vec n{~(vec_is_zero v)})
  : q: vec n{vec_is_unit q /\ vec_scalar_mul q (vec_norm v) == v} =
  let a = vec_norm v in
  let q = vec_scalar_div v a in
  vec_dot_scalar_mul_l q v a;
  scalar_mul_assoc (vec_dot q q) a a;
  scalar_mul_cancel_r (vec_dot q q) scalar_one (scalar_mul a a);
  q
