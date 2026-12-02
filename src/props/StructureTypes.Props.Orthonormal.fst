module StructureTypes.Props.Orthonormal

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Vector.Norm
open StructureTypes.Rect

(* every col of m is ortho to w *)
let rec ortho (#n #k: nat) (m: rect n k) (w: cvec n) : prop =
  match m with
  | RNil -> True
  | RCons v m' -> scalar_is_zero (vec_dot v w) /\ ortho m' w

(* every col of m is unit and ortho to the rest *)
let rec orthonormal (#n #k: nat) (m: rect n k) : prop =
  match m with
  | RNil -> True
  | RCons v m' -> vec_is_unit v /\ ortho m' v /\ orthonormal m'

let rec ortho_rect_sub (#n #k: nat) (m: rect n k) (c: cvec n) (r: rvec k) (w: cvec n)
  : Lemma (requires ortho m w /\ scalar_is_zero (vec_dot c w))
          (ensures ortho (rect_sub m (vec_rect_outer c r)) w)
          [SMTPat (ortho (rect_sub m (vec_rect_outer c r)) w)] =
  match m with
  | RNil -> ()
  | RCons v m' ->
    let VCons y r' = r in
    ortho_rect_sub m' c r' w;
    vec_dot_add_l v (vec_neg (vec_scalar_mul c y)) w;
    vec_dot_neg_l (vec_scalar_mul c y) w;
    vec_dot_scalar_mul_l c w y

let rec ortho_rect_reject (#n #k: nat) (m: rect n k) (q: cvec n)
  : Lemma (requires vec_is_unit q) (ensures ortho (rect_reject m q) q)
          [SMTPat (ortho (rect_reject m q) q)] =
  match m with
  | RNil -> ()
  | RCons v m' ->
    let t = vec_dot q v in
    ortho_rect_reject m' q;
    vec_dot_add_l v (vec_neg (vec_scalar_mul q t)) q;
    vec_dot_neg_l (vec_scalar_mul q t) q;
    vec_dot_scalar_mul_l q q t;
    vec_dot_comm v q
