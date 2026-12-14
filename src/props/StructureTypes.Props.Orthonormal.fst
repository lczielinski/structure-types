module StructureTypes.Props.Orthonormal

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Dot
open StructureTypes.Vector.Norm
open StructureTypes.Matrix
open StructureTypes.Block

(* project each col of m onto q *)
let mat_proj (#n #k: nat) (m: gmat n k) (q: cvec n) : gmat n k = vec_outer q (vec_mat_mul q m)

(* remove q from m *)
let mat_reject (#n #k: nat) (m: gmat n k) (q: cvec n) : gmat n k = mat_sub m (mat_proj m q)

(* every col of m is ortho to w *)
let rec ortho (#n #k: nat) (m: gmat n k) (w: cvec n) : prop =
  if k = 0 then True
  else
    let (|v, m'|) = mat_col_split #n #(k - 1) m in
    scalar_is_zero (vec_dot v w) /\ ortho m' w

(* every col of m is unit and ortho to the rest *)
let rec orthonormal (#n #k: nat) (m: gmat n k) : prop =
  if k = 0 then True
  else
    let (|v, m'|) = mat_col_split #n #(k - 1) m in
    vec_is_unit v /\ ortho m' v /\ orthonormal m'

let ortho_col_cons (#n #k: nat) (#k1: pos{k1 == k + 1}) (v: cvec n) (m: gmat n k) (w: cvec n)
  : Lemma (ortho #n #k1 (mat_col_cons v m) w <==> scalar_is_zero (vec_dot v w) /\ ortho m w)
          [SMTPat (ortho #n #k1 (mat_col_cons v m) w)] =
  let (|v', m'|) = mat_col_split #n #k (mat_col_cons v m) in
  mat_col_cons_inj v v' m m'

let orthonormal_col_cons (#n #k: nat) (#k1: pos{k1 == k + 1}) (v: cvec n) (m: gmat n k)
  : Lemma (orthonormal #n #k1 (mat_col_cons v m) <==> vec_is_unit v /\ ortho m v /\ orthonormal m)
          [SMTPat (orthonormal #n #k1 (mat_col_cons v m))] =
  let (|v', m'|) = mat_col_split #n #k (mat_col_cons v m) in
  mat_col_cons_inj v v' m m'

let rec ortho_mat_sub (#n #k: nat) (m: gmat n k) (c: cvec n) (r: rvec k) (w: cvec n)
  : Lemma (requires ortho m w /\ scalar_is_zero (vec_dot c w))
          (ensures ortho (mat_sub m (vec_outer c r)) w)
          [SMTPat (ortho (mat_sub m (vec_outer c r)) w)] =
  if k = 0 then ()
  else begin
    let (|v, m'|) = mat_col_split #n #(k - 1) m in
    let VCons y r' = r in
    ortho_col_cons #n #(k - 1) #k v m' w;
    ortho_mat_sub m' c r' w;
    vec_outer_col_cons c y r';
    vec_dot_add_l v (vec_neg (vec_scalar_mul c y)) w;
    vec_dot_neg_l (vec_scalar_mul c y) w;
    vec_dot_scalar_mul_l c w y
  end

let rec ortho_mat_reject (#n #k: nat) (m: gmat n k) (q: cvec n)
  : Lemma (requires vec_is_unit q) (ensures ortho (mat_reject m q) q)
          [SMTPat (ortho (mat_reject m q) q)] =
  if k = 0 then ()
  else begin
    let (|v, m'|) = mat_col_split #n #(k - 1) m in
    let t = vec_dot q v in
    ortho_mat_reject m' q;
    vec_outer_col_cons q t (vec_mat_mul q m');
    vec_dot_add_l v (vec_neg (vec_scalar_mul q t)) q;
    vec_dot_neg_l (vec_scalar_mul q t) q;
    vec_dot_scalar_mul_l q q t;
    vec_dot_comm v q
  end
