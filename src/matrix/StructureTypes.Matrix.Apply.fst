module StructureTypes.Matrix.Apply

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Matrix

let rec mat_vec_mul_neg_r (#n #k: nat) (m: gmat n k) (c: cvec k)
  : Lemma (mat_vec_mul m (vec_neg c) == vec_neg (mat_vec_mul m c))
          [SMTPat (mat_vec_mul m (vec_neg c))] =
  match m with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons _ _ _ m' -> let VCons _ c' = c in mat_vec_mul_neg_r m' c'

let rec mat_vec_mul_neg_l (#n #k: nat) (m: gmat n k) (v: cvec k)
  : Lemma (mat_vec_mul (mat_neg m) v == vec_neg (mat_vec_mul m v)) =
  match m with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a b c m' ->
    let VCons x u = v in
    mat_vec_mul_neg_l m' u;
    scalar_mul_neg_l a x;
    vec_dot_neg_l b u;
    vec_scalar_mul_neg_l c x

let rec mat_vec_mul_add_r (#n #k: nat) (m: gmat n k) (v1 v2: cvec k)
  : Lemma (mat_vec_mul m (vec_add v1 v2) == vec_add (mat_vec_mul m v1) (mat_vec_mul m v2)) =
  match m with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a b c m' ->
    let VCons x1 u1 = v1 in
    let VCons x2 u2 = v2 in
    mat_vec_mul_add_r m' u1 u2;
    scalar_mul_add_r a x1 x2;
    vec_dot_add_r b u1 u2;
    scalar_add_middle_swap (scalar_mul a x1) (scalar_mul a x2) (vec_dot b u1) (vec_dot b u2);
    vec_scalar_mul_add_r c x1 x2;
    vec_add_middle_swap (vec_scalar_mul c x1) (vec_scalar_mul c x2) (mat_vec_mul m' u1) (mat_vec_mul m' u2)

let rec mat_vec_mul_add_l (#n #k: nat) (m1 m2: gmat n k) (v: cvec k)
  : Lemma (mat_vec_mul (mat_add m1 m2) v == vec_add (mat_vec_mul m1 v) (mat_vec_mul m2 v)) =
  match m1 with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a1 b1 c1 m1' ->
    let MCons a2 b2 c2 m2' = m2 in
    let VCons x u = v in
    mat_vec_mul_add_l m1' m2' u;
    vec_dot_add_l b1 b2 u;
    scalar_add_middle_swap (scalar_mul a1 x) (scalar_mul a2 x) (vec_dot b1 u) (vec_dot b2 u);
    vec_add_middle_swap (vec_scalar_mul c1 x) (vec_scalar_mul c2 x) (mat_vec_mul m1' u) (mat_vec_mul m2' u)

let rec mat_vec_mul_scalar_mul_r (#n #k: nat) (m: gmat n k) (v: cvec k) (s: num)
  : Lemma (mat_vec_mul m (vec_scalar_mul v s) == vec_scalar_mul (mat_vec_mul m v) s) =
  match m with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a b c m' ->
    let VCons x u = v in
    mat_vec_mul_scalar_mul_r m' u s;
    scalar_mul_assoc a x s;
    vec_dot_scalar_mul_r b u s;
    vec_scalar_mul_assoc c x s;
    vec_scalar_mul_add_l (vec_scalar_mul c x) (mat_vec_mul m' u) s

let mat_vec_mul_scalar_div_r (#n #k: nat) (m: gmat n k) (c: cvec k) (l: num{scalar_is_nnz l})
  : Lemma (mat_vec_mul m (vec_scalar_div c l) == vec_scalar_div (mat_vec_mul m c) l)
          [SMTPat (mat_vec_mul m (vec_scalar_div c l))] =
  mat_vec_mul_scalar_mul_r m (vec_scalar_div c l) l;
  vec_scalar_mul_div_cancel (mat_vec_mul m (vec_scalar_div c l)) l

let rec mat_vec_mul_zero_l (#n #k: nat) (v: cvec k)
  : Lemma (vec_is_zero (mat_vec_mul (mat_zero #n #k) v)) [SMTPat (mat_vec_mul (mat_zero #n #k) v)] =
  match v with
  | VNil -> ()
  | VCons _ v' -> if n = 0 then () else mat_vec_mul_zero_l #(n - 1) v'

let rec mat_vec_mul_vec_outer_l (#n #k: nat) (c: cvec n) (r: rvec k) (v: cvec k)
  : Lemma (mat_vec_mul (vec_outer c r) v == vec_scalar_mul c (vec_dot r v)) =
  match c with
  | VNil -> ()
  | VCons p c' ->
    match r with
    | VNil -> ()
    | VCons q r' ->
      let VCons y v' = v in
      mat_vec_mul_vec_outer_l c' r' v';
      scalar_mul_assoc p q y;
      vec_dot_scalar_mul_l r' v' p;
      scalar_mul_comm (vec_dot r' v') p;
      scalar_mul_add_r p (scalar_mul q y) (vec_dot r' v');
      vec_scalar_mul_assoc c' q y;
      vec_scalar_mul_add_r c' (scalar_mul q y) (vec_dot r' v')

let rec vec_dot_vec_mat_mul_l (#n #k: nat) (r: rvec n) (m: gmat n k) (v: cvec k)
  : Lemma (vec_dot (vec_mat_mul r m) v == vec_dot r (mat_vec_mul m v)) =
  match m with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a b c m' ->
    let VCons s r' = r in
    let VCons x u = v in
    vec_dot_vec_mat_mul_l r' m' u;
    scalar_mul_add_l (scalar_mul s a) (vec_dot r' c) x;
    vec_dot_add_l (vec_scalar_mul b s) (vec_mat_mul r' m') u;
    scalar_mul_assoc s a x;
    vec_dot_scalar_mul_r r' c x;
    vec_dot_scalar_mul_l b u s;
    scalar_mul_comm (vec_dot b u) s;
    scalar_mul_add_r s (scalar_mul a x) (vec_dot b u);
    vec_dot_add_r r' (vec_scalar_mul c x) (mat_vec_mul m' u);
    scalar_add_middle_swap
      (scalar_mul s (scalar_mul a x)) (vec_dot r' (vec_scalar_mul c x))
      (scalar_mul s (vec_dot b u)) (vec_dot r' (mat_vec_mul m' u))

(* matrices that act the same on every vector are equal *)
let rec mat_ext (#n #k: nat) (m1 m2: gmat n k)
  : Lemma (requires forall (c: cvec k). mat_vec_mul m1 c == mat_vec_mul m2 c) (ensures m1 == m2) =
  match m1 with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons #_ #j a1 b1 c1 m1' ->
    let MCons a2 b2 c2 m2' = m2 in
    let e : cvec k = VCons scalar_one (vec_zero #j) in
    assert (mat_vec_mul m1 e == mat_vec_mul m2 e);
    let aux (v: cvec j)
      : Lemma (mat_vec_mul m1' v == mat_vec_mul m2' v /\ vec_dot b1 v == vec_dot b2 v) =
      let e' : cvec k = VCons scalar_zero v in
      assert (mat_vec_mul m1 e' == mat_vec_mul m2 e')
    in
    FStar.Classical.forall_intro aux;
    mat_ext m1' m2';
    vec_ext b1 b2
