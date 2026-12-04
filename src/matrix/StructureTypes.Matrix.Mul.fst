module StructureTypes.Matrix.Mul

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply

let rec mat_vec_mul_assoc (#n #k #j: nat) (m1: gmat n k) (m2: gmat k j) (v: cvec j)
  : Lemma (mat_vec_mul (mat_mul m1 m2) v == mat_vec_mul m1 (mat_vec_mul m2 v))
          [SMTPat (mat_vec_mul m1 (mat_vec_mul m2 v)); SMTPat (mat_mul m1 m2)] =
  match m1 with
  | MNoRows -> ()
  | MNoCols -> ()
  | MCons a1 b1 c1 m1' ->
    match m2 with
    | MNoCols -> ()
    | MCons a2 b2 c2 m2' ->
      let VCons x v' = v in
      mat_vec_mul_assoc m1' m2' v';
      let s1 = scalar_mul (scalar_mul a1 a2) x in
      let s2 = scalar_mul (vec_dot b1 c2) x in
      let s3 = scalar_mul (vec_dot b2 v') a1 in
      let s4 = vec_dot b1 (mat_vec_mul m2' v') in
      scalar_mul_add_l (scalar_mul a1 a2) (vec_dot b1 c2) x;
      vec_dot_add_l (vec_scalar_mul b2 a1) (vec_mat_mul b1 m2') v';
      vec_dot_scalar_mul_l b2 v' a1;
      vec_dot_vec_mat_mul_l b1 m2' v';
      scalar_mul_add_r a1 (scalar_mul a2 x) (vec_dot b2 v');
      scalar_mul_assoc a1 a2 x;
      scalar_mul_comm a1 (vec_dot b2 v');
      vec_dot_add_r b1 (vec_scalar_mul c2 x) (mat_vec_mul m2' v');
      vec_dot_scalar_mul_r b1 c2 x;
      scalar_add_middle_swap s1 s2 s3 s4;
      let w1 = vec_scalar_mul c1 (scalar_mul a2 x) in
      let w2 = vec_scalar_mul (mat_vec_mul m1' c2) x in
      let w3 = vec_scalar_mul c1 (vec_dot b2 v') in
      let w4 = mat_vec_mul m1' (mat_vec_mul m2' v') in
      vec_scalar_mul_add_l (vec_scalar_mul c1 a2) (mat_vec_mul m1' c2) x;
      vec_scalar_mul_assoc c1 a2 x;
      mat_vec_mul_add_l (vec_outer c1 b2) (mat_mul m1' m2') v';
      mat_vec_mul_vec_outer_l c1 b2 v';
      vec_scalar_mul_add_r c1 (scalar_mul a2 x) (vec_dot b2 v');
      mat_vec_mul_add_r m1' (vec_scalar_mul c2 x) (mat_vec_mul m2' v');
      mat_vec_mul_scalar_mul_r m1' c2 x;
      vec_add_middle_swap w1 w2 w3 w4

let mat_mul_assoc (#n #k #j #l: nat) (a: gmat n k) (b: gmat k j) (c: gmat j l)
  : Lemma (mat_mul (mat_mul a b) c == mat_mul a (mat_mul b c)) =
  let aux (x: cvec l)
    : Lemma (mat_vec_mul (mat_mul (mat_mul a b) c) x == mat_vec_mul (mat_mul a (mat_mul b c)) x) =
    mat_vec_mul_assoc (mat_mul a b) c x;
    mat_vec_mul_assoc a b (mat_vec_mul c x);
    mat_vec_mul_assoc b c x;
    mat_vec_mul_assoc a (mat_mul b c) x
  in
  FStar.Classical.forall_intro aux;
  mat_ext (mat_mul (mat_mul a b) c) (mat_mul a (mat_mul b c))

let mat_mul_sub_r (#n #k #j: nat) (m: gmat n k) (m1 m2: gmat k j)
  : Lemma (mat_mul m (mat_sub m1 m2) == mat_sub (mat_mul m m1) (mat_mul m m2))
          [SMTPat (mat_mul m (mat_sub m1 m2))] =
  let lhs = mat_mul m (mat_sub m1 m2) in
  let rhs = mat_sub (mat_mul m m1) (mat_mul m m2) in
  let aux (x: cvec j) : Lemma (mat_vec_mul lhs x == mat_vec_mul rhs x) =
    mat_vec_mul_assoc m (mat_sub m1 m2) x;
    mat_vec_mul_add_l m1 (mat_neg m2) x;
    mat_vec_mul_neg_l m2 x;
    mat_vec_mul_add_r m (mat_vec_mul m1 x) (vec_neg (mat_vec_mul m2 x));
    mat_vec_mul_add_l (mat_mul m m1) (mat_neg (mat_mul m m2)) x;
    mat_vec_mul_neg_l (mat_mul m m2) x;
    mat_vec_mul_assoc m m1 x;
    mat_vec_mul_assoc m m2 x
  in
  FStar.Classical.forall_intro aux;
  mat_ext lhs rhs

let mat_mul_sub_l (#n #k #j: nat) (m1 m2: gmat n k) (m: gmat k j)
  : Lemma (mat_mul (mat_sub m1 m2) m == mat_sub (mat_mul m1 m) (mat_mul m2 m))
          [SMTPat (mat_mul (mat_sub m1 m2) m)] =
  let lhs = mat_mul (mat_sub m1 m2) m in
  let rhs = mat_sub (mat_mul m1 m) (mat_mul m2 m) in
  let aux (x: cvec j) : Lemma (mat_vec_mul lhs x == mat_vec_mul rhs x) =
    mat_vec_mul_assoc (mat_sub m1 m2) m x;
    mat_vec_mul_add_l m1 (mat_neg m2) (mat_vec_mul m x);
    mat_vec_mul_neg_l m2 (mat_vec_mul m x);
    mat_vec_mul_add_l (mat_mul m1 m) (mat_neg (mat_mul m2 m)) x;
    mat_vec_mul_neg_l (mat_mul m2 m) x;
    mat_vec_mul_assoc m1 m x;
    mat_vec_mul_assoc m2 m x
  in
  FStar.Classical.forall_intro aux;
  mat_ext lhs rhs

let mat_mul_vec_outer_r (#n #k #j: nat) (m: gmat n k) (c: cvec k) (r: rvec j)
  : Lemma (mat_mul m (vec_outer c r) == vec_outer (mat_vec_mul m c) r)
          [SMTPat (mat_mul m (vec_outer c r))] =
  let lhs = mat_mul m (vec_outer c r) in
  let rhs = vec_outer (mat_vec_mul m c) r in
  let aux (x: cvec j) : Lemma (mat_vec_mul lhs x == mat_vec_mul rhs x) =
    mat_vec_mul_assoc m (vec_outer c r) x;
    mat_vec_mul_vec_outer_l c r x;
    mat_vec_mul_scalar_mul_r m c (vec_dot r x);
    mat_vec_mul_vec_outer_l (mat_vec_mul m c) r x
  in
  FStar.Classical.forall_intro aux;
  mat_ext lhs rhs

let vec_outer_vec_mat_mul_r (#n #k #j: nat) (c: cvec n) (r: rvec k) (m: gmat k j)
  : Lemma (vec_outer c (vec_mat_mul r m) == mat_mul (vec_outer c r) m) =
  let lhs = vec_outer c (vec_mat_mul r m) in
  let rhs = mat_mul (vec_outer c r) m in
  let aux (x: cvec j) : Lemma (mat_vec_mul lhs x == mat_vec_mul rhs x) =
    mat_vec_mul_vec_outer_l c (vec_mat_mul r m) x;
    vec_dot_vec_mat_mul_l r m x;
    mat_vec_mul_assoc (vec_outer c r) m x;
    mat_vec_mul_vec_outer_l c r (mat_vec_mul m x)
  in
  FStar.Classical.forall_intro aux;
  mat_ext lhs rhs

let mat_mul_inverse_cancel (#n: nat) (a b c m: mat n)
  : Lemma (requires mat_mul b c == mat_id)
          (ensures mat_mul (mat_mul a b) (mat_mul c m) == mat_mul a m)
          [SMTPat (mat_mul (mat_mul a b) (mat_mul c m))] =
  mat_mul_assoc a b (mat_mul c m);
  mat_mul_assoc b c m

let mat_mul_id_ext (#n: nat) (m r: mat n)
  : Lemma (requires forall (v: cvec n). mat_vec_mul m (mat_vec_mul r v) == v) (ensures mat_mul m r == mat_id) =
  let aux (v: cvec n) : Lemma (mat_vec_mul (mat_mul m r) v == mat_vec_mul mat_id v) = mat_vec_mul_assoc m r v in
  FStar.Classical.forall_intro aux;
  mat_ext (mat_mul m r) mat_id

let mat_inverse_unique (#n: nat) (m r1 r2: mat n)
  : Lemma (requires mat_is_inverse m r1 /\ mat_is_inverse m r2) (ensures r1 == r2) =
  mat_mul_assoc r1 m r2
