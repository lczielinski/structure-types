module StructureTypes.Matrix

open StructureTypes.Scalar
open StructureTypes.Vector

(* MCons a b c m is the block matrix [[a, b], [c, m]]; MNoRows has no rows, MNoCols has no columns *)
noeq type gmat : nat -> nat -> Type =
  | MNoRows : #k: nat -> gmat 0 k
  | MNoCols : #n: pos -> gmat n 0
  | MCons : #n: nat -> #k: nat -> num -> rvec k -> cvec n -> gmat n k -> gmat (n + 1) (k + 1)

let mat (n: nat) : Type = gmat n n

let rec mat_zero (#n #k: nat) : gmat n k =
  if n = 0 then MNoRows
  else if k = 0 then MNoCols
  else MCons scalar_zero vec_zero vec_zero (mat_zero #(n - 1) #(k - 1))

let mat_is_zero (#n #k: nat) (m: gmat n k) : prop = m == mat_zero

let rec mat_id (#n: nat) : mat n =
  if n = 0 then MNoRows else MCons scalar_one vec_zero vec_zero (mat_id #(n - 1))

let mat_is_id (#n: nat) (m: mat n) : prop = m == mat_id

let top_left_nnz (#n #k: nat) (m: gmat n k) : prop =
  match m with
  | MCons a _ _ _ -> scalar_is_nnz a
  | _ -> False

val mat_vec_mul (#n #k: nat) (m: gmat n k) (c1: cvec k) : c2: cvec n
  {vec_is_zero c1 ==> vec_is_zero c2}

val vec_mat_mul (#n #k: nat) (r1: rvec n) (m: gmat n k) : r2: rvec k
  {vec_is_zero r1 ==> vec_is_zero r2}

val vec_outer (#n #k: nat) (c: cvec n) (r: rvec k)
  : m: gmat n k {(vec_is_zero c \/ vec_is_zero r) ==> mat_is_zero m}

val mat_add (#n #k: nat) (m1 m2: gmat n k) : m3: gmat n k
  {(mat_is_zero m1 ==> m3 == m2) /\ (mat_is_zero m2 ==> m3 == m1)}

val mat_neg (#n #k: nat) (m: gmat n k) : gmat n k

let mat_sub (#n #k: nat) (m1 m2: gmat n k) : gmat n k = mat_add m1 (mat_neg m2)

val mat_mul (#n #k #j: nat) (m1: gmat n k) (m2: gmat k j) : gmat n j

val mat_transpose (#n #k: nat) (m: gmat n k) : gmat k n

(* schur complement d - (c / a) b of m = [[a, b], [c, d]] *)
let mat_schur (#n: pos) (m: mat n{top_left_nnz m}) : mat (n - 1) =
  let MCons a b c d = m in
  mat_sub d (vec_outer (vec_scalar_div c a) b)

let mat_is_inverse (#n: nat) (l r: mat n) : prop =
  mat_mul r l == mat_id /\ mat_mul l r == mat_id

val mat_vec_mul_id (#n: nat) (v: cvec n)
  : Lemma (mat_vec_mul (mat_id #n) v == v) [SMTPat (mat_vec_mul (mat_id #n) v)]

val vec_mat_mul_id (#n: nat) (v: rvec n)
  : Lemma (vec_mat_mul v (mat_id #n) == v) [SMTPat (vec_mat_mul v (mat_id #n))]

val mat_mul_id_l (#n #k: nat) (m: gmat n k)
  : Lemma (mat_mul (mat_id #n) m == m) [SMTPat (mat_mul (mat_id #n) m)]

val mat_mul_id_r (#n #k: nat) (m: gmat n k)
  : Lemma (mat_mul m (mat_id #k) == m) [SMTPat (mat_mul m (mat_id #k))]

val mat_mul_empty (#n #j: nat) (m1: gmat n 0) (m2: gmat 0 j)
  : Lemma (mat_is_zero (mat_mul m1 m2)) [SMTPat (mat_mul #n #0 #j m1 m2)]

val mat_vec_mul_cons (#n #k: nat) (#n1: pos{n1 == n + 1}) (#k1: pos{k1 == k + 1})
    (a: num) (b: rvec k) (c: cvec n) (m: gmat n k) (x: num) (v: cvec k)
  : Lemma (mat_vec_mul #n1 #k1 (MCons a b c m) (VCons x v)
           == VCons (scalar_add (scalar_mul a x) (vec_dot b v))
                    (vec_add (vec_scalar_mul c x) (mat_vec_mul m v)))
          [SMTPat (mat_vec_mul #n1 #k1 (MCons a b c m) (VCons x v))]

val vec_mat_mul_cons (#n #k: nat) (#n1: pos{n1 == n + 1}) (#k1: pos{k1 == k + 1})
    (x: num) (r: rvec n) (a: num) (b: rvec k) (c: cvec n) (m: gmat n k)
  : Lemma (vec_mat_mul #n1 #k1 (VCons x r) (MCons a b c m)
           == VCons (scalar_add (scalar_mul x a) (vec_dot r c))
                    (vec_add (vec_scalar_mul b x) (vec_mat_mul r m)))
          [SMTPat (vec_mat_mul #n1 #k1 (VCons x r) (MCons a b c m))]

val vec_outer_cons (#n #k: nat) (#n1: pos{n1 == n + 1}) (#k1: pos{k1 == k + 1})
    (x: num) (c: cvec n) (y: num) (r: rvec k)
  : Lemma (vec_outer #n1 #k1 (VCons x c) (VCons y r)
           == MCons (scalar_mul x y) (vec_scalar_mul r x) (vec_scalar_mul c y) (vec_outer c r))
          [SMTPat (vec_outer #n1 #k1 (VCons x c) (VCons y r))]

val mat_add_cons (#n #k: nat) (#n1: pos{n1 == n + 1}) (#k1: pos{k1 == k + 1})
    (a1: num) (b1: rvec k) (c1: cvec n) (m1: gmat n k)
    (a2: num) (b2: rvec k) (c2: cvec n) (m2: gmat n k)
  : Lemma (mat_add #n1 #k1 (MCons a1 b1 c1 m1) (MCons a2 b2 c2 m2)
           == MCons (scalar_add a1 a2) (vec_add b1 b2) (vec_add c1 c2) (mat_add m1 m2))
          [SMTPat (mat_add #n1 #k1 (MCons a1 b1 c1 m1) (MCons a2 b2 c2 m2))]

val mat_neg_cons (#n #k: nat) (#n1: pos{n1 == n + 1}) (#k1: pos{k1 == k + 1})
    (a: num) (b: rvec k) (c: cvec n) (m: gmat n k)
  : Lemma (mat_neg #n1 #k1 (MCons a b c m) == MCons (scalar_neg a) (vec_neg b) (vec_neg c) (mat_neg m))
          [SMTPat (mat_neg #n1 #k1 (MCons a b c m))]

val mat_mul_cons (#n #k #j: nat) (#n1: pos{n1 == n + 1}) (#k1: pos{k1 == k + 1}) (#j1: pos{j1 == j + 1})
    (a1: num) (b1: rvec k) (c1: cvec n) (m1: gmat n k)
    (a2: num) (b2: rvec j) (c2: cvec k) (m2: gmat k j)
  : Lemma (mat_mul #n1 #k1 #j1 (MCons a1 b1 c1 m1) (MCons a2 b2 c2 m2)
           == MCons (scalar_add (scalar_mul a1 a2) (vec_dot b1 c2))
                    (vec_add (vec_scalar_mul b2 a1) (vec_mat_mul b1 m2))
                    (vec_add (vec_scalar_mul c1 a2) (mat_vec_mul m1 c2))
                    (mat_add (vec_outer c1 b2) (mat_mul m1 m2)))
          [SMTPat (mat_mul #n1 #k1 #j1 (MCons a1 b1 c1 m1) (MCons a2 b2 c2 m2))]

val mat_transpose_cons (#n #k: nat) (#n1: pos{n1 == n + 1}) (#k1: pos{k1 == k + 1})
    (a: num) (b: rvec k) (c: cvec n) (m: gmat n k)
  : Lemma (mat_transpose #n1 #k1 (MCons a b c m) == MCons a c b (mat_transpose m))
          [SMTPat (mat_transpose #n1 #k1 (MCons a b c m))]
