module StructureTypes.Block

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Matrix

(* prepend a row to m *)
val mat_row_cons (#n #k: nat) (r: rvec k) (m: gmat n k) : gmat (n + 1) k

(* prepend a column to m *)
val mat_col_cons (#n #k: nat) (c: cvec n) (m: gmat n k) : gmat n (k + 1)

val mat_row_split (#n #k: nat) (m: gmat (n + 1) k) : r: rvec k & m': gmat n k{mat_row_cons r m' == m}

val mat_col_split (#n #k: nat) (m: gmat n (k + 1)) : c: cvec n & m': gmat n k{mat_col_cons c m' == m}

val mat_row_cons_inj (#n #k: nat) (r1 r2: rvec k) (m1 m2: gmat n k)
  : Lemma (requires mat_row_cons r1 m1 == mat_row_cons r2 m2) (ensures r1 == r2 /\ m1 == m2)
          [SMTPat (mat_row_cons r1 m1); SMTPat (mat_row_cons r2 m2)]

val mat_col_cons_inj (#n #k: nat) (c1 c2: cvec n) (m1 m2: gmat n k)
  : Lemma (requires mat_col_cons c1 m1 == mat_col_cons c2 m2) (ensures c1 == c2 /\ m1 == m2)
          [SMTPat (mat_col_cons c1 m1); SMTPat (mat_col_cons c2 m2)]

val mat_row_cons_zero (#n #k: nat)
  : Lemma (mat_row_cons (vec_zero #k) (mat_zero #n #k) == mat_zero)
          [SMTPat (mat_row_cons (vec_zero #k) (mat_zero #n #k))]

val mat_col_cons_zero (#n #k: nat)
  : Lemma (mat_col_cons (vec_zero #n) (mat_zero #n #k) == mat_zero)
          [SMTPat (mat_col_cons (vec_zero #n) (mat_zero #n #k))]

val mat_vec_mul_row_cons (#n #k: nat) (#n1: pos{n1 == n + 1}) (r: rvec k) (m: gmat n k) (x: cvec k)
  : Lemma (mat_vec_mul #n1 #k (mat_row_cons r m) x == VCons (vec_dot r x) (mat_vec_mul m x))
          [SMTPat (mat_vec_mul #n1 #k (mat_row_cons r m) x)]

val mat_vec_mul_col_cons (#n #k: nat) (#k1: pos{k1 == k + 1}) (c: cvec n) (m: gmat n k) (x: num) (v: cvec k)
  : Lemma (mat_vec_mul #n #k1 (mat_col_cons c m) (VCons x v) == vec_add (vec_scalar_mul c x) (mat_vec_mul m v))
          [SMTPat (mat_vec_mul #n #k1 (mat_col_cons c m) (VCons x v))]

val vec_mat_mul_row_cons (#n #k: nat) (#n1: pos{n1 == n + 1}) (x: num) (v: rvec n) (r: rvec k) (m: gmat n k)
  : Lemma (vec_mat_mul #n1 #k (VCons x v) (mat_row_cons r m) == vec_add (vec_scalar_mul r x) (vec_mat_mul v m))
          [SMTPat (vec_mat_mul #n1 #k (VCons x v) (mat_row_cons r m))]

val vec_mat_mul_col_cons (#n #k: nat) (#k1: pos{k1 == k + 1}) (v: rvec n) (c: cvec n) (m: gmat n k)
  : Lemma (vec_mat_mul #n #k1 v (mat_col_cons c m) == VCons (vec_dot v c) (vec_mat_mul v m))
          [SMTPat (vec_mat_mul #n #k1 v (mat_col_cons c m))]

val mat_add_col_cons (#n #k: nat) (#k1: pos{k1 == k + 1}) (c1: cvec n) (m1: gmat n k) (c2: cvec n) (m2: gmat n k)
  : Lemma (mat_add #n #k1 (mat_col_cons c1 m1) (mat_col_cons c2 m2) == mat_col_cons (vec_add c1 c2) (mat_add m1 m2))
          [SMTPat (mat_add #n #k1 (mat_col_cons c1 m1) (mat_col_cons c2 m2))]

val mat_neg_col_cons (#n #k: nat) (#k1: pos{k1 == k + 1}) (c: cvec n) (m: gmat n k)
  : Lemma (mat_neg #n #k1 (mat_col_cons c m) == mat_col_cons (vec_neg c) (mat_neg m))
          [SMTPat (mat_neg #n #k1 (mat_col_cons c m))]

val vec_outer_col_cons (#n #k: nat) (c: cvec n) (y: num) (r: rvec k)
  : Lemma (vec_outer c (VCons y r) == mat_col_cons (vec_scalar_mul c y) (vec_outer c r))

(* mat_block a b c d is [[a, b], [c, d]] *)
val mat_block (#n1 #n2: nat) (a: mat n1) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2) : mat (n1 + n2)

val mat_split (n1: nat) (#n2: nat) (m: mat (n1 + n2))
  : a: mat n1 & b: gmat n1 n2 & c: gmat n2 n1 & d: mat n2{mat_block a b c d == m}

val mat_block_nil (#n2: nat) (a: mat 0) (b: gmat 0 n2) (c: gmat n2 0) (d: mat n2)
  : Lemma (mat_block a b c d == d) [SMTPat (mat_block #0 #n2 a b c d)]

val mat_block_cons (#n1 #n2: nat) (#k: pos{k == n1 + 1})
    (a0: num) (ab: rvec n1) (ac: cvec n1) (a: mat n1)
    (b0: rvec n2) (b: gmat n1 n2) (c0: cvec n2) (c: gmat n2 n1) (d: mat n2)
  : Lemma (mat_block #k #n2 (MCons a0 ab ac a) (mat_row_cons b0 b) (mat_col_cons c0 c) d
           == MCons a0 (vec_append ab b0) (vec_append ac c0) (mat_block a b c d))
          [SMTPat (mat_block #k #n2 (MCons a0 ab ac a) (mat_row_cons b0 b) (mat_col_cons c0 c) d)]

val mat_block_inj (#n1 #n2: nat) (a1: mat n1) (b1: gmat n1 n2) (c1: gmat n2 n1) (d1: mat n2)
                                 (a2: mat n1) (b2: gmat n1 n2) (c2: gmat n2 n1) (d2: mat n2)
  : Lemma (requires mat_block a1 b1 c1 d1 == mat_block a2 b2 c2 d2)
          (ensures a1 == a2 /\ b1 == b2 /\ c1 == c2 /\ d1 == d2)
          [SMTPat (mat_block a1 b1 c1 d1); SMTPat (mat_block a2 b2 c2 d2)]

val mat_block_mcons (#n: nat) (a: num) (b: rvec n) (c: cvec n) (d: mat n)
  : Lemma (mat_block #1 #n (MCons a VNil VNil MNoRows) (mat_row_cons b MNoRows) (mat_col_cons c (mat_zero #n #0)) d == MCons a b c d)

val mat_id_block (#n1 #n2: nat)
  : Lemma (mat_block (mat_id #n1) (mat_zero #n1 #n2) (mat_zero #n2 #n1) (mat_id #n2) == mat_id)
          [SMTPat (mat_block (mat_id #n1) (mat_zero #n1 #n2) (mat_zero #n2 #n1) (mat_id #n2))]

val mat_zero_block (#n1 #n2: nat)
  : Lemma (mat_block (mat_zero #n1 #n1) (mat_zero #n1 #n2) (mat_zero #n2 #n1) (mat_zero #n2 #n2) == mat_zero)
          [SMTPat (mat_block (mat_zero #n1 #n1) (mat_zero #n1 #n2) (mat_zero #n2 #n1) (mat_zero #n2 #n2))]
