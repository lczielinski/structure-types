module StructureTypes.Rect

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Matrix

(* RCons v m is the rectangular matrix [v | m] *)
noeq type rect (n: nat) : nat -> Type =
  | RNil : rect n 0
  | RCons : #k: nat -> cvec n -> rect n k -> rect n (k + 1)

let rec rect_zero (#n #k: nat) : rect n k =
  if k = 0 then RNil else RCons vec_zero (rect_zero #n #(k - 1))

let rect_is_zero (#n #k: nat) (m: rect n k) : prop = m == rect_zero

val rect_vec_mul (#n #k: nat) (m: rect n k) (x: cvec k) : y: cvec n
  {vec_is_zero x ==> vec_is_zero y}

(* dot r with each col of m *)
val vec_rect_mul (#n #k: nat) (r: rvec n) (m: rect n k) : rvec k

(* col j is c scaled by r_j *)
val vec_rect_outer (#n #k: nat) (c: cvec n) (r: rvec k) : rect n k

val rect_add (#n #k: nat) (m1 m2: rect n k) : rect n k

val rect_neg (#n #k: nat) (m: rect n k) : rect n k

let rect_sub (#n #k: nat) (m1 m2: rect n k) : rect n k = rect_add m1 (rect_neg m2)

(* project each col of m onto q *)
let rect_proj (#n #k: nat) (m: rect n k) (q: cvec n) : rect n k = vec_rect_outer q (vec_rect_mul q m)

(* remove q from m *)
let rect_reject (#n #k: nat) (m: rect n k) (q: cvec n) : rect n k = rect_sub m (rect_proj m q)

(* n x k matrix times k x k matrix *)
val rect_mat_mul (#n #k: nat) (q: rect n k) (r: mat k) : m: rect n k
  {k == 0 ==> m == q}

(* m applied to each col of q *)
val mat_rect_mul (#n #k: nat) (m: mat n) (q: rect n k) : rect n k

(* x^T y *)
val rect_rect_mul (#n #k: nat) (x y: rect n k) : mat k

(* x y^T *)
val rect_outer (#n #k: nat) (x y: rect n k) : r: mat n{k == 0 ==> mat_is_zero r}

val rect_vec_mul_cons (#n #k: nat) (#j: pos{j == k + 1}) (v: cvec n) (m: rect n k) (x: num) (y: cvec k)
  : Lemma (rect_vec_mul #n #j (RCons v m) (VCons x y) == vec_add (vec_scalar_mul v x) (rect_vec_mul m y))
          [SMTPat (rect_vec_mul #n #j (RCons v m) (VCons x y))]

val vec_rect_mul_cons (#n #k: nat) (#j: pos{j == k + 1}) (r: rvec n) (v: cvec n) (m: rect n k)
  : Lemma (vec_rect_mul #n #j r (RCons v m) == VCons (vec_dot r v) (vec_rect_mul r m))
          [SMTPat (vec_rect_mul #n #j r (RCons v m))]

val vec_rect_outer_cons (#n #k: nat) (#j: pos{j == k + 1}) (c: cvec n) (y: num) (r: rvec k)
  : Lemma (vec_rect_outer #n #j c (VCons y r) == RCons (vec_scalar_mul c y) (vec_rect_outer c r))
          [SMTPat (vec_rect_outer #n #j c (VCons y r))]

val rect_add_cons (#n #k: nat) (#j: pos{j == k + 1}) (v1: cvec n) (m1: rect n k) (v2: cvec n) (m2: rect n k)
  : Lemma (rect_add #n #j (RCons v1 m1) (RCons v2 m2) == RCons (vec_add v1 v2) (rect_add m1 m2))
          [SMTPat (rect_add #n #j (RCons v1 m1) (RCons v2 m2))]

val rect_neg_cons (#n #k: nat) (#j: pos{j == k + 1}) (v: cvec n) (m: rect n k)
  : Lemma (rect_neg #n #j (RCons v m) == RCons (vec_neg v) (rect_neg m))
          [SMTPat (rect_neg #n #j (RCons v m))]

val rect_mat_mul_cons (#n #k: nat) (#j: pos{j == k + 1})
    (q: cvec n) (qs: rect n k) (a: num) (b: rvec k) (c: cvec k) (r: mat k)
  : Lemma (rect_mat_mul #n #j (RCons q qs) (MCons a b c r)
           == RCons (vec_add (vec_scalar_mul q a) (rect_vec_mul qs c))
                    (rect_add (vec_rect_outer q b) (rect_mat_mul qs r)))
          [SMTPat (rect_mat_mul #n #j (RCons q qs) (MCons a b c r))]

val mat_rect_mul_cons (#n #k: nat) (#j: pos{j == k + 1}) (m: mat n) (v: cvec n) (q: rect n k)
  : Lemma (mat_rect_mul #n #j m (RCons v q) == RCons (mat_vec_mul m v) (mat_rect_mul m q))
          [SMTPat (mat_rect_mul #n #j m (RCons v q))]

val rect_rect_mul_cons (#n #k: nat) (#j: pos{j == k + 1}) (x0: cvec n) (x: rect n k) (y0: cvec n) (y: rect n k)
  : Lemma (rect_rect_mul #n #j (RCons x0 x) (RCons y0 y)
           == MCons (vec_dot x0 y0) (vec_rect_mul x0 y) (vec_rect_mul y0 x) (rect_rect_mul x y))
          [SMTPat (rect_rect_mul #n #j (RCons x0 x) (RCons y0 y))]

val rect_outer_cons (#n #k: nat) (#j: pos{j == k + 1}) (x0: cvec n) (x: rect n k) (y0: cvec n) (y: rect n k)
  : Lemma (rect_outer #n #j (RCons x0 x) (RCons y0 y) == mat_add (vec_outer x0 y0) (rect_outer x y))
          [SMTPat (rect_outer #n #j (RCons x0 x) (RCons y0 y))]
