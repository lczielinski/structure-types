module StructureTypes.Props.Band

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Support
open StructureTypes.Matrix

(* zero more than p below the diagonal *)
let rec lower_band (#n: nat) (p: nat) (m: mat n) : prop =
  match m with
  | MNoRows -> True
  | MCons _ _ c m' -> vec_is_zero_from p c /\ lower_band p m'

(* zero more than q above the diagonal *)
let rec upper_band (#n: nat) (q: nat) (m: mat n) : prop =
  match m with
  | MNoRows -> True
  | MCons _ b _ m' -> vec_is_zero_from q b /\ upper_band q m'

let banded (#n: nat) (p q: nat) (m: mat n) : prop = lower_band p m /\ upper_band q m

let diagonal (#n: nat) (m: mat n) : prop = banded 0 0 m

let tridiagonal (#n: nat) (m: mat n) : prop = banded 1 1 m

let lower_bidiagonal (#n: nat) (m: mat n) : prop = banded 1 0 m

let upper_bidiagonal (#n: nat) (m: mat n) : prop = banded 0 1 m

let upper_hessenberg (#n: nat) (m: mat n) : prop = lower_band 1 m

let lower_band_cons (#n: nat) (#k: pos{k == n + 1}) (p: nat) (a: num) (b: rvec n) (c: cvec n) (m: mat n)
  : Lemma (requires lower_band #k p (MCons a b c m)) (ensures vec_is_zero_from p c /\ lower_band p m)
          [SMTPat (lower_band #k p (MCons a b c m))] = ()

let upper_band_cons (#n: nat) (#k: pos{k == n + 1}) (q: nat) (a: num) (b: rvec n) (c: cvec n) (m: mat n)
  : Lemma (requires upper_band #k q (MCons a b c m)) (ensures vec_is_zero_from q b /\ upper_band q m)
          [SMTPat (upper_band #k q (MCons a b c m))] = ()

let rec lower_band_mono (#n: nat) (p q: nat) (m: mat n)
  : Lemma (requires lower_band p m /\ p <= q) (ensures lower_band q m)
          [SMTPat (lower_band p m); SMTPat (lower_band q m)] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> lower_band_mono p q m'

let rec upper_band_mono (#n: nat) (p q: nat) (m: mat n)
  : Lemma (requires upper_band p m /\ p <= q) (ensures upper_band q m)
          [SMTPat (upper_band p m); SMTPat (upper_band q m)] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> upper_band_mono p q m'

(* every n x n matrix has lower bandwidth n - 1 *)
let rec lower_band_full (#n: nat) (p: nat) (m: mat n)
  : Lemma (requires n <= p + 1) (ensures lower_band p m) [SMTPat (lower_band p m)] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> lower_band_full p m'

(* every n x n matrix has upper bandwidth n - 1 *)
let rec upper_band_full (#n: nat) (q: nat) (m: mat n)
  : Lemma (requires n <= q + 1) (ensures upper_band q m) [SMTPat (upper_band q m)] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> upper_band_full q m'

let rec lower_band_mat_id (#n: nat) (p: nat)
  : Lemma (lower_band p (mat_id #n)) [SMTPat (lower_band p (mat_id #n))] =
  if n = 0 then () else lower_band_mat_id #(n - 1) p

let rec upper_band_mat_id (#n: nat) (q: nat)
  : Lemma (upper_band q (mat_id #n)) [SMTPat (upper_band q (mat_id #n))] =
  if n = 0 then () else upper_band_mat_id #(n - 1) q

let rec lower_band_mat_transpose (#n: nat) (p: nat) (m: mat n)
  : Lemma (lower_band p (mat_transpose m) <==> upper_band p m)
          [SMTPat (lower_band p (mat_transpose m))] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> lower_band_mat_transpose p m'

let rec upper_band_mat_transpose (#n: nat) (q: nat) (m: mat n)
  : Lemma (upper_band q (mat_transpose m) <==> lower_band q m)
          [SMTPat (upper_band q (mat_transpose m))] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> upper_band_mat_transpose q m'

let rec lower_band_mat_add (#n: nat) (p: nat) (m1 m2: mat n)
  : Lemma (requires lower_band p m1 /\ lower_band p m2) (ensures lower_band p (mat_add m1 m2))
          [SMTPat (lower_band p (mat_add m1 m2))] =
  match m1 with
  | MNoRows -> ()
  | MCons _ _ _ m1' -> let MCons _ _ _ m2' = m2 in lower_band_mat_add p m1' m2'

let rec upper_band_mat_add (#n: nat) (q: nat) (m1 m2: mat n)
  : Lemma (requires upper_band q m1 /\ upper_band q m2) (ensures upper_band q (mat_add m1 m2))
          [SMTPat (upper_band q (mat_add m1 m2))] =
  match m1 with
  | MNoRows -> ()
  | MCons _ _ _ m1' -> let MCons _ _ _ m2' = m2 in upper_band_mat_add q m1' m2'

let rec lower_band_mat_neg (#n: nat) (p: nat) (m: mat n)
  : Lemma (requires lower_band p m) (ensures lower_band p (mat_neg m))
          [SMTPat (lower_band p (mat_neg m))] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> lower_band_mat_neg p m'

let rec upper_band_mat_neg (#n: nat) (q: nat) (m: mat n)
  : Lemma (requires upper_band q m) (ensures upper_band q (mat_neg m))
          [SMTPat (upper_band q (mat_neg m))] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> upper_band_mat_neg q m'

let rec lower_band_vec_outer (#n: nat) (p: nat) (c: cvec n) (r: rvec n)
  : Lemma (requires vec_is_zero_from p c) (ensures lower_band p (vec_outer c r))
          [SMTPat (lower_band p (vec_outer c r))] =
  match c with
  | VNil -> ()
  | VCons _ c' -> let VCons _ r' = r in lower_band_vec_outer p c' r'

let rec upper_band_vec_outer (#n: nat) (q: nat) (c: cvec n) (r: rvec n)
  : Lemma (requires vec_is_zero_from q r) (ensures upper_band q (vec_outer c r))
          [SMTPat (upper_band q (vec_outer c r))] =
  match c with
  | VNil -> ()
  | VCons _ c' -> let VCons _ r' = r in upper_band_vec_outer q c' r'

let lower_band_mat_schur (#n: pos) (#k: nat{k == n - 1}) (p: nat) (m: mat n)
  : Lemma (requires lower_band p m /\ top_left_nnz m) (ensures lower_band #k p (mat_schur m))
          [SMTPat (lower_band #k p (mat_schur m))] = ()

let upper_band_mat_schur (#n: pos) (#k: nat{k == n - 1}) (q: nat) (m: mat n)
  : Lemma (requires upper_band q m /\ top_left_nnz m) (ensures upper_band #k q (mat_schur m))
          [SMTPat (upper_band #k q (mat_schur m))] = ()

(* if v is zero from k, m v is zero from p + k *)
let rec lower_band_mat_vec_mul (#n: nat) (p k j: nat) (m: mat n) (v: cvec n)
  : Lemma (requires lower_band p m /\ vec_is_zero_from k v /\ p + k <= j)
          (ensures vec_is_zero_from j (mat_vec_mul m v))
          [SMTPat (vec_is_zero_from j (mat_vec_mul m v)); SMTPat (lower_band p m); SMTPat (vec_is_zero_from k v)] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> let VCons _ v' = v in if k = 0 then () else lower_band_mat_vec_mul p (k - 1) (j - 1) m' v'

(* if v is zero from k, v m is zero from q + k *)
let rec upper_band_vec_mat_mul (#n: nat) (q k j: nat) (v: rvec n) (m: mat n)
  : Lemma (requires upper_band q m /\ vec_is_zero_from k v /\ q + k <= j)
          (ensures vec_is_zero_from j (vec_mat_mul v m))
          [SMTPat (vec_is_zero_from j (vec_mat_mul v m)); SMTPat (upper_band q m); SMTPat (vec_is_zero_from k v)] =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> let VCons _ v' = v in if k = 0 then () else upper_band_vec_mat_mul q (k - 1) (j - 1) v' m'

let rec lower_band_mat_mul (#n: nat) (p1 p2 p: nat) (m1 m2: mat n)
  : Lemma (requires lower_band p1 m1 /\ lower_band p2 m2 /\ p1 + p2 <= p)
          (ensures lower_band p (mat_mul m1 m2))
          [SMTPat (lower_band p (mat_mul m1 m2)); SMTPat (lower_band p1 m1); SMTPat (lower_band p2 m2)] =
  match m1 with
  | MNoRows -> ()
  | MCons _ _ c1 m1' ->
    let MCons _ b2 c2 m2' = m2 in
    vec_is_zero_from_mono p1 p c1;
    lower_band_mat_vec_mul p1 p2 p m1' c2;
    lower_band_vec_outer p c1 b2;
    lower_band_mat_mul p1 p2 p m1' m2'

let rec upper_band_mat_mul (#n: nat) (q1 q2 q: nat) (m1 m2: mat n)
  : Lemma (requires upper_band q1 m1 /\ upper_band q2 m2 /\ q1 + q2 <= q)
          (ensures upper_band q (mat_mul m1 m2))
          [SMTPat (upper_band q (mat_mul m1 m2)); SMTPat (upper_band q1 m1); SMTPat (upper_band q2 m2)] =
  match m1 with
  | MNoRows -> ()
  | MCons _ b1 c1 m1' ->
    let MCons _ b2 _ m2' = m2 in
    vec_is_zero_from_mono q2 q b2;
    upper_band_vec_mat_mul q2 q1 q b1 m2';
    upper_band_vec_outer q c1 b2;
    upper_band_mat_mul q1 q2 q m1' m2'
