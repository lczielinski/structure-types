module StructureTypes.Rect.Apply

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Dot
open StructureTypes.Rect

let rec rect_vec_mul_add_l (#n #k: nat) (m1 m2: rect n k) (x: cvec k)
  : Lemma (rect_vec_mul (rect_add m1 m2) x == vec_add (rect_vec_mul m1 x) (rect_vec_mul m2 x)) =
  match m1 with
  | RNil -> ()
  | RCons v1 m1' ->
    let RCons v2 m2' = m2 in
    let VCons x1 x' = x in
    rect_vec_mul_add_l m1' m2' x';
    vec_add_middle_swap (vec_scalar_mul v1 x1) (vec_scalar_mul v2 x1) (rect_vec_mul m1' x') (rect_vec_mul m2' x')

let rec rect_vec_mul_neg_l (#n #k: nat) (m: rect n k) (x: cvec k)
  : Lemma (rect_vec_mul (rect_neg m) x == vec_neg (rect_vec_mul m x)) =
  match m with
  | RNil -> ()
  | RCons v m' ->
    let VCons x1 x' = x in
    rect_vec_mul_neg_l m' x';
    vec_scalar_mul_neg_l v x1

let rec rect_vec_mul_scalar_mul_r (#n #k: nat) (m: rect n k) (x: cvec k) (s: num)
  : Lemma (rect_vec_mul m (vec_scalar_mul x s) == vec_scalar_mul (rect_vec_mul m x) s) =
  match m with
  | RNil -> ()
  | RCons v m' ->
    let VCons x1 x' = x in
    rect_vec_mul_scalar_mul_r m' x' s;
    vec_scalar_mul_assoc v x1 s

let rec rect_vec_mul_vec_rect_outer_l (#n #k: nat) (c: cvec n) (r: rvec k) (x: cvec k)
  : Lemma (rect_vec_mul (vec_rect_outer c r) x == vec_scalar_mul c (vec_dot r x)) =
  match r with
  | VNil -> ()
  | VCons y r' ->
    let VCons x1 x' = x in
    rect_vec_mul_vec_rect_outer_l c r' x';
    vec_scalar_mul_assoc c y x1;
    vec_scalar_mul_add_r c (scalar_mul y x1) (vec_dot r' x')

let rec rect_vec_mul_add_r (#n #k: nat) (m: rect n k) (x y: cvec k)
  : Lemma (rect_vec_mul m (vec_add x y) == vec_add (rect_vec_mul m x) (rect_vec_mul m y)) =
  match m with
  | RNil -> ()
  | RCons v m' ->
    let VCons x1 x' = x in
    let VCons y1 y' = y in
    rect_vec_mul_add_r m' x' y';
    vec_scalar_mul_add_r v x1 y1;
    vec_add_middle_swap (vec_scalar_mul v x1) (vec_scalar_mul v y1) (rect_vec_mul m' x') (rect_vec_mul m' y')

let rec vec_rect_mul_add_l (#n #k: nat) (r1 r2: rvec n) (m: rect n k)
  : Lemma (vec_rect_mul (vec_add r1 r2) m == vec_add (vec_rect_mul r1 m) (vec_rect_mul r2 m)) =
  match m with
  | RNil -> ()
  | RCons v m' -> vec_rect_mul_add_l r1 r2 m'; vec_dot_add_l r1 r2 v

let rec vec_rect_mul_add_r (#n #k: nat) (r: rvec n) (m1 m2: rect n k)
  : Lemma (vec_rect_mul r (rect_add m1 m2) == vec_add (vec_rect_mul r m1) (vec_rect_mul r m2)) =
  match m1 with
  | RNil -> ()
  | RCons v1 m1' -> let RCons v2 m2' = m2 in vec_rect_mul_add_r r m1' m2'; vec_dot_add_r r v1 v2

let rec vec_rect_mul_scalar_mul_l (#n #k: nat) (r: rvec n) (m: rect n k) (a: num)
  : Lemma (vec_rect_mul (vec_scalar_mul r a) m == vec_scalar_mul (vec_rect_mul r m) a) =
  match m with
  | RNil -> ()
  | RCons v m' -> vec_rect_mul_scalar_mul_l r m' a; vec_dot_scalar_mul_l r v a

let rec vec_rect_mul_vec_rect_outer (#n #k: nat) (v c: cvec n) (r: rvec k)
  : Lemma (vec_rect_mul v (vec_rect_outer c r) == vec_scalar_mul r (vec_dot v c)) =
  match r with
  | VNil -> ()
  | VCons y r' -> vec_rect_mul_vec_rect_outer v c r'; scalar_mul_comm (vec_dot v c) y

let rec vec_dot_rect_vec_mul (#n #k: nat) (r: rvec n) (m: rect n k) (x: cvec k)
  : Lemma (vec_dot r (rect_vec_mul m x) == vec_dot (vec_rect_mul r m) x) =
  match m with
  | RNil -> ()
  | RCons v m' ->
    let VCons x1 x' = x in
    vec_dot_rect_vec_mul r m' x';
    vec_dot_add_r r (vec_scalar_mul v x1) (rect_vec_mul m' x')

let rec rect_vec_mul_zero_l (#n #k: nat) (x: cvec k)
  : Lemma (vec_is_zero (rect_vec_mul (rect_zero #n #k) x)) [SMTPat (rect_vec_mul (rect_zero #n #k) x)] =
  match x with
  | VNil -> ()
  | VCons _ x' -> rect_vec_mul_zero_l #n x'

let rec vec_rect_mul_zero_r (#n #k: nat) (r: rvec n)
  : Lemma (vec_is_zero (vec_rect_mul r (rect_zero #n #k))) [SMTPat (vec_rect_mul r (rect_zero #n #k))] =
  if k = 0 then () else vec_rect_mul_zero_r #n #(k - 1) r

let rec rect_vec_mul_neg_r (#n #k: nat) (m: rect n k) (x: cvec k)
  : Lemma (rect_vec_mul m (vec_neg x) == vec_neg (rect_vec_mul m x)) =
  match m with
  | RNil -> ()
  | RCons v m' -> let VCons x1 x' = x in rect_vec_mul_neg_r m' x'

let rec vec_rect_mul_zero_l (#n #k: nat) (m: rect n k)
  : Lemma (vec_is_zero (vec_rect_mul (vec_zero #n) m)) [SMTPat (vec_rect_mul (vec_zero #n) m)] =
  match m with
  | RNil -> ()
  | RCons _ m' -> vec_rect_mul_zero_l m'

let rec vec_rect_mul_neg_r (#n #k: nat) (r: rvec n) (m: rect n k)
  : Lemma (vec_rect_mul r (rect_neg m) == vec_neg (vec_rect_mul r m)) =
  match m with
  | RNil -> ()
  | RCons v m' -> vec_rect_mul_neg_r r m'
