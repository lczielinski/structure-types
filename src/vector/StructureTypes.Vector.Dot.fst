module StructureTypes.Vector.Dot

open StructureTypes.Scalar
open StructureTypes.Scalar.Lemmas
open StructureTypes.Vector
open StructureTypes.Vector.Add
open StructureTypes.Vector.Scale

let rec vec_dot_comm (#n: nat) (u v: vec n) : Lemma (vec_dot u v == vec_dot v u) =
  match u with
  | VNil -> ()
  | VCons x u' -> let VCons y v' = v in vec_dot_comm u' v'; scalar_mul_comm x y

let rec vec_dot_neg_r (#n: nat) (r: rvec n) (c: cvec n)
  : Lemma (vec_dot r (vec_neg c) == scalar_neg (vec_dot r c))
          [SMTPat (vec_dot r (vec_neg c))] =
  match r with
  | VNil -> ()
  | VCons _ r' -> let VCons _ c' = c in vec_dot_neg_r r' c'

let rec vec_dot_neg_l (#n: nat) (r: rvec n) (c: cvec n)
  : Lemma (vec_dot (vec_neg r) c == scalar_neg (vec_dot r c)) =
  match r with
  | VNil -> ()
  | VCons x r' ->
    let VCons y c' = c in
    vec_dot_neg_l r' c';
    scalar_mul_neg_l x y

let rec vec_dot_add_r (#n: nat) (r: rvec n) (c1 c2: cvec n)
  : Lemma (vec_dot r (vec_add c1 c2) == scalar_add (vec_dot r c1) (vec_dot r c2)) =
  match r with
  | VNil -> ()
  | VCons x r' ->
    let VCons y1 u1 = c1 in
    let VCons y2 u2 = c2 in
    vec_dot_add_r r' u1 u2;
    scalar_mul_add_r x y1 y2;
    scalar_add_middle_swap (scalar_mul x y1) (scalar_mul x y2) (vec_dot r' u1) (vec_dot r' u2)

let rec vec_dot_add_l (#n: nat) (r1 r2: rvec n) (c: cvec n)
  : Lemma (vec_dot (vec_add r1 r2) c == scalar_add (vec_dot r1 c) (vec_dot r2 c)) =
  match c with
  | VNil -> ()
  | VCons y c' ->
    let VCons x1 r1' = r1 in
    let VCons x2 r2' = r2 in
    vec_dot_add_l r1' r2' c';
    scalar_add_middle_swap (scalar_mul x1 y) (scalar_mul x2 y) (vec_dot r1' c') (vec_dot r2' c')

let rec vec_dot_scalar_mul_r (#n: nat) (r: rvec n) (c: cvec n) (a: num)
  : Lemma (vec_dot r (vec_scalar_mul c a) == scalar_mul (vec_dot r c) a)
          [SMTPat (vec_dot r (vec_scalar_mul c a))] =
  match r with
  | VNil -> ()
  | VCons x r' ->
    let VCons y c' = c in
    vec_dot_scalar_mul_r r' c' a;
    scalar_mul_assoc x y a

let rec vec_dot_scalar_mul_l (#n: nat) (r: rvec n) (c: cvec n) (a: num)
  : Lemma (vec_dot (vec_scalar_mul r a) c == scalar_mul (vec_dot r c) a) =
  match r with
  | VNil -> ()
  | VCons x r' ->
    let VCons y c' = c in
    vec_dot_scalar_mul_l r' c' a;
    scalar_mul_swap_r x a y

let vec_dot_scalar_div_l (#n: nat) (r: rvec n) (c: cvec n) (a: num{scalar_is_nnz a})
  : Lemma (vec_dot (vec_scalar_div r a) c == scalar_div (vec_dot r c) a)
          [SMTPat (vec_dot (vec_scalar_div r a) c)] =
  vec_dot_scalar_mul_l (vec_scalar_div r a) c a;
  scalar_mul_cancel_r (vec_dot (vec_scalar_div r a) c) (scalar_div (vec_dot r c) a) a

(* rows with the same dot product against every col are equal *)
let rec vec_ext (#n: nat) (r1 r2: rvec n)
  : Lemma (requires forall (c: cvec n). vec_dot r1 c == vec_dot r2 c) (ensures r1 == r2) =
  match r1 with
  | VNil -> ()
  | VCons #m x r1' ->
    let VCons y r2' = r2 in
    let e : cvec n = VCons scalar_one (vec_zero #m) in
    assert (vec_dot r1 e == vec_dot r2 e);
    let aux (c': cvec m) : Lemma (vec_dot r1' c' == vec_dot r2' c') =
      let c : cvec n = VCons scalar_zero c' in
      assert (vec_dot r1 c == vec_dot r2 c)
    in
    FStar.Classical.forall_intro aux;
    vec_ext r1' r2'
