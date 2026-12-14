module StructureTypes.Hodlr

open StructureTypes.Vector
open StructureTypes.Vector.Scale
open StructureTypes.Vector.Append
open StructureTypes.Matrix
open StructureTypes.Matrix.Add
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Outer
open StructureTypes.Matrix.Mul
open StructureTypes.Block
open StructureTypes.Block.Apply
open StructureTypes.Block.Add

(* u1 v1^T + ... + ur vr^T, an n x k block of rank at most r *)
noeq type lowrank (n k: nat) =
  | LNil : lowrank n k
  | LCons : cvec n -> rvec k -> lowrank n k -> lowrank n k

let rec lowrank_mat (#n #k: nat) (l: lowrank n k) : gmat n k =
  match l with
  | LNil -> mat_zero
  | LCons u v l' -> mat_add (vec_outer u v) (lowrank_mat l')

let rec lowrank_rank (#n #k: nat) (l: lowrank n k) : nat =
  match l with
  | LNil -> 0
  | LCons _ _ l' -> lowrank_rank l' + 1

(* HNode a b c d is [[a, b], [c, d]] with a and d again hodlr and b, c low rank *)
noeq type hodlr : nat -> Type =
  | HLeaf : #n: nat -> mat n -> hodlr n
  | HNode : #n1: pos -> #n2: pos -> hodlr n1 -> lowrank n1 n2 -> lowrank n2 n1 -> hodlr n2 -> hodlr (n1 + n2)

let rec hodlr_mat (#n: nat) (h: hodlr n) : mat n =
  match h with
  | HLeaf m -> m
  | HNode a b c d -> mat_block (hodlr_mat a) (lowrank_mat b) (lowrank_mat c) (hodlr_mat d)

(* every off-diagonal block has rank at most r *)
let rec hodlr_rank (#n: nat) (r: nat) (h: hodlr n) : prop =
  match h with
  | HLeaf _ -> True
  | HNode a b c d -> lowrank_rank b <= r /\ lowrank_rank c <= r /\ hodlr_rank r a /\ hodlr_rank r d

let mat_vec_mul_lowrank_cons (#n #k: nat) (u: cvec n) (v: rvec k) (l: lowrank n k) (x: cvec k)
  : Lemma (mat_vec_mul (lowrank_mat (LCons u v l)) x
           == vec_add (vec_scalar_mul u (vec_dot v x)) (mat_vec_mul (lowrank_mat l) x))
          [SMTPat (mat_vec_mul (lowrank_mat (LCons u v l)) x)] =
  mat_vec_mul_add_l (vec_outer u v) (lowrank_mat l) x;
  mat_vec_mul_vec_outer_l u v x

let mat_mul_lowrank_nil (#n #k #j: nat) (m: gmat n k)
  : Lemma (mat_mul m (lowrank_mat (LNil #k #j)) == mat_zero) [SMTPat (mat_mul m (lowrank_mat (LNil #k #j)))] =
  let aux (x: cvec j) : Lemma (mat_vec_mul (mat_mul m (mat_zero #k #j)) x == mat_vec_mul (mat_zero #n #j) x) =
    mat_vec_mul_assoc m (mat_zero #k #j) x
  in
  FStar.Classical.forall_intro aux;
  mat_ext (mat_mul m (mat_zero #k #j)) mat_zero

let mat_mul_lowrank_cons (#n #k #j: nat) (m: gmat n k) (u: cvec k) (v: rvec j) (l: lowrank k j)
  : Lemma (mat_mul m (lowrank_mat (LCons u v l))
           == mat_add (vec_outer (mat_vec_mul m u) v) (mat_mul m (lowrank_mat l)))
          [SMTPat (mat_mul m (lowrank_mat (LCons u v l)))] =
  let ml = lowrank_mat l in
  let lhs = mat_mul m (lowrank_mat (LCons u v l)) in
  let rhs = mat_add (vec_outer (mat_vec_mul m u) v) (mat_mul m ml) in
  let aux (x: cvec j) : Lemma (mat_vec_mul lhs x == mat_vec_mul rhs x) =
    let t = vec_dot v x in
    mat_vec_mul_assoc m (lowrank_mat (LCons u v l)) x;
    mat_vec_mul_add_r m (vec_scalar_mul u t) (mat_vec_mul ml x);
    mat_vec_mul_scalar_mul_r m u t;
    mat_vec_mul_add_l (vec_outer (mat_vec_mul m u) v) (mat_mul m ml) x;
    mat_vec_mul_vec_outer_l (mat_vec_mul m u) v x;
    mat_vec_mul_assoc m ml x
  in
  FStar.Classical.forall_intro aux;
  mat_ext lhs rhs

let vec_outer_block (#n1 #n2: nat) (u1: cvec n1) (u2: cvec n2) (v1: rvec n1) (v2: rvec n2)
  : Lemma (vec_outer (vec_append u1 u2) (vec_append v1 v2)
           == mat_block (vec_outer u1 v1) (vec_outer u1 v2) (vec_outer u2 v1) (vec_outer u2 v2)) =
  let k = n1 + n2 in
  let lhs : mat k = vec_outer (vec_append u1 u2) (vec_append v1 v2) in
  let rhs : mat k = mat_block (vec_outer u1 v1) (vec_outer u1 v2) (vec_outer u2 v1) (vec_outer u2 v2) in
  let aux (x: cvec k) : Lemma (mat_vec_mul lhs x == mat_vec_mul rhs x) =
    let (|x1, x2|) = vec_split n1 #n2 x in
    let t1 = vec_dot v1 x1 in
    let t2 = vec_dot v2 x2 in
    mat_vec_mul_vec_outer_l (vec_append u1 u2) (vec_append v1 v2) x;
    mat_vec_mul_block #n1 #n2 #k (vec_outer u1 v1) (vec_outer u1 v2) (vec_outer u2 v1) (vec_outer u2 v2) x1 x2;
    mat_vec_mul_vec_outer_l u1 v1 x1;
    mat_vec_mul_vec_outer_l u1 v2 x2;
    mat_vec_mul_vec_outer_l u2 v1 x1;
    mat_vec_mul_vec_outer_l u2 v2 x2;
    vec_scalar_mul_add_r u1 t1 t2;
    vec_scalar_mul_add_r u2 t1 t2
  in
  FStar.Classical.forall_intro aux;
  mat_ext lhs rhs

let rec lowrank_append (#n #k: nat) (l1 l2: lowrank n k)
  : l: lowrank n k{lowrank_mat l == mat_add (lowrank_mat l1) (lowrank_mat l2)} =
  match l1 with
  | LNil -> l2
  | LCons u v l1' ->
    mat_add_assoc (vec_outer u v) (lowrank_mat l1') (lowrank_mat l2);
    LCons u v (lowrank_append l1' l2)

let rec lowrank_neg (#n #k: nat) (l: lowrank n k) : l': lowrank n k{lowrank_mat l' == mat_neg (lowrank_mat l)} =
  match l with
  | LNil -> mat_neg_zero #n #k; LNil
  | LCons u v l1 ->
    vec_outer_neg_l u v;
    mat_neg_add (vec_outer u v) (lowrank_mat l1);
    LCons (vec_neg u) v (lowrank_neg l1)

(* cut each term into its four blocks *)
let rec lowrank_split (n1: nat) (#n2: nat) (l: lowrank (n1 + n2) (n1 + n2))
  : l11: lowrank n1 n1 & l12: lowrank n1 n2 & l21: lowrank n2 n1 & l22: lowrank n2 n2
    {lowrank_mat l == mat_block (lowrank_mat l11) (lowrank_mat l12) (lowrank_mat l21) (lowrank_mat l22)} =
  match l with
  | LNil -> mat_zero_block #n1 #n2; (|LNil, LNil, LNil, LNil|)
  | LCons u v l' ->
    let (|u1, u2|) = vec_split n1 #n2 u in
    let (|v1, v2|) = vec_split n1 #n2 v in
    let (|l11, l12, l21, l22|) = lowrank_split n1 l' in
    vec_outer_block u1 u2 v1 v2;
    (|LCons u1 v1 l11, LCons u1 v2 l12, LCons u2 v1 l21, LCons u2 v2 l22|)

(* subtract l from h, growing the off-diagonal ranks *)
let rec hodlr_sub_lowrank (#n: nat) (h: hodlr n) (l: lowrank n n)
  : h': hodlr n{hodlr_mat h' == mat_sub (hodlr_mat h) (lowrank_mat l)} =
  match h with
  | HLeaf m -> HLeaf (mat_sub m (lowrank_mat l))
  | HNode #n1 #n2 a b c d ->
    let (|l11, l12, l21, l22|) = lowrank_split n1 #n2 l in
    HNode (hodlr_sub_lowrank a l11) (lowrank_append b (lowrank_neg l12))
          (lowrank_append c (lowrank_neg l21)) (hodlr_sub_lowrank d l22)
