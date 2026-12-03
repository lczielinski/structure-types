module StructureTypes.Block

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Matrix
open StructureTypes.Rect

(* mat_block a bt c d is [[a, b], [c, d]] with b stored by rows *)
val mat_block (#n1 #n2: nat) (a: mat n1) (bt c: rect n2 n1) (d: mat n2) : mat (n1 + n2)

val mat_split (n1: nat) (#n2: nat) (m: mat (n1 + n2))
  : a: mat n1 & bt: rect n2 n1 & c: rect n2 n1 & d: mat n2{mat_block a bt c d == m}

val mat_block_nil (#n2: nat) (a: mat 0) (bt c: rect n2 0) (d: mat n2)
  : Lemma (mat_block a bt c d == d) [SMTPat (mat_block #0 #n2 a bt c d)]

val mat_block_cons (#n1 #n2: nat) (#k: pos{k == n1 + 1})
    (a0: num) (ab: rvec n1) (ac: cvec n1) (a: mat n1)
    (b0: rvec n2) (bt: rect n2 n1) (c0: cvec n2) (c: rect n2 n1) (d: mat n2)
  : Lemma (mat_block #k #n2 (MCons a0 ab ac a) (RCons b0 bt) (RCons c0 c) d
           == MCons a0 (vec_append ab b0) (vec_append ac c0) (mat_block a bt c d))
          [SMTPat (mat_block #k #n2 (MCons a0 ab ac a) (RCons b0 bt) (RCons c0 c) d)]

val mat_block_inj (#n1 #n2: nat) (a1: mat n1) (bt1 c1: rect n2 n1) (d1: mat n2)
                                 (a2: mat n1) (bt2 c2: rect n2 n1) (d2: mat n2)
  : Lemma (requires mat_block a1 bt1 c1 d1 == mat_block a2 bt2 c2 d2)
          (ensures a1 == a2 /\ bt1 == bt2 /\ c1 == c2 /\ d1 == d2)
          [SMTPat (mat_block a1 bt1 c1 d1); SMTPat (mat_block a2 bt2 c2 d2)]

val mat_block_mcons (#n: nat) (a: num) (b: rvec n) (c: cvec n) (d: mat n)
  : Lemma (mat_block #1 #n (MCons a VNil VNil MNil) (RCons b RNil) (RCons c RNil) d == MCons a b c d)

val mat_id_block (#n1 #n2: nat)
  : Lemma (mat_block (mat_id #n1) (rect_zero #n2 #n1) (rect_zero #n2 #n1) (mat_id #n2) == mat_id)
          [SMTPat (mat_block (mat_id #n1) (rect_zero #n2 #n1) (rect_zero #n2 #n1) (mat_id #n2))]

val mat_zero_block (#n1 #n2: nat)
  : Lemma (mat_block (mat_zero #n1) (rect_zero #n2 #n1) (rect_zero #n2 #n1) (mat_zero #n2) == mat_zero)
          [SMTPat (mat_block (mat_zero #n1) (rect_zero #n2 #n1) (rect_zero #n2 #n1) (mat_zero #n2))]
