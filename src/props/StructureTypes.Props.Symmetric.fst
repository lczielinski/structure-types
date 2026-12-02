module StructureTypes.Props.Symmetric

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Matrix

let rec symmetric (#n: nat) (m: mat n) : prop =
  match m with
  | MNil -> True
  | MCons _ b c m' -> b == c /\ symmetric m'

let symmetric_cons (#n: nat) (#k: pos{k == n + 1}) (a: num) (b: rvec n) (c: cvec n) (m: mat n)
  : Lemma (requires symmetric #k (MCons a b c m)) (ensures b == c /\ symmetric m)
          [SMTPat (symmetric #k (MCons a b c m))] = ()

let rec symmetric_eq_transpose (#n: nat) (m: mat n)
  : Lemma (symmetric m <==> m == mat_transpose m) =
  match m with
  | MNil -> ()
  | MCons _ _ _ m' -> symmetric_eq_transpose m'
