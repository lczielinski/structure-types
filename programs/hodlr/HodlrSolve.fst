module HodlrSolve

open StructureTypes.All
open CholeskySolve
open HodlrMatvec

(* m times each u_i *)
let rec lowrank_mul_l (#n #k: nat) (#m: gmat n k) (f: (x: cvec k -> y: cvec n{y == mat_vec_mul m x}))
    (#j: nat) (l: lowrank k j)
  : l': lowrank n j{lowrank_mat l' == mat_mul m (lowrank_mat l)} =
  match l with
  | LNil -> LNil
  | LCons u v l' -> LCons (f u) v (lowrank_mul_l #_ #_ #m f l')

(* m^-1 times each u_i *)
let rec lowrank_solve (#n #k: nat) (#m: mat n) (solve: (y: cvec n -> x: cvec n{mat_vec_mul m x == y}))
    (l: lowrank n k)
  : w: lowrank n k{mat_mul m (lowrank_mat w) == lowrank_mat l} =
  match l with
  | LNil -> LNil
  | LCons u v l' -> LCons (solve u) v (lowrank_solve #_ #_ #m solve l')

let rec hodlr_solve (#n: nat) (h: hodlr n{spd (hodlr_mat h)}) (f: cvec n)
  : x: cvec n{mat_vec_mul (hodlr_mat h) x == f} =
  match h with
  | HLeaf m -> cholesky_solve m f
  | HNode #n1 #n2 a b c d ->
    let (|f1, f2|) = vec_split n1 #n2 f in
    let w = lowrank_solve #_ #_ #(hodlr_mat a) (hodlr_solve a) b in                    (* a^-1 b *)
    let s = hodlr_sub_lowrank d (lowrank_mul_l #_ #_ #(lowrank_mat c) (lowrank_vec_mul c) w) in  (* d - c a^-1 b *)
    let y1 = hodlr_solve a f1 in
    let x2 = hodlr_solve s (vec_sub f2 (lowrank_vec_mul c y1)) in
    vec_append (vec_sub y1 (lowrank_vec_mul w x2)) x2
