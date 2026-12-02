module CholeskySolve

open StructureTypes.All
open Cholesky
open ForwardSub
open BackSub

let cholesky_solve (#n: nat) (a: mat n{spd a}) (b: cvec n)
  : x: cvec n{mat_vec_mul a x == b} =
  let l = cholesky a in
  let y = forward_sub l b in
  back_sub (mat_transpose l) y
