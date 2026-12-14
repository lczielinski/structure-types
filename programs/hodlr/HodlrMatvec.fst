module HodlrMatvec

open StructureTypes.All

let rec lowrank_vec_mul (#n #k: nat) (l: lowrank n k) (x: cvec k)
  : y: cvec n{y == mat_vec_mul (lowrank_mat l) x} =
  match l with
  | LNil -> vec_zero
  | LCons u v l' -> vec_add (vec_scalar_mul u (vec_dot v x)) (lowrank_vec_mul l' x)

let rec hodlr_vec_mul (#n: nat) (h: hodlr n) (x: cvec n)
  : y: cvec n{y == mat_vec_mul (hodlr_mat h) x} =
  match h with
  | HLeaf m -> mat_vec_mul m x
  | HNode #n1 #n2 a b c d ->
    let (|x1, x2|) = vec_split n1 #n2 x in
    vec_append (vec_add (hodlr_vec_mul a x1) (lowrank_vec_mul b x2))
               (vec_add (lowrank_vec_mul c x1) (hodlr_vec_mul d x2))
