module BlockSolve

open StructureTypes.All

let block_forward_sub (#n1 #n2: nat) (l: gmat n2 n1) (v: cvec (n1 + n2))
  : w: cvec (n1 + n2){mat_vec_mul (mat_block mat_id mat_zero l mat_id) w == v} =
  let (|f, g|) = vec_split n1 v in
  vec_append f (vec_sub g (mat_vec_mul l f))

let block_back_sub (#n1 #n2: nat) (a: mat n1) (ai: mat n1{mat_is_inverse a ai}) (b: gmat n1 n2) (s: mat n2)
    (s_solve: (g: cvec n2 -> y: cvec n2{mat_vec_mul s y == g})) (w: cvec (n1 + n2))
  : z: cvec (n1 + n2){mat_vec_mul (mat_block a b mat_zero s) z == w} =
  let (|f, g|) = vec_split n1 w in
  let y = s_solve g in
  let x = mat_vec_mul ai (vec_sub f (mat_vec_mul b y)) in
  vec_append x y

let block_solve (#n1 #n2: nat) (a: mat n1) (ai: mat n1{mat_is_inverse a ai}) (b: gmat n1 n2) (c: gmat n2 n1) (d: mat n2)
    (s_solve: (g: cvec n2 -> y: cvec n2{mat_vec_mul (mat_block_schur ai b c d) y == g})) (v: cvec (n1 + n2))
  : x: cvec (n1 + n2){mat_vec_mul (mat_block a b c d) x == v} =
  let w = block_forward_sub (mat_mul c ai) v in
  block_back_sub a ai b (mat_block_schur ai b c d) s_solve w
