module BlockSolve

open StructureTypes.All

let block_forward_sub (#n1 #n2: nat) (l: rect n2 n1) (b: cvec (n1 + n2))
  : w: cvec (n1 + n2){mat_vec_mul (mat_block mat_id rect_zero l mat_id) w == b} =
  let (|f, g|) = vec_split n1 b in
  vec_append f (vec_sub g (rect_vec_mul l f))

let block_back_sub (#n1 #n2: nat) (a: mat n1) (ai: mat n1{mat_is_inverse a ai}) (bt: rect n2 n1) (s: mat n2)
    (s_solve: (g: cvec n2 -> y: cvec n2{mat_vec_mul s y == g})) (w: cvec (n1 + n2))
  : z: cvec (n1 + n2){mat_vec_mul (mat_block a bt rect_zero s) z == w} =
  let (|f, g|) = vec_split n1 w in
  let y = s_solve g in
  let x = mat_vec_mul ai (vec_sub f (vec_rect_mul y bt)) in
  vec_append x y

let block_solve (#n1 #n2: nat) (a: mat n1) (ai: mat n1{mat_is_inverse a ai}) (bt c: rect n2 n1) (d: mat n2)
    (s_solve: (g: cvec n2 -> y: cvec n2{mat_vec_mul (mat_block_schur ai bt c d) y == g})) (b: cvec (n1 + n2))
  : x: cvec (n1 + n2){mat_vec_mul (mat_block a bt c d) x == b} =
  let w = block_forward_sub (rect_mat_mul c ai) b in
  block_back_sub a ai bt (mat_block_schur ai bt c d) s_solve w
