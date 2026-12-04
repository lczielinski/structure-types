module StructureTypes.Props.Symmetric

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Dot
open StructureTypes.Matrix
open StructureTypes.Matrix.Apply
open StructureTypes.Matrix.Mul
open StructureTypes.Matrix.Transpose

let rec symmetric (#n: nat) (m: mat n) : prop =
  match m with
  | MNoRows -> True
  | MCons _ b c m' -> b == c /\ symmetric m'

let symmetric_cons (#n: nat) (#k: pos{k == n + 1}) (a: num) (b: rvec n) (c: cvec n) (m: mat n)
  : Lemma (requires symmetric #k (MCons a b c m)) (ensures b == c /\ symmetric m)
          [SMTPat (symmetric #k (MCons a b c m))] = ()

let rec symmetric_eq_transpose (#n: nat) (m: mat n)
  : Lemma (symmetric m <==> m == mat_transpose m) =
  match m with
  | MNoRows -> ()
  | MCons _ _ _ m' -> symmetric_eq_transpose m'

let symmetric_vec_dot (#n: nat) (m: mat n) (x y: cvec n)
  : Lemma (requires symmetric m) (ensures vec_dot x (mat_vec_mul m y) == vec_dot y (mat_vec_mul m x)) =
  symmetric_eq_transpose m;
  vec_dot_vec_mat_mul_l x m y;
  vec_mat_mul_mat_transpose x m;
  vec_dot_comm (mat_vec_mul m x) y

let symmetric_intro (#n: nat) (m: mat n)
  : Lemma (requires forall (x y: cvec n). vec_dot x (mat_vec_mul m y) == vec_dot y (mat_vec_mul m x))
          (ensures symmetric m) =
  let aux (v: cvec n) : Lemma (mat_vec_mul (mat_transpose m) v == mat_vec_mul m v) =
    let row (c: cvec n) : Lemma (vec_dot (vec_mat_mul v m) c == vec_dot (mat_vec_mul m v) c) =
      vec_dot_vec_mat_mul_l v m c;
      vec_dot_comm c (mat_vec_mul m v)
    in
    FStar.Classical.forall_intro row;
    vec_ext (vec_mat_mul v m) (mat_vec_mul m v);
    vec_mat_mul_mat_transpose v (mat_transpose m)
  in
  FStar.Classical.forall_intro aux;
  mat_ext (mat_transpose m) m;
  symmetric_eq_transpose m

let symmetric_inverse (#n: nat) (a ai: mat n)
  : Lemma (requires symmetric a /\ mat_is_inverse a ai) (ensures symmetric ai) =
  let aux (x y: cvec n) : Lemma (vec_dot x (mat_vec_mul ai y) == vec_dot y (mat_vec_mul ai x)) =
    let xi = mat_vec_mul ai x in
    let yi = mat_vec_mul ai y in
    mat_vec_mul_assoc a ai x;
    mat_vec_mul_assoc a ai y;
    vec_dot_comm (mat_vec_mul a xi) yi;
    symmetric_vec_dot a yi xi;
    vec_dot_comm xi y
  in
  FStar.Classical.forall_intro_2 aux;
  symmetric_intro ai
