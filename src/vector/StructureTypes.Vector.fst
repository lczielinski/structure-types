module StructureTypes.Vector

open StructureTypes.Scalar

let rec vec_add #n v1 v2 =
  match v1 with
  | VNil -> VNil
  | VCons x v1' -> let VCons y v2' = v2 in VCons (scalar_add x y) (vec_add v1' v2')

let rec vec_neg #n v1 =
  match v1 with
  | VNil -> VNil
  | VCons x v1' -> VCons (scalar_neg x) (vec_neg v1')

let rec vec_scalar_mul #n v1 a =
  match v1 with
  | VNil -> VNil
  | VCons x v1' -> VCons (scalar_mul x a) (vec_scalar_mul v1' a)

let rec vec_scalar_div #n v1 a =
  match v1 with
  | VNil -> VNil
  | VCons x v1' -> VCons (scalar_div x a) (vec_scalar_div v1' a)

let rec vec_dot #n r c =
  match r with
  | VNil -> scalar_zero
  | VCons x r' -> let VCons y c' = c in scalar_add (scalar_mul x y) (vec_dot r' c')

let rec vec_append #n1 #n2 v w =
  match v with
  | VNil -> w
  | VCons x v' -> VCons x (vec_append v' w)

let vec_add_cons #n #k x v y w = ()
let vec_neg_cons #n #k x v = ()
let vec_scalar_mul_cons #n #k x v a = ()
let vec_scalar_div_cons #n #k x v a = ()
let vec_dot_cons #n #k x r y c = ()
let vec_append_nil #n2 v w = ()
let vec_append_cons #n1 #n2 #k x v w = ()
