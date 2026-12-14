module StructureTypes.Block

open StructureTypes.Scalar
open StructureTypes.Vector
open StructureTypes.Vector.Append
open StructureTypes.Matrix

let rec mat_row_cons #n #k r m =
  match r with
  | VNil -> MNoCols
  | VCons x r' ->
    match m with
    | MNoRows -> MCons x r' VNil MNoRows
    | MCons a b c m' -> MCons x r' (VCons a c) (mat_row_cons b m')

let rec mat_col_cons #n #k c m =
  match c with
  | VNil -> MNoRows
  | VCons y c' ->
    match m with
    | MNoCols -> MCons y VNil c' mat_zero
    | MCons a b c2 m' -> MCons y (VCons a b) c' (mat_col_cons c2 m')

let rec mat_row_cons_col_cons (#n #k: nat) (x: num) (r: rvec k) (c: cvec n) (m: gmat n k)
  : Lemma (mat_row_cons (VCons x r) (mat_col_cons c m) == MCons x r c m) =
  match c with
  | VNil -> ()
  | VCons _ _ ->
    match m with
    | MNoCols -> ()
    | MCons a b c2 m' -> mat_row_cons_col_cons a b c2 m'

let rec mat_col_cons_row_cons (#n #k: nat) (y: num) (r: rvec k) (c: cvec n) (m: gmat n k)
  : Lemma (mat_col_cons (VCons y c) (mat_row_cons r m) == MCons y r c m) =
  match r with
  | VNil -> ()
  | VCons _ _ ->
    match m with
    | MNoRows -> ()
    | MCons a b c2 m' -> mat_col_cons_row_cons a b c2 m'

let mat_row_split #n #k m =
  match m with
  | MNoCols -> (|VNil, mat_zero|)
  | MCons x r c m' -> mat_row_cons_col_cons x r c m'; (|VCons x r, mat_col_cons c m'|)

let mat_col_split #n #k m =
  match m with
  | MNoRows -> (|VNil, MNoRows|)
  | MCons y r c m' -> mat_col_cons_row_cons y r c m'; (|VCons y c, mat_row_cons r m'|)

let rec mat_row_cons_inj #n #k r1 r2 m1 m2 =
  match r1 with
  | VNil -> ()
  | VCons _ r1' ->
    let VCons _ r2' = r2 in
    match m1 with
    | MNoRows -> ()
    | MCons _ b1 _ m1' -> let MCons _ b2 _ m2' = m2 in mat_row_cons_inj b1 b2 m1' m2'

let rec mat_col_cons_inj #n #k c1 c2 m1 m2 =
  match c1 with
  | VNil -> ()
  | VCons _ c1' ->
    let VCons _ c2' = c2 in
    match m1 with
    | MNoCols -> ()
    | MCons _ _ x1 m1' -> let MCons _ _ x2 m2' = m2 in mat_col_cons_inj x1 x2 m1' m2'

let rec mat_row_cons_zero #n #k =
  if k = 0 || n = 0 then () else mat_row_cons_zero #(n - 1) #(k - 1)

let rec mat_col_cons_zero #n #k =
  if k = 0 || n = 0 then () else mat_col_cons_zero #(n - 1) #(k - 1)

let rec mat_vec_mul_row_cons #n #k #n1 r m x =
  match r with
  | VNil -> ()
  | VCons _ r' ->
    let VCons _ x' = x in
    match m with
    | MNoRows -> ()
    | MCons _ b _ m' -> mat_vec_mul_row_cons #_ #_ #n b m' x'

let rec mat_vec_mul_col_cons #n #k #k1 c m x v =
  match c with
  | VNil -> ()
  | VCons _ _ ->
    match m with
    | MNoCols -> ()
    | MCons _ _ c2 m' -> let VCons v0 v' = v in mat_vec_mul_col_cons #_ #_ #k c2 m' v0 v'

let rec vec_mat_mul_row_cons #n #k #n1 x v r m =
  match r with
  | VNil -> ()
  | VCons r0 r' ->
    match m with
    | MNoRows -> scalar_mul_comm x r0
    | MCons _ b _ m' ->
      let VCons v0 v' = v in
      scalar_mul_comm x r0;
      vec_mat_mul_row_cons #_ #_ #n v0 v' b m'

let rec vec_mat_mul_col_cons #n #k #k1 v c m =
  match c with
  | VNil -> ()
  | VCons _ _ ->
    let VCons v0 v' = v in
    match m with
    | MNoCols -> ()
    | MCons a _ c2 m' -> scalar_mul_comm a v0; vec_mat_mul_col_cons #_ #_ #k v' c2 m'

let rec mat_add_col_cons #n #k #k1 c1 m1 c2 m2 =
  match c1 with
  | VNil -> ()
  | VCons _ _ ->
    match m1 with
    | MNoCols -> let MNoCols = m2 in ()
    | MCons _ _ x1 m1' -> let MCons _ _ x2 m2' = m2 in mat_add_col_cons #_ #_ #k x1 m1' x2 m2'

let rec mat_neg_col_cons #n #k #k1 c m =
  match c with
  | VNil -> ()
  | VCons _ _ ->
    match m with
    | MNoCols -> ()
    | MCons _ _ c2 m' -> mat_neg_col_cons #_ #_ #k c2 m'

let rec vec_outer_col_cons #n #k c y r =
  match c with
  | VNil -> ()
  | VCons x c' ->
    match r with
    | VNil -> ()
    | VCons z r' -> scalar_mul_comm z x; vec_outer_col_cons c' z r'

let rec mat_block #n1 #n2 a b c d =
  match a with
  | MNoRows -> d
  | MCons a0 ab ac a' ->
    let (|b0, b'|) = mat_row_split b in
    let (|c0, c'|) = mat_col_split c in
    MCons a0 (vec_append ab b0) (vec_append ac c0) (mat_block a' b' c' d)

let rec mat_split n1 #n2 m =
  if n1 = 0 then (|MNoRows, MNoRows, mat_zero, m|)
  else
    let MCons a0 b c m' = m in
    let (|ab, b0|) = vec_split (n1 - 1) b in
    let (|ac, c0|) = vec_split (n1 - 1) c in
    let (|a, bb, cc, d|) = mat_split (n1 - 1) m' in
    (|MCons a0 ab ac a, mat_row_cons b0 bb, mat_col_cons c0 cc, d|)

let mat_block_nil #n2 a b c d = ()

let mat_block_cons #n1 #n2 #k a0 ab ac a b0 b c0 c d = ()

let rec mat_block_inj #n1 #n2 a1 b1 c1 d1 a2 b2 c2 d2 =
  match a1 with
  | MNoRows -> ()
  | MCons #j _ ab1 ac1 a1' ->
    let MCons _ ab2 ac2 a2' = a2 in
    let (|x1, b1'|) = mat_row_split b1 in
    let (|x2, b2'|) = mat_row_split b2 in
    let (|y1, c1'|) = mat_col_split c1 in
    let (|y2, c2'|) = mat_col_split c2 in
    vec_append_inj ab1 ab2 x1 x2;
    vec_append_inj ac1 ac2 y1 y2;
    mat_block_inj #j #n2 a1' b1' c1' d1 a2' b2' c2' d2

let mat_block_mcons #n a b c d = ()

let rec mat_id_block #n1 #n2 =
  if n1 = 0 then ()
  else begin
    mat_row_cons_zero #(n1 - 1) #n2;
    mat_col_cons_zero #n2 #(n1 - 1);
    mat_id_block #(n1 - 1) #n2
  end

let rec mat_zero_block #n1 #n2 =
  if n1 = 0 then ()
  else begin
    mat_row_cons_zero #(n1 - 1) #n2;
    mat_col_cons_zero #n2 #(n1 - 1);
    mat_zero_block #(n1 - 1) #n2
  end
