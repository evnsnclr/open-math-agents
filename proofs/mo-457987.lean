import OMAStatements.S_mo_457987

/-
Crux: let color be the switched quadratic graph coloring on Fin 64, W the
Walsh matrix, and S the switched Walsh matrix defined below. Then
  ∀ (i : Fin 3) (a b : Fin 64),
    (∑ x ∈ Finset.univ.filter (fun x => color x 0 = i), S x a * S x b) =
    ∑ x ∈ Finset.univ.filter (fun x => color x 0 = i), W x (a ^^^ b).

The reflection on {3, 7, 19, 23} preserves the Gram sum on that class
because the entire block lies in color 1 about 0. In the other classes
the rows are unchanged.
-/

namespace Mo457987
open scoped BigOperators

private abbrev V := Fin 64
private abbrev C := Fin 3

private def q (x : V) : Bool :=
  let b := x.val.testBit
  ((b 0 && b 1) != (b 2 && b 3)) != (b 4 && b 5)

private def inBlock (x : V) : Bool := x.val &&& 43 == 3

private def edge (x y : V) : Bool :=
  q (x ^^^ y) !=
    ((inBlock x && (y.val.testBit 3 || y.val.testBit 5)) ||
     (inBlock y && (x.val.testBit 3 || x.val.testBit 5)))

private def color (x y : V) : C := if x = y then 0 else if edge x y then 1 else 2

private def parity (x : V) : Bool :=
  let b := x.val.testBit
  ((((b 0 != b 1) != b 2) != b 3) != b 4) != b 5

private def walsh (x a : V) : ℤ := if parity (x &&& a) then -1 else 1

private def sign (x a : V) : ℤ :=
  if inBlock x && (a.val.testBit 2 || a.val.testBit 4) then -walsh x a else walsh x a

private def sumZ (f : V → ℤ) : ℤ := (List.ofFn f).sum

private theorem sumZ_eq (f : V → ℤ) : sumZ f = ∑ x, f x := List.sum_ofFn

private theorem walsh_comm (x a : V) : walsh x a = walsh a x := by
  have h : x &&& a = a &&& x := Fin.ext (by simp [Nat.land_comm])
  simp [walsh, h]

local instance : Std.Commutative (fun x y : Bool => x != y) := ⟨fun _ _ => bne_comm⟩

private theorem walsh_mul (x a b : V) : walsh x a * walsh x b = walsh x (a ^^^ b) := by
  have h (x y : Bool) :
      (if x then (-1 : ℤ) else 1) * (if y then -1 else 1) =
        (if (x != y) then -1 else 1) := by cases x <;> cases y <;> decide
  unfold walsh
  rw [h]
  congr 1
  simp only [parity, Fin.and_val, Fin.xor_val_of_two_pow (w := 6), Nat.testBit_and,
    Nat.testBit_xor, Bool.and_xor_distrib_left]
  ac_rfl

private def block : Finset V := {3, 7, 19, 23}

private theorem block_eq : ∀ x : V, inBlock x = true ↔ x ∈ block := by decide

private theorem block_color : ∀ x : V, x ∈ block → color x 0 = 1 := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem reflect_int : ∀ x a : V, x ∈ block →
    2 * sign x a = (walsh 3 a + walsh 7 a + walsh 19 a + walsh 23 a) -
      2 * walsh x a := by decide +kernel

private def W (x a : V) : ℂ := walsh x a
private def S : Matrix V V ℂ := fun x a => sign x a

private theorem reflect_on_block (x a : V) (hx : x ∈ block) :
    S x a = (∑ z ∈ block, W z a) / 2 - W x a := by
  have h : (2 : ℂ) * S x a = (∑ z ∈ block, W z a) - 2 * W x a := by
    have h' := congrArg (Int.cast : ℤ → ℂ) (reflect_int x a hx)
    push_cast at h'
    simpa [S, W, block, add_assoc] using h'
  linear_combination h / 2

private theorem reflect_off_block (x a : V) (hx : x ∉ block) : S x a = W x a := by
  have h : inBlock x = false := by
    cases hb : inBlock x
    · rfl
    · exact (hx ((block_eq x).mp hb)).elim
  simp [S, W, sign, h]

private theorem reflect_dot (a b : V) :
    (∑ x ∈ block, S x a * S x b) = ∑ x ∈ block, W x a * W x b := by
  calc
    _ = ∑ x ∈ block, (((∑ z ∈ block, W z a) / 2 - W x a) *
        ((∑ z ∈ block, W z b) / 2 - W x b)) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [reflect_on_block x a hx, reflect_on_block x b hx]
    _ = _ := by
      have hc : block.card = 4 := by decide
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
        ← Finset.mul_sum, ← Finset.sum_mul, hc, nsmul_eq_mul]
      ring

private theorem gram_on (F : Finset V) (hF : block ⊆ F ∨ Disjoint F block) (a b : V) :
    (∑ x ∈ F, S x a * S x b) = ∑ x ∈ F, W x (a ^^^ b) := by
  have hw (x : V) : W x a * W x b = W x (a ^^^ b) := by
    unfold W
    exact_mod_cast walsh_mul x a b
  simp_rw [← hw]
  rcases hF with hsub | hdis
  · rw [← Finset.sum_sdiff hsub, ← Finset.sum_sdiff hsub, reflect_dot]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    rw [reflect_off_block x a (Finset.mem_sdiff.mp hx).2,
      reflect_off_block x b (Finset.mem_sdiff.mp hx).2]
  · apply Finset.sum_congr rfl
    intro x hx
    have hx' : x ∉ block := fun h => Finset.disjoint_left.mp hdis hx h
    rw [reflect_off_block x a hx', reflect_off_block x b hx']

private theorem gram (i : C) (a b : V) :
    (∑ x ∈ Finset.univ.filter (fun x => color x 0 = i), S x a * S x b) =
      ∑ x ∈ Finset.univ.filter (fun x => color x 0 = i), W x (a ^^^ b) := by
  apply gram_on
  by_cases hi : i = 1
  · left
    intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (block_color x hx).trans hi.symm⟩
  · right
    exact Finset.disjoint_left.mpr fun x hx hb =>
      hi ((Finset.mem_filter.mp hx).2.symm.trans (block_color x hb))

private theorem xor_cancel (a b : V) : (a ^^^ b) ^^^ b = a := by
  rw [Fin.xor_assoc (n := 6) rfl, Fin.xor_self, Fin.xor_zero]

private def xorPerm (b : V) : V ≃ V where
  toFun a := a ^^^ b
  invFun a := a ^^^ b
  left_inv a := xor_cancel a b
  right_inv a := xor_cancel a b

private theorem xor_shift (x y b : V) : (x ^^^ b) ^^^ (y ^^^ b) = x ^^^ y := by
  rw [← Fin.xor_assoc (n := 6) rfl, Fin.xor_comm x b,
    Fin.xor_assoc (n := 6) rfl b x y, Fin.xor_comm b (x ^^^ y), xor_cancel]

private def flipVertex (x : V) : Bool := x.val.testBit 3 || x.val.testBit 5

private def shift (t : Fin 4) : V := Fin.ofNat 64 (4 * (t.val % 2) + 16 * (t.val / 2))

private def representative (r : Fin 16) : V :=
  Fin.ofNat 64 (r.val % 4 + 8 * (r.val / 4 % 2) + 32 * (r.val / 8))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem vertex_decomposition : ∀ x : V, ∃ r : Fin 16, ∃ t : Fin 4,
    x = representative r ^^^ shift t := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem vertex_flags : ∀ (t : Fin 4) (x : V),
    inBlock (x ^^^ shift t) = inBlock x ∧
    flipVertex (x ^^^ shift t) = flipVertex x := by decide +kernel

private theorem edge_shift (x y : V) (t : Fin 4) :
    edge (x ^^^ shift t) (y ^^^ shift t) = edge x y := by
  change (q ((x ^^^ shift t) ^^^ (y ^^^ shift t)) !=
    ((inBlock (x ^^^ shift t) && flipVertex (y ^^^ shift t)) ||
     (inBlock (y ^^^ shift t) && flipVertex (x ^^^ shift t)))) = _
  rw [xor_shift, (vertex_flags t x).1, (vertex_flags t x).2,
    (vertex_flags t y).1, (vertex_flags t y).2]
  rfl

private theorem color_shift (x y : V) (t : Fin 4) :
    color (x ^^^ shift t) (y ^^^ shift t) = color x y := by
  have h : x ^^^ shift t = y ^^^ shift t ↔ x = y := (xorPerm (shift t)).injective.eq_iff
  simp only [color, h, edge_shift]

private theorem sign_shift (x a : V) (t : Fin 4) :
    sign (x ^^^ shift t) a = sign x a * walsh (shift t) a := by
  have hw : walsh (x ^^^ shift t) a = walsh x a * walsh (shift t) a := by
    rw [walsh_comm (x ^^^ shift t), ← walsh_mul, walsh_comm a x, walsh_comm a (shift t)]
  simp only [sign, (vertex_flags t x).1, hw]
  split <;> simp_all

private def count (p : V → Bool) : ℕ :=
  (List.ofFn fun x => (p x).toNat).sum

private theorem count_eq (p : V → Bool) :
    count p = (Finset.univ.filter (fun x => p x = true)).card := by
  simp only [count, List.sum_ofFn, Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases p x <;> decide

private theorem count_equiv (e : V ≃ V) (p q : V → Bool) (h : ∀ x, p x = q (e x)) :
    count p = count q := by
  simp only [count, List.sum_ofFn]
  exact Fintype.sum_equiv e _ _ fun x => congrArg Bool.toNat (h x)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem common_certificate : ∀ (r : Fin 16) (y : V),
    count (fun z => edge (representative r) z && edge y z) =
      if representative r = y then 28 else 12 := by
  decide +kernel

private theorem common_neighbors (x y : V) :
    count (fun z => edge x z && edge y z) = if x = y then 28 else 12 := by
  obtain ⟨r, t, rfl⟩ := vertex_decomposition x
  let shiftEquiv := xorPerm (shift t)
  have hy : shiftEquiv (shiftEquiv y) = y := by
    change (y ^^^ shift t) ^^^ shift t = y
    exact xor_cancel y (shift t)
  calc
    _ = count (fun z => edge (representative r) z && edge (shiftEquiv y) z) := by
      apply count_equiv shiftEquiv
      intro z
      change (edge (representative r ^^^ shift t) z && edge y z) =
        (edge (representative r) (z ^^^ shift t) && edge (y ^^^ shift t) (z ^^^ shift t))
      rw [edge_shift, ← edge_shift (representative r) (z ^^^ shift t) t, xor_cancel]
    _ = _ := by
      rw [common_certificate]
      have h : representative r = shiftEquiv y ↔ representative r ^^^ shift t = y := by
        constructor
        · intro hh
          change shiftEquiv (representative r) = y
          rw [hh, hy]
        · intro hh
          apply shiftEquiv.injective
          rwa [hy]
      simp only [h]

private def eigenvalue (i : C) (a : V) : ℤ :=
  sumZ fun z => if color 0 z = i then walsh z a else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem eigen_certificate : ∀ (r : Fin 16) (a : V) (i : C),
    sumZ (fun z => if color (representative r) z = i then sign z a else 0) =
      sign (representative r) a * eigenvalue i a := by
  decide +kernel

private theorem eigen_int (x a : V) (i : C) :
    (∑ z, if color x z = i then sign z a else 0) = sign x a * eigenvalue i a := by
  obtain ⟨r, t, rfl⟩ := vertex_decomposition x
  calc
    _ = ∑ z, (if color (representative r) z = i then sign z a else 0) * walsh (shift t) a := by
      apply Fintype.sum_equiv (xorPerm (shift t)).symm
      intro z
      change (if color (representative r ^^^ shift t) z = i then sign z a else 0) =
        (if color (representative r) (z ^^^ shift t) = i then sign (z ^^^ shift t) a else 0)
           * walsh (shift t) a
      rw [← color_shift (representative r) (z ^^^ shift t) t, xor_cancel, ite_mul,
        zero_mul, ← sign_shift, xor_cancel]
    _ = _ := by
      rw [← Finset.sum_mul, ← sumZ_eq, eigen_certificate, sign_shift]
      ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem walsh_sum : ∀ c : V, sumZ (fun x => walsh x c) =
    if c = 0 then 64 else 0 := by decide +kernel

private theorem xor_eq_zero (a b : V) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    calc a = (a ^^^ b) ^^^ b := (xor_cancel a b).symm
         _ = b := by rw [h, Fin.xor_comm, Fin.xor_zero]
  · rintro rfl
    exact Fin.xor_self a

private theorem orthogonal_columns :
    S.conjTranspose * S = (64 : ℂ) • (1 : Matrix V V ℂ) := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, S, star_intCast]
  change (∑ x, S x a * S x b) = _
  rw [gram_on Finset.univ (Or.inl (Finset.subset_univ _))]
  have h := congrArg (Int.cast : ℤ → ℂ) (walsh_sum (a ^^^ b))
  simp only [sumZ_eq, Int.cast_sum, Int.cast_ite, Int.cast_ofNat, Int.cast_zero, xor_eq_zero] at h
  simp only [W, h, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp_all

private theorem orthogonal_rows :
    S * S.conjTranspose = (64 : ℂ) • (1 : Matrix V V ℂ) := by
  let T := (64 : ℂ)⁻¹ • S.conjTranspose
  have hT : T * S = 1 := by
    change ((64 : ℂ)⁻¹ • S.conjTranspose) * S = 1
    rw [Matrix.smul_mul, orthogonal_columns, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  have h := mul_eq_one_comm.mp hT
  change S * ((64 : ℂ)⁻¹ • S.conjTranspose) = 1 at h
  rw [Matrix.mul_smul] at h
  have h' := congrArg (fun M : Matrix V V ℂ => (64 : ℂ) • M) h
  change (64 : ℂ) • ((64 : ℂ)⁻¹ • (S * S.conjTranspose)) = (64 : ℂ) • (1 : Matrix V V ℂ) at h'
  rw [smul_smul, mul_inv_cancel₀ (by norm_num), one_smul] at h'
  exact h'

private theorem color_diagonal (x y : V) : color x y = 0 ↔ x = y := by
  by_cases h : x = y
  · simp [color, h]
  · simp only [color, h, if_false, iff_false]
    split <;> decide

private theorem no_loops : ∀ x : V, edge x x = false := by decide

private theorem color_edge (x y : V) : color x y = 1 ↔ edge x y = true := by
  by_cases h : x = y
  · subst y
    simp [color, no_loops]
  · simp only [color, h, if_false]
    cases edge x y <;> decide

private theorem edge_symm (x y : V) : edge x y = edge y x := by
  unfold edge
  rw [Fin.xor_comm x y, Bool.or_comm]

private theorem color_symm (x y : V) : color x y = color y x := by
  simp only [color, eq_comm (a := x) (b := y), edge_symm x y]

private def pairCount (x y : V) (i j : C) : ℕ :=
  (Finset.univ.filter fun z => color x z = i ∧ color z y = j).card

private def rowCount (x : V) (i : C) : ℕ :=
  (Finset.univ.filter fun z => color x z = i).card

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem row_certificate : ∀ (x : V) (i : C),
    count (fun z => decide (color x z = i)) = if i = 0 then 1 else if i = 1 then 28 else 35 := by
  decide +kernel

private theorem row_count (x : V) (i : C) :
    rowCount x i = if i = 0 then 1 else if i = 1 then 28 else 35 := by
  simpa only [count_eq, decide_eq_true_eq, rowCount] using row_certificate x i

private theorem pair_swap (x y : V) (i j : C) :
    pairCount x y i j = pairCount y x j i := by
  unfold pairCount
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← color_symm x z,
    ← color_symm z y, and_comm]

private theorem pair_zero (x y : V) (j : C) :
    pairCount x y 0 j = if color x y = j then 1 else 0 := by
  unfold pairCount
  have h : (Finset.univ.filter fun z => color x z = 0 ∧ color z y = j) =
      if color x y = j then {x} else ∅ := by
    ext z
    by_cases h : color x y = j
    · simp only [h, if_true, Finset.mem_filter, Finset.mem_univ, true_and,
        color_diagonal, Finset.mem_singleton]
      exact ⟨fun w => w.1.symm, fun w => ⟨w.symm, w ▸ h⟩⟩
    · simp only [h, if_false, Finset.mem_filter, Finset.mem_univ, true_and,
        color_diagonal, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hz⟩
      exact h hz
  rw [h]
  split <;> simp

private theorem pair_one_one (x y : V) :
    pairCount x y 1 1 = if color x y = 0 then 28 else 12 := by
  simp only [color_diagonal]
  rw [← common_neighbors x y, count_eq]
  unfold pairCount
  congr 1
  ext z
  simp only [Finset.mem_filter, Bool.and_eq_true, color_edge, edge_symm z y]

private theorem color_cases : ∀ i : C, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem pair_row (x y : V) (i : C) :
    pairCount x y i 0 + pairCount x y i 1 + pairCount x y i 2 = rowCount x i := by
  simp only [pairCount, rowCount, Finset.card_eq_sum_ones, Finset.sum_filter,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rcases color_cases (color z y) with hz | hz | hz <;>
    by_cases h : color x z = i <;> simp [h, hz]

private theorem pair_column (x y : V) (j : C) :
    pairCount x y 0 j + pairCount x y 1 j + pairCount x y 2 j = rowCount y j := by
  rw [pair_swap x y 0, pair_swap x y 1, pair_swap x y 2, pair_row]

private theorem pair_invariant (x y u v : V) (h : color x y = color u v) (i j : C) :
    pairCount x y i j = pairCount u v i j := by
  have hz (j : C) : pairCount x y 0 j = pairCount u v 0 j := by
    rw [pair_zero, pair_zero, h]
  have hz' (i : C) : pairCount x y i 0 = pairCount u v i 0 := by
    rw [pair_swap x y, pair_swap u v, pair_zero, pair_zero, color_symm y x,
      color_symm v u, h]
  have h11 : pairCount x y 1 1 = pairCount u v 1 1 := by
    rw [pair_one_one, pair_one_one, h]
  have hr (i : C) := (pair_row x y i).trans ((row_count x i).trans (row_count u i).symm)
  have hc (j : C) := (pair_column x y j).trans ((row_count y j).trans (row_count v j).symm)
  have h12 : pairCount x y 1 2 = pairCount u v 1 2 := by
    have hr1 := (hr 1).trans (pair_row u v 1).symm
    have h10 := hz' 1
    omega
  have h21 : pairCount x y 2 1 = pairCount u v 2 1 := by
    have hc1 := (hc 1).trans (pair_column u v 1).symm
    have h01 := hz 1
    omega
  have h22 : pairCount x y 2 2 = pairCount u v 2 2 := by
    have hr2 := (hr 2).trans (pair_row u v 2).symm
    have h20 := hz' 2
    omega
  rcases color_cases i with rfl | rfl | rfl <;>
    rcases color_cases j with rfl | rfl | rfl <;> first | apply hz | apply hz' | assumption

private def colorVertex : C → V := ![0, 3, 1]

private theorem color_witness : ∀ i : C, color 0 (colorVertex i) = i := by decide

open OMA.S_mo_457987

private def scheme : AssociationScheme 64 2 where
  color := color
  nonemptyClass i := ⟨0, colorVertex i, color_witness i⟩
  diagonal := color_diagonal
  transposeClass i := ⟨i, fun x y => by rw [color_symm x y]⟩
  intersection := by
    refine ⟨fun i j k => pairCount 0 (colorVertex k) i j, ?_, ?_⟩
    · intro i j k
      change pairCount 0 (colorVertex k) i j = pairCount 0 (colorVertex k) j i
      rw [pair_swap 0 (colorVertex k) i j]
      exact pair_invariant _ _ _ _ (color_symm _ _) j i
    · intro i j x y
      change pairCount x y i j = pairCount 0 (colorVertex (color x y)) i j
      exact pair_invariant _ _ _ _ (color_witness (color x y)).symm i j

private theorem base_row : ∀ a : V, sign 0 a = 1 := by decide
private theorem base_column : ∀ x : V, sign x 0 = 1 := by decide

private theorem eigen_complex (i : C) :
    adjacency scheme i * S = S * Matrix.diagonal (fun a => (eigenvalue i a : ℂ)) := by
  ext x a
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  change (∑ z : V, (if color x z = i then (1 : ℂ) else 0) * (sign z a : ℂ)) =
    (sign x a : ℂ) * (eigenvalue i a : ℂ)
  have h := congrArg (Int.cast : ℤ → ℂ) (eigen_int x a i)
  push_cast at h
  simpa only [ite_mul, one_mul, zero_mul] using h

private theorem profile (a b : V) (i : C) :
    dualProfile scheme 0 S a b i =
      (64 : ℂ)⁻¹ * ∑ x ∈ Finset.univ.filter (fun x => color x 0 = i), W x (a ^^^ b) := by
  unfold dualProfile
  change (64 : ℂ)⁻¹ * (∑ x ∈ Finset.univ.filter (fun x => color x 0 = i),
      star (S x a) * S x b) = _
  simp only [S, star_intCast]
  exact congrArg ((64 : ℂ)⁻¹ * ·) (gram i a b)

private theorem scheme_dual : HasDelsarteDual scheme := by
  classical
  refine ⟨0, 0, S, orthogonal_rows, ?_, ?_, ?_, ?_⟩
  · intro a
    simp [S, base_row]
  · intro x
    simp [S, base_column]
  · exact fun i => ⟨_, eigen_complex i⟩
  · intro p a b
    let e := xorPerm (a ^^^ b)
    have h (c : V) : dualProfile scheme 0 S a c = dualProfile scheme 0 S b (e c) := by
      funext i
      rw [profile, profile]
      have he : b ^^^ (e c) = a ^^^ c := by
        change b ^^^ (c ^^^ (a ^^^ b)) = a ^^^ c
        have hab : (a ^^^ b) ^^^ b = a := xor_cancel a b
        rw [Fin.xor_comm b, Fin.xor_assoc (n := 6) rfl c, hab, Fin.xor_comm c a]
      rw [he]
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Fintype.sum_equiv e _ _ fun c => by rw [h c]

private def triangleCount (x y z : V) : ℕ :=
  count fun w => edge x w && edge y w && edge z w

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem at_zero : ∀ y z : V, edge 0 y = true → edge 0 z = true →
    edge y z = true → triangleCount 0 y z = 6 := by
  decide +kernel

private theorem at_three :
    edge 3 9 = true ∧ edge 3 34 = true ∧ edge 9 34 = true ∧ triangleCount 3 9 34 = 4 := by
  decide

private theorem translation_equiv {α : Type} [AddCommGroup α]
    (c : α → α → C) (hc : ∀ x y z, c (x + z) (y + z) = c x y) (a b : α) :
    ∃ e : α ≃ α, e a = b ∧ ∀ x y, c (e x) (e y) = c x y := by
  let t := b - a
  refine ⟨Equiv.addRight t, ?_, fun x y => hc x y t⟩
  change a + t = b
  exact (add_comm a t).trans (sub_add_cancel b a)

private theorem no_color_equiv (e : V ≃ V) (he : e 3 = 0)
    (heColor : ∀ x y, color (e x) (e y) = color x y) : False := by
  have h (x y : V) : edge (e x) (e y) = edge x y := by
    apply Bool.eq_iff_iff.mpr
    rw [← color_edge, ← color_edge, heColor]
  have hc : triangleCount 3 9 34 = triangleCount 0 (e 9) (e 34) := by
    unfold triangleCount
    apply count_equiv e
    intro w
    change _ = (edge 0 (e w) && edge (e 9) (e w) && edge (e 34) (e w))
    rw [← he, h, h, h]
  have h6 := at_zero (e 9) (e 34)
    (by rw [← he, h]; exact at_three.1)
    (by rw [← he, h]; exact at_three.2.1)
    (by rw [h]; exact at_three.2.2.1)
  exact (by decide : (4 : ℕ) ≠ 6) (at_three.2.2.2.symm.trans (hc.trans h6))

private theorem not_translation : ¬ IsTranslation scheme := by
  rintro ⟨_, hG⟩
  change ∀ x y z : V, color (x + z) (y + z) = color x y at hG
  obtain ⟨e, he, heColor⟩ := @translation_equiv V (Fin.addCommGroup 64) color hG 3 0
  exact no_color_equiv e he heColor

end Mo457987

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_457987.main) := by
  intro h
  exact Mo457987.not_translation (h 64 2 (by decide) (by decide) Mo457987.scheme Mo457987.scheme_dual)
