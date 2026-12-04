import OMAStatements.S_mo_405696

/-
Crux. Let G be the free group on two copies of ℕ and let M be the Hilbert
space of square-summable complex matrices indexed by ℕ × ℕ. For each
index i : ℕ the first copy of generators flips the sign of row i and the
second swaps rows 0 and i. The second factor acts by the corresponding
column operations. For every universe v, every E₁ E₂ : RepSpace.{v},
every a₁ : G →* (E₁ →ₗ[ℂ] E₁), every
a₂ : G →* (E₂ →ₗ[ℂ] E₂), and every jointly continuous complex bilinear
b : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] M, suppose there exist x : E₁ and y : E₂ with
b x y ≠ 0 and that for every g h : G, x : E₁, and y : E₂,
(g,h) • b x y = b (a₁ g x) (a₂ h y).
Then there exists a jointly continuous complex bilinear
c : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] ℂ such that for every L : M →L[ℂ] ℂ there
exist x : E₁ and y : E₂ with L (b x y) ≠ c x y.
-/

open Set Filter
open scoped ContDiff Manifold Topology ENNReal InnerProductSpace
open OMA.S_mo_405696

namespace OMA.Mo405696

noncomputable section

abbrev Index := ℕ × ℕ
abbrev MatrixSpace := lp (fun _ : Index => ℂ) 2
abbrev Generators := ℕ ⊕ ℕ
abbrev G := FreeGroup Generators

universe u₁ u₂ v

abbrev LiftedG.{u} := ULift.{u} G
abbrev H := EuclideanSpace ℝ (Fin 0)

scoped instance : TopologicalSpace (LiftedG.{u₁}) := ⊥
scoped instance : DiscreteTopology (LiftedG.{u₁}) := ⟨rfl⟩
scoped instance : SecondCountableTopology (LiftedG.{u₁}) := by
  apply (isTopologicalBasis_singletons _).secondCountableTopology
  simpa only [Set.range, eq_comm] using
    (Set.countable_range (fun x : LiftedG.{u₁} => ({x} : Set LiftedG.{u₁})))
scoped instance : ChartedSpace H (LiftedG.{u₁}) := ChartedSpace.ofDiscreteTopology
scoped instance : LieGroup (𝓘(ℝ, H)) ∞ (LiftedG.{u₁}) where
  toIsManifold := IsManifold.of_discreteTopology _
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

abbrev matrixRepSpace : RepSpace.{v} where
  carrier := ULift.{v} MatrixSpace
  locallyConvexSpace := NormedSpace.toLocallyConvexSpace' ℂ

abbrev complexRepSpace : RepSpace.{v} where
  carrier := ULift.{v} ℂ
  locallyConvexSpace := NormedSpace.toLocallyConvexSpace' ℂ

private theorem twoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
private theorem twoReal_pos : 0 < (2 : ℝ≥0∞).toReal := by rw [twoReal]; norm_num

private def weightedFun (e : Index ≃ Index) (s : Index → ℂ)
    (hs : ∀ i, ‖s i‖ = 1) (f : MatrixSpace) : MatrixSpace :=
  ⟨fun i => s i * f (e i), by
    apply memℓp_gen
    simpa only [norm_mul, hs, one_mul, Function.comp_def] using
      (e.summable_iff.mpr ((lp.memℓp f).summable twoReal_pos))⟩

private def weighted (e : Index ≃ Index) (s : Index → ℂ) (hs : ∀ i, ‖s i‖ = 1) :
    MatrixSpace ≃ₗᵢ[ℂ] MatrixSpace where
  toFun := weightedFun e s hs
  invFun := weightedFun e.symm (fun i => (s (e.symm i))⁻¹)
    (fun i => by rw [norm_inv, hs, inv_one])
  left_inv f := by
    apply lp.ext
    funext i
    change (s (e.symm i))⁻¹ * (s (e.symm i) * f (e (e.symm i))) = f i
    have h : s (e.symm i) ≠ 0 := by intro h; simpa [h] using hs (e.symm i)
    rw [← mul_assoc, inv_mul_cancel₀ h, one_mul, e.apply_symm_apply]
  right_inv f := by
    apply lp.ext
    funext i
    change s i * ((s (e.symm (e i)))⁻¹ * f (e.symm (e i))) = f i
    have h : s i ≠ 0 := by intro h; simpa [h] using hs i
    rw [e.symm_apply_apply, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  map_add' f g := by
    apply lp.ext
    funext i
    exact mul_add _ _ _
  map_smul' a f := by
    apply lp.ext
    funext i
    change s i * (a * f (e i)) = a * (s i * f (e i))
    exact mul_left_comm _ _ _
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow twoReal_pos, lp.norm_eq_tsum_rpow twoReal_pos]
    apply congrArg (fun z : ℝ => z ^ (1 / (2 : ℝ≥0∞).toReal))
    change (∑' i, ‖s i * f (e i)‖ ^ (2 : ℝ≥0∞).toReal) = _
    simp only [norm_mul, hs, one_mul]
    exact e.tsum_eq (fun i : Index => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)

private def permute (e : Index ≃ Index) : MatrixSpace ≃ₗᵢ[ℂ] MatrixSpace :=
  weighted e (fun _ => 1) (fun _ => norm_one)

@[simp] private theorem permute_apply (e : Index ≃ Index) (f : MatrixSpace) (i : Index) :
    permute e f i = f (e i) := one_mul _

private def sign (i j : ℕ) : ℂ := if j = i then -1 else 1

private theorem norm_sign (i j : ℕ) : ‖sign i j‖ = 1 := by
  unfold sign
  split <;> simp

private def rowGen : Generators → MatrixSpace ≃ₗᵢ[ℂ] MatrixSpace
  | .inl i => weighted (Equiv.refl _) (fun j => sign i j.1) (fun j => norm_sign i j.1)
  | .inr i => permute ((Equiv.swap 0 i).prodCongr (Equiv.refl ℕ))

private def colGen : Generators → MatrixSpace ≃ₗᵢ[ℂ] MatrixSpace
  | .inl i => weighted (Equiv.refl _) (fun j => sign i j.2) (fun j => norm_sign i j.2)
  | .inr i => permute ((Equiv.refl ℕ).prodCongr (Equiv.swap 0 i))

@[simp] private theorem rowGen_sign (i : ℕ) (f : MatrixSpace) (j : Index) :
    rowGen (.inl i) f j = sign i j.1 * f j := rfl

@[simp] private theorem colGen_sign (i : ℕ) (f : MatrixSpace) (j : Index) :
    colGen (.inl i) f j = sign i j.2 * f j := rfl

@[simp] private theorem rowGen_swap (i : ℕ) (f : MatrixSpace) (j : Index) :
    rowGen (.inr i) f j = f (Equiv.swap 0 i j.1, j.2) := permute_apply _ _ _

@[simp] private theorem colGen_swap (i : ℕ) (f : MatrixSpace) (j : Index) :
    colGen (.inr i) f j = f (j.1, Equiv.swap 0 i j.2) := permute_apply _ _ _

private theorem commuteGen (a b : Generators) : Commute (rowGen a) (colGen b) := by
  apply LinearIsometryEquiv.ext
  intro f
  apply lp.ext
  funext j
  change rowGen a (colGen b f) j = colGen b (rowGen a f) j
  cases a <;> cases b <;> simp [mul_left_comm]

private def row : G →* (MatrixSpace ≃ₗᵢ[ℂ] MatrixSpace) := FreeGroup.lift rowGen
private def col : G →* (MatrixSpace ≃ₗᵢ[ℂ] MatrixSpace) := FreeGroup.lift colGen

@[simp] private theorem row_of (a : Generators) : row (FreeGroup.of a) = rowGen a :=
  FreeGroup.lift_apply_of

@[simp] private theorem col_of (a : Generators) : col (FreeGroup.of a) = colGen a :=
  FreeGroup.lift_apply_of

private theorem commuteActions (g h : G) : Commute (row g) (col h) := by
  induction g using FreeGroup.induction_on with
  | C1 => simp [Commute.one_left]
  | of a =>
    induction h using FreeGroup.induction_on with
    | C1 => simp [Commute.one_right]
    | of b => simpa using commuteGen a b
    | inv_of b ih => simpa only [map_inv] using ih.inv_right
    | mul b c hb hc => simpa only [map_mul] using hb.mul_right hc
  | inv_of a ih => simpa only [map_inv] using ih.inv_left
  | mul a b ha hb => simpa only [map_mul] using ha.mul_left hb

private def isoAction : G × G →* (MatrixSpace ≃ₗᵢ[ℂ] MatrixSpace) :=
  row.noncommCoprod col commuteActions

private def isoToLinear : (MatrixSpace ≃ₗᵢ[ℂ] MatrixSpace) →* (MatrixSpace →ₗ[ℂ] MatrixSpace) where
  toFun f := f.toLinearEquiv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

private def matrixAction : G × G →* (MatrixSpace →ₗ[ℂ] MatrixSpace) :=
  isoToLinear.comp isoAction

private theorem matrixAction_apply (g h : G) (f : MatrixSpace) :
    matrixAction (g, h) f = row g (col h f) := rfl

@[simp] private theorem row_action (g : G) (f : MatrixSpace) :
    matrixAction (g, 1) f = row g f := by simp [matrixAction_apply]

@[simp] private theorem col_action (g : G) (f : MatrixSpace) :
    matrixAction (1, g) f = col g f := by simp [matrixAction_apply]

private def flip (i : ℕ) : G := FreeGroup.of (.inl i)
private def swap (i : ℕ) : G := FreeGroup.of (.inr i)

private def single (i : Index) (z : ℂ) : MatrixSpace := lp.single 2 i z

private theorem single_smul (i : Index) (a z : ℂ) :
    a • single i z = single i (a * z) :=
  ((lp.lsingle (𝕜 := ℂ) (E := fun _ : Index => ℂ) 2 i).map_smul a z).symm

private theorem half_sub_sign (i j : ℕ) (z : ℂ) :
    (2 : ℂ)⁻¹ * (z - sign i j * z) = if j = i then z else 0 := by
  by_cases h : j = i <;> simp only [sign, h, if_true, if_false]
  · ring
  · ring

-- Half the difference from a sign flip projects onto one row or column.
private def rowProject (i : ℕ) (f : MatrixSpace) : MatrixSpace :=
  (2 : ℂ)⁻¹ • (f - matrixAction (flip i, 1) f)

private def colProject (j : ℕ) (f : MatrixSpace) : MatrixSpace :=
  (2 : ℂ)⁻¹ • (f - matrixAction (1, flip j) f)

private theorem rowProject_apply (i : ℕ) (f : MatrixSpace) (p : Index) :
    rowProject i f p = if p.1 = i then f p else 0 := by
  change (2 : ℂ)⁻¹ * (f p - matrixAction (flip i, 1) f p) = _
  simp only [row_action, flip, row_of, rowGen_sign, half_sub_sign]

private theorem colProject_apply (j : ℕ) (f : MatrixSpace) (p : Index) :
    colProject j f p = if p.2 = j then f p else 0 := by
  change (2 : ℂ)⁻¹ * (f p - matrixAction (1, flip j) f p) = _
  simp only [col_action, flip, col_of, colGen_sign, half_sub_sign]

private theorem isolate (i j : ℕ) (f : MatrixSpace) :
    colProject j (rowProject i f) = single (i, j) (f (i, j)) := by
  apply lp.ext
  funext p
  rw [colProject_apply, rowProject_apply]
  rcases p with ⟨r, s⟩
  by_cases hr : r = i <;> by_cases hs : s = j <;>
    simp [single, Prod.ext_iff, hr, hs]

private theorem swap_single (r s i j : ℕ) (z : ℂ) :
    matrixAction (swap r, swap s) (single (i, j) z) =
      single (Equiv.swap 0 r i, Equiv.swap 0 s j) z := by
  apply lp.ext
  funext p
  simp [matrixAction_apply, swap, single, Pi.single_apply, Prod.ext_iff, Equiv.swap_apply_eq_iff]

private theorem permute_single (e : Index ≃ Index) (i : Index) (z : ℂ) :
    permute e (single i z) = single (e.symm i) z := by
  apply lp.ext
  funext p
  have he : e p = i ↔ p = e.symm i := by
    constructor
    · intro h
      rw [← h, e.symm_apply_apply]
    · rintro rfl
      exact e.apply_symm_apply i
  simp [single, Pi.single_apply, he]

private theorem exists_nonzero_entry {f : MatrixSpace} (hf : f ≠ 0) :
    ∃ i j : ℕ, f (i, j) ≠ 0 := by
  by_contra! h
  exact hf (lp.ext (funext fun p => h p.1 p.2))

private theorem matrix_irreducible (S : Submodule ℂ MatrixSpace) (hS : IsClosed (S : Set MatrixSpace))
    (hinv : ∀ (g : G × G) (f : MatrixSpace), f ∈ S → matrixAction g f ∈ S) :
    S = ⊥ ∨ S = ⊤ := by
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨f, hf, hf₀⟩ := S.ne_bot_iff.mp hbot
  obtain ⟨i, j, hij⟩ := exists_nonzero_entry hf₀
  have hrow : rowProject i f ∈ S := S.smul_mem _ (S.sub_mem hf (hinv _ _ hf))
  have hcol : colProject j (rowProject i f) ∈ S :=
    S.smul_mem _ (S.sub_mem hrow (hinv _ _ hrow))
  rw [isolate] at hcol
  have hsingle := S.smul_mem (f (i, j))⁻¹ hcol
  rw [single_smul, inv_mul_cancel₀ hij] at hsingle
  have hzero := hinv (swap i, swap j) _ hsingle
  rw [swap_single, Equiv.swap_apply_right, Equiv.swap_apply_right] at hzero
  have hbasis (i j : ℕ) : single (i, j) 1 ∈ S := by
    have hh := hinv (swap i, swap j) _ hzero
    simpa only [swap_single, Equiv.swap_apply_left] using hh
  apply S.eq_top_iff'.2
  intro x
  apply hS.mem_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) x)
  exact Filter.Eventually.of_forall (fun t => S.sum_mem fun p _ => by
    rcases p with ⟨i, j⟩
    change single (i, j) (x (i, j)) ∈ S
    have hp := S.smul_mem (x (i, j)) (hbasis i j)
    simpa only [single_smul, mul_one] using hp)

private theorem one_entry_nonzero : single (0, 0) 1 ≠ 0 := by
  intro h
  have hh := congrArg (fun f : MatrixSpace => f (0, 0)) h
  simp [single, lp.single_apply_self] at hh

private def transpose : MatrixSpace ≃ₗᵢ[ℂ] MatrixSpace := permute (Equiv.prodComm ℕ ℕ)

private def pairing : MatrixSpace →ₗ[ℂ] MatrixSpace →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun f g => ⟪star f, transpose g⟫_ℂ)
    (by intros; simp)
    (by intros; simp [star_smul, mul_comm])
    (by intros; simp)
    (by intros; simp)

private theorem star_single_one (i : Index) : star (single i 1) = single i 1 := by
  apply lp.ext
  funext k
  change star (single i 1 k) = single i 1 k
  by_cases hk : k = i
  · subst k
    simp [single]
  · have hzero : single i 1 k = 0 :=
      lp.single_apply_ne (E := fun _ : Index => ℂ) 2 i 1 hk
    rw [hzero, star_zero]

private theorem pairing_single (i : ℕ) : pairing (single (i, 0) 1) (single (0, i) 1) = 1 := by
  change ⟪star (single (i, 0) 1), transpose (single (0, i) 1)⟫_ℂ = 1
  rw [star_single_one, transpose, permute_single]
  apply inner_self_eq_one_of_norm_eq_one
  change ‖lp.single (E := fun _ : Index => ℂ) 2 (i, 0) 1‖ = 1
  rw [lp.norm_single (by norm_num), norm_one]

-- A sum of n diagonal units has norm √n and would have functional value n.
private theorem no_diagonal_functional (L : MatrixSpace →L[ℂ] ℂ)
    (hL : ∀ i : ℕ, L (single (i, i) 1) = 1) : False := by
  obtain ⟨n, hn⟩ := exists_nat_gt (‖L‖ ^ 2)
  let d : MatrixSpace := ∑ i ∈ Finset.range n, single (i, i) 1
  let emb : ℕ ↪ Index := ⟨fun i => (i, i), fun _ _ h => congrArg Prod.fst h⟩
  have hd : ‖d‖ ^ 2 = (n : ℝ) := by
    have hd' := lp.norm_sum_single twoReal_pos (fun _ : Index => (1 : ℂ)) ((Finset.range n).map emb)
    simp only [Finset.sum_map, twoReal, Real.rpow_two, norm_one,
      one_pow, Finset.sum_const, Finset.card_map, Finset.card_range, nsmul_eq_mul, mul_one] at hd'
    exact hd'
  have hLd : L d = (n : ℂ) := by simp [d, map_sum, hL]
  have hh := L.le_opNorm d
  rw [hLd, Complex.norm_natCast] at hh
  have hpos : 0 < ‖d‖ := by
    have hnpos : (0 : ℝ) < n := (sq_nonneg _).trans_lt hn
    by_contra! h
    have hzero := le_antisymm h (norm_nonneg d)
    rw [hzero, zero_pow (by norm_num)] at hd
    exact hnpos.ne hd
  rw [← hd, pow_two] at hh
  have hle : ‖d‖ ≤ ‖L‖ := le_of_mul_le_mul_right hh hpos
  have hh₂ : ‖d‖ ^ 2 ≤ ‖L‖ ^ 2 := by gcongr
  exact (not_lt_of_ge (hd ▸ hh₂)) hn

private theorem bilinear_obstruction {E₁ E₂ : RepSpace.{v}}
    (a₁ : G →* (E₁ →ₗ[ℂ] E₁)) (a₂ : G →* (E₂ →ₗ[ℂ] E₂))
    (b : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] MatrixSpace)
    (hb : Continuous (fun p : E₁ × E₂ => b p.1 p.2))
    (hnz : ∃ x y, b x y ≠ 0)
    (heq : ∀ g h x y, matrixAction (g, h) (b x y) = b (a₁ g x) (a₂ h y)) :
    ∃ c : E₁ →ₗ[ℂ] E₂ →ₗ[ℂ] ℂ, Continuous (fun p : E₁ × E₂ => c p.1 p.2) ∧
      ∀ L : MatrixSpace →L[ℂ] ℂ, ∃ x y, L (b x y) ≠ c x y := by
  obtain ⟨x, y, hxy⟩ := hnz
  obtain ⟨i, j, hij⟩ := exists_nonzero_entry hxy
  let x' : E₁ := (2 : ℂ)⁻¹ • (x - a₁ (flip i) x)
  let y' : E₂ := (2 : ℂ)⁻¹ • (y - a₂ (flip j) y)
  have hr (w : E₂) : b x' w = rowProject i (b x w) := by
    have h := heq (flip i) 1 x w
    rw [map_one, Module.End.one_apply] at h
    simp only [x', rowProject, map_smul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, h]
  have hc (w : E₁) : b w y' = colProject j (b w y) := by
    have h := heq 1 (flip j) w y
    rw [map_one, Module.End.one_apply] at h
    simp only [y', colProject, map_smul, map_sub, h]
  have hxy' : b x' y' = single (i, j) (b x y (i, j)) := by rw [hc, hr, isolate]
  let x₀ : E₁ := a₁ (swap i) ((b x y (i, j))⁻¹ • x')
  let y₀ : E₂ := a₂ (swap j) y'
  have hunit : b x₀ y₀ = single (0, 0) 1 := by
    change b (a₁ (swap i) ((b x y (i, j))⁻¹ • x')) (a₂ (swap j) y') = _
    rw [← heq, b.map_smul, LinearMap.smul_apply, hxy', single_smul, inv_mul_cancel₀ hij,
      swap_single, Equiv.swap_apply_right, Equiv.swap_apply_right]
  let xx (k : ℕ) : E₁ := a₁ (swap k) x₀
  let yy (k : ℕ) : E₂ := a₂ (swap k) y₀
  have hxyk (k l : ℕ) : b (xx k) (yy l) = single (k, l) 1 := by
    change b (a₁ (swap k) x₀) (a₂ (swap l) y₀) = _
    rw [← heq, hunit, swap_single, Equiv.swap_apply_left, Equiv.swap_apply_left]
  have hxk (k : ℕ) : b (xx k) y₀ = single (k, 0) 1 := by
    have h := heq (swap k) 1 x₀ y₀
    rw [map_one, Module.End.one_apply, hunit, row_action] at h
    rw [← h]
    apply lp.ext
    funext p
    simp [swap, single, Pi.single_apply, Prod.ext_iff, Equiv.swap_apply_eq_iff]
  have hyk (k : ℕ) : b x₀ (yy k) = single (0, k) 1 := by
    have h := heq 1 (swap k) x₀ y₀
    rw [map_one, Module.End.one_apply, hunit, col_action] at h
    rw [← h]
    apply lp.ext
    funext p
    simp [swap, single, Pi.single_apply, Prod.ext_iff, Equiv.swap_apply_eq_iff]
  let c := pairing.compl₁₂ (b.flip y₀) (b x₀)
  have hleft : Continuous (fun p : E₁ × E₂ => b p.1 y₀) :=
    hb.comp (continuous_fst.prodMk continuous_const)
  have hright : Continuous (fun p : E₁ × E₂ => b x₀ p.2) :=
    hb.comp (continuous_const.prodMk continuous_snd)
  refine ⟨c, ?_, ?_⟩
  · change Continuous (fun p : E₁ × E₂ => ⟪star (b p.1 y₀), transpose (b x₀ p.2)⟫_ℂ)
    exact (continuous_star.comp hleft).inner (transpose.continuous.comp hright)
  · intro L
    by_contra! hL
    apply no_diagonal_functional L
    intro k
    have h := hL (xx k) (yy k)
    change L (b (xx k) (yy k)) = pairing (b (xx k) y₀) (b x₀ (yy k)) at h
    simpa only [hxyk, hxk, hyk, pairing_single] using h

-- Transport the construction to the universes quantified by the pinned statement.
private def matrixDown : matrixRepSpace.{v} ≃L[ℂ] MatrixSpace :=
  (LinearIsometryEquiv.ulift ℂ MatrixSpace).toContinuousLinearEquiv

private def complexDown : complexRepSpace.{v} ≃L[ℂ] ℂ :=
  (LinearIsometryEquiv.ulift ℂ ℂ).toContinuousLinearEquiv

private def liftedAction :
    LiftedG.{u₁} × LiftedG.{u₂} →* (matrixRepSpace.{v} →ₗ[ℂ] matrixRepSpace.{v}) where
  toFun g := matrixDown.symm.toLinearEquiv.toLinearMap.comp
    ((matrixAction (g.1.down, g.2.down)).comp matrixDown.toLinearEquiv.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro x
    change ULift.up (matrixAction (1, 1) x.down) = x
    rw [show ((1 : G), (1 : G)) = 1 from rfl, map_one, Module.End.one_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    change ULift.up (matrixAction ((g.1.down, g.2.down) * (h.1.down, h.2.down)) x.down) =
      ULift.up (matrixAction (g.1.down, g.2.down) (matrixAction (h.1.down, h.2.down) x.down))
    rw [map_mul, Module.End.mul_apply]

private theorem constant_contDiff {E : RepSpace} (f : E → E) (hf : Continuous f) :
    ∀ (n : ℕ) (K : Type) [TopologicalSpace K] [AddCommGroup K] [Module ℝ K]
      (s : Set K), contDiffInCharts n (fun _ e => f e) s := by
  intro n
  induction n generalizing f with
  | zero =>
    intro K _ _ _ s
    exact (hf.comp continuous_snd).continuousOn
  | succ n ih =>
    intro K _ _ _ s
    refine ⟨(hf.comp continuous_snd).continuousOn, (fun _ _ => 0), ?_, ?_⟩
    · intro x hx h e
      simpa only [sub_self, smul_zero] using
        (tendsto_const_nhds (x := (0 : E)) (f := 𝓝[≠] (0 : ℝ)))
    · exact ih (fun _ => 0) continuous_const (K × K) (s ×ˢ univ)

private def liftedRep : SmoothRep (LiftedG.{u₁} × LiftedG.{u₂}) (ModelProd H H)
    matrixRepSpace.{v} where
  action := liftedAction
  smooth g n := by
    have hsub : Subsingleton (ModelProd H H) := inferInstanceAs (Subsingleton (H × H))
    let k := (chartAt (ModelProd H H) g).symm 0
    have hk (x : ModelProd H H) : (chartAt (ModelProd H H) g).symm x = k :=
      congrArg (chartAt (ModelProd H H) g).symm (@Subsingleton.elim _ hsub x 0)
    simp only [hk]
    apply constant_contDiff
    change Continuous (fun x : ULift.{v} MatrixSpace =>
      ULift.up (isoAction (k.1.down, k.2.down) x.down))
    exact continuous_uliftUp.comp ((isoAction (k.1.down, k.2.down)).continuous.comp continuous_uliftDown)

private theorem lifted_irreducible :
    (liftedRep : SmoothRep (LiftedG.{u₁} × LiftedG.{u₂}) (ModelProd H H)
      matrixRepSpace.{v}).Irreducible := by
  constructor
  · refine ⟨⟨ULift.up (single (0, 0) 1), 0, ?_⟩⟩
    intro h
    exact one_entry_nonzero (congrArg ULift.down h)
  · intro S hS hinv
    let T : Submodule ℂ MatrixSpace := S.comap matrixDown.symm.toLinearEquiv.toLinearMap
    have hT : IsClosed (T : Set MatrixSpace) := hS.preimage matrixDown.symm.continuous
    have ht (g : G × G) (f : MatrixSpace) (hf : f ∈ T) : matrixAction g f ∈ T :=
      hinv (ULift.up g.1, ULift.up g.2) (ULift.up f) hf
    rcases matrix_irreducible T hT ht with h | h
    · left
      apply le_antisymm _ bot_le
      intro z hz
      have hz' : z.down ∈ T := hz
      rw [h, Submodule.mem_bot] at hz'
      rw [Submodule.mem_bot]
      exact ULift.down_injective hz'
    · right
      apply S.eq_top_iff'.2
      intro z
      have hz : z.down ∈ T := h.symm ▸ Submodule.mem_top
      exact hz

end

end OMA.Mo405696

open OMA.Mo405696
open scoped OMA.Mo405696

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405696.main) := by
  intro h
  obtain ⟨E₁, E₂, ρ₁, ρ₂, b, _, _, hb, heq⟩ :=
    h (n₁ := 0) (n₂ := 0) LiftedG LiftedG matrixRepSpace liftedRep lifted_irreducible
  let b' := b.compr₂ matrixDown.toLinearEquiv.toLinearMap
  have hb' : Continuous (fun p : E₁ × E₂ => b' p.1 p.2) := matrixDown.continuous.comp hb.1
  have hnz : ∃ x y, b' x y ≠ 0 := by
    by_contra! hz
    obtain ⟨L, _, huniq⟩ := hb.2 matrixRepSpace b hb.1
    have hId := huniq (ContinuousLinearMap.id ℂ matrixRepSpace) (fun x y => rfl)
    have hZero := huniq 0 (fun x y => by
      change (0 : matrixRepSpace) = b x y
      exact (congrArg ULift.up (hz x y)).symm)
    have hEq := hId.trans hZero.symm
    exact one_entry_nonzero (congrArg (fun F => (F (ULift.up (single (0, 0) 1))).down) hEq)
  let a₁ : G →* (E₁ →ₗ[ℂ] E₁) := ρ₁.action.comp MulEquiv.ulift.symm.toMonoidHom
  let a₂ : G →* (E₂ →ₗ[ℂ] E₂) := ρ₂.action.comp MulEquiv.ulift.symm.toMonoidHom
  have heq' (g h : G) (x : E₁) (y : E₂) :
      matrixAction (g, h) (b' x y) = b' (a₁ g x) (a₂ h y) :=
    congrArg ULift.down (heq (ULift.up g) (ULift.up h) x y)
  obtain ⟨c, hc, hbad⟩ := bilinear_obstruction a₁ a₂ b' hb' hnz heq'
  let c' := c.compr₂ complexDown.symm.toLinearEquiv.toLinearMap
  have hc' : Continuous (fun p : E₁ × E₂ => c' p.1 p.2) := complexDown.symm.continuous.comp hc
  obtain ⟨L, hL, _⟩ := hb.2 complexRepSpace c' hc'
  let L' := complexDown.toContinuousLinearMap.comp (L.comp matrixDown.symm.toContinuousLinearMap)
  obtain ⟨x, y, hxy⟩ := hbad L'
  exact hxy (congrArg ULift.down (hL x y))
