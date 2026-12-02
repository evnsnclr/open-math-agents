import OMAStatements.S_mo_310695

/- Crux: Let F be the free group on two generators acting on the two-dimensional
torus by the shears (x,y) ↦ (x+3y,y) and (x,y) ↦ (x,y+3x), and let μ be
normalized Haar measure. For every sequence A : ℕ → Set of the torus with
each A(n) measurable, if for every g : F the real measures
μ(A(n) ∆ gA(n)) tend to zero as n tends to infinity, then the real numbers
μ(A(n))(1−μ(A(n))) tend to zero as n tends to infinity.
The shears preserve Haar measure. -/

open Filter MeasureTheory Set
open scoped Topology ENNReal symmDiff
open OMA.S_mo_310695
open UnitAddTorus

noncomputable section

section

universe u v w

private abbrev Torus := UnitAddTorus (Fin 2)
private abbrev Words := FreeGroup Bool
private abbrev Frequencies := Fin 2 → ℤ

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private abbrev μ : Measure Torus := volume

private def shearFun {G : Type*} [AddCommGroup G] (a : ℤ) (b : Bool)
    (x : Fin 2 → G) : Fin 2 → G :=
  if b then ![x 0 + a • x 1, x 1] else ![x 0, x 1 + a • x 0]

private theorem shear_cancel {G : Type*} [AddCommGroup G] (a : ℤ) (b : Bool)
    (x : Fin 2 → G) : shearFun (-a) b (shearFun a b x) = x := by
  funext i
  cases b <;> fin_cases i <;> simp [shearFun, add_assoc]

private def shear {G : Type*} [AddCommGroup G] (a : ℤ) (b : Bool) :
    Equiv.Perm (Fin 2 → G) where
  toFun := shearFun a b
  invFun := shearFun (-a) b
  left_inv := shear_cancel a b
  right_inv x := by simpa only [neg_neg] using shear_cancel (-a) b x

private theorem continuous_shear (a : ℤ) (b : Bool) :
    Continuous (shear a b : Torus → Torus) := by
  apply continuous_pi
  intro i
  cases b <;> fin_cases i <;> simp [shear, shearFun] <;> fun_prop

private theorem preserving_shear (a : ℤ) (b : Bool) :
    MeasurePreserving (shear a b : Torus → Torus) μ μ := by
  let f : Torus →+ Torus :=
    { toFun := shear a b
      map_zero' := by
        funext i
        cases b <;> fin_cases i <;> simp [shear, shearFun]
      map_add' := by
        intro x y
        funext i
        cases b <;> fin_cases i <;> simp [shear, shearFun, smul_add] <;> abel }
  exact f.measurePreserving (continuous_shear a b) (shear a b).surjective rfl

private def actionHom : Words →* Equiv.Perm Torus :=
  FreeGroup.lift (shear 3)

local instance : MulAction Words Torus := MulAction.compHom Torus actionHom

private theorem preserving_action (g : Words) :
    MeasurePreserving (fun x : Torus => g • x) μ μ := by
  change MeasurePreserving (actionHom g : Torus → Torus) μ μ
  induction g using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact MeasurePreserving.id μ
  | of b =>
    simpa only [actionHom, FreeGroup.lift_apply_of] using preserving_shear 3 b
  | inv_of b _ =>
    simp only [actionHom, map_inv, FreeGroup.lift_apply_of]
    exact preserving_shear (-3) b
  | mul g h hg hh =>
    rw [map_mul]
    exact hg.comp hh

private theorem character_shear (a : ℤ) (b : Bool) (k : Frequencies) (x : Torus) :
    mFourier k (shear a b x) = mFourier (shear a (!b) k) x := by
  cases b <;>
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two, shear, Equiv.coe_fn_mk,
      shearFun, Bool.false_eq_true, if_false, if_true, Bool.not_true, Bool.not_false,
      Matrix.cons_val_zero, Matrix.cons_val_one, fourier_apply, zsmul_add, add_zsmul,
      smul_smul, zsmul_eq_mul, Int.cast_id, AddCircle.toCircle_add, Circle.coe_mul] <;>
    rw [mul_comm a]
  case false =>
    let A := ((k 0 • x 0 : UnitAddCircle).toCircle : ℂ)
    let B := ((k 1 • x 1 : UnitAddCircle).toCircle : ℂ)
    let C := (((k 1 * a) • x 0 : UnitAddCircle).toCircle : ℂ)
    exact (congrArg (A * ·) (mul_comm B C)).trans (mul_assoc A C B).symm
  case true =>
    let A := ((k 0 • x 0 : UnitAddCircle).toCircle : ℂ)
    let B := ((k 1 • x 1 : UnitAddCircle).toCircle : ℂ)
    let C := (((k 0 * a) • x 1 : UnitAddCircle).toCircle : ℂ)
    exact (mul_assoc A C B).trans (congrArg (A * ·) (mul_comm C B))

private abbrev Coeff := lp (fun _ : Frequencies => ℂ) 2
private abbrev TorusLp := Lp ℂ 2 μ

private abbrev coeff (f : TorusLp) : Coeff := mFourierBasis.repr f

private theorem shear_neg (a : ℤ) (b : Bool) (k : Frequencies) :
    shear a b (-k) = -(shear a b k) := by
  funext i
  cases b <;> fin_cases i <;> simp [shear, shearFun, add_comm]

private theorem shear_symm {G : Type*} [AddCommGroup G] (a : ℤ) (b : Bool) :
    (shear a b : Equiv.Perm (Fin 2 → G)).symm = shear (-a) b := by
  ext x i
  rfl

private def pull (a : ℤ) (b : Bool) (f : TorusLp) : TorusLp :=
  Lp.compMeasurePreserving (shear a b) (preserving_shear a b) f

private theorem coeff_pull (a : ℤ) (b : Bool) (f : TorusLp) (k : Frequencies) :
    coeff (pull a b f) k = coeff f (shear (-a) (!b) k) := by
  simp only [coeff, mFourierBasis_repr, mFourierCoeff]
  let e : Torus ≃ᵐ Torus :=
    ⟨shear (-a) b, (continuous_shear (-a) b).measurable,
      by rw [shear_symm, neg_neg]; exact (continuous_shear a b).measurable⟩
  have he : MeasurePreserving e μ μ := preserving_shear (-a) b
  conv_lhs => rw [← he.integral_comp']
  apply integral_congr_ae
  have hf := Lp.coeFn_compMeasurePreserving f (preserving_shear a b)
  have hfe : ∀ᵐ x ∂μ, pull a b f (e x) = f (shear a b (e x)) := by
    apply (e.measurableEmbedding.ae_map_iff
      (p := fun y => pull a b f y = f (shear a b y))).mp
    rw [he.map_eq]
    exact hf
  filter_upwards [hfe] with x hx
  change pull a b f (shear (-a) b x) = f (shear a b (shear (-a) b x)) at hx
  change mFourier (-k) (shear (-a) b x) • pull a b f (shear (-a) b x) = _
  have hc : shear a b (shear (-a) b x) = x := by
    change shearFun a b (shearFun (-a) b x) = x
    simpa only [neg_neg] using shear_cancel (-a) b x
  rw [character_shear, shear_neg, hx, hc]

private def masked (s : Set Frequencies) (v : Coeff) : Coeff :=
  ⟨s.indicator v, (lp.memℓp v).mono' (by
    classical
    intro i
    by_cases hi : i ∈ s <;> simp [hi])⟩

private theorem masked_apply (s : Set Frequencies) (v : Coeff) (i : Frequencies) :
    masked s v i = s.indicator v i := rfl

private def mass (s : Set Frequencies) (v : Coeff) : ℝ := ‖masked s v‖ ^ 2

private theorem mass_sum (s : Set Frequencies) (v : Coeff) :
    mass s v = ∑' i, s.indicator (fun j => ‖v j‖ ^ 2) i := by
  have h₂ : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (by rw [h₂]; norm_num) (masked s v)
  simp only [h₂, Real.rpow_two, masked_apply] at h
  unfold mass
  rw [h]
  apply tsum_congr
  intro i
  by_cases hi : i ∈ s <;> simp [hi]

private theorem mass_summable (s : Set Frequencies) (v : Coeff) :
    Summable (s.indicator (fun j => ‖v j‖ ^ 2)) := by
  have h₂ : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  apply ((lp.memℓp (masked s v)).summable (by rw [h₂]; norm_num)).congr
  intro i
  rw [h₂, Real.rpow_two, masked_apply]
  by_cases hi : i ∈ s <;> simp [hi]

private theorem mass_mono {s t : Set Frequencies} (h : s ⊆ t) (v : Coeff) :
    mass s v ≤ mass t v := by
  rw [mass_sum, mass_sum]
  apply (mass_summable s v).tsum_le_tsum _ (mass_summable t v)
  intro i
  by_cases hi : i ∈ s
  · simp [hi, h hi]
  · simp only [indicator_of_notMem hi]
    by_cases hj : i ∈ t <;> simp [hj]

private theorem mass_union {s t : Set Frequencies} (h : Disjoint s t) (v : Coeff) :
    mass (s ∪ t) v = mass s v + mass t v := by
  rw [mass_sum, mass_sum, mass_sum, ← (mass_summable s v).tsum_add (mass_summable t v)]
  apply tsum_congr
  intro i
  by_cases hi : i ∈ s
  · have hj : i ∉ t := fun hj => Set.disjoint_left.mp h hi hj
    simp [hi, hj]
  · by_cases hj : i ∈ t <;> simp [hi, hj]

private theorem mass_pull (a : ℤ) (b : Bool) (s : Set Frequencies) (f : TorusLp) :
    mass s (coeff (pull a b f)) = mass (shear (-a) (!b) '' s) (coeff f) := by
  rw [mass_sum, mass_sum]
  conv_rhs => rw [← (shear (-a) (!b) : Equiv.Perm Frequencies).tsum_eq]
  apply tsum_congr
  intro i
  have hi' := (shear (-a) (!b) : Equiv.Perm Frequencies).injective.mem_set_image
    (s := s) (a := i)
  by_cases hi : i ∈ s
  · rw [indicator_of_mem hi, indicator_of_mem (hi'.2 hi), coeff_pull]
  · rw [indicator_of_notMem hi, indicator_of_notMem (fun h => hi (hi'.1 h))]

private theorem mass_compare (s : Set Frequencies) (v w : Coeff)
    (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    mass s v ≤ mass s w + 2 * dist v w := by
  have hr (z : Coeff) : ‖masked s z‖ ≤ ‖z‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    rw [masked_apply]
    by_cases hi : i ∈ s <;> simp [hi]
  have hd : ‖masked s v - masked s w‖ ≤ dist v w := by
    rw [dist_eq_norm]
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    change ‖masked s v i - masked s w i‖ ≤ ‖v i - w i‖
    rw [masked_apply, masked_apply]
    by_cases hi : i ∈ s <;> simp [hi]
  have hdiff := (le_abs_self (‖masked s v‖ - ‖masked s w‖)).trans
    ((abs_norm_sub_norm_le _ _).trans hd)
  unfold mass
  calc
    ‖masked s v‖ ^ 2 = ‖masked s w‖ ^ 2 +
        (‖masked s v‖ - ‖masked s w‖) * (‖masked s v‖ + ‖masked s w‖) := by ring
    _ ≤ ‖masked s w‖ ^ 2 + dist v w * (‖masked s v‖ + ‖masked s w‖) := by gcongr
    _ ≤ ‖masked s w‖ ^ 2 + 2 * dist v w := by
      rw [mul_comm 2]
      gcongr
      linarith [hr v, hr w]

-- The two shears of each cone give disjoint subsets of the other cone.
private def horizontal : Set Frequencies := {k | k ≠ 0 ∧ |k 1| ≤ |k 0|}
private def vertical : Set Frequencies := {k | |k 0| < |k 1|}

private theorem cone_shear (x y : ℤ) (hx : x ≠ 0) (h : |y| ≤ |x|) :
    |x| < |y + 3 * x| ∧ |x| < |y - 3 * x| := by
  rcases lt_or_gt_of_ne hx with hn | hp
  · rw [abs_of_neg hn] at h ⊢
    have hy := abs_le.mp h
    rw [abs_of_neg (show y + 3 * x < 0 by omega),
      abs_of_nonneg (show 0 ≤ y - 3 * x by omega)]
    omega
  · rw [abs_of_nonneg hp.le] at h ⊢
    have hy := abs_le.mp h
    rw [abs_of_nonneg (show 0 ≤ y + 3 * x by omega),
      abs_of_neg (show y - 3 * x < 0 by omega)]
    omega

private theorem horizontal_coord {k : Frequencies} (hk : k ∈ horizontal) : k 0 ≠ 0 := by
  intro h
  rcases hk with ⟨hne, hk⟩
  apply hne
  have h₁ : k 1 = 0 := by simpa [h] using hk
  funext i
  fin_cases i <;> assumption

private theorem horizontal_images :
    (shear 3 false '' horizontal ⊆ vertical) ∧
    (shear (-3) false '' horizontal ⊆ vertical) ∧
    Disjoint (shear 3 false '' horizontal) (shear (-3) false '' horizontal) := by
  refine ⟨?_, ?_, Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    simpa [vertical, shear, shearFun, zsmul_eq_mul] using
      (cone_shear _ _ (horizontal_coord hk) hk.2).1
  · rintro _ ⟨k, hk, rfl⟩
    simpa [vertical, shear, shearFun, zsmul_eq_mul, sub_eq_add_neg] using
      (cone_shear _ _ (horizontal_coord hk) hk.2).2
  · rintro _ ⟨k, hk, rfl⟩ ⟨l, hl, he⟩
    have e₀ := congrFun he (0 : Fin 2)
    have e₁ := congrFun he (1 : Fin 2)
    simp [shear, shearFun] at e₀ e₁
    have hk₀ := horizontal_coord hk
    have hk₁ := abs_le.mp hk.2
    have hl₁ := abs_le.mp hl.2
    rw [e₀] at hl₁ e₁
    rcases lt_or_gt_of_ne hk₀ with h | h
    · rw [abs_of_neg h] at hk₁ hl₁
      omega
    · rw [abs_of_nonneg h.le] at hk₁ hl₁
      omega

private theorem vertical_coord {k : Frequencies} (hk : k ∈ vertical) : k 1 ≠ 0 := by
  intro h
  change |k 0| < |k 1| at hk
  rw [h, abs_zero] at hk
  exact (abs_nonneg _).not_gt hk

private theorem vertical_images :
    (shear 3 true '' vertical ⊆ horizontal) ∧
    (shear (-3) true '' vertical ⊆ horizontal) ∧
    Disjoint (shear 3 true '' vertical) (shear (-3) true '' vertical) := by
  refine ⟨?_, ?_, Set.disjoint_left.mpr ?_⟩
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h
      apply vertical_coord hk
      simpa [shear, shearFun] using congrFun h (1 : Fin 2)
    · simpa [shear, shearFun, zsmul_eq_mul] using
        (cone_shear _ _ (vertical_coord hk) (le_of_lt hk)).1.le
  · rintro _ ⟨k, hk, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h
      apply vertical_coord hk
      simpa [shear, shearFun] using congrFun h (1 : Fin 2)
    · simpa [shear, shearFun, zsmul_eq_mul, sub_eq_add_neg] using
        (cone_shear _ _ (vertical_coord hk) (le_of_lt hk)).2.le
  · rintro _ ⟨k, hk, rfl⟩ ⟨l, hl, he⟩
    have e₀ := congrFun he (0 : Fin 2)
    have e₁ := congrFun he (1 : Fin 2)
    simp [shear, shearFun] at e₀ e₁
    have hk₁ := vertical_coord hk
    have hk₀ := abs_le.mp (le_of_lt (show |k 0| < |k 1| from hk))
    have hl₀ := abs_le.mp (le_of_lt (show |l 0| < |l 1| from hl))
    rw [e₁] at hl₀ e₀
    rcases lt_or_gt_of_ne hk₁ with h | h
    · rw [abs_of_neg h] at hk₀ hl₀
      omega
    · rw [abs_of_nonneg h.le] at hk₀ hl₀
      omega

private theorem mass_cones (v : Coeff) :
    mass horizontal v + mass vertical v = ‖v‖ ^ 2 - ‖v 0‖ ^ 2 := by
  have hd : Disjoint horizontal vertical := Set.disjoint_left.mpr fun _ h h' =>
    h.2.not_gt h'
  have hd₀ : Disjoint (horizontal ∪ vertical) {0} := by
    apply Set.disjoint_left.mpr
    rintro k hk h₀
    have : k = 0 := h₀
    subst k
    simp [horizontal, vertical] at hk
  have hu : (horizontal ∪ vertical) ∪ {0} = univ := by
    apply eq_univ_of_forall
    intro k
    by_cases hk : k = 0
    · exact Or.inr hk
    rcases le_or_gt |k 1| |k 0| with h | h
    · exact Or.inl (Or.inl ⟨hk, h⟩)
    · exact Or.inl (Or.inr h)
  have hmask : masked univ v = v := by
    apply lp.ext
    funext i
    simp [masked_apply]
  have hsingle : mass {0} v = ‖v 0‖ ^ 2 := by
    rw [mass_sum, tsum_eq_single 0]
    · simp
    · intro k hk
      simp [hk]
  have h := mass_union hd₀ v
  rw [hu, mass_union hd, hsingle, mass, hmask] at h
  linarith

private def setVector (s : Set Torus) (hs : MeasurableSet s) : TorusLp :=
  indicatorConstLp 2 hs (measure_ne_top _ _) (1 : ℂ)

private theorem norm_setVector (s : Set Torus) (hs : MeasurableSet s) :
    ‖setVector s hs‖ = Real.sqrt (μ.real s) := by
  rw [setVector, norm_indicatorConstLp (by norm_num) (by norm_num), Real.sqrt_eq_rpow]
  norm_num

private theorem coeff_setVector_zero (s : Set Torus) (hs : MeasurableSet s) :
    coeff (setVector s hs) 0 = (μ.real s : ℂ) := by
  simp only [coeff, mFourierBasis_repr, mFourierCoeff, neg_zero, mFourier_zero,
    ContinuousMap.one_apply, one_smul]
  have he : ⇑(setVector s hs) =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  rw [integral_congr_ae he, integral_indicator_const _ hs, Complex.real_smul, mul_one]

private theorem preimage_action (g : Words) (s : Set Torus) :
    (fun x : Torus => g • x) ⁻¹' s = (fun x : Torus => g⁻¹ • x) '' s := by
  ext x
  constructor
  · intro hx
    exact ⟨g • x, hx, inv_smul_smul _ _⟩
  · rintro ⟨y, hy, rfl⟩
    change g • (g⁻¹ • y) ∈ s
    simpa using hy

private theorem shear_action (b : Bool) (x : Torus) :
    (FreeGroup.of b : Words) • x = shear 3 b x := by
  change actionHom (FreeGroup.of b) x = _
  rw [actionHom, FreeGroup.lift_apply_of]

private theorem shear_action_inv (b : Bool) (x : Torus) :
    (FreeGroup.of b : Words)⁻¹ • x = shear (-3) b x := by
  change actionHom ((FreeGroup.of b)⁻¹) x = _
  rw [map_inv, actionHom, FreeGroup.lift_apply_of]
  rfl

private theorem dist_setVector (s : Set Torus) (hs : MeasurableSet s)
    (a : ℤ) (b : Bool) (g : Words) (hg : (⇑(shear a b) : Torus → Torus) = (g • ·)) :
    dist (coeff (pull a b (setVector s hs))) (coeff (setVector s hs)) =
      Real.sqrt (μ.real (s ∆ ((g⁻¹ • ·) '' s))) := by
  have he : (shear a b : Torus → Torus) ⁻¹' s = (g⁻¹ • ·) '' s := by
    rw [hg, preimage_action]
  rw [mFourierBasis.repr.isometry.dist_eq]
  unfold pull setVector
  rw [Lp.indicatorConstLp_compMeasurePreserving, dist_comm, dist_indicatorConstLp_eq_norm,
    norm_indicatorConstLp (by norm_num) (by norm_num), Real.sqrt_eq_rpow, he]
  norm_num

private theorem mass_bound (f : TorusLp) (s t : Set Frequencies) (b : Bool)
    (h₁ : shear 3 (!b) '' s ⊆ t) (h₂ : shear (-3) (!b) '' s ⊆ t)
    (hd : Disjoint (shear 3 (!b) '' s) (shear (-3) (!b) '' s))
    (hf : ‖f‖ ≤ 1) :
    2 * mass s (coeff f) ≤ mass t (coeff f) +
      2 * (dist (coeff (pull 3 b f)) (coeff f) +
        dist (coeff (pull (-3) b f)) (coeff f)) := by
  have hv : ‖coeff f‖ ≤ 1 := by simpa only [LinearIsometryEquiv.norm_map] using hf
  have hw (a : ℤ) : ‖coeff (pull a b f)‖ ≤ 1 := by
    simpa only [LinearIsometryEquiv.norm_map, pull, Lp.norm_compMeasurePreserving] using hf
  have hp := mass_compare s (coeff f) (coeff (pull 3 b f)) hv (hw 3)
  have hm := mass_compare s (coeff f) (coeff (pull (-3) b f)) hv (hw (-3))
  rw [mass_pull, dist_comm (coeff f)] at hp hm
  rw [neg_neg] at hm
  have h := mass_mono (union_subset h₁ h₂) (coeff f)
  rw [mass_union hd] at h
  change mass (shear 3 (!b) '' s) (coeff f) +
    mass (shear (-3) (!b) '' s) (coeff f) ≤ _ at h
  linarith

private theorem strong_action : StronglyErgodic (Γ := Words) μ := by
  refine ⟨preserving_action, ?_⟩
  intro A hA hlim
  let f n := setVector (A n) (hA n)
  let d (a : ℤ) (b : Bool) (n : ℕ) := dist (coeff (pull a b (f n))) (coeff (f n))
  have hp (b : Bool) : Tendsto (d 3 b) atTop (𝓝 0) := by
    simp only [d, f, dist_setVector _ _ 3 b (FreeGroup.of b)
      (funext (shear_action b)).symm]
    simpa only [Real.sqrt_zero] using (hlim (FreeGroup.of b)⁻¹).sqrt
  have hm (b : Bool) : Tendsto (d (-3) b) atTop (𝓝 0) := by
    simp only [d, f, dist_setVector _ _ (-3) b (FreeGroup.of b)⁻¹
      (funext (shear_action_inv b)).symm]
    simpa only [inv_inv, Real.sqrt_zero] using (hlim (FreeGroup.of b)).sqrt
  have hupper : Tendsto (fun n => 2 * (d 3 true n + d (-3) true n +
      (d 3 false n + d (-3) false n))) atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using
      tendsto_const_nhds.mul (((hp true).add (hm true)).add ((hp false).add (hm false)))
  refine squeeze_zero (fun n => mul_nonneg measureReal_nonneg
    (sub_nonneg.mpr measureReal_le_one)) (fun n => ?_) hupper
  have hnorm : ‖f n‖ = Real.sqrt (μ.real (A n)) := norm_setVector _ _
  have hb : ‖f n‖ ≤ 1 := by
    rw [hnorm]
    exact (Real.sqrt_le_sqrt measureReal_le_one).trans_eq Real.sqrt_one
  have h₁ := mass_bound (f n) horizontal vertical true horizontal_images.1
    horizontal_images.2.1 horizontal_images.2.2 hb
  have h₂ := mass_bound (f n) vertical horizontal false vertical_images.1
    vertical_images.2.1 vertical_images.2.2 hb
  change 2 * mass horizontal (coeff (f n)) ≤ mass vertical (coeff (f n)) +
    2 * (d 3 true n + d (-3) true n) at h₁
  change 2 * mass vertical (coeff (f n)) ≤ mass horizontal (coeff (f n)) +
    2 * (d 3 false n + d (-3) false n) at h₂
  have hc := mass_cones (coeff (f n))
  rw [LinearIsometryEquiv.norm_map, hnorm, Real.sq_sqrt measureReal_nonneg,
    coeff_setVector_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg measureReal_nonneg] at hc
  linarith

private theorem strong_lift : StronglyErgodic (Γ := ULift.{u} Words)
    (μ.map (ULift.up : Torus → ULift.{v} Torus)) := by
  let e : Torus ≃ᵐ ULift.{v} Torus := MeasurableEquiv.ulift.symm
  have he : MeasurePreserving e μ (μ.map ULift.up) := ⟨e.measurable, rfl⟩
  refine ⟨fun g => ?_, ?_⟩
  · exact he.comp ((preserving_action g.down).comp (MeasurePreserving.symm e he))
  intro A hA hlim
  have hmeasure (s : Set (ULift.{v} Torus)) :
      (μ.map (ULift.up : Torus → ULift.{v} Torus)).real s = μ.real (e ⁻¹' s) :=
    congrArg ENNReal.toReal (e.map_apply s)
  have hpre (g : Words) (s : Set (ULift.{v} Torus)) :
      e ⁻¹' ((fun y : ULift.{v} Torus => (ULift.up g : ULift.{u} Words) • y) '' s) =
        (fun x : Torus => g • x) '' (e ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨y, hy, hxy⟩
      exact ⟨y.down, hy, congrArg ULift.down hxy⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨e y, hy, rfl⟩
  simp only [hmeasure]
  apply strong_action.2 (fun n => e ⁻¹' A n) (fun n => (hA n).preimage e.measurable)
  intro g
  simpa only [hmeasure, preimage_symmDiff, hpre] using hlim (ULift.up g)

private abbrev WordBall (n : ℕ) := {g : Words // FreeGroup.norm g ≤ n}

private theorem wordBall_finite (n : ℕ) : Finite (WordBall n) := by
  have : Finite {l : List (Bool × Bool) // l.length ≤ n} :=
    (List.finite_length_le _ _).to_subtype
  let f (g : WordBall n) : {l : List (Bool × Bool) // l.length ≤ n} :=
    ⟨g.1.toWord, g.2⟩
  exact Finite.of_injective f fun _ _ h =>
    Subtype.ext (FreeGroup.toWord_injective (congrArg Subtype.val h))

private def neighborhood (n : ℕ) (s : Set Torus) : Set Torus :=
  ⋃ g : WordBall n, (fun x : Torus => g.1 • x) ⁻¹' s

private theorem mem_neighborhood (n : ℕ) (s : Set Torus) (x : Torus) :
    x ∈ neighborhood n s ↔ ∃ g : Words, FreeGroup.norm g ≤ n ∧ g • x ∈ s := by
  simp only [neighborhood, mem_iUnion, mem_preimage, Subtype.exists, exists_prop]

private theorem measurable_neighborhood (n : ℕ) {s : Set Torus} (hs : MeasurableSet s) :
    MeasurableSet (neighborhood n s) :=
  MeasurableSet.iUnion fun g => hs.preimage (preserving_action g.1).measurable

-- The distance to s along the orbit, capped at n.
private def depth (n : ℕ) (s : Set Torus) (x : Torus) : ℕ :=
  sInf (insert n {j | x ∈ neighborhood j s})

private theorem depth_le_iff (n : ℕ) (s : Set Torus) (x : Torus) (j : ℕ) :
    depth n s x ≤ j ↔ n ≤ j ∨ x ∈ neighborhood j s := by
  constructor
  · intro h
    have hm : depth n s x ∈ insert n {j | x ∈ neighborhood j s} :=
      Nat.sInf_mem ⟨n, mem_insert _ _⟩
    rcases mem_insert_iff.mp hm with he | hm
    · exact Or.inl (he ▸ h)
    · obtain ⟨g, hg, hx⟩ := (mem_neighborhood _ _ _).mp hm
      exact Or.inr ((mem_neighborhood _ _ _).mpr ⟨g, hg.trans h, hx⟩)
  · rintro (h | h)
    · exact (Nat.sInf_le (mem_insert n {j | x ∈ neighborhood j s})).trans h
    · exact Nat.sInf_le (mem_insert_of_mem _ h)

private theorem depth_le (n : ℕ) (s : Set Torus) (x : Torus) : depth n s x ≤ n :=
  (depth_le_iff _ _ _ _).mpr (Or.inl le_rfl)

private theorem measurable_depth (n : ℕ) {s : Set Torus} (hs : MeasurableSet s) :
    Measurable (depth n s) := by
  apply measurable_of_Iic
  intro j
  by_cases h : n ≤ j
  · have he : depth n s ⁻¹' Iic j = univ := by
      apply eq_univ_of_forall
      intro x
      exact (depth_le _ _ _).trans h
    rw [he]
    exact MeasurableSet.univ
  · have he : depth n s ⁻¹' Iic j = neighborhood j s := by
      ext x
      change depth n s x ≤ j ↔ _
      rw [depth_le_iff, or_iff_right h]
    rw [he]
    exact measurable_neighborhood j hs

private theorem depth_shift (n : ℕ) (s : Set Torus) (g : Words) (x : Torus) :
    depth n s (g • x) ≤ depth n s x + FreeGroup.norm g := by
  have hh := (depth_le_iff n s x (depth n s x)).mp le_rfl
  apply (depth_le_iff _ _ _ _).mpr
  rcases hh with hh | hh
  · exact Or.inl (hh.trans (Nat.le_add_right _ _))
  · obtain ⟨h, hn, hx⟩ := (mem_neighborhood _ _ _).mp hh
    apply Or.inr
    refine (mem_neighborhood _ _ _).mpr ⟨h * g⁻¹, ?_, ?_⟩
    · exact (FreeGroup.norm_mul_le _ _).trans (by simpa using Nat.add_le_add_right hn (FreeGroup.norm g))
    · simpa [mul_smul] using hx

private def bump (n : ℕ) (s : Set Torus) (x : Torus) : ℝ :=
  1 - (depth n s x : ℝ) / n

private theorem measurable_bump (n : ℕ) {s : Set Torus} (hs : MeasurableSet s) :
    Measurable (bump n s) :=
  measurable_const.sub (((measurable_of_countable ((↑) : ℕ → ℝ)).comp
    (measurable_depth n hs)).div_const _)

private theorem bump_one (n : ℕ) (s : Set Torus) {x : Torus} (hx : x ∈ s) :
    bump n s x = 1 := by
  have h : depth n s x = 0 := Nat.eq_zero_of_le_zero <|
    (depth_le_iff _ _ _ _).mpr (Or.inr ((mem_neighborhood _ _ _).mpr ⟨1, by simp, by simpa⟩))
  simp [bump, h]

private theorem bump_zero (n : ℕ) (hn : 0 < n) (s : Set Torus) {x : Torus}
    (hx : x ∉ neighborhood n s) : bump n s x = 0 := by
  have h : depth n s x = n := by
    apply le_antisymm (depth_le _ _ _)
    rcases (depth_le_iff n s x (depth n s x)).mp le_rfl with h | h
    · exact h
    · exfalso
      obtain ⟨g, hg, hxs⟩ := (mem_neighborhood _ _ _).mp h
      exact hx ((mem_neighborhood _ _ _).mpr ⟨g, hg.trans (depth_le _ _ _), hxs⟩)
  have hn' : (n : ℝ) ≠ 0 := by positivity
  simp [bump, h, hn']

private theorem bump_shift (n : ℕ) (s : Set Torus) (g : Words) (x : Torus) :
    dist (bump n s x) (bump n s (g • x)) ≤ (FreeGroup.norm g : ℝ) / n := by
  have h₁ := depth_shift n s g x
  have h₂ := depth_shift n s g⁻¹ (g • x)
  rw [inv_smul_smul, FreeGroup.norm_inv_eq] at h₂
  have h₁' : (depth n s (g • x) : ℝ) ≤ (depth n s x : ℝ) + (FreeGroup.norm g : ℝ) := by
    exact_mod_cast h₁
  have h₂' : (depth n s x : ℝ) ≤ (depth n s (g • x) : ℝ) + (FreeGroup.norm g : ℝ) := by
    exact_mod_cast h₂
  have hn : |(n : ℝ)| = n := abs_of_nonneg (Nat.cast_nonneg n)
  rw [Real.dist_eq, bump, bump, show
    1 - (depth n s x : ℝ) / n - (1 - (depth n s (g • x) : ℝ) / n) =
      ((depth n s (g • x) : ℝ) - (depth n s x : ℝ)) / n by ring,
    abs_div, hn]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem small_open (n : ℕ) (x : Torus) :
    ∃ U : Set Torus, x ∈ U ∧ IsOpen U ∧
      μ (neighborhood n U) ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
  let : Finite (WordBall n) := wordBall_finite n
  let : Fintype (WordBall n) := Fintype.ofFinite _
  have : Nontrivial UnitAddCircle := by
    refine ⟨⟨((1 / 2 : ℝ) : UnitAddCircle), 0, ?_⟩⟩
    intro h
    have hh := (AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
      (a := (1 / 2 : ℝ)) (by norm_num)).mp h
    norm_num at hh
  have : NullSingletonClass (volume : Measure UnitAddCircle) :=
    Measure.IsAddHaarMeasure.nullSingletonClass _
  let m : ℝ := Fintype.card (WordBall n)
  let r : ℝ := 1 / (2 * (m + 1))
  have hm : 0 ≤ m := by dsimp [m]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hsing : μ ({x} : Set Torus) < ENNReal.ofReal r := by
    rw [measure_singleton]
    exact ENNReal.ofReal_pos.mpr hr
  obtain ⟨U, hsubset, hU, hmeasure⟩ := ({x} : Set Torus).exists_isOpen_lt_of_lt _ hsing
  refine ⟨U, hsubset (mem_singleton x), hU, ?_⟩
  calc
    μ (neighborhood n U) ≤ ∑ g : WordBall n, μ ((fun y : Torus => g.1 • y) ⁻¹' U) :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : WordBall n, ENNReal.ofReal r := by
      refine Finset.sum_le_sum fun g _ => ?_
      rw [(preserving_action g.1).measure_preimage hU.measurableSet.nullMeasurableSet]
      exact hmeasure.le
    _ = ENNReal.ofReal (m * r) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (s := Finset.univ) (f := fun _ : WordBall n => r)
        (fun _ _ => hr.le), Finset.sum_const, nsmul_eq_mul]
      rfl
    _ ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp only [r]
      rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 2 * (m + 1))]
      linarith

private theorem cover (n : ℕ) :
    ∃ (C : Finset Torus) (U : Torus → Set Torus),
      (∀ c, IsOpen (U c)) ∧
      (∀ c, μ (neighborhood n (U c)) ≤ ENNReal.ofReal (1 / 2 : ℝ)) ∧
      ∀ x, ∃ c : C, x ∈ U c := by
  classical
  choose U hU hOpen hSmall using small_open n
  have hcover : (univ : Set Torus) ⊆ ⋃ c, U c := fun x _ => mem_iUnion.mpr ⟨x, hU x⟩
  obtain ⟨C, hC⟩ := isCompact_univ.elim_finite_subcover U hOpen hcover
  refine ⟨C, U, hOpen, hSmall, fun x => ?_⟩
  obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp (hC (mem_univ x))
  exact ⟨⟨c, hc⟩, hx⟩

private theorem stage_tendsto (C : ℕ → Finset Torus) (e : (Σ n, ↥(C n)) ≃ ℕ) :
    Tendsto (fun k => (e.symm k).1) atTop atTop := by
  classical
  apply tendsto_atTop.mpr
  intro n
  rw [← Nat.cofinite_eq_atTop]
  let S := ⋃ j ∈ Finset.range n, Set.range (fun c : ↥(C j) => e ⟨j, c⟩)
  have hS : S.Finite := (Finset.range n).finite_toSet.biUnion fun _ _ => Set.finite_range _
  filter_upwards [hS.eventually_cofinite_notMem] with k hk
  apply not_lt.mp
  intro h
  apply hk
  exact mem_iUnion₂.mpr ⟨(e.symm k).1, Finset.mem_range.mpr h,
    ⟨(e.symm k).2, e.apply_symm_apply k⟩⟩

local instance : TopologicalSpace.SeparableSpace (ULift.{w} ℝ) :=
  Homeomorph.ulift.symm.isQuotientMap.separableSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310695.main) := by
  classical
  intro claim
  choose C U hOpen hSmall hCover using fun n : ℕ => cover (n + 1)
  choose cell hCell using fun (n : ℕ) (x : Torus) => hCover n x
  -- Enumerate all cells. Only finitely many belong to stages below any fixed stage.
  have : Infinite (Σ n, ↥(C n)) :=
    Infinite.of_injective (fun n : ℕ => (⟨n, cell n 0⟩ : Σ n, ↥(C n)))
      (fun _ _ h => congrArg Sigma.fst h)
  let : Denumerable (Σ n, ↥(C n)) := Classical.choice (nonempty_denumerable _)
  let e : (Σ n, ↥(C n)) ≃ ℕ := Denumerable.eqv _
  let stage k := (e.symm k).1
  let σ (k : ℕ) := bump (stage k + 1) (U (stage k) (e.symm k).2)
  have hσ (k : ℕ) : Measurable (σ k) := measurable_bump _ (hOpen _ _).measurableSet
  have hinv (x : Torus) (g : Words) :
      Tendsto (fun k => dist (σ k x) (σ k (g • x))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun k => bump_shift _ _ g x)
    have h : Tendsto (fun j : ℕ => (FreeGroup.norm g : ℝ) / ↑(j + 1)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (FreeGroup.norm g : ℝ)).comp
        (tendsto_add_atTop_nat 1)
    exact h.comp (stage_tendsto C e)
  have hp := claim (ULift Words) (ULift Torus) (ULift ℝ) (μ.map ULift.up) strong_lift
    (fun k y => ULift.up (σ k y.down))
    (fun k => measurable_up.comp ((hσ k).comp measurable_down))
    (Eventually.of_forall fun y g => hinv y.down g.down)
  obtain ⟨x', hx'⟩ := (Measure.ae_ae_of_ae_prod hp).exists
  let x := x'.down
  have hx : ∀ᵐ y ∂μ, Tendsto (fun k => dist (σ k x) (σ k y)) atTop (𝓝 0) :=
    (MeasurableEquiv.ulift.symm.measurableEmbedding.ae_map_iff.mp hx')
  let idx (n : ℕ) := e ⟨n, cell n x⟩
  -- Select one bump equal to one at x in each stage.
  have hidx : Tendsto idx atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Function.Injective.tendsto_cofinite (fun _ _ h => congrArg Sigma.fst (e.injective h))
  let f (n : ℕ) (y : Torus) := dist (σ (idx n) x) (σ (idx n) y)
  have hf : ∀ᵐ y ∂μ, Tendsto (fun n => f n y) atTop (𝓝 (0 : ℝ)) :=
    hx.mono fun _ hy => hy.comp hidx
  have hm : TendstoInMeasure μ f atTop (fun _ => (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (measurable_const.dist (hσ (idx n))).aestronglyMeasurable) hf
  have hlim := tendstoInMeasure_iff_dist.mp hm (1 / 2) (by norm_num)
  let q : ℝ≥0∞ := 1 - ENNReal.ofReal (1 / 2 : ℝ)
  have hq : 0 < q := by
    apply tsub_pos_of_lt
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hlower (N : ℕ) : q ≤ μ {y | (1 / 2 : ℝ) ≤ dist (f N y) 0} := by
    let s := U N (cell N x)
    have hcompl : q ≤ μ (neighborhood (N + 1) s)ᶜ := by
      rw [measure_compl (measurable_neighborhood _ (hOpen _ _).measurableSet)
        (measure_ne_top _ _), measure_univ]
      exact tsub_le_tsub_left (hSmall N (cell N x)) _
    refine hcompl.trans (measure_mono ?_)
    intro y hy
    have hxe := bump_one (N + 1) s (hCell N x)
    have hye := bump_zero (N + 1) (by omega) s hy
    change (1 / 2 : ℝ) ≤ dist (f N y) 0
    dsimp only [f, σ, stage, idx]
    rw [e.symm_apply_apply, hxe, hye]
    norm_num [Real.dist_eq]
  exact hq.not_ge (ge_of_tendsto' hlim hlower)

end
