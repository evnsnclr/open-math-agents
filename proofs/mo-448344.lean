import OMAStatements.S_mo_448344

/-
Anchored reconstruction. For every f : TestFunction and x : Fin 3 → ℝ with 0 ≤ x j ≤ 1 for every
j : Fin 3, put w(y) = ∏ j : Fin 3, (y j + 1) and let e_j : Fin 3 → ℝ
equal one at j and zero at every other index. Then the integral over
Icc (-1) x of y ↦ iteratedFDeriv ℝ 3 (fun z ↦ w(z) * f.val z) y
(fun j ↦ e_j) equals w(x) * f.val x.
-/

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ContDiff NNReal ENNReal BigOperators Topology

namespace OMA.S_mo_448344

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℝ

private def dirs (n : ℕ) (i : Fin n) : V n := Pi.single i 1

private theorem integrated_partial {n : ℕ} {a b : V (n + 1)} (hab : a ≤ b)
    (g : V (n + 1) → ℝ) (g' : V (n + 1) → V (n + 1) →L[ℝ] ℝ)
    (hc : Continuous g) (hd : ∀ x, HasFDerivAt g (g' x) x)
    (hi : Continuous (fun x ↦ g' x (dirs (n + 1) 0))) :
    (∫ x in Icc a b, g' x (dirs (n + 1) 0)) =
      (∫ y in Icc (Fin.tail a) (Fin.tail b), g (Fin.cons (b 0) y)) -
        ∫ y in Icc (Fin.tail a) (Fin.tail b), g (Fin.cons (a 0) y) := by
  classical
  let f (i : Fin (n + 1)) (x : V (n + 1)) : ℝ := if i = 0 then g x else 0
  let f' (i : Fin (n + 1)) (x : V (n + 1)) : V (n + 1) →L[ℝ] ℝ :=
    if i = 0 then g' x else 0
  have hsum (x : V (n + 1)) :
      (∑ i : Fin (n + 1), f' i x (Pi.single i 1)) = g' x (dirs (n + 1) 0) := by
    rw [Finset.sum_eq_single 0]
    · simp [f', dirs]
    · intro i _ hne
      simp [f', hne]
    · simp
  have hc' (i : Fin (n + 1)) : ContinuousOn (f i) (Icc a b) := by
    by_cases h : i = 0
    · simpa [f, h] using hc.continuousOn
    · simp [f, h, continuousOn_const]
  have hd' (x : V (n + 1)) (i : Fin (n + 1)) : HasFDerivAt (f i) (f' i x) x := by
    by_cases h : i = 0
    · simpa [f, f', h] using hd x
    · simpa [f, f', h] using (hasFDerivAt_const (𝕜 := ℝ) (x := x) (c := (0 : ℝ)))
  have hi' : IntegrableOn (fun x ↦ ∑ i : Fin (n + 1), f' i x (Pi.single i 1)) (Icc a b) := by
    simp_rw [hsum]
    exact hi.continuousOn.integrableOn_compact isCompact_Icc
  rw [← (show (fun x ↦ ∑ i : Fin (n + 1), f' i x (Pi.single i 1)) =
      (fun x ↦ g' x (dirs (n + 1) 0)) from funext hsum)]
  rw [integral_divergence_of_hasFDerivAt_off_countable' a b hab f f' ∅ countable_empty
    hc' (fun x _ i ↦ hd' x i) hi', Finset.sum_eq_single 0]
  · simp [f, Fin.insertNth_zero', Fin.tail_def, Fin.succAbove_zero, Function.comp_def]
  · intro i _ hne
    simp [f, hne]
  · simp

private def prependZero (n : ℕ) : V n →L[ℝ] V (n+1) :=
  ContinuousLinearMap.pi (Fin.cons 0 (fun j : Fin n ↦ ContinuousLinearMap.proj j))

private theorem prependZero_apply {n : ℕ} (y : V n) :
    prependZero n y = Fin.cons 0 y := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp [prependZero]

private theorem prependZero_dirs {n : ℕ} (i : Fin n) :
    prependZero n (dirs n i) = dirs (n+1) i.succ := by
  rw [prependZero_apply]
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · simp [dirs, Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm]
  · simp [dirs, Pi.single_apply, Fin.succ_inj]

private theorem cons_as_add {n : ℕ} (c : ℝ) (y : V n) :
    Fin.cons c y = Fin.cons c (0 : V n) + prependZero n y := by
  rw [prependZero_apply]
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp

private theorem contDiff_cons {n : ℕ} (c : ℝ) :
    ContDiff ℝ ∞ (fun y : V n ↦ (Fin.cons c y : V (n+1))) := by
  rw [show (fun y : V n ↦ (Fin.cons c y : V (n+1))) =
    (fun y ↦ (Fin.cons c (0 : V n) : V (n+1)) + prependZero n y) from funext (cons_as_add c)]
  exact contDiff_const.add (prependZero n).contDiff

private theorem iterated_face {n : ℕ} {f : V (n+1) → ℝ} (hf : ContDiff ℝ ∞ f)
    (c : ℝ) (y : V n) :
    iteratedFDeriv ℝ n (fun z ↦ f (Fin.cons c z)) y (dirs n) =
      iteratedFDeriv ℝ n f (Fin.cons c y) (fun i ↦ dirs (n+1) i.succ) := by
  let g : V (n+1) → ℝ := fun z ↦ f ((Fin.cons c (0 : V n) : V (n+1)) + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : (fun z : V n ↦ f (Fin.cons c z)) = g ∘ prependZero n := by
    ext z
    rw [cons_as_add]
    rfl
  have hn : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := WithTop.coe_le_coe.mpr le_top
  rw [he, (prependZero n).iteratedFDeriv_comp_right hg y hn,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp only [prependZero_dirs, g, iteratedFDeriv_comp_add_left, ← cons_as_add]

private theorem boxFTC (n : ℕ) (f : V n → ℝ) (hf : ContDiff ℝ ∞ f)
    (a b : V n) (hab : a ≤ b)
    (hzero : ∀ i : Fin n, ∀ x : V n, x i = a i → f x = 0) :
    (∫ x in Icc a b, iteratedFDeriv ℝ n f x (dirs n)) = f b := by
  induction n with
  | zero =>
    have hset : Icc a b = univ := by
      ext x
      simp only [mem_Icc, mem_univ, iff_true]
      exact ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    simp_rw [iteratedFDeriv_zero_apply, hset, setIntegral_univ, show ∀ x : V 0, f x = f b from
      fun x ↦ congrArg f (Subsingleton.elim x b)]
    have hv : volume (univ : Set (V 0)) = 1 := by
      rw [← hset, Real.volume_Icc_pi]
      simp
    simp [integral_const, measureReal_def, hv]
  | succ n ih =>
    let w (i : Fin n) : V (n+1) := dirs (n+1) i.succ
    let ev : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ V (n+1)) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ _ ℝ w
    let g (x : V (n+1)) := iteratedFDeriv ℝ n f x w
    let g' (x : V (n+1)) := ev.comp (fderiv ℝ (iteratedFDeriv ℝ n f) x)
    have hc : Continuous g :=
      ev.continuous.comp (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
    have hd (x : V (n+1)) : HasFDerivAt g (g' x) x :=
      ev.hasFDerivAt.comp x ((hf.differentiable_iteratedFDeriv (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top n)) x).hasFDerivAt)
    have he (x : V (n+1)) : g' x (dirs (n+1) 0) = iteratedFDeriv ℝ (n+1) f x (dirs (n+1)) := by
      rw [iteratedFDeriv_succ_apply_left]
      rfl
    have hi : Continuous (fun x ↦ g' x (dirs (n+1) 0)) := by
      simp_rw [he]
      exact (ContinuousMultilinearMap.apply ℝ _ ℝ (dirs (n+1))).continuous.comp
        (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
    simp_rw [← he]
    rw [integrated_partial hab g g' hc hd hi]
    have face_integral (c : ℝ) (hc' : ∀ i : Fin n, ∀ x : V n,
        x i = Fin.tail a i → f (Fin.cons c x) = 0) :
        (∫ y in Icc (Fin.tail a) (Fin.tail b), g (Fin.cons c y)) =
          f (Fin.cons c (Fin.tail b)) := by
      simp_rw [g, w, ← iterated_face hf]
      exact ih _ (hf.comp (contDiff_cons c)) _ _ (fun i ↦ hab i.succ) hc'
    rw [face_integral (b 0) (fun i x hx ↦ hzero i.succ _ hx),
      face_integral (a 0) (fun i x hx ↦ hzero i.succ _ hx)]
    have hz : f (Fin.cons (a 0) (Fin.tail b)) = 0 := hzero 0 _ (Fin.cons_zero _ _)
    rw [hz, sub_zero, Fin.cons_self_tail]

private def weight {n : ℕ} (x : V n) : ℝ := ∏ j, (x j + 1)

private theorem weight_smooth {n : ℕ} : ContDiff ℝ ∞ (weight (n := n)) := by
  unfold weight
  exact contDiff_prod (fun i _ ↦ (contDiff_apply ℝ ℝ i).add contDiff_const)

private theorem anchored_reconstruction (f : TestFunction) (x : Ambient)
    (hx : x ∈ Icc (0 : Ambient) 1) :
    (∫ t in Icc (-1 : Ambient) x,
      iteratedFDeriv ℝ 3 (fun y ↦ weight y * f.val y) t (dirs 3)) =
      weight x * f.val x := by
  apply boxFTC 3 _ (weight_smooth.mul f.property.1)
  · intro i
    have := hx.1 i
    change 0 ≤ x i at this
    change -1 ≤ x i
    linarith
  · intro i y hy
    change y i = -1 at hy
    have h : weight y = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hy, neg_add_cancel])
    simp [h]

/- Finite collections of evaluations determine a measure on the cylinder σ-algebra. -/
private def evalAll (T : Distribution) (f : TestFunction) : ℝ := T f

private theorem evalAll_comap :
    MeasurableSpace.comap evalAll inferInstance = (inferInstance : MeasurableSpace Distribution) :=
  MeasurableSpace.comap_process_pi (fun f (T : Distribution) ↦ T f)

private theorem measurable_evalAll : Measurable evalAll :=
  Measurable.of_comap_le (le_of_eq evalAll_comap)

private theorem measurable_eval (f : TestFunction) : Measurable (fun T : Distribution ↦ T f) :=
  measurable_evalAll.eval

private theorem char_fun_ext (μ ν : Measure Distribution)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : TestFunction,
      (∫ T : Distribution, Complex.exp (Complex.I * (T f : ℂ)) ∂μ) =
        ∫ T : Distribution, Complex.exp (Complex.I * (T f : ℂ)) ∂ν) : μ = ν := by
  classical
  have hfinite (I : Finset TestFunction) :
      μ.map (fun T : Distribution ↦ fun f : I ↦ T f) =
        ν.map (fun T : Distribution ↦ fun f : I ↦ T f) := by
    let E := fun T : Distribution ↦ fun f : I ↦ T f
    have hmE : Measurable E := measurable_pi_lambda _ (fun f ↦ measurable_eval f)
    letI : IsProbabilityMeasure (μ.map E) := Measure.isProbabilityMeasure_map hmE.aemeasurable
    letI : IsProbabilityMeasure (ν.map E) := Measure.isProbabilityMeasure_map hmE.aemeasurable
    change μ.map E = ν.map E
    apply Measure.ext_of_charFunDual
    funext L
    let f : TestFunction := ∑ i : I, (L (Pi.single i 1)) • i.val
    have he (T : Distribution) : L (E T) = T f := by
      calc
        L (E T) = L (∑ i : I, Pi.single i (E T i)) := by rw [Finset.univ_sum_single]
        _ = ∑ i : I, (E T i) * L (Pi.single i 1) := by
          rw [map_sum]
          congr 1
          ext i
          rw [show Pi.single i (E T i) = E T i • Pi.single i (1 : ℝ) by
            ext j
            by_cases hj : j = i
            · subst j
              simp
            · simp [Pi.single_eq_of_ne hj]]
          simp [smul_eq_mul]
        _ = T f := by
          simp only [f, map_sum, map_smul, smul_eq_mul, E]
          exact Finset.sum_congr rfl (fun i _ ↦ mul_comm _ _)
    rw [charFunDual_apply, charFunDual_apply,
      integral_map hmE.aemeasurable (by fun_prop), integral_map hmE.aemeasurable (by fun_prop)]
    simp_rw [he, mul_comm _ Complex.I]
    exact h f
  have hp (m : Measure Distribution) [IsProbabilityMeasure m] :
      IsProbabilityMeasure (m.map evalAll) := Measure.isProbabilityMeasure_map measurable_evalAll.aemeasurable
  letI := hp μ
  letI := hp ν
  let P (I : Finset TestFunction) := μ.map (fun T : Distribution ↦ fun f : I ↦ T f)
  haveI (I : Finset TestFunction) : IsProbabilityMeasure (P I) := by
    apply Measure.isProbabilityMeasure_map
    exact (measurable_pi_lambda _ fun f : I ↦ measurable_eval (f : TestFunction)).aemeasurable
  have hμ : IsProjectiveLimit (μ.map evalAll) P := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict _) measurable_evalAll]
    rfl
  have hν : IsProjectiveLimit (ν.map evalAll) P := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict _) measurable_evalAll]
    exact (hfinite I).symm
  have hm := hμ.unique hν
  ext s hs
  have hs' : @MeasurableSet _ (MeasurableSpace.comap evalAll inferInstance) s := evalAll_comap ▸ hs
  obtain ⟨u, hu, rfl⟩ := hs'
  rw [← Measure.map_apply measurable_evalAll hu, ← Measure.map_apply measurable_evalAll hu, hm]

private def unitMeasure : Measure Ambient := volume.restrict (Icc 0 1)

private def testVariance (f : TestFunction) : ℝ≥0 :=
  Real.toNNReal (∫ x, (f.val x)^2 ∂unitMeasure)

private theorem testVariance_coe (f : TestFunction) :
    (testVariance f : ℝ) = ∫ x in Icc (0 : Ambient) 1, (f.val x)^2 :=
  Real.coe_toNNReal _ (integral_nonneg (fun x ↦ sq_nonneg (f.val x)))

private theorem phi_of_evalLaw (μ : Measure Distribution)
    (h : ∀ f : TestFunction, μ.map (fun T : Distribution ↦ T f) = gaussianReal 0 (testVariance f))
    (f : TestFunction) :
    (phi f : ℂ) = ∫ T : Distribution, Complex.exp (Complex.I * (T f : ℂ)) ∂μ := by
  have he : ∫ T : Distribution, Complex.exp (Complex.I * (T f : ℂ)) ∂μ =
      charFun (μ.map (fun T : Distribution ↦ T f)) 1 := by
    rw [charFun_apply, integral_map (measurable_eval f).aemeasurable (by fun_prop)]
    congr 1
    ext T
    simp [mul_comm]
  rw [he, h, charFun_gaussianReal, phi, Complex.ofReal_exp, ← testVariance_coe]
  congr 1
  push_cast
  ring

/- The mixed derivative of the weighted test function defines a continuous map into L². -/
private def largeCube : Set Ambient := Icc (-1) 1

private instance : CompactSpace largeCube := isCompact_iff_compactSpace.mp isCompact_Icc

private def boxMeasure : Measure Ambient := volume.restrict largeCube

private instance : IsFiniteMeasure boxMeasure :=
  isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top

private abbrev BoxH := Lp ℝ 2 boxMeasure

private abbrev UnitH := Lp ℝ 2 unitMeasure

private instance : IsFiniteMeasure unitMeasure :=
  isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top

private def mixed (f : TestFunction) (x : Ambient) : ℝ :=
  iteratedFDeriv ℝ 3 (fun y ↦ weight y * f.val y) x (dirs 3)

private theorem mixed_continuous (f : TestFunction) : Continuous (mixed f) :=
  (ContinuousMultilinearMap.apply ℝ _ ℝ (dirs 3)).continuous.comp
    ((weight_smooth.mul f.property.1).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))

private theorem mixed_add (f g : TestFunction) (x : Ambient) :
    mixed (f + g) x = mixed f x + mixed g x := by
  simp only [mixed]
  have he : (fun y ↦ weight y * (f + g).val y) =
      ((fun y ↦ weight y * f.val y) + fun y ↦ weight y * g.val y) := by
    ext y
    change weight y * (f.val y + g.val y) = _
    simp [mul_add]
  rw [he, iteratedFDeriv_add_apply
    ((weight_smooth.mul f.property.1).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    ((weight_smooth.mul g.property.1).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  rfl

private theorem mixed_smul (c : ℝ) (f : TestFunction) (x : Ambient) :
    mixed (c • f) x = c * mixed f x := by
  simp only [mixed]
  have he : (fun y ↦ weight y * (c • f).val y) = c • (fun y ↦ weight y * f.val y) := by
    ext y
    change weight y * (c * f.val y) = c * (weight y * f.val y)
    ring
  rw [he, iteratedFDeriv_const_smul_apply
    ((weight_smooth.mul f.property.1).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  rfl

private def boxDeriv (f : TestFunction) (n : ℕ) :=
  (derivatives f n).restrict largeCube

private theorem boxDeriv_continuous (n : ℕ) :
    Continuous (fun f : TestFunction ↦ boxDeriv f n) := by
  exact (ContinuousMap.continuous_precomp
    (⟨Subtype.val, continuous_subtype_val⟩ : C(largeCube, Ambient))).comp
      ((continuous_apply n).comp
        (show Continuous derivatives from continuous_induced_dom))

private theorem boxDeriv_sub (f g : TestFunction) (n : ℕ) :
    boxDeriv (f - g) n = boxDeriv f n - boxDeriv g n := by
  ext x w
  change iteratedFDeriv ℝ n (f.val - g.val) x w = _
  rw [iteratedFDeriv_sub_apply
    (f.property.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
    (g.property.1.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
  rfl

private def weightDeriv (n : ℕ) :
    C(largeCube, ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Ambient) ℝ) :=
  (⟨iteratedFDeriv ℝ n weight,
    weight_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)⟩ :
    C(Ambient, ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ Ambient) ℝ)).restrict largeCube

private def weightBound (n : ℕ) : ℝ :=
  ((Nat.choose 3 n : ℕ) : ℝ) * ‖weightDeriv n‖

private def derivBound (f : TestFunction) : ℝ :=
  ∑ i ∈ Finset.range 4, weightBound i * ‖boxDeriv f (3 - i)‖

private theorem weightBound_nonneg (n : ℕ) : 0 ≤ weightBound n :=
  mul_nonneg (Nat.cast_nonneg _) (norm_nonneg (weightDeriv n))

private theorem derivBound_nonneg (f : TestFunction) : 0 ≤ derivBound f :=
  by
  unfold derivBound
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (weightBound_nonneg i) (norm_nonneg (boxDeriv f (3 - i)))

private theorem mixed_bound (f : TestFunction) (x : largeCube) :
    ‖mixed f x‖ ≤ derivBound f := by
  have hnorm : ∏ i, ‖dirs 3 i‖ = 1 := by simp [dirs, Pi.norm_single]
  have hle := (iteratedFDeriv ℝ 3 (fun y ↦ weight y * f.val y) (x : Ambient)).le_opNorm (dirs 3)
  simp only [hnorm, mul_one] at hle
  refine hle.trans ((norm_iteratedFDeriv_mul_le weight_smooth f.property.1 x
    (n := 3) (WithTop.coe_le_coe.mpr le_top)).trans ?_)
  apply Finset.sum_le_sum
  intro i _
  unfold weightBound
  exact mul_le_mul (mul_le_mul_of_nonneg_left ((weightDeriv i).norm_coe_le_norm x) (Nat.cast_nonneg _))
    ((boxDeriv f (3 - i)).norm_coe_le_norm x) (norm_nonneg _) (weightBound_nonneg _)

private theorem mixed_memLp (f : TestFunction) : MemLp (mixed f) 2 boxMeasure := by
  apply MemLp.of_bound (mixed_continuous f).aestronglyMeasurable (derivBound f)
  rw [boxMeasure]
  filter_upwards [ae_restrict_mem (isClosed_Icc.measurableSet : MeasurableSet largeCube)] with x hx
  exact mixed_bound f ⟨x, hx⟩

private def boxLinear : TestFunction →ₗ[ℝ] BoxH where
  toFun f := (mixed_memLp f).toLp (mixed f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(mixed_memLp (f + g)).coeFn_toLp, (mixed_memLp f).coeFn_toLp,
      (mixed_memLp g).coeFn_toLp, Lp.coeFn_add ((mixed_memLp f).toLp (mixed f))
        ((mixed_memLp g).toLp (mixed g))] with x hf hg hh ha
    rw [hf, ha]
    change mixed (f + g) x = _ + _
    rw [hg, hh, mixed_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(mixed_memLp (c • f)).coeFn_toLp, (mixed_memLp f).coeFn_toLp,
      Lp.coeFn_smul c ((mixed_memLp f).toLp (mixed f))] with x hc hf hs
    rw [hc, RingHom.id_apply, hs]
    change mixed (c • f) x = c * _
    rw [hf, mixed_smul]

private theorem boxLinear_bound (f : TestFunction) :
    ‖boxLinear f‖ ≤ ((measureUnivNNReal boxMeasure : ℝ) ^ (2 : ℝ)⁻¹) * derivBound f := by
  apply Lp.norm_le_of_ae_bound (derivBound_nonneg f)
  filter_upwards [(mixed_memLp f).coeFn_toLp,
    (show ∀ᵐ x ∂boxMeasure, x ∈ largeCube from ae_restrict_mem isClosed_Icc.measurableSet)]
    with x hx hx'
  change ((mixed_memLp f).toLp (mixed f)) x = mixed f x at hx
  change ‖((mixed_memLp f).toLp (mixed f)) x‖ ≤ derivBound f
  rw [hx]
  exact mixed_bound f ⟨x, hx'⟩

private theorem boxDeriv_diff_continuous (f : TestFunction) (n : ℕ) :
    Continuous (fun g : TestFunction ↦ ‖boxDeriv (g - f) n‖) := by
  simp only [boxDeriv_sub]
  let D := C(largeCube, Ambient [×n]→L[ℝ] ℝ)
  have hc : Continuous (fun z : D ↦ dist z (0 : D)) := continuous_id.dist continuous_const
  exact hc.comp ((boxDeriv_continuous n).sub (continuous_const (y := boxDeriv f n)))

private theorem derivBound_zero : derivBound 0 = 0 := by
  unfold derivBound
  apply Finset.sum_eq_zero
  intro i _
  have he : boxDeriv 0 (3 - i) = 0 := by
    simpa only [sub_self] using boxDeriv_sub 0 0 (3 - i)
  rw [he]
  let D := C(largeCube, Ambient [×(3 - i)]→L[ℝ] ℝ)
  change weightBound i * dist (0 : D) 0 = 0
  rw [dist_self, mul_zero]

private theorem boxLinear_continuous : Continuous boxLinear := by
  apply continuous_iff_continuousAt.mpr
  intro f
  let c := (measureUnivNNReal boxMeasure : ℝ) ^ (2 : ℝ)⁻¹
  let F (g : TestFunction) : ℝ := c * derivBound (g - f)
  have hF : Continuous F := continuous_const.mul (continuous_finset_sum _ fun i _ ↦
    continuous_const.mul (boxDeriv_diff_continuous f (3 - i)))
  have hF0 : F f = 0 := by rw [show F f = c * derivBound (f - f) from rfl, sub_self,
    derivBound_zero, mul_zero]
  have hbound (g : TestFunction) : ‖boxLinear g - boxLinear f‖ ≤ F g := by
    rw [← map_sub]
    exact boxLinear_bound (g - f)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (hF0 ▸ hF.continuousAt)

private def boxMap : TestFunction →L[ℝ] BoxH :=
  ⟨boxLinear, boxLinear_continuous⟩

/- Integrating the mixed derivative against a bounded kernel recovers the test function. -/
private def rectangle (x : Ambient) : Set Ambient := Icc (-1) x

private def kernelFn (x t : Ambient) : ℝ := by
  classical
  exact (rectangle x).indicator (fun _ ↦ if x ∈ Icc (0 : Ambient) 1 then (weight x)⁻¹ else 0) t

private theorem kernelFn_measurable : Measurable (fun p : Ambient × Ambient ↦ kernelFn p.1 p.2) := by
  classical
  let s : Set (Ambient × Ambient) := {p | (-1 : Ambient) ≤ p.2 ∧ p.2 ≤ p.1}
  have hs : MeasurableSet s :=
    (isClosed_le continuous_const continuous_snd).measurableSet.inter
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hc : Measurable (fun p : Ambient × Ambient ↦
      if p.1 ∈ Icc (0 : Ambient) 1 then (weight p.1)⁻¹ else 0) :=
    (((weight_smooth.continuous.measurable.comp measurable_fst).inv).piecewise
      (measurable_fst isClosed_Icc.measurableSet) measurable_const)
  exact hc.indicator hs

private theorem weight_one_le (x : Ambient) (hx : x ∈ Icc (0 : Ambient) 1) : 1 ≤ weight x := by
  have h (i : Fin 3) : 1 ≤ x i + 1 := by
    have hi : (0 : ℝ) ≤ x i := hx.1 i
    linarith
  simp only [weight, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  exact (one_le_mul_of_one_le_of_one_le (h _) (one_le_mul_of_one_le_of_one_le (h _) (h _)))

private theorem kernelFn_bound (x t : Ambient) : ‖kernelFn x t‖ ≤ 1 := by
  classical
  unfold kernelFn
  by_cases ht : t ∈ rectangle x
  · rw [indicator_of_mem ht]
    split_ifs with hx
    · have h := weight_one_le x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_le_one_of_one_le₀ h
    · simp
  · simp [indicator_of_notMem ht]

private theorem kernelFn_memLp (x : Ambient) : MemLp (kernelFn x) 2 boxMeasure :=
  MemLp.of_bound ((kernelFn_measurable.comp
    (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
    (Eventually.of_forall (kernelFn_bound x))

private def kernel (x : Ambient) : BoxH := (kernelFn_memLp x).toLp (kernelFn x)

private def boxC : ℝ := (measureUnivNNReal boxMeasure : ℝ) ^ (2 : ℝ)⁻¹

private theorem boxC_nonneg : 0 ≤ boxC := Real.rpow_nonneg (NNReal.coe_nonneg _) _

private theorem kernel_bound (x : Ambient) : ‖kernel x‖ ≤ boxC := by
  have h : ‖kernel x‖ ≤ boxC * 1 := by
    apply Lp.norm_le_of_ae_bound zero_le_one
    filter_upwards [(kernelFn_memLp x).coeFn_toLp] with t ht
    change kernel x t = _ at ht
    rw [ht]
    exact kernelFn_bound x t
  simpa only [mul_one] using h

private def boxIntegrand (u : BoxH) (x : Ambient) : ℝ := inner ℝ (kernel x) u

private theorem boxIntegrand_eq (u : BoxH) (x : Ambient) :
    boxIntegrand u x = ∫ t, kernelFn x t * u t ∂boxMeasure := by
  rw [boxIntegrand, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(kernelFn_memLp x).coeFn_toLp] with t ht
  rw [show kernel x t = kernelFn x t from ht, Real.inner_apply]

private theorem boxIntegrand_measurable (u : BoxH) : Measurable (boxIntegrand u) := by
  let hu := Lp.aestronglyMeasurable u
  have h : StronglyMeasurable (fun p : Ambient × Ambient ↦ kernelFn p.1 p.2 * hu.mk u p.2) :=
    kernelFn_measurable.stronglyMeasurable.mul
      (hu.stronglyMeasurable_mk.comp_measurable measurable_snd)
  have he : boxIntegrand u = fun x ↦ ∫ t, kernelFn x t * hu.mk u t ∂boxMeasure := by
    ext x
    rw [boxIntegrand_eq]
    exact integral_congr_ae (hu.ae_eq_mk.mono fun _ ht ↦ congrArg _ ht)
  rw [he]
  exact h.integral_prod_right'.measurable

private theorem boxIntegrand_bound (u : BoxH) (x : Ambient) :
    ‖boxIntegrand u x‖ ≤ boxC * ‖u‖ :=
  (abs_real_inner_le_norm (kernel x) u).trans
    (mul_le_mul_of_nonneg_right (kernel_bound x) (norm_nonneg _))

private theorem boxIntegrand_memLp (u : BoxH) : MemLp (boxIntegrand u) 2 unitMeasure :=
  MemLp.of_bound (boxIntegrand_measurable u).aestronglyMeasurable
    (boxC * ‖u‖) (Eventually.of_forall (boxIntegrand_bound u))

private def recoverLinear : BoxH →ₗ[ℝ] UnitH where
  toFun u := (boxIntegrand_memLp u).toLp (boxIntegrand u)
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(boxIntegrand_memLp (u + v)).coeFn_toLp,
      (boxIntegrand_memLp u).coeFn_toLp, (boxIntegrand_memLp v).coeFn_toLp,
      Lp.coeFn_add ((boxIntegrand_memLp u).toLp (boxIntegrand u))
        ((boxIntegrand_memLp v).toLp (boxIntegrand v))] with x huv hu hv ha
    rw [huv, ha]
    change boxIntegrand (u + v) x = _ + _
    rw [hu, hv]
    exact inner_add_right _ _ _
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(boxIntegrand_memLp (c • u)).coeFn_toLp, (boxIntegrand_memLp u).coeFn_toLp,
      Lp.coeFn_smul c ((boxIntegrand_memLp u).toLp (boxIntegrand u))] with x hcu hu hs
    rw [hcu, RingHom.id_apply, hs]
    change boxIntegrand (c • u) x = c * _
    rw [hu]
    exact inner_smul_right _ _ _

private def recover : BoxH →L[ℝ] UnitH :=
  recoverLinear.mkContinuous (((measureUnivNNReal unitMeasure : ℝ) ^ (2 : ℝ)⁻¹) * boxC)
    (fun u ↦ by
      rw [mul_assoc]
      apply Lp.norm_le_of_ae_bound (mul_nonneg boxC_nonneg (norm_nonneg _))
      filter_upwards [(boxIntegrand_memLp u).coeFn_toLp] with x hx
      exact hx.symm ▸ boxIntegrand_bound u x)

private theorem recover_ae (u : BoxH) :
    (recover u : Ambient → ℝ) =ᵐ[unitMeasure] boxIntegrand u :=
  (boxIntegrand_memLp u).coeFn_toLp

private theorem recover_boxMap (f : TestFunction) :
    (recover (boxMap f) : Ambient → ℝ) =ᵐ[unitMeasure] f.val := by
  classical
  filter_upwards [recover_ae (boxMap f),
    (show ∀ᵐ x ∂unitMeasure, x ∈ Icc (0 : Ambient) 1 from ae_restrict_mem isClosed_Icc.measurableSet)]
    with x hx hx'
  rw [hx, boxIntegrand_eq]
  have he : (∫ t, kernelFn x t * boxMap f t ∂boxMeasure) =
      ∫ t, kernelFn x t * mixed f t ∂boxMeasure :=
    integral_congr_ae ((mixed_memLp f).coeFn_toLp.mono fun _ ht ↦ congrArg _ ht)
  rw [he]
  have hk : (fun t ↦ kernelFn x t * mixed f t) =
      (rectangle x).indicator (fun t ↦ (weight x)⁻¹ * mixed f t) := by
    funext t
    by_cases h : t ∈ rectangle x <;> simp [kernelFn, hx', h]
  rw [hk]
  change (∫ t, (rectangle x).indicator (fun t ↦ (weight x)⁻¹ * mixed f t) t ∂boxMeasure) = _
  have hi : (∫ t, (rectangle x).indicator (fun t ↦ (weight x)⁻¹ * mixed f t) t ∂boxMeasure) =
      ∫ t in rectangle x, (weight x)⁻¹ * mixed f t ∂boxMeasure :=
    integral_indicator (isClosed_Icc.measurableSet : MeasurableSet (rectangle x))
  rw [hi, integral_const_mul,
    boxMeasure, Measure.restrict_restrict_of_subset
      (show rectangle x ⊆ largeCube from Icc_subset_Icc_right hx'.2)]
  rw [show (∫ t in rectangle x, mixed f t) = weight x * f.val x from
    anchored_reconstruction f x hx']
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one (weight_one_le x hx'))),
    one_mul]

private theorem recover_boxMap_norm_sq (f : TestFunction) :
    ‖recover (boxMap f)‖ ^ 2 = (testVariance f : ℝ) := by
  rw [testVariance_coe, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [recover_boxMap f] with x hx
  rw [hx, Real.inner_apply, pow_two]

/- Bessel’s inequality bounds the squared norms by the integral of the squared kernel. -/
private theorem recover_squares {ι : Type*} {b : ι → BoxH} (hb : Orthonormal ℝ b) :
    Summable fun i ↦ ‖recover (b i)‖ ^ 2 := by
  classical
  apply summable_of_sum_le (c := boxC ^ 2 * unitMeasure.real univ) (fun _ ↦ sq_nonneg _)
  intro s
  have hnorm (i : ι) : ‖recover (b i)‖ ^ 2 =
      ∫ x, boxIntegrand (b i) x ^ 2 ∂unitMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [recover_ae (b i)] with x hx
    rw [hx, Real.inner_apply, pow_two]
  have hint (i : ι) : Integrable (fun x ↦ boxIntegrand (b i) x ^ 2) unitMeasure := by
    exact (boxIntegrand_memLp (b i)).integrable_sq
  simp_rw [hnorm]
  rw [← integral_finset_sum s (fun i _ ↦ hint i)]
  have hB (x : Ambient) : ∑ i ∈ s, boxIntegrand (b i) x ^ 2 ≤ boxC ^ 2 := by
    apply le_trans _ (pow_le_pow_left₀ (norm_nonneg _) (kernel_bound x) 2)
    simpa only [boxIntegrand, real_inner_comm, Real.norm_eq_abs, sq_abs] using
      (hb.sum_inner_products_le (s := s) (kernel x))
  have hh := integral_mono (integrable_finset_sum s (fun i _ ↦ hint i))
    (integrable_const (boxC ^ 2)) hB
  simpa [integral_const, smul_eq_mul, mul_comm] using hh

private theorem basis_squares {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : HilbertBasis ι ℝ H) (x : H) :
    HasSum (fun i ↦ (inner ℝ (b i) x) ^ 2) (‖x‖ ^ 2) := by
  simpa only [sq, real_inner_self_eq_norm_sq, real_inner_comm x] using b.hasSum_inner_mul_inner x x

private theorem recover_adjoint_squares {ι : Type*} (e : HilbertBasis ι ℝ UnitH) :
    Summable fun i ↦ ‖recover.adjoint (e i)‖ ^ 2 := by
  obtain ⟨_, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := BoxH)
  have hb := recover_squares b.orthonormal
  refine summable_of_sum_le (c := ∑' j, ‖recover (b j)‖ ^ 2) (fun _ ↦ sq_nonneg _) ?_
  intro s
  have hs := hasSum_sum (s := s) (fun i _ ↦ basis_squares b (recover.adjoint (e i)))
  rw [← hs.tsum_eq]
  refine hs.summable.tsum_le_tsum ?_ hb
  intro j
  simp_rw [ContinuousLinearMap.adjoint_inner_right]
  simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm (recover (b j))] using
    (e.orthonormal.sum_inner_products_le (s := s) (recover (b j)))


/- Independent Gaussians multiply the coefficients of the adjoint expansion. -/
private def normalProduct (ι : Type) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ ↦ gaussianReal 0 1

private instance (ι : Type) : IsProbabilityMeasure (normalProduct ι) := by
  unfold normalProduct
  infer_instance

private theorem normal_eval {ι : Type} (i : ι) :
    MeasurePreserving (Function.eval i) (normalProduct ι) (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi (fun _ ↦ gaussianReal 0 1) i

private theorem normal_indep (ι : Type) :
    iIndepFun (fun (i : ι) (sample : ι → ℝ) ↦ sample i) (normalProduct ι) := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ (normal_eval i).measurable)]
  change (normalProduct ι).map id = _
  rw [Measure.map_id]
  unfold normalProduct
  congr 1
  funext i
  exact (normal_eval i).map_eq.symm

private theorem normal_memLp {ι : Type} (i : ι) :
    MemLp (Function.eval i) 2 (normalProduct ι) := by
  have hm := memLp_id_gaussianReal (μ := 0) (v := 1) 2
  have he := (normal_eval i).map_eq
  exact (memLp_map_measure_iff (g := id) (by fun_prop) (normal_eval i).aemeasurable).mp
    (by simpa only [he, ENNReal.coe_ofNat] using hm)

private theorem normal_mean {ι : Type} (i : ι) :
    ∫ sample, sample i ∂normalProduct ι = 0 := by
  rw [← integral_id_gaussianReal (μ := 0) (v := 1), ← (normal_eval i).map_eq]
  exact (integral_map (normal_eval i).aemeasurable (aestronglyMeasurable_id)).symm

private theorem normal_square {ι : Type} (i : ι) :
    ∫ sample, (sample i) ^ 2 ∂normalProduct ι = 1 := by
  have hv := (normal_eval i).variance_fun_comp (f := id) (by fun_prop)
  change Var[fun sample : ι → ℝ ↦ sample i; normalProduct ι] =
    Var[fun x : ℝ ↦ x; gaussianReal 0 1] at hv
  rw [variance_eq_integral (show AEMeasurable (fun sample : ι → ℝ ↦ sample i) _
    from (normal_eval i).aemeasurable), variance_fun_id_gaussianReal] at hv
  simpa only [id_eq, normal_mean, sub_zero, NNReal.coe_one] using hv

private theorem normal_smul_memLp {ι : Type} (i : ι) (u : BoxH) :
    MemLp (fun sample ↦ sample i • u) 2 (normalProduct ι) := by
  exact (ContinuousLinearMap.toSpanSingleton ℝ u).lipschitz.comp_memLp
    (map_zero _) (normal_memLp i)

private def normalSmul {ι : Type} (i : ι) (u : BoxH) : Lp BoxH 2 (normalProduct ι) :=
  (normal_smul_memLp i u).toLp (fun sample ↦ sample i • u)

private theorem normalSmul_ae {ι : Type} (i : ι) (u : BoxH) :
    (normalSmul i u : (ι → ℝ) → BoxH) =ᵐ[normalProduct ι] fun sample ↦ sample i • u :=
  (normal_smul_memLp i u).coeFn_toLp

private theorem normalSmul_inner {ι : Type} (i j : ι) (u v : BoxH) :
    inner ℝ (normalSmul i u) (normalSmul j v) =
      (∫ sample, sample i * sample j ∂normalProduct ι) * inner ℝ u v := by
  rw [L2.inner_def, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [normalSmul_ae i u, normalSmul_ae j v] with sample hi hj
  rw [hi, hj, real_inner_smul_left, real_inner_smul_right, mul_assoc]

private def normalLinear {ι : Type} (i : ι) : BoxH →ₗ[ℝ] Lp BoxH 2 (normalProduct ι) where
  toFun := normalSmul i
  map_add' u v := by
    apply Lp.ext
    filter_upwards [normalSmul_ae i (u + v), normalSmul_ae i u, normalSmul_ae i v,
      Lp.coeFn_add (normalSmul i u) (normalSmul i v)] with sample huv hu hv hadd
    rw [huv, hadd]
    change sample i • (u + v) = _ + _
    rw [hu, hv, smul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [normalSmul_ae i (c • u), normalSmul_ae i u,
      Lp.coeFn_smul c (normalSmul i u)] with sample hcu hu hs
    rw [hcu, RingHom.id_apply, hs]
    change sample i • (c • u) = c • _
    rw [hu, smul_comm]
private def normalIsometry {ι : Type} (i : ι) : BoxH →ₗᵢ[ℝ] Lp BoxH 2 (normalProduct ι) where
  toLinearMap := normalLinear i
  norm_map' u := by
    change ‖normalSmul i u‖ = ‖u‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, normalSmul_inner,
      show (∫ sample, sample i * sample i ∂normalProduct ι) = 1 by simpa only [pow_two] using normal_square i,
      one_mul, real_inner_self_eq_norm_sq]

private theorem normal_orthogonal (ι : Type) :
    OrthogonalFamily ℝ (fun _ : ι ↦ BoxH) normalIsometry := by
  intro i j hij u v
  change inner ℝ (normalSmul i u) (normalSmul j v) = 0
  rw [normalSmul_inner, ((normal_indep ι).indepFun hij).integral_fun_mul_eq_mul_integral
    (normal_eval i).measurable.aestronglyMeasurable
    (normal_eval j).measurable.aestronglyMeasurable]
  simp [normal_mean]

private theorem expLine_lipschitz (t : ℝ) :
    LipschitzWith ‖t‖₊ (fun x : ℝ ↦ Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) - 1) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [dist_eq_norm, sub_sub_sub_cancel_right, coe_nnnorm]
  have he : Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((t * y : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((t * y : ℝ) : ℂ)) *
      (Complex.exp (Complex.I * ((t * (x - y) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [he, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul, ← norm_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/- The characteristic function at a fixed frequency is continuous in the L² random variable. -/
private theorem continuous_Lp_char {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t : ℝ) :
    Continuous (fun z : Lp ℝ 2 P ↦ charFun (P.map (z : Ω → ℝ)) t) := by
  let F := fun x : ℝ ↦ Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) - 1
  have hF : LipschitzWith ‖t‖₊ F := expLine_lipschitz t
  have h0 : F 0 = 0 := by simp [F]
  let c := Lp.const 2 P (1 : ℂ)
  let G (z : Lp ℝ 2 P) := inner ℂ c (hF.compLp h0 z) + 1
  have hG : Continuous G := ((innerSL ℂ c).continuous.comp (hF.continuous_compLp h0)).add continuous_const
  convert hG using 1
  funext z
  rw [charFun_apply, integral_map (Lp.aestronglyMeasurable z).aemeasurable (by fun_prop)]
  change _ = inner ℂ c (hF.compLp h0 z) + 1
  rw [L2.inner_def]
  have he : (∫ sample, inner ℂ (c sample) ((hF.compLp h0 z) sample) ∂P) = ∫ sample, F (z sample) ∂P := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := P) (c := (1 : ℂ)),
      hF.coeFn_compLp h0 z] with sample hc hz
    change c sample = 1 at hc
    simp [hc, hz, RCLike.inner_apply]
  rw [he]
  have hi : Integrable (fun sample ↦ F (z sample)) P :=
    ((Lp.memLp (hF.compLp h0 z)).integrable (by norm_num)).congr (hF.coeFn_compLp h0 z)
  rw [show (1 : ℂ) = ∫ _ : Ω, (1 : ℂ) ∂P by simp, ← integral_add hi (integrable_const 1)]
  apply integral_congr_ae
  filter_upwards with sample
  simp [F, mul_comm, mul_left_comm]

private def squareNN (x : ℝ) : ℝ≥0 := ⟨x ^ 2, sq_nonneg _⟩

private theorem squareNN_coe (x : ℝ) : (squareNN x : ℝ) = x ^ 2 := rfl

private theorem normal_finset_char {ι : Type} (s : Finset ι) (a : ι → ℝ) (t : ℝ) :
    charFun ((normalProduct ι).map (fun sample ↦ ∑ i ∈ s, sample i * a i)) t =
      Complex.exp (-(↑(∑ i ∈ s, a i ^ 2) : ℂ) * (t : ℂ) ^ 2 / 2) := by
  have hi : iIndepFun (fun i : ι ↦ fun sample : ι → ℝ ↦ sample i * a i) (normalProduct ι) :=
    (normal_indep ι).comp (fun i x ↦ x * a i) (fun _ ↦ by fun_prop)
  have hm (i : ι) : AEMeasurable (fun sample : ι → ℝ ↦ sample i * a i) (normalProduct ι) :=
    ((normal_eval i).measurable.mul_const _).aemeasurable
  have he := congrFun ((hi.restrict s).charFun_map_fun_finsetSum_eq_prod
    (fun i _ ↦ hm i)) t
  rw [he]
  rw [Finset.prod_apply]
  have hlam (i : ι) : (normalProduct ι).map (fun sample ↦ sample i * a i) =
      gaussianReal 0 (squareNN (a i)) := by
    have h := (gaussianReal_mul_const (normal_eval i).hasLaw (a i)).map_eq
    change _ = gaussianReal (a i * 0) (squareNN (a i) * 1) at h
    simpa only [mul_zero, mul_one] using h
  simp_rw [hlam, charFun_gaussianReal, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    squareNN_coe, ← Complex.exp_sum]
  congr 1
  push_cast
  simp only [Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.sum_div, neg_mul, neg_div]

private theorem gaussian_vector {ι : Type} (e : HilbertBasis ι ℝ UnitH) :
    ∃ Y : Lp BoxH 2 (normalProduct ι), ∀ h : BoxH,
      (normalProduct ι).map (fun sample ↦ inner ℝ h (Y sample)) =
        gaussianReal 0 (squareNN ‖recover h‖) := by
  let c (i : ι) := recover.adjoint (e i)
  let Z (i : ι) := normalSmul i (c i)
  have hs : Summable Z :=
    ((normal_orthogonal ι).summable_iff_norm_sq_summable c).mpr (recover_adjoint_squares e)
  let Y := ∑' i, Z i
  refine ⟨Y, fun h ↦ ?_⟩
  let L := (innerSL ℝ h).compLpL 2 (normalProduct ι)
  let a (i : ι) := inner ℝ (e i) (recover h)
  have ha (i : ι) : inner ℝ h (c i) = a i := by
    rw [show c i = recover.adjoint (e i) from rfl, ContinuousLinearMap.adjoint_inner_right]
    exact real_inner_comm _ _
  have hY : (L Y : (ι → ℝ) → ℝ) =ᵐ[normalProduct ι] fun sample ↦ inner ℝ h (Y sample) :=
    ContinuousLinearMap.coeFn_compLpL _ _
  have hZ (s : Finset ι) :
      (L (∑ i ∈ s, Z i) : (ι → ℝ) → ℝ) =ᵐ[normalProduct ι]
        fun sample ↦ ∑ i ∈ s, sample i * a i := by
    rw [map_sum]
    apply (Lp.coeFn_fun_finsetSum _ _).trans
    have hi : ∀ᵐ sample ∂normalProduct ι, ∀ i ∈ s, L (Z i) sample = sample i * a i := by
      apply (ae_ball_iff (μ := normalProduct ι) s.finite_toSet.countable
        (p := fun sample i _ ↦ L (Z i) sample = sample i * a i)).mpr
      intro i _
      filter_upwards [ContinuousLinearMap.coeFn_compLpL (innerSL ℝ h) (Z i),
        normalSmul_ae i (c i)] with sample hL hz
      change L (Z i) sample = inner ℝ h (Z i sample) at hL
      change Z i sample = sample i • c i at hz
      rw [hL, hz, real_inner_smul_right, ha]
    exact hi.mono fun _ hi ↦ Finset.sum_congr rfl hi
  have hm := (innerSL ℝ h).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable Y)
  letI : IsProbabilityMeasure ((normalProduct ι).map (fun sample ↦ inner ℝ h (Y sample))) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFun
  funext t
  have hlim := ((continuous_Lp_char (normalProduct ι) t).comp L.continuous).continuousAt.tendsto.comp
    (show Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, Z i) atTop (𝓝 Y) from hs.hasSum)
  have hlim' : Tendsto (fun s : Finset ι ↦
      Complex.exp (-(↑(∑ i ∈ s, a i ^ 2) : ℂ) * (t : ℂ) ^ 2 / 2)) atTop
      (𝓝 (Complex.exp (-(↑(‖recover h‖ ^ 2) : ℂ) * (t : ℂ) ^ 2 / 2))) := by
    have hc : Continuous (fun v : ℝ ↦ Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2)) := by fun_prop
    exact hc.continuousAt.tendsto.comp (basis_squares e (recover h))
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, squareNN_coe, ← neg_div, ← neg_mul]
  rw [← Measure.map_congr hY]
  have he (s : Finset ι) :
      charFun ((normalProduct ι).map (L (∑ i ∈ s, Z i) : (ι → ℝ) → ℝ)) t =
        Complex.exp (-(↑(∑ i ∈ s, a i ^ 2) : ℂ) * (t : ℂ) ^ 2 / 2) := by
    rw [Measure.map_congr (hZ s), normal_finset_char]
  exact tendsto_nhds_unique hlim (hlim'.congr fun s ↦ (he s).symm)

/- Pairing against the mixed derivative gives a continuous linear functional on test functions. -/
private def vectorDistribution (y : BoxH) : Distribution := (innerSL ℝ y).comp boxMap

private theorem toDistribution_measurable {Ω : Type} [MeasurableSpace Ω] {Y : Ω → BoxH}
    (hY : StronglyMeasurable Y) : Measurable (vectorDistribution ∘ Y) := by
  have h : Measurable (evalAll ∘ (vectorDistribution ∘ Y)) := by
    apply measurable_pi_lambda
    intro f
    change Measurable (fun sample ↦ inner ℝ (Y sample) (boxMap f))
    have hm : Measurable (fun sample ↦ inner ℝ (boxMap f) (Y sample)) :=
      ((innerSL ℝ (boxMap f)).continuous.comp_stronglyMeasurable hY).measurable
    convert hm using 1
    funext sample
    exact real_inner_comm _ _
  apply Measurable.of_comap_le
  calc
    MeasurableSpace.comap (vectorDistribution ∘ Y) inferInstance =
        MeasurableSpace.comap (vectorDistribution ∘ Y)
          (MeasurableSpace.comap evalAll inferInstance) :=
      congrArg (MeasurableSpace.comap (vectorDistribution ∘ Y)) evalAll_comap.symm
    _ ≤ _ := by
      rw [MeasurableSpace.comap_comp]
      exact measurable_iff_comap_le.mp h

private theorem existence :
    ∃ μ : Measure Distribution, IsProbabilityMeasure μ ∧
      ∀ f : TestFunction, μ.map (fun T : Distribution ↦ T f) = gaussianReal 0 (testVariance f) := by
  obtain ⟨_, e, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := UnitH)
  obtain ⟨Y, hY⟩ := gaussian_vector e
  let hm := Lp.aestronglyMeasurable Y
  let F := vectorDistribution ∘ hm.mk Y
  have hF : Measurable F := toDistribution_measurable hm.stronglyMeasurable_mk
  refine ⟨(normalProduct _).map F, Measure.isProbabilityMeasure_map hF.aemeasurable, ?_⟩
  intro f
  rw [Measure.map_map (measurable_eval f) hF]
  have he : ((fun T : Distribution ↦ T f) ∘ F) =ᵐ[normalProduct _]
      fun sample ↦ inner ℝ (boxMap f) (Y sample) := by
    filter_upwards [hm.ae_eq_mk] with sample hsample
    change inner ℝ (hm.mk Y sample) (boxMap f) = inner ℝ (boxMap f) (Y sample)
    rw [← hsample, real_inner_comm]
  rw [Measure.map_congr he, hY]
  congr 1
  apply NNReal.eq
  exact recover_boxMap_norm_sq f

end
end OMA.S_mo_448344

open MeasureTheory ProbabilityTheory OMA.S_mo_448344

theorem OMA.solution : type_of% @OMA.S_mo_448344.main := by
  obtain ⟨μ, hμ, he⟩ := existence
  letI := hμ
  refine ⟨μ, ⟨hμ, fun f ↦ ⟨0, testVariance f, he f⟩, phi_of_evalLaw μ he⟩, ?_⟩
  intro ν hν
  letI := hν.1
  exact char_fun_ext ν μ (fun f ↦ (hν.2.2 f).symm.trans (phi_of_evalLaw μ he f))
