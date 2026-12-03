import OMAStatements.S_mo_462741
import Mathlib.MeasureTheory.Measure.Prokhorov

/-
Crux. For every n : ℕ, m : Symbol n and bounded complex-linear operator
T : L1 n →L[ℂ] L1 n satisfying
  ∀ f : L1 n, ∀ᵐ ξ ∂(volume : Measure (Euclidean n)),
    𝓕 (T f : Euclidean n → ℂ) ξ = m ξ * 𝓕 (f : Euclidean n → ℂ) ξ,
there exists u : ℕ → L1 n such that ∀ k : ℕ, ‖u k‖ ≤ ‖T‖, and
  ∀ φ : 𝓢(Euclidean n, ℂ),
    Tendsto (fun k ↦ ∫ x, u k x * φ (-x)) atTop
      (𝓝 (𝓕 (Lp.toTemperedDistribution m) φ)).
The normalized Gaussian approximate identity is from Grafakos, Theorem 2.5.8.
-/

open OMA.S_mo_462741 MeasureTheory Filter Complex
open scoped BoundedContinuousFunction ENNReal FourierTransform SchwartzMap Topology RealInnerProductSpace NNReal

noncomputable section

set_option maxHeartbeats 800000 in
private lemma fourier_pair {n : ℕ} {f : Euclidean n → ℂ}
    (hf : Integrable f) (g : 𝓢(Euclidean n, ℂ)) :
    ∫ x, 𝓕 f x * g x = ∫ x, f x * (𝓕 g) x := by
  simpa only [ContinuousLinearMap.mul_apply', flip_innerₗ, SchwartzMap.fourier_coe,
    Real.fourier_eq, VectorFourier.fourierIntegral, innerₗ_apply_apply] using
    VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ (Euclidean n))
      Real.continuous_fourierChar continuous_inner
      (μ := (volume : Measure (Euclidean n))) (ν := (volume : Measure (Euclidean n)))
      hf g.integrable

set_option maxHeartbeats 800000 in
private lemma gaussian_input (n : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ f : L1 n, ‖f‖ = 1 ∧ ∀ ξ : Euclidean n,
      𝓕 (f : Euclidean n → ℂ) ξ = Complex.exp (-(Real.pi : ℂ)^2 * ‖ξ‖^2 / b) := by
  let g : Euclidean n → ℂ := fun x ↦ Complex.exp (-(b : ℂ) * ‖x‖^2)
  let d : ℂ := ((Real.pi : ℂ) / b) ^ ((Module.finrank ℝ (Euclidean n) : ℂ) / 2)
  have hbr : 0 < (b : ℂ).re := by simpa using hb
  have hg : Integrable g := by
    simpa [g] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hbr 0 (0 : Euclidean n)
  have hdpos : 0 < (Real.pi / b) ^ ((Module.finrank ℝ (Euclidean n) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _
  have hd : d = ((Real.pi / b) ^ ((Module.finrank ℝ (Euclidean n) : ℝ) / 2) : ℝ) := by
    simp [d, Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / b)]
  have hdn : d ≠ 0 := by rw [hd]; exact_mod_cast hdpos.ne'
  have hgLp := memLp_one_iff_integrable.mpr hg
  let f := hgLp.toLp g
  refine ⟨d⁻¹ • f, ?_, ?_⟩
  · rw [norm_smul, norm_inv, MeasureTheory.L1.norm_eq_integral_norm]
    have hg' : ∫ x, ‖f x‖ = ‖d‖ := by
      rw [show ‖d‖ = (Real.pi / b) ^ ((Module.finrank ℝ (Euclidean n) : ℝ) / 2) by
        rw [hd, Complex.norm_real, Real.norm_of_nonneg hdpos.le]]
      rw [← GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Euclidean n) hb]
      apply integral_congr_ae
      filter_upwards [hgLp.coeFn_toLp] with x hx
      change f x = g x at hx
      rw [hx]
      simp [g, Complex.norm_exp, ← Complex.ofReal_pow]
    rw [hg', inv_mul_cancel₀ (norm_ne_zero_iff.mpr hdn)]
  · intro ξ
    change Real.Lp.fourierTransformCLM (Euclidean n) ℂ (d⁻¹ • f) ξ = _
    rw [map_smul]
    change d⁻¹ * 𝓕 (f : Euclidean n → ℂ) ξ = _
    rw [Real.fourier_congr_ae hgLp.coeFn_toLp ξ]
    rw [show 𝓕 g ξ = d * Complex.exp (-(Real.pi : ℂ)^2 * ‖ξ‖^2 / b) from
      fourier_gaussian_innerProductSpace hbr ξ]
    rw [← mul_assoc, inv_mul_cancel₀ hdn, one_mul]

set_option maxHeartbeats 800000 in
private lemma approximate_kernel {n : ℕ} (m : Symbol n) (T : L1 n →L[ℂ] L1 n)
    (hT : ∀ f : L1 n, ∀ᵐ ξ ∂(volume : Measure (Euclidean n)),
      𝓕 (T f : Euclidean n → ℂ) ξ = m ξ * 𝓕 (f : Euclidean n → ℂ) ξ) :
    ∃ u : ℕ → L1 n, (∀ k, ‖u k‖ ≤ ‖T‖) ∧
      ∀ φ : 𝓢(Euclidean n, ℂ),
        Tendsto (fun k ↦ ∫ x, u k x * φ (-x)) atTop
          (𝓝 (𝓕 (Lp.toTemperedDistribution m) φ)) := by
  choose f hnorm hfourier using fun k : ℕ ↦ gaussian_input n ((k : ℝ) + 1) (by positivity)
  refine ⟨fun k ↦ T (f k), fun k ↦ ?_, ?_⟩
  · simpa [hnorm] using T.le_opNorm (f k)
  intro φ
  let G : 𝓢(Euclidean n, ℂ) := 𝓕 φ
  let a : ℕ → Euclidean n → ℂ :=
    fun k x ↦ Complex.exp (-(Real.pi : ℂ)^2 * ‖x‖^2 / ((k : ℂ) + 1))
  have hFourier : ∀ k ξ, 𝓕 (f k : Euclidean n → ℂ) ξ = a k ξ := by
    simpa only [a, ofReal_add, ofReal_natCast, ofReal_one] using hfourier
  have hswap : ∀ k, (∫ x, T (f k) x * φ (-x)) = ∫ ξ, m ξ * a k ξ * G ξ := by
    intro k
    have hGG : ∀ x, (𝓕 G) x = φ (-x) := by
      intro x
      calc
        (𝓕 G) x = 𝓕⁻ (G : Euclidean n → ℂ) (-x) := by
          rw [Real.fourierInv_eq_fourier_neg, neg_neg, SchwartzMap.fourier_coe]
        _ = (𝓕⁻ G) (-x) := by rw [SchwartzMap.fourierInv_coe]
        _ = φ (-x) := by simp [G]
    calc
      _ = ∫ x, T (f k) x * (𝓕 G) x := by simp only [hGG]
      _ = ∫ ξ, 𝓕 (T (f k) : Euclidean n → ℂ) ξ * G ξ :=
        (fourier_pair (MeasureTheory.L1.integrable_coeFn _) G).symm
      _ = _ := integral_congr_ae ((hT (f k)).mono fun ξ hξ ↦ by dsimp only; rw [hξ, hFourier])
  simp only [hswap, TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    smul_eq_mul]
  change Tendsto (fun k ↦ ∫ ξ, m ξ * a k ξ * G ξ) atTop (𝓝 (∫ ξ, G ξ * m ξ))
  have hbounded : ∀ᵐ x ∂(volume : Measure (Euclidean n)), ‖m x‖ ≤ ‖m‖ := by
    have hfin := (Lp.memLp m).2.ne
    rw [eLpNorm_exponent_top] at hfin
    filter_upwards [ae_le_eLpNormEssSup (f := (m : Euclidean n → ℂ)) (μ := volume)] with x hx
    rw [Lp.norm_def, eLpNorm_exponent_top, ← toReal_enorm]
    exact ENNReal.toReal_mono hfin hx
  have hreal : ∀ k x, a k x = (Real.exp (-Real.pi^2 * ‖x‖^2 / ((k : ℝ) + 1)) : ℝ) := by
    intros
    push_cast [Complex.ofReal_exp]
    rfl
  apply tendsto_integral_of_dominated_convergence (fun x ↦ ‖m‖ * ‖G x‖)
  · intro k
    exact ((Lp.aestronglyMeasurable m).mul (by dsimp [a]; fun_prop)).mul
      G.continuous.aestronglyMeasurable
  · exact G.integrable.norm.const_mul ‖m‖
  · intro k
    filter_upwards [hbounded] with x hx
    rw [norm_mul, norm_mul, hreal, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hle : -Real.pi^2 * ‖x‖^2 / ((k : ℝ) + 1) ≤ 0 := by
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))
        (add_nonneg (Nat.cast_nonneg k) zero_le_one)
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr hle)).trans hx
  · filter_upwards with x
    have hlim : Tendsto (fun k : ℕ ↦ -Real.pi^2 * ‖x‖^2 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hexp : Tendsto (fun k ↦ a k x) atTop (𝓝 1) := by
      have ht : Tendsto (fun k : ℕ ↦ (Real.exp (-Real.pi^2 * ‖x‖^2 / ((k : ℝ) + 1)) : ℂ))
          atTop (𝓝 ((Real.exp 0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp hlim)
      rw [Real.exp_zero, Complex.ofReal_one] at ht
      exact ht.congr (fun k ↦ (hreal k x).symm)
    have ht := (tendsto_const_nhds (x := m x) |>.mul hexp).mul
      (tendsto_const_nhds (x := G x))
    rwa [mul_one, mul_comm (m x)] at ht

section

variable {X : Type*} [MeasurableSpace X]

private def weightedMeasure (ν : FiniteMeasure X) (c : ℂ) : ComplexMeasure X :=
  (ν : Measure X).withDensityᵥ (fun _ ↦ c)

set_option maxHeartbeats 800000 in
private lemma weightedMeasure_apply (ν : FiniteMeasure X) (c : ℂ) {s : Set X}
    (hs : MeasurableSet s) : weightedMeasure ν c s = ((ν : Measure X).real s : ℂ) * c := by
  rw [weightedMeasure, MeasureTheory.withDensityᵥ_apply (integrable_const _) hs,
    setIntegral_const, Complex.real_smul]

set_option maxHeartbeats 800000 in
private lemma weightedMeasure_variation (ν : FiniteMeasure X) (c : ℂ) (hc : ‖c‖ = 1) :
    (weightedMeasure ν c).variation = (ν : Measure X) := by
  rw [weightedMeasure, Measure.variation_withDensityᵥ (integrable_const _), withDensity_const]
  have he : ‖c‖ₑ = 1 := by simp [← ofReal_norm, hc]
  simp [he]

set_option maxHeartbeats 800000 in
private lemma weightedMeasure_integral (ν : FiniteMeasure X) (c : ℂ) (hc : ‖c‖ = 1)
    {f : X → ℂ} (hf : Integrable f (ν : Measure X)) :
    (weightedMeasure ν c).integral f (ContinuousLinearMap.mul ℝ ℂ) =
      (∫ x, f x ∂(ν : Measure X)) * c := by
  let μ := weightedMeasure ν c
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hμ : μ.variation = (ν : Measure X) := weightedMeasure_variation ν c hc
  change μ.integral f B = _
  refine Integrable.induction (fun f ↦ μ.integral f B = (∫ x, f x ∂(ν : Measure X)) * c)
    ?_ ?_ ?_ ?_ hf
  · intro z s hs hfin
    haveI : IsFiniteMeasure μ.variation := by rw [hμ]; infer_instance
    rw [VectorMeasure.integral_indicator_const z hs, integral_indicator hs,
      setIntegral_const, weightedMeasure_apply ν c hs]
    simp [B, ContinuousLinearMap.mul_apply', Complex.real_smul, mul_left_comm, mul_assoc, mul_comm]
  · intro f g hdis hf hg hfa hga
    have hf' : μ.Integrable f := by simpa [VectorMeasure.Integrable, hμ] using hf
    have hg' : μ.Integrable g := by simpa [VectorMeasure.Integrable, hμ] using hg
    change μ.integral (f + g) B = (∫ x, f x + g x ∂(ν : Measure X)) * c
    rw [VectorMeasure.integral_add hf' hg', integral_add hf hg, hfa, hga, add_mul]
  · have hcont : Continuous (fun f : X →₁[(ν : Measure X)] ℂ ↦ μ.integral f B) := by
      rw [← hμ]
      exact VectorMeasure.continuous_integral
    exact isClosed_eq hcont (MeasureTheory.continuous_integral.mul continuous_const)
  · intro f g hfg hf h
    have hfg' : f =ᵐ[μ.variation] g := by rwa [hμ]
    calc
      _ = μ.integral f B := (VectorMeasure.integral_congr_ae hfg').symm
      _ = _ := h.trans (congrArg (· * c) (integral_congr_ae hfg))

private def coefficients : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

set_option maxHeartbeats 800000 in
private lemma coefficients_norm (i : Fin 4) : ‖coefficients i‖ = 1 := by
  fin_cases i <;> simp [coefficients]

private def assembleMeasure (ν : Fin 4 → FiniteMeasure X) : ComplexMeasure X :=
  ∑ i, weightedMeasure (ν i) (coefficients i)

set_option maxHeartbeats 800000 in
private lemma assembleMeasure_finite (ν : Fin 4 → FiniteMeasure X) :
    IsFiniteMeasure (assembleMeasure ν).variation := by
  apply isFiniteMeasure_of_le (μ := ∑ i, ((ν i : FiniteMeasure X) : Measure X))
  unfold assembleMeasure
  apply (VectorMeasure.variation_finsetSum_le _ _).trans
  simp_rw [weightedMeasure_variation _ _ (coefficients_norm _)]
  exact le_rfl

set_option maxHeartbeats 800000 in
private lemma assembleMeasure_integral (ν : Fin 4 → FiniteMeasure X) {f : X → ℂ}
    (hf : ∀ i, Integrable f (ν i : Measure X)) :
    (assembleMeasure ν).integral f (ContinuousLinearMap.mul ℝ ℂ) =
      ∑ i, (∫ x, f x ∂(ν i : Measure X)) * coefficients i := by
  have hf' (i : Fin 4) : (weightedMeasure (ν i) (coefficients i)).Integrable f := by
    simpa [VectorMeasure.Integrable, weightedMeasure_variation _ _ (coefficients_norm _)] using hf i
  rw [assembleMeasure, VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ ↦ hf' i)]
  exact Finset.sum_congr rfl (fun i _ ↦ weightedMeasure_integral _ _ (coefficients_norm i) (hf i))

set_option maxHeartbeats 800000 in
private lemma exists_assembleMeasure (μ : ComplexMeasure X) :
    ∃ ν : Fin 4 → FiniteMeasure X, assembleMeasure ν = μ := by
  let r : SignedMeasure X := μ.mapRange Complex.reCLM.toLinearMap.toAddMonoidHom
    Complex.reCLM.continuous
  let j : SignedMeasure X := μ.mapRange Complex.imCLM.toLinearMap.toAddMonoidHom
    Complex.imCLM.continuous
  let ν : Fin 4 → FiniteMeasure X :=
    ![⟨r.toJordanDecomposition.posPart, inferInstance⟩,
      ⟨r.toJordanDecomposition.negPart, inferInstance⟩,
      ⟨j.toJordanDecomposition.posPart, inferInstance⟩,
      ⟨j.toJordanDecomposition.negPart, inferInstance⟩]
  refine ⟨ν, ?_⟩
  ext s hs
  rw [assembleMeasure, Fin.sum_univ_four, add_apply, add_apply, add_apply]
  simp only [weightedMeasure_apply _ _ hs]
  change ((r.toJordanDecomposition.posPart.real s : ℝ) : ℂ) * 1 +
    ((r.toJordanDecomposition.negPart.real s : ℝ) : ℂ) * (-1) +
    ((j.toJordanDecomposition.posPart.real s : ℝ) : ℂ) * Complex.I +
    ((j.toJordanDecomposition.negPart.real s : ℝ) : ℂ) * (-Complex.I) = μ s
  have hr := SignedMeasure.apply_eq_posPart_real_sub_negPart_real r hs
  have hj := SignedMeasure.apply_eq_posPart_real_sub_negPart_real j hs
  change (μ s).re = _ at hr
  change (μ s).im = _ at hj
  nth_rw 1 [← Complex.re_add_im (μ s)]
  rw [hr, hj]
  push_cast
  ring

end

local instance {n : ℕ} : MeasurableSpace (OnePoint (Euclidean n)) := borel _
local instance {n : ℕ} : BorelSpace (OnePoint (Euclidean n)) := ⟨rfl⟩

set_option maxHeartbeats 800000 in
private lemma weak_limit_along_ultrafilter {n : ℕ} (U : Ultrafilter ℕ)
    (ν : ℕ → FiniteMeasure (Euclidean n)) (C : ℝ≥0) (hν : ∀ k, (ν k).mass ≤ C) :
    ∃ η : FiniteMeasure (Euclidean n), ∀ φ : 𝓢(Euclidean n, ℂ),
      Tendsto (fun k ↦ ∫ x, φ (-x) ∂(ν k : Measure _)) (U : Filter ℕ)
        (𝓝 (∫ x, φ x ∂(η : Measure _))) := by
  let e : Euclidean n → OnePoint (Euclidean n) := OnePoint.some
  have he : MeasurableEmbedding e := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let r : Euclidean n → OnePoint (Euclidean n) := fun x ↦ e (-x)
  have hr : Measurable r := he.measurable.comp measurable_neg
  -- Take the limit on the compactification and pull it back to Euclidean space.
  let pushed := fun k ↦ (ν k).map r
  obtain ⟨limit, -, hlim⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (OnePoint (Euclidean n)) C)
      |>.ultrafilter_le_nhds' (U.map pushed) (by
        change {k | (pushed k).mass ≤ C} ∈ (U : Filter ℕ)
        exact Filter.Eventually.of_forall fun k ↦ (FiniteMeasure.mass_map_le _ _).trans (hν k))
  refine ⟨limit.comap e, fun φ ↦ ?_⟩
  -- Schwartz functions extend by zero at the added point.
  let F : OnePoint (Euclidean n) →ᵇ ℂ := BoundedContinuousFunction.mkOfCompact <|
    OnePoint.continuousMapMk φ.toContinuousMap 0 (by
      rw [coclosedCompact_eq_cocompact]
      exact φ.tendsto_cocompact)
  have hf := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (show Tendsto pushed (U : Filter ℕ) (𝓝 limit) from hlim) F
  have hleft (k : ℕ) :
      (∫ y, F y ∂(pushed k : Measure _)) = ∫ x, φ (-x) ∂(ν k : Measure _) := by
    change (∫ y, F y ∂Measure.map r (ν k : Measure _)) = _
    rw [integral_map hr.aemeasurable F.continuous.aestronglyMeasurable]
    rfl
  have hright :
      (∫ y, F y ∂(limit : Measure _)) = ∫ x, φ x ∂(limit.comap e : Measure _) := by
    change (∫ y, F y ∂(limit : Measure _)) = ∫ x, F (e x) ∂Measure.comap e (limit : Measure _)
    rw [← he.integral_map, he.map_comap, ← integral_indicator he.measurableSet_range]
    congr 1
    funext y
    cases y with
    | infty => simp [e, F, OnePoint.continuousMapMk]
    | coe x =>
      have hx : e x ∈ Set.range e := ⟨x, rfl⟩
      exact (Set.indicator_of_mem hx F).symm
  simpa only [hleft, hright] using hf

private def positiveParts (z : ℂ) (i : Fin 4) : ℝ :=
  (![max z.re 0, max (-z.re) 0, max z.im 0, max (-z.im) 0] : Fin 4 → ℝ) i

set_option maxHeartbeats 800000 in
private lemma positiveParts_nonneg (z : ℂ) (i : Fin 4) : 0 ≤ positiveParts z i := by
  fin_cases i <;> exact le_max_right _ _

set_option maxHeartbeats 800000 in
private lemma positiveParts_le (z : ℂ) (i : Fin 4) : positiveParts z i ≤ ‖z‖ := by
  fin_cases i <;> apply max_le (α := ℝ) _ (norm_nonneg z)
  · exact (le_abs_self _).trans (abs_re_le_norm z)
  · exact (neg_le_abs _).trans (abs_re_le_norm z)
  · exact (le_abs_self _).trans (abs_im_le_norm z)
  · exact (neg_le_abs _).trans (abs_im_le_norm z)

set_option maxHeartbeats 800000 in
private lemma positiveParts_continuous (i : Fin 4) : Continuous (fun z ↦ positiveParts z i) := by
  fin_cases i
  · exact continuous_re.max continuous_const
  · exact continuous_re.neg.max continuous_const
  · exact continuous_im.max continuous_const
  · exact continuous_im.neg.max continuous_const

set_option maxHeartbeats 800000 in
private lemma positiveParts_integrable {n : ℕ} (u : L1 n) (i : Fin 4) :
    Integrable (fun x ↦ positiveParts (u x) i) := by
  refine (MeasureTheory.L1.integrable_coeFn u).norm.mono'
    ((positiveParts_continuous i).comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
  exact Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (positiveParts_nonneg _ _)]
    exact positiveParts_le _ _

private def positiveMeasure {n : ℕ} (u : L1 n) (i : Fin 4) : FiniteMeasure (Euclidean n) := by
  use (volume : Measure (Euclidean n)).withDensity (fun x ↦ ENNReal.ofReal (positiveParts (u x) i))
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (positiveParts_integrable u i)
      (Eventually.of_forall fun _ ↦ positiveParts_nonneg _ _)]
  exact ENNReal.ofReal_lt_top

set_option maxHeartbeats 800000 in
private lemma positiveMeasure_mass {n : ℕ} (u : L1 n) (i : Fin 4) :
    (positiveMeasure u i).mass ≤ ‖u‖₊ := by
  rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
  change ((volume : Measure (Euclidean n)).withDensity
    (fun x ↦ ENNReal.ofReal (positiveParts (u x) i))) Set.univ ≤ _
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (positiveParts_integrable u i)
      (Eventually.of_forall fun _ ↦ positiveParts_nonneg _ _)]
  change _ ≤ ‖u‖ₑ
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal <| by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    exact integral_mono (positiveParts_integrable u i) (MeasureTheory.L1.integrable_coeFn u).norm
      (fun x ↦ positiveParts_le _ _)

set_option maxHeartbeats 800000 in
private lemma positiveMeasure_pair {n : ℕ} (u : L1 n) (i : Fin 4) (f : Euclidean n → ℂ) :
    (∫ x, f x ∂(positiveMeasure u i : Measure _)) =
      ∫ x, (positiveParts (u x) i : ℂ) * f x := by
  change (∫ x, f x ∂(volume : Measure (Euclidean n)).withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (positiveParts_integrable u i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (positiveParts_nonneg _ _), Complex.real_smul]

set_option maxHeartbeats 800000 in
private lemma positiveParts_sum (z : ℂ) :
    (∑ i, (positiveParts z i : ℂ) * coefficients i) = z := by
  rw [Fin.sum_univ_four]
  change ((max z.re 0 : ℝ) : ℂ) * 1 + ((max (-z.re) 0 : ℝ) : ℂ) * (-1) +
    ((max z.im 0 : ℝ) : ℂ) * Complex.I +
    ((max (-z.im) 0 : ℝ) : ℂ) * (-Complex.I) = z
  have hr := congrArg (fun t : ℝ ↦ (t : ℂ)) (max_zero_sub_max_neg_zero_eq_self z.re)
  have hi := congrArg (fun t : ℝ ↦ (t : ℂ)) (max_zero_sub_max_neg_zero_eq_self z.im)
  push_cast at hr hi
  calc
    _ = (((max z.re 0 : ℝ) : ℂ) - (max (-z.re) 0 : ℝ)) +
        (((max z.im 0 : ℝ) : ℂ) - (max (-z.im) 0 : ℝ)) * Complex.I := by ring
    _ = z := by rw [hr, hi, Complex.re_add_im]

set_option maxHeartbeats 800000 in
private lemma pairing_sum {n : ℕ} (u : L1 n) (φ : 𝓢(Euclidean n, ℂ)) :
    (∑ i, (∫ x, φ (-x) ∂(positiveMeasure u i : Measure (Euclidean n))) * coefficients i) =
      ∫ x, u x * φ (-x) := by
  have hInt (i : Fin 4) : Integrable (fun x ↦ ((positiveParts (u x) i : ℂ) * φ (-x))) := by
    refine (positiveParts_integrable u i).ofReal.mul_bdd (c := SchwartzMap.seminorm ℝ 0 0 φ)
      ((φ.continuous.comp continuous_neg).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x ↦ φ.norm_le_seminorm ℝ (-x)
  simp_rw [positiveMeasure_pair, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ ↦ (hInt i).mul_const _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x ↦ by
    dsimp only
    calc
      _ = (∑ i, (positiveParts (u x) i : ℂ) * coefficients i) * φ (-x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        ring
      _ = _ := by rw [positiveParts_sum]

set_option maxHeartbeats 800000 in
private lemma measure_of_multiplier {n : ℕ} (m : Symbol n) (hm : IsL1Multiplier m) :
    FourierIsFiniteMeasure m := by
  obtain ⟨T, hT⟩ := hm
  obtain ⟨u, hu, hpair⟩ := approximate_kernel m T hT
  -- Use one ultrafilter for all four positive components of the complex measure.
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hν (i : Fin 4) := weak_limit_along_ultrafilter U (fun k ↦ positiveMeasure (u k) i) ‖T‖₊
    (fun k ↦ (positiveMeasure_mass _ _).trans (hu k))
  choose η hη using hν
  refine ⟨assembleMeasure η, assembleMeasure_finite η, fun φ ↦ ?_⟩
  have hφ (i : Fin 4) : Integrable (⇑φ) (η i : Measure (Euclidean n)) := by
    exact (MemLp.of_bound (p := 1) (μ := (η i : Measure (Euclidean n)))
      φ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ)
      (Eventually.of_forall fun x ↦ φ.norm_le_seminorm ℝ x)).integrable le_rfl
  rw [assembleMeasure_integral η hφ]
  apply tendsto_nhds_unique ((hpair φ).mono_left (Ultrafilter.of_le atTop))
  refine (tendsto_finsetSum Finset.univ (fun i _ ↦ (hη i φ).mul_const (coefficients i))).congr ?_
  intro k
  exact pairing_sum (u k) φ

private def convFun {n : ℕ} (ν : FiniteMeasure (Euclidean n)) (f : Euclidean n → ℂ) :
    Euclidean n → ℂ := fun x ↦ ∫ y, f (x - y) ∂(ν : Measure _)

set_option maxHeartbeats 800000 in
private lemma conv_integrand {n : ℕ} (ν : FiniteMeasure (Euclidean n)) {f : Euclidean n → ℂ}
    (hf : Integrable f) :
    Integrable (fun p : Euclidean n × Euclidean n ↦ f (p.1 - p.2))
      ((volume : Measure (Euclidean n)).prod (ν : Measure _)) := by
  simpa only [ContinuousLinearMap.mul_apply', one_mul] using
    (integrable_const (1 : ℂ) : Integrable (fun _ : Euclidean n ↦ (1 : ℂ)) (ν : Measure _))
      |>.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hf

set_option maxHeartbeats 800000 in
private lemma conv_integrable {n : ℕ} (ν : FiniteMeasure (Euclidean n)) {f : Euclidean n → ℂ}
    (hf : Integrable f) : Integrable (convFun ν f) :=
  (conv_integrand ν hf).integral_prod_left

set_option maxHeartbeats 800000 in
private lemma conv_congr {n : ℕ} (ν : FiniteMeasure (Euclidean n)) {f g : Euclidean n → ℂ}
    (h : f =ᵐ[(volume : Measure (Euclidean n))] g) :
    convFun ν f =ᵐ[(volume : Measure (Euclidean n))] convFun ν g := by
  apply Measure.ae_ae_of_ae_prod
    (h.comp_tendsto (quasiMeasurePreserving_sub_of_right_invariant volume (ν : Measure _)).tendsto_ae)
    |>.mono
  intro x hx
  exact integral_congr_ae hx

set_option maxHeartbeats 800000 in
private def convolve {n : ℕ} (ν : FiniteMeasure (Euclidean n)) : L1 n →L[ℂ] L1 n := by
  let f' (f : L1 n) := conv_integrable ν (MeasureTheory.L1.integrable_coeFn f)
  let T : L1 n →ₗ[ℂ] L1 n :=
    { toFun := fun f ↦ (f' f).toL1 _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [((f' (f + g)).coeFn_toL1),
          Lp.coeFn_add ((f' f).toL1 _) ((f' g).toL1 _),
          (f' f).coeFn_toL1, (f' g).coeFn_toL1,
          conv_congr ν (Lp.coeFn_add f g),
          (conv_integrand ν (MeasureTheory.L1.integrable_coeFn f)).prod_right_ae,
          (conv_integrand ν (MeasureTheory.L1.integrable_coeFn g)).prod_right_ae] with
          x h₁ h₂ h₃ h₄ h₅ hf hg
        rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅]
        exact integral_add hf hg
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [(f' (c • f)).coeFn_toL1,
          Lp.coeFn_smul c ((f' f).toL1 _), (f' f).coeFn_toL1,
          conv_congr ν (Lp.coeFn_smul c f)] with x h₁ h₂ h₃ h₄
        rw [RingHom.id_apply, h₁, h₂, Pi.smul_apply, h₃, h₄]
        exact integral_smul c _ }
  refine T.mkContinuous ((ν : Measure (Euclidean n)).real Set.univ) (fun f ↦ ?_)
  have hf := MeasureTheory.L1.integrable_coeFn f
  have hbound := (conv_integrand ν hf).norm.integral_prod_left
  change ‖(f' f).toL1 _‖ ≤ _
  rw [MeasureTheory.L1.norm_eq_integral_norm, MeasureTheory.L1.norm_eq_integral_norm f]
  calc
    _ = ∫ x, ‖convFun ν f x‖ := integral_congr_ae ((f' f).coeFn_toL1.mono fun x hx ↦ congrArg norm hx)
    _ ≤ ∫ x, ∫ y, ‖f (x - y)‖ ∂(ν : Measure (Euclidean n)) ∂(volume : Measure (Euclidean n)) :=
      integral_mono_ae (f' f).norm hbound (Eventually.of_forall fun x ↦ norm_integral_le_integral_norm _)
    _ = _ := by
      rw [integral_integral_swap (conv_integrand ν hf).norm]
      simp_rw [integral_sub_right_eq_self (fun x ↦ ‖f x‖), integral_const, smul_eq_mul]

set_option maxHeartbeats 800000 in
private lemma convolve_coe {n : ℕ} (ν : FiniteMeasure (Euclidean n)) (f : L1 n) :
    ((convolve ν f : L1 n) : Euclidean n → ℂ) =ᵐ[(volume : Measure (Euclidean n))] convFun ν f :=
  (conv_integrable ν (MeasureTheory.L1.integrable_coeFn f)).coeFn_toL1

private def phase {n : ℕ} (y ξ : Euclidean n) : ℂ :=
  Real.fourierChar (-inner ℝ y ξ)

set_option maxHeartbeats 800000 in
private lemma phase_norm {n : ℕ} (y ξ : Euclidean n) : ‖phase y ξ‖ = 1 := Circle.norm_coe _

set_option maxHeartbeats 800000 in
private lemma phase_add_left {n : ℕ} (x y ξ : Euclidean n) :
    phase (x + y) ξ = phase x ξ * phase y ξ := by
  simp [phase, inner_add_left, neg_add, AddChar.map_add_eq_mul, mul_comm]

private def measure_symbol {n : ℕ} (ν : FiniteMeasure (Euclidean n)) (ξ : Euclidean n) : ℂ :=
  ∫ y, phase y ξ ∂(ν : Measure _)

set_option maxHeartbeats 800000 in
private lemma convolve_fourier {n : ℕ} (ν : FiniteMeasure (Euclidean n)) (f : L1 n)
    (ξ : Euclidean n) :
    𝓕 (convolve ν f : Euclidean n → ℂ) ξ =
      measure_symbol ν ξ * 𝓕 (f : Euclidean n → ℂ) ξ := by
  rw [Real.fourier_congr_ae (convolve_coe ν f) ξ]
  have hf := MeasureTheory.L1.integrable_coeFn f
  have hp : Continuous (fun x : Euclidean n ↦ phase x ξ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  have hpair : Integrable (fun p : Euclidean n × Euclidean n ↦ phase p.1 ξ * f (p.1 - p.2))
      ((volume : Measure (Euclidean n)).prod (ν : Measure _)) := by
    refine (conv_integrand ν hf).mono
      ((hp.comp continuous_fst).aestronglyMeasurable.mul (conv_integrand ν hf).1) ?_
    exact Eventually.of_forall fun p ↦ by rw [norm_mul, phase_norm, one_mul]
  calc
    _ = ∫ x, (phase x ξ * ∫ y, f (x - y) ∂(ν : Measure (Euclidean n))) ∂(volume : Measure (Euclidean n)) := rfl
    _ = ∫ x, ∫ y, phase x ξ * f (x - y) ∂(ν : Measure (Euclidean n)) ∂(volume : Measure (Euclidean n)) := by
      simp only [integral_const_mul]
    _ = ∫ y, ∫ x, phase x ξ * f (x - y) ∂(volume : Measure (Euclidean n)) ∂(ν : Measure (Euclidean n)) :=
      integral_integral_swap hpair
    _ = ∫ y, ∫ x, phase (y + x) ξ * f x ∂(volume : Measure (Euclidean n)) ∂(ν : Measure (Euclidean n)) := by
      congr 1
      funext y
      simpa only [add_comm y, sub_add_cancel] using
        (integral_sub_right_eq_self (fun x ↦ phase (y + x) ξ * f x) y (μ := volume))
    _ = _ := by
      simp_rw [phase_add_left, mul_assoc, integral_const_mul, integral_mul_const]
      rfl

private def reflected {n : ℕ} (ν : FiniteMeasure (Euclidean n)) : FiniteMeasure (Euclidean n) :=
  ν.map Neg.neg

private def inverse_symbol {n : ℕ} (ν : FiniteMeasure (Euclidean n)) (ξ : Euclidean n) : ℂ :=
  ∫ y, phase (-y) ξ ∂(ν : Measure (Euclidean n))

set_option maxHeartbeats 800000 in
private lemma inverse_symbol_eq {n : ℕ} (ν : FiniteMeasure (Euclidean n)) (ξ : Euclidean n) :
    measure_symbol (reflected ν) ξ = inverse_symbol ν ξ := by
  exact integral_map measurable_neg.aemeasurable
    ((show Continuous (fun y : Euclidean n ↦ phase y ξ) from
      continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))).aestronglyMeasurable)

set_option maxHeartbeats 800000 in
private lemma inverse_symbol_continuous {n : ℕ} (ν : FiniteMeasure (Euclidean n)) :
    Continuous (inverse_symbol ν) := by
  have h : Continuous (fun p : Euclidean n × Euclidean n ↦ (-innerₗ (Euclidean n)) p.1 p.2) := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]
    fun_prop
  have hEq : inverse_symbol ν = VectorFourier.fourierIntegral Real.fourierChar
      (ν : Measure (Euclidean n)) (-innerₗ (Euclidean n)) (fun _ ↦ (1 : ℂ)) := by
    funext ξ
    simp only [inverse_symbol, phase, VectorFourier.fourierIntegral, Circle.smul_def, smul_eq_mul,
      mul_one, LinearMap.neg_apply, innerₗ_apply_apply, inner_neg_left]
  rw [hEq]
  exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar h (integrable_const (1 : ℂ))

set_option maxHeartbeats 800000 in
private lemma inverse_symbol_bound {n : ℕ} (ν : FiniteMeasure (Euclidean n)) (ξ : Euclidean n) :
    ‖inverse_symbol ν ξ‖ ≤ (ν : Measure (Euclidean n)).real Set.univ := by
  unfold inverse_symbol
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [phase_norm])

set_option maxHeartbeats 800000 in
private lemma inverse_symbol_pair {n : ℕ} (ν : FiniteMeasure (Euclidean n))
    (φ : 𝓢(Euclidean n, ℂ)) :
    (∫ ξ, inverse_symbol ν ξ * φ ξ) =
      ∫ x, (𝓕⁻ φ) x ∂(ν : Measure (Euclidean n)) := by
  have h : Continuous (fun p : Euclidean n × Euclidean n ↦ (-innerₗ (Euclidean n)) p.1 p.2) := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]
    fun_prop
  simpa only [inverse_symbol, phase, inner_neg_left, ContinuousLinearMap.mul_apply',
    VectorFourier.fourierIntegral, Circle.smul_def, smul_eq_mul, mul_one, one_mul,
    LinearMap.flip_apply, LinearMap.neg_apply, innerₗ_apply_apply, neg_neg,
    real_inner_comm, SchwartzMap.fourierInv_coe, Real.fourierInv_eq] using
    VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
      Real.continuous_fourierChar h
      (μ := (ν : Measure (Euclidean n))) (ν := (volume : Measure (Euclidean n)))
      (integrable_const (1 : ℂ)) φ.integrable

set_option maxHeartbeats 800000 in
private lemma multiplier_of_measure {n : ℕ} (m : Symbol n) (hm : FourierIsFiniteMeasure m) :
    IsL1Multiplier m := by
  obtain ⟨μ, hμfin, hμ⟩ := hm
  obtain ⟨ν, rfl⟩ := exists_assembleMeasure μ
  let s : Euclidean n → ℂ := fun ξ ↦ ∑ i, inverse_symbol (ν i) ξ * coefficients i
  have hsCont : Continuous s := continuous_finsetSum _ fun i _ ↦
    (inverse_symbol_continuous (ν i)).mul continuous_const
  have hsLp : MemLp s ∞ (volume : Measure (Euclidean n)) := by
    refine memLp_top_of_bound hsCont.aestronglyMeasurable
      (∑ i, (ν i : Measure (Euclidean n)).real Set.univ) (Eventually.of_forall fun ξ ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_mul, coefficients_norm, mul_one]
    exact inverse_symbol_bound _ _
  let S : Symbol n := hsLp.toLp s
  have hDist : Lp.toTemperedDistribution S = Lp.toTemperedDistribution m := by
    apply DFunLike.ext
    intro φ
    let ψ : 𝓢(Euclidean n, ℂ) := 𝓕⁻ φ
    have hφ (i : Fin 4) : Integrable (⇑ψ) (ν i : Measure (Euclidean n)) := by
      exact (MemLp.of_bound (p := 1) (μ := (ν i : Measure (Euclidean n)))
        ψ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 ψ)
        (Eventually.of_forall fun x ↦ ψ.norm_le_seminorm ℝ x)).integrable le_rfl
    have hp := hμ (𝓕⁻ φ)
    rw [TemperedDistribution.fourier_apply, FourierTransform.fourier_fourierInv_eq,
      assembleMeasure_integral ν hφ] at hp
    rw [hp, Lp.toTemperedDistribution_apply]
    calc
      _ = ∫ x, φ x * s x := by
        apply integral_congr_ae
        filter_upwards [hsLp.coeFn_toLp] with ξ hξ
        rw [smul_eq_mul, hξ]
      _ = _ := by
        have hI (i : Fin 4) : Integrable (fun x ↦ inverse_symbol (ν i) x * φ x) :=
          φ.integrable.bdd_mul (c := (ν i : Measure (Euclidean n)).real Set.univ)
            (inverse_symbol_continuous (ν i)).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ inverse_symbol_bound _ x)
        simp only [s, Finset.mul_sum]
        simp_rw [← mul_assoc, mul_comm (φ _) (inverse_symbol _ _)]
        rw [integral_finsetSum _ (fun i _ ↦ (hI i).mul_const _)]
        simp_rw [integral_mul_const, inverse_symbol_pair]
        change (∑ i, (∫ x, ψ x ∂(ν i : Measure (Euclidean n))) * coefficients i) = _
        rfl
  have hm' : S = m := by
    apply LinearMap.ker_eq_bot.mp
      (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure (Euclidean n))) (p := ∞))
    exact hDist
  have hae : (m : Euclidean n → ℂ) =ᵐ[(volume : Measure (Euclidean n))] s := by
    rw [← hm']
    exact hsLp.coeFn_toLp
  -- Reflect the measure because the hypothesis uses the forward distributional transform.
  let T : L1 n →L[ℂ] L1 n := ∑ i, coefficients i • convolve (reflected (ν i))
  refine ⟨T, fun f ↦ hae.mono fun ξ hξ ↦ ?_⟩
  let F := (BoundedContinuousFunction.evalCLM ℂ ξ).comp
    (Real.Lp.fourierTransformCLM (Euclidean n) ℂ)
  change F (T f) = m ξ * 𝓕 (f : Euclidean n → ℂ) ξ
  rw [hξ]
  simp only [T, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul,
    smul_eq_mul]
  change (∑ i, coefficients i * 𝓕 (convolve (reflected (ν i)) f : Euclidean n → ℂ) ξ) =
    (∑ i, inverse_symbol (ν i) ξ * coefficients i) * 𝓕 (f : Euclidean n → ℂ) ξ
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [convolve_fourier, inverse_symbol_eq]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_462741.main := by
  intro n m
  exact ⟨measure_of_multiplier m, multiplier_of_measure m⟩
