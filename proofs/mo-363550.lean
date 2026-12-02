import OMAStatements.S_mo_363550

-- Crux: ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
--   |OMA.S_mo_363550.kernel 1 t| ≤ C * (max 1 t) ^ (-(3 / 4 : ℝ)).

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace OMA.S_mo_363550

private noncomputable def coeff (j n : ℕ) (t : ℝ) : ℝ :=
  (-t) ^ n / ((n.factorial : ℝ) * ((n + j).factorial : ℝ))

private noncomputable def series (j : ℕ) (t : ℝ) : ℝ :=
  ∑' n, coeff j n t

private lemma norm_coeff_le (j n : ℕ) {t R : ℝ} (h : |t| ≤ R) :
    ‖coeff j n t‖ ≤ R ^ n / (n.factorial : ℝ) := by
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hg : 1 ≤ ((n + j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + j)
  rw [coeff, norm_div, norm_pow, norm_neg, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact (div_le_div_of_nonneg_left (by positivity) hf (by nlinarith)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) hf.le)

private lemma summable_coeff (j : ℕ) (t : ℝ) : Summable (fun n ↦ coeff j n t) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |t|) (fun n ↦ norm_coeff_le j n le_rfl)

private lemma coeff_succ (j n : ℕ) (t : ℝ) :
    (n + 1 : ℝ) * coeff j (n + 1) t = -t * coeff (j + 1) n t := by
  have he : n + 1 + j = n + (j + 1) := by omega
  simp only [coeff, he, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp

private lemma hasDerivAt_coeff_succ (j n : ℕ) (t : ℝ) :
    HasDerivAt (coeff j (n + 1)) (-coeff (j + 1) n t) t := by
  have h := (((hasDerivAt_id t).neg.pow (n + 1)).div_const
    (((n + 1).factorial : ℝ) * ((n + 1 + j).factorial : ℝ)))
  refine h.congr_deriv ?_
  change ((n + 1 : ℕ) : ℝ) * (-t) ^ (n + 1 - 1) * -1 /
      (((n + 1).factorial : ℝ) * ((n + 1 + j).factorial : ℝ)) = _
  have he : n + 1 + j = n + (j + 1) := by omega
  simp only [coeff, he, Nat.add_sub_cancel, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_succ]
  field_simp

private lemma hasDerivAt_series (j : ℕ) (t : ℝ) :
    HasDerivAt (series j) (-series (j + 1) t) t := by
  let R := |t| + 1
  have ht : t ∈ Ioo (-R) R := by
    rw [mem_Ioo, ← abs_lt]
    dsimp [R]
    linarith
  have h := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial R)
    (t := Ioo (-R) R) isOpen_Ioo (convex_Ioo _ _).isPreconnected
    (fun n y _ ↦ hasDerivAt_coeff_succ j n y)
    (fun n y hy ↦ by
      rw [norm_neg]
      exact norm_coeff_le (j + 1) n (abs_lt.mpr hy).le)
    ht ((summable_coeff j t).comp_injective Nat.succ_injective) ht
  rw [tsum_neg] at h
  have he : series j = fun y ↦ coeff j 0 0 + ∑' n, coeff j (n + 1) y := by
    funext y
    change (∑' n, coeff j n y) = _
    rw [(summable_coeff j y).tsum_eq_zero_add]
    simp [coeff]
  rw [he]
  exact h.const_add (coeff j 0 0)

private lemma continuous_series (j : ℕ) : Continuous (series j) :=
  continuous_iff_continuousAt.mpr (fun t ↦ (hasDerivAt_series j t).continuousAt)

private lemma ode (t : ℝ) : series 1 t = 2 * series 2 t - t * series 3 t := by
  have hshift : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * coeff 2 (n + 1) t) =
      fun n : ℕ ↦ -t * coeff 3 n t := by
    funext n
    rw [Nat.cast_succ, coeff_succ]
  have hsumm : Summable (fun n : ℕ ↦ (n : ℝ) * coeff 2 n t) := by
    apply (summable_nat_add_iff 1).mp
    change Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * coeff 2 (n + 1) t)
    rw [hshift]
    exact (summable_coeff 3 t).mul_left _
  have hs : (∑' n : ℕ, (n : ℝ) * coeff 2 n t) = -t * series 3 t := by
    rw [hsumm.tsum_eq_zero_add, hshift, tsum_mul_left]
    simp [series]
  have hterm (n : ℕ) : coeff 1 n t = 2 * coeff 2 n t + (n : ℝ) * coeff 2 n t := by
    have he : n + 2 = (n + 1) + 1 := by omega
    simp only [coeff, he, Nat.factorial_succ (n + 1), Nat.cast_succ, Nat.cast_mul]
    field_simp; ring
  calc
    series 1 t = ∑' n : ℕ, (2 * coeff 2 n t + (n : ℝ) * coeff 2 n t) :=
      tsum_congr hterm
    _ = _ := by
      rw [((summable_coeff 2 t).mul_left 2).tsum_add hsumm, tsum_mul_left, hs]
      change 2 * series 2 t + -t * series 3 t = _
      ring

private lemma kernel_eq_series {x y : ℝ} (h : 0 ≤ x * y) :
    kernel x y = series 1 (x * y) := by
  rcases h.eq_or_lt with hz | hp
  · rw [kernel, ← hz, if_pos rfl, series, tsum_eq_single 0]
    · norm_num [coeff]
    · intro n hn
      simp [coeff, zero_pow hn]
  rw [kernel, if_neg hp.ne', besselJ1, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    ← tsum_div_const, series]
  apply tsum_congr
  intro n
  rw [coeff, neg_eq_neg_one_mul, mul_pow, pow_succ, pow_mul, Real.sq_sqrt hp.le]
  have hsq := (Real.sqrt_pos.2 hp).ne'
  field_simp
  ring

private noncomputable def velocity (t : ℝ) : ℝ :=
  (3 / 4) * series 1 t - t * series 2 t

-- For v(t) = t^(3/4) K(t), velocity(t) = t^(1/4) v'(t).
-- The energy is v(t)^2 + t^2 / (t - 3/16) * v'(t)^2.
private noncomputable def energy (t : ℝ) : ℝ :=
  t ^ (3 / 2 : ℝ) * (series 1 t ^ 2 + velocity t ^ 2 / (t - 3 / 16))

private lemma hasDerivAt_velocity (t : ℝ) :
    HasDerivAt velocity ((1 / 4) * series 2 t - series 1 t) t := by
  refine (((hasDerivAt_series 1 t).const_mul (3 / 4)).sub
    ((hasDerivAt_id t).mul (hasDerivAt_series 2 t))).congr_deriv ?_
  change (3 / 4) * (-series 2 t) - (1 * series 2 t + t * (-series 3 t)) = _
  linarith [ode t]

private lemma hasDerivAt_energy {t : ℝ} (ht : 3 / 16 < t) :
    HasDerivAt energy
      (-(3 / 16) * t ^ (1 / 2 : ℝ) * velocity t ^ 2 / (t - 3 / 16) ^ 2) t := by
  have ht0 : 0 < t := by linarith
  have hden : t - 3 / 16 ≠ 0 := by linarith
  have hp := Real.hasDerivAt_rpow_const (p := 3 / 2) (Or.inl ht0.ne')
  have hq := ((hasDerivAt_velocity t).pow 2).div
    ((hasDerivAt_id t).sub_const (3 / 16)) hden
  refine (hp.mul (((hasDerivAt_series 1 t).pow 2).add hq)).congr_deriv ?_
  change (3 / 2) * t ^ ((3 / 2 : ℝ) - 1) *
      (series 1 t ^ 2 + velocity t ^ 2 / (t - 3 / 16)) +
    t ^ (3 / 2 : ℝ) *
      ((2 * series 1 t ^ 1 * (-series 2 t)) +
        (2 * velocity t ^ 1 * (1 / 4 * series 2 t - series 1 t) * (t - 3 / 16) -
          velocity t ^ 2 * 1) / (t - 3 / 16) ^ 2) = _
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one ht0.ne']
  dsimp [velocity]
  field_simp [show 16 * t - 3 ≠ 0 by linarith, show t * 16 - 3 ≠ 0 by linarith]
  ring

private lemma kernel_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |kernel 1 t| ≤ C * (max 1 t) ^ (-(3 / 4 : ℝ)) := by
  have hanti : AntitoneOn energy (Ioi (3 / 16 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun t ht ↦ (hasDerivAt_energy ht).continuousAt.continuousWithinAt
    · rw [isOpen_Ioi.interior_eq]
      exact fun t ht ↦ (hasDerivAt_energy ht).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioi.interior_eq]
      intro t ht
      rw [(hasDerivAt_energy ht).deriv]
      have ht0 : 0 ≤ t := by have : 3 / 16 < t := ht; linarith
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg ht0 _))
          (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨s, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (continuous_series 1).abs.continuousOn
  let C := max (|series 1 s| + 1) (Real.sqrt (energy 1))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  rw [kernel_eq_series (by simpa using ht), one_mul]
  by_cases ht1 : t ≤ 1
  · rw [max_eq_left ht1, Real.one_rpow, mul_one]
    exact (hmax (show t ∈ Icc (0 : ℝ) 1 from ⟨ht, ht1⟩)).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
  · have ht1' : 1 ≤ t := le_of_not_ge ht1
    have hden : 0 ≤ t - 3 / 16 := by linarith
    have hbound : t ^ (3 / 2 : ℝ) * series 1 t ^ 2 ≤ energy 1 := by
      calc
        _ ≤ energy t := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hden)) (Real.rpow_nonneg ht _)
        _ ≤ energy 1 := hanti (by norm_num : (1 : ℝ) ∈ Ioi (3 / 16)) (by
          change 3 / 16 < t
          linarith) ht1'
    have hsquare : (|series 1 t| * t ^ (3 / 4 : ℝ)) ^ 2 ≤ energy 1 := by
      rw [mul_pow, sq_abs, ← Real.rpow_mul_natCast ht, mul_comm]
      convert hbound using 2; norm_num
    have hroot : |series 1 t| * t ^ (3 / 4 : ℝ) ≤ Real.sqrt (energy 1) := by
      rw [← Real.sqrt_sq (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht _))]
      exact Real.sqrt_le_sqrt hsquare
    rw [max_eq_right ht1', Real.rpow_neg ht, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    exact hroot.trans (le_max_right _ _)

private noncomputable def weightedKernel (t : ℝ) : ℝ :=
  |series 1 t| / Real.sqrt t

private lemma weightedKernel_nonneg (t : ℝ) : 0 ≤ weightedKernel t :=
  div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

private lemma measurable_weightedKernel : Measurable weightedKernel :=
  (continuous_series 1).abs.measurable.div Real.continuous_sqrt.measurable

private lemma integrable_weightedKernel : Integrable weightedKernel halfLineMeasure := by
  obtain ⟨C, hC, hCbound⟩ := kernel_decay
  have hb (t : ℝ) (ht : 0 ≤ t) : |series 1 t| ≤ C * (max 1 t) ^ (-(3 / 4 : ℝ)) := by
    simpa only [kernel_eq_series (x := 1) (y := t) (by simpa using ht), one_mul] using hCbound t ht
  change IntegrableOn weightedKernel (Ioi (0 : ℝ))
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have h : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine (h.1.const_mul C).mono' measurable_weightedKernel.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (weightedKernel_nonneg t), weightedKernel,
      Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ht.1.le]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.1.le _)
    simpa [max_eq_left ht.2] using hb t ht.1.le
  · have h : IntegrableOn (fun t : ℝ ↦ t ^ (-(5 / 4 : ℝ))) (Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine (h.const_mul C).mono' measurable_weightedKernel.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := ht
    have ht0 : 0 < t := by linarith
    rw [Real.norm_of_nonneg (weightedKernel_nonneg t), weightedKernel,
      Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
    calc
      _ ≤ (C * t ^ (-(3 / 4 : ℝ))) * t ^ (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by simpa [max_eq_right ht1.le] using hb t ht0.le)
          (Real.rpow_nonneg ht0.le _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add ht0]
        norm_num

private noncomputable def schurBound : ℝ≥0∞ :=
  ∫⁻ t, ENNReal.ofReal (weightedKernel t) ∂halfLineMeasure

private lemma schurBound_lt_top : schurBound < ⊤ := by
  have h := hasFiniteIntegral_iff_enorm.mp integrable_weightedKernel.hasFiniteIntegral
  simpa only [schurBound, Real.enorm_eq_ofReal (weightedKernel_nonneg _)] using h

private lemma ae_pos : ∀ᵐ x ∂halfLineMeasure, 0 < x :=
  ae_restrict_mem measurableSet_Ioi

private instance : SigmaFinite halfLineMeasure := by
  unfold halfLineMeasure
  infer_instance

-- The weight ratio in Schur's test is √x / √y, or x / √(xy) on the positive half-line.
private noncomputable def rowKernel (x y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal x * ENNReal.ofReal (weightedKernel (x * y))

private lemma measurable_rowKernel {α : Type*} [MeasurableSpace α] {x y : α → ℝ}
    (hx : Measurable x) (hy : Measurable y) : Measurable (fun a ↦ rowKernel (x a) (y a)) :=
  hx.ennreal_ofReal.mul (measurable_weightedKernel.comp (hx.mul hy)).ennreal_ofReal

private lemma integral_rowKernel {x : ℝ} (hx : 0 < x) :
    (∫⁻ y, rowKernel x y ∂halfLineMeasure) = schurBound := by
  have hm : Measurable (fun y : ℝ ↦ x * y) := measurable_const.mul measurable_id
  have hmap : Measure.map (fun y : ℝ ↦ x * y) halfLineMeasure =
      ENNReal.ofReal x⁻¹ • halfLineMeasure := by
    have hp : (fun y : ℝ ↦ x * y) ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
      rw [preimage_const_mul_Ioi₀ _ hx, zero_div]
    rw [halfLineMeasure, ← hp, ← Measure.restrict_map hm measurableSet_Ioi,
      Real.map_volume_mul_left hx.ne', abs_of_pos (inv_pos.mpr hx), Measure.restrict_smul]
    rw [hp]
  calc
    _ = ENNReal.ofReal x * (∫⁻ t, ENNReal.ofReal (weightedKernel t)
          ∂(Measure.map (fun y : ℝ ↦ x * y) halfLineMeasure)) := by
      rw [lintegral_map measurable_weightedKernel.ennreal_ofReal hm]
      exact lintegral_const_mul _ (show Measurable (fun y ↦
        ENNReal.ofReal (weightedKernel (x * y))) from
          (measurable_weightedKernel.comp hm).ennreal_ofReal)
    _ = schurBound := by
      rw [hmap, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_mul hx.le, mul_inv_cancel₀ hx.ne', ENNReal.ofReal_one, one_mul]
      rfl

private lemma rowKernel_mul_swap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rowKernel x y * rowKernel y x = (ENNReal.ofReal |series 1 (x * y)|) ^ (2 : ℝ) := by
  have hxy : 0 < x * y := mul_pos hx hy
  rw [rowKernel, rowKernel, mul_comm y x, ← ENNReal.ofReal_mul hx.le,
    ← ENNReal.ofReal_mul hy.le, ← ENNReal.ofReal_mul (mul_nonneg hx.le (weightedKernel_nonneg _)),
    ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _)]
  congr 1
  unfold weightedKernel
  calc
    _ = (x * y) * (|series 1 (x * y)| ^ 2 / (Real.sqrt (x * y)) ^ 2) := by ring
    _ = _ := by
      rw [Real.sq_sqrt hxy.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hxy.ne']

private noncomputable def extendedIntegrand (f : HalfLineL2) (x y : ℝ) : ℂ :=
  (series 1 (x * y) : ℂ) * f y

private lemma measurable_extendedIntegrand {α : Type*} [MeasurableSpace α] (f : HalfLineL2)
    {x y : α → ℝ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun a ↦ extendedIntegrand f (x a) (y a)) :=
  (Complex.continuous_ofReal.measurable.comp ((continuous_series 1).measurable.comp
    (hx.mul hy))).mul ((Lp.stronglyMeasurable f).measurable.comp hy)

private lemma extendedIntegrand_ae_eq (f : HalfLineL2) {x : ℝ} (hx : 0 < x) :
    extendedIntegrand f x =ᵐ[halfLineMeasure] integrand f x := by
  filter_upwards [ae_pos] with y hy
  simp only [extendedIntegrand, integrand, kernel_eq_series (mul_pos hx hy).le]

private noncomputable def schurAux (f : HalfLineL2) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ y, rowKernel y x * ‖f y‖ₑ ^ (2 : ℝ) ∂halfLineMeasure

private lemma measurable_schurAux (f : HalfLineL2) : Measurable (schurAux f) := by
  exact ((measurable_rowKernel measurable_snd measurable_fst).mul
    (((Lp.stronglyMeasurable f).measurable.comp measurable_snd).enorm.pow_const _)
    : Measurable (fun p : ℝ × ℝ ↦ rowKernel p.2 p.1 * ‖f p.2‖ₑ ^ (2 : ℝ))).lintegral_prod_right'

private lemma lintegral_schurAux (f : HalfLineL2) :
    (∫⁻ x, schurAux f x ∂halfLineMeasure) =
      schurBound * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂halfLineMeasure := by
  have hm := (Lp.stronglyMeasurable f).measurable
  unfold schurAux
  rw [lintegral_lintegral_swap (show AEMeasurable
    (fun p : ℝ × ℝ ↦ rowKernel p.2 p.1 * ‖f p.2‖ₑ ^ (2 : ℝ))
    (halfLineMeasure.prod halfLineMeasure) from
      ((measurable_rowKernel measurable_snd measurable_fst).mul
        ((hm.comp measurable_snd).enorm.pow_const _)).aemeasurable)]
  rw [← lintegral_const_mul _ (hm.enorm.pow_const (2 : ℝ))]
  apply lintegral_congr_ae
  filter_upwards [ae_pos] with y hy
  rw [lintegral_mul_const _ (show Measurable (rowKernel y) from
      measurable_rowKernel measurable_const measurable_id),
    integral_rowKernel hy]

private lemma schur_row_bound (f : HalfLineL2) {x : ℝ} (hx : 0 < x) :
    (∫⁻ y, ‖extendedIntegrand f x y‖ₑ ∂halfLineMeasure) ^ (2 : ℝ) ≤
      schurBound * schurAux f x := by
  let a : ℝ → ℝ≥0∞ := fun y ↦ rowKernel x y
  let b : ℝ → ℝ≥0∞ := fun y ↦ rowKernel y x * ‖f y‖ₑ ^ (2 : ℝ)
  have ha : Measurable a := measurable_rowKernel measurable_const measurable_id
  have hb : Measurable b := (measurable_rowKernel measurable_id measurable_const).mul
    ((Lp.stronglyMeasurable f).measurable.enorm.pow_const _)
  have hab : (fun y ↦ ‖extendedIntegrand f x y‖ₑ) =ᵐ[halfLineMeasure]
      fun y ↦ a y ^ (1 / 2 : ℝ) * b y ^ (1 / 2 : ℝ) := by
    filter_upwards [ae_pos] with y hy
    change ‖extendedIntegrand f x y‖ₑ =
      rowKernel x y ^ (1 / 2 : ℝ) * (rowKernel y x * ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
    rw [extendedIntegrand, enorm_mul, ← ofReal_norm, Complex.norm_real,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)), ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ)),
      rowKernel_mul_swap hx hy]
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
    rfl
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq halfLineMeasure hconj
    (ha.pow_const (1 / 2 : ℝ)).aemeasurable (hb.pow_const (1 / 2 : ℝ)).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h
  have hs := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
  rw [lintegral_congr_ae hab]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_one] at hs
  change _ ≤ (∫⁻ y, rowKernel x y ∂halfLineMeasure) * schurAux f x at hs
  rw [integral_rowKernel hx] at hs
  exact hs

private lemma integrable_extendedIntegrand_ae (f : HalfLineL2) :
    ∀ᵐ x ∂halfLineMeasure, Integrable (extendedIntegrand f x) halfLineMeasure := by
  have hnorm : (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂halfLineMeasure) < ⊤ := by
    simpa only [ENNReal.toReal_ofNat] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (Lp.eLpNorm_lt_top f)
  have hfin : (∫⁻ x, schurAux f x ∂halfLineMeasure) < ⊤ := by
    rw [lintegral_schurAux]
    exact ENNReal.mul_lt_top schurBound_lt_top hnorm
  filter_upwards [ae_pos, ae_lt_top (measurable_schurAux f) hfin.ne] with x hx hxfin
  refine ⟨(show Measurable (extendedIntegrand f x) from
    measurable_extendedIntegrand f measurable_const measurable_id).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
    ((schur_row_bound f hx).trans_lt (ENNReal.mul_lt_top schurBound_lt_top hxfin))

private noncomputable def integralOperator (f : HalfLineL2) (x : ℝ) : ℂ :=
  ∫ y, extendedIntegrand f x y ∂halfLineMeasure

private lemma eLpNorm_integralOperator (f : HalfLineL2) :
    eLpNorm (integralOperator f) 2 halfLineMeasure ≤ schurBound * eLpNorm f 2 halfLineMeasure := by
  have hsquare : (∫⁻ x, ‖integralOperator f x‖ₑ ^ (2 : ℝ) ∂halfLineMeasure) ≤
      schurBound ^ (2 : ℝ) * ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ) ∂halfLineMeasure := by
    calc
      _ ≤ ∫⁻ x, schurBound * schurAux f x ∂halfLineMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_pos] with x hx
        exact (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm
          (μ := halfLineMeasure) (extendedIntegrand f x)) (by norm_num : (0 : ℝ) ≤ 2)).trans
          (schur_row_bound f hx)
      _ = _ := by
        rw [lintegral_const_mul _ (measurable_schurAux f), lintegral_schurAux, ← mul_assoc,
          ENNReal.rpow_two, pow_two]
  simp only [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat]
  have h := ENNReal.rpow_le_rpow hsquare (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h
  exact h

private lemma memLp_integralOperator (f : HalfLineL2) :
    MemLp (integralOperator f) 2 halfLineMeasure := by
  have hm := (measurable_extendedIntegrand f measurable_fst measurable_snd).stronglyMeasurable
  exact ⟨(hm.integral_prod_right' (ν := halfLineMeasure)).aestronglyMeasurable,
    (eLpNorm_integralOperator f).trans_lt (ENNReal.mul_lt_top schurBound_lt_top (Lp.eLpNorm_lt_top f))⟩

private noncomputable def integralLp (f : HalfLineL2) : HalfLineL2 :=
  (memLp_integralOperator f).toLp (integralOperator f)

private lemma integralLp_ae_eq (f : HalfLineL2) :
    integralLp f =ᵐ[halfLineMeasure] integralOperator f :=
  (memLp_integralOperator f).coeFn_toLp

private noncomputable def integralLinear : HalfLineL2 →ₗ[ℂ] HalfLineL2 where
  toFun := integralLp
  map_add' f g := by
    apply Lp.ext
    filter_upwards [integralLp_ae_eq (f + g), integralLp_ae_eq f, integralLp_ae_eq g,
      Lp.coeFn_add (integralLp f) (integralLp g),
      integrable_extendedIntegrand_ae f, integrable_extendedIntegrand_ae g]
      with x hfg hf hg hadd hfi hgi
    have h : extendedIntegrand (f + g) x =ᵐ[halfLineMeasure]
        extendedIntegrand f x + extendedIntegrand g x := by
      filter_upwards [Lp.coeFn_add f g] with y hy
      simp only [extendedIntegrand, Pi.add_apply, hy, mul_add]
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    simp only [integralOperator, integral_congr_ae h]
    exact integral_add hfi hgi
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [integralLp_ae_eq (c • f), integralLp_ae_eq f,
      Lp.coeFn_smul c (integralLp f)] with x hcf hf hsmul
    have h : extendedIntegrand (c • f) x =ᵐ[halfLineMeasure] c • extendedIntegrand f x := by
      filter_upwards [Lp.coeFn_smul c f] with y hy
      simp only [extendedIntegrand, Pi.smul_apply, hy, smul_eq_mul]
      exact mul_left_comm _ _ _
    rw [RingHom.id_apply, hcf, hsmul, Pi.smul_apply, hf]
    simp only [integralOperator, integral_congr_ae h]
    exact integral_smul c _

private lemma norm_integralLinear (f : HalfLineL2) :
    ‖integralLinear f‖ ≤ schurBound.toReal * ‖f‖ := by
  change ‖integralLp f‖ ≤ _
  rw [integralLp, Lp.norm_toLp, Lp.norm_def f, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_lt_top schurBound_lt_top (Lp.eLpNorm_lt_top f)).ne (eLpNorm_integralOperator f)

end OMA.S_mo_363550

open OMA.S_mo_363550 in
theorem OMA.solution : type_of% @OMA.S_mo_363550.main := by
  refine ⟨integralLinear.mkContinuous schurBound.toReal norm_integralLinear, fun f ↦ ?_⟩
  filter_upwards [ae_pos, integrable_extendedIntegrand_ae f, integralLp_ae_eq f] with x hx hi he
  have h := extendedIntegrand_ae_eq f hx
  exact ⟨hi.congr h, he.trans (integral_congr_ae h)⟩
