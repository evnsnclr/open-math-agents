import OMAStatements.S_mo_412913

/- Crux (one-step finite Abel–Plana).
For every real a > 0, with F and I as in the statement,
I(a+1) - I(a) = (F(a) + F(a+1))/2 - ∫ t in a..a+1, F(t).
Apply Cauchy–Goursat after subtracting the affine interpolant. -/

open Complex Filter MeasureTheory Set
open scoped Interval Topology

namespace OMA.MO412913

open OMA.S_mo_412913 (F)

private noncomputable def den (z : ℂ) : ℂ :=
  Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * z) - 1

private theorem den_zero : den 0 = 0 := by simp [den]

private theorem den_one : den 1 = 0 := by
  simp [den, Complex.exp_neg, Complex.exp_two_pi_mul_I]

private theorem den_ne {z : ℂ} (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1) (hz₀ : z ≠ 0)
    (hz₁ : z ≠ 1) : den z ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
  have he := mul_left_cancel₀ Complex.two_pi_I_ne_zero
    (show (2 * (Real.pi : ℂ) * Complex.I) * (-z) =
        (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) by
      calc
        _ = -(2 * (Real.pi : ℂ) * Complex.I) * z := by ring
        _ = _ := hn.trans (mul_comm _ _))
  have hz : z = -(n : ℂ) := neg_eq_iff_eq_neg.mp he
  have hnr : z.re = (-n : ℤ) := by simp [hz]
  have hn₀ : (0 : ℤ) ≤ -n := by exact_mod_cast (hnr ▸ h₀)
  have hn₁ : -n ≤ (1 : ℤ) := by exact_mod_cast (hnr ▸ h₁)
  obtain hn' | hn' : -n = 0 ∨ -n = 1 := by omega
  · apply hz₀
    rw [hz, ← Int.cast_neg, hn', Int.cast_zero]
  · apply hz₁
    rw [hz, ← Int.cast_neg, hn', Int.cast_one]

private theorem den_deriv (z : ℂ) :
    HasDerivAt den (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * z) *
      -(2 * (Real.pi : ℂ) * Complex.I)) z := by
  change HasDerivAt (fun w => Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * w) - 1) _ z
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id z).const_mul (-(2 * (Real.pi : ℂ) * Complex.I))).cexp).sub_const 1

private theorem den_deriv_ne (z : ℂ) : deriv den z ≠ 0 := by
  rw [(den_deriv z).deriv]
  exact mul_ne_zero (Complex.exp_ne_zero _) (neg_ne_zero.mpr Complex.two_pi_I_ne_zero)

private noncomputable def quotient (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then deriv g 0 / deriv den 0
  else if z = 1 then deriv g 1 / deriv den 1
  else g z / den z

private theorem quotient_eq {g : ℂ → ℂ} {z : ℂ} (hz₀ : z ≠ 0) (hz₁ : z ≠ 1) :
    quotient g z = g z / den z := by simp [quotient, hz₀, hz₁]

private theorem quotient_continuousAt {g : ℂ → ℂ} {z : ℂ}
    (hg₀ : z = 0 → g 0 = 0) (hg₁ : z = 1 → g 1 = 0)
    (hz₀ : 0 ≤ z.re) (hz₁ : z.re ≤ 1) (hg : DifferentiableAt ℂ g z) :
    ContinuousAt (quotient g) z := by
  have hslope (c w : ℂ) (hc : g c = 0) (hd : den c = 0) (hw : w ≠ c) :
      dslope g c w / dslope den c w = g w / den w := by
    simp only [dslope_of_ne _ hw, slope, hc, hd, vsub_eq_sub, sub_zero, smul_eq_mul]
    exact mul_div_mul_left _ _ (inv_ne_zero (sub_ne_zero.mpr hw))
  have hrem (c : ℂ) (hc : DifferentiableAt ℂ g c) :
      ContinuousAt (fun w => dslope g c w / dslope den c w) c :=
    (continuousAt_dslope_same.mpr hc).div
      (continuousAt_dslope_same.mpr (den_deriv c).differentiableAt)
      (by simpa using den_deriv_ne c)
  by_cases hzero : z = 0
  · subst z
    apply (hrem 0 hg).congr
    filter_upwards [isOpen_ne.mem_nhds (show (0 : ℂ) ≠ 1 by norm_num)] with w hw
    by_cases h : w = 0
    · subst w
      simp [quotient]
    · rw [quotient_eq h hw, hslope 0 w (hg₀ rfl) den_zero h]
  by_cases hone : z = 1
  · subst z
    apply (hrem 1 hg).congr
    filter_upwards [isOpen_ne.mem_nhds (show (1 : ℂ) ≠ 0 by norm_num)] with w hw
    by_cases h : w = 1
    · subst w
      simp [quotient]
    · rw [quotient_eq hw h, hslope 1 w (hg₁ rfl) den_one h]
  apply (hg.continuousAt.div (den_deriv z).continuousAt
    (den_ne hz₀ hz₁ hzero hone)).congr
  filter_upwards [isOpen_ne.mem_nhds hzero, isOpen_ne.mem_nhds hone] with w hw₀ hw₁
  exact (quotient_eq hw₀ hw₁).symm

private theorem quotient_differentiableAt {g : ℂ → ℂ} {z : ℂ} (hz₀ : 0 < z.re)
    (hz₁ : z.re < 1) (hg : DifferentiableAt ℂ g z) :
    DifferentiableAt ℂ (quotient g) z := by
  have h₀ : z ≠ 0 := by rintro rfl; simp at hz₀
  have h₁ : z ≠ 1 := by rintro rfl; simp at hz₁
  apply (hg.div (den_deriv z).differentiableAt (den_ne hz₀.le hz₁.le h₀ h₁)).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds h₀, isOpen_ne.mem_nhds h₁] with w hw₀ hw₁
  exact quotient_eq hw₀ hw₁

private theorem den_vertical (y : ℝ) :
    den (Complex.I * (y : ℂ)) = (Real.exp (2 * Real.pi * y) : ℂ) - 1 := by
  rw [den, Complex.ofReal_exp]
  congr 2
  push_cast
  calc
    _ = -(2 * (Real.pi : ℂ) * (y : ℂ)) * (Complex.I * Complex.I) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

private theorem den_vertical_one (y : ℝ) :
    den (1 + Complex.I * (y : ℂ)) = den (Complex.I * (y : ℂ)) := by
  rw [den, den, mul_add, mul_one, Complex.exp_add, Complex.exp_neg,
    Complex.exp_two_pi_mul_I, inv_one, one_mul]

private theorem quotient_decay {g : ℂ → ℂ} {C : ℝ} {z : ℂ}
    (hg : ‖g z‖ ≤ C * (1 + |z.im|)) (hC : 0 ≤ C) (hz : 1 ≤ z.im) :
    ‖quotient g z‖ ≤ (2 * C) * Real.exp (-Real.pi * z.im) := by
  have h₀ : z ≠ 0 := by rintro rfl; norm_num at hz
  have h₁ : z ≠ 1 := by rintro rfl; norm_num at hz
  have hre : (-(2 * (Real.pi : ℂ) * Complex.I) * z).re = 2 * Real.pi * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  have hp : 1 + z.im ≤ Real.exp (Real.pi * z.im) := by
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
      (show 0 ≤ z.im by linarith)
    have := Real.add_one_le_exp (Real.pi * z.im)
    linarith
  have hp' : 2 ≤ Real.exp (2 * Real.pi * z.im) := by
    have hmul := mul_le_mul_of_nonneg_right (show 1 ≤ Real.pi by linarith [Real.pi_gt_three])
      (show 0 ≤ z.im by linarith)
    have := Real.add_one_le_exp (2 * Real.pi * z.im)
    linarith
  have hden : Real.exp (2 * Real.pi * z.im) / 2 ≤ ‖den z‖ := by
    have ht := norm_sub_norm_le (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * z)) 1
    rw [Complex.norm_exp, hre, norm_one] at ht
    change _ ≤ ‖Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * z) - 1‖
    linarith
  have hpos : 0 < Real.exp (2 * Real.pi * z.im) / 2 := by positivity
  rw [quotient_eq h₀ h₁, norm_div]
  calc
    ‖g z‖ / ‖den z‖ ≤ (C * Real.exp (Real.pi * z.im)) /
        (Real.exp (2 * Real.pi * z.im) / 2) := by
      apply div_le_div₀ (by positivity) _ hpos hden
      rw [abs_of_nonneg (show 0 ≤ z.im by linarith)] at hg
      exact hg.trans (mul_le_mul_of_nonneg_left hp hC)
    _ = _ := by
      rw [show 2 * Real.pi * z.im = Real.pi * z.im + Real.pi * z.im by ring,
        Real.exp_add, neg_mul, Real.exp_neg]
      field_simp

private theorem integrable_decay {f : ℝ → ℂ} {C : ℝ}
    (hc : ContinuousOn f (Ici 0))
    (hb : ∀ y ≥ 1, ‖f y‖ ≤ C * Real.exp (-Real.pi * y)) :
    IntegrableOn f (Ioi 0) := by
  have hc' : ContinuousOn f (Ioi (1 : ℝ)) :=
    hc.mono (fun _ h => (show (0 : ℝ) ≤ 1 by norm_num).trans (mem_Ioi.mp h).le)
  have htail : IntegrableOn f (Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos Real.pi_pos) 1).const_mul C).mono'
      (hc'.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hy
    exact hb y hy.le
  rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num)]
  have hin : IntegrableOn f (Icc (0 : ℝ) 1) :=
    (hc.mono (fun _ h => h.1)).integrableOn_Icc
  exact (hin.mono_set Ioc_subset_Icc_self).union htail

private theorem upper_rectangle {g : ℂ → ℂ} (hg₀ : g 0 = 0) (hg₁ : g 1 = 0)
    (hd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → DifferentiableAt ℂ g z)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖g z‖ ≤ C * (1 + |z.im|)) :
    (∫ t : ℝ in 0..1, quotient g (t : ℂ)) +
      Complex.I * (∫ y : ℝ in Ioi 0, quotient g (1 + Complex.I * (y : ℂ))) -
      Complex.I * (∫ y : ℝ in Ioi 0, quotient g (Complex.I * (y : ℂ))) = 0 ∧
    IntegrableOn (fun y : ℝ => quotient g (Complex.I * (y : ℂ))) (Ioi 0) ∧
    IntegrableOn (fun y : ℝ => quotient g (1 + Complex.I * (y : ℂ))) (Ioi 0) := by
  have hc {z : ℂ} (h₀ : 0 ≤ z.re) (h₁ : z.re ≤ 1) :=
    quotient_continuousAt (fun _ => hg₀) (fun _ => hg₁) h₀ h₁ (hd z h₀ h₁)
  have hleft : IntegrableOn (fun y : ℝ => quotient g (Complex.I * (y : ℂ))) (Ioi 0) := by
    apply integrable_decay (C := 2 * C)
    · intro y _
      apply ContinuousAt.continuousWithinAt
      exact (hc (by simp [Complex.mul_re]) (by simp [Complex.mul_re])).comp
        (f := fun y : ℝ => Complex.I * (y : ℂ)) (by fun_prop)
    · intro y hy
      simpa [Complex.mul_im] using quotient_decay (hb (Complex.I * (y : ℂ))
        (by simp [Complex.mul_re]) (by simp [Complex.mul_re])) hC
        (by simpa [Complex.mul_im] using hy)
  have hright :
      IntegrableOn (fun y : ℝ => quotient g (1 + Complex.I * (y : ℂ))) (Ioi 0) := by
    apply integrable_decay (C := 2 * C)
    · intro y _
      apply ContinuousAt.continuousWithinAt
      exact (hc (by simp [Complex.mul_re]) (by simp [Complex.mul_re])).comp
        (f := fun y : ℝ => 1 + Complex.I * (y : ℂ)) (by fun_prop)
    · intro y hy
      simpa [Complex.mul_im] using quotient_decay (hb (1 + Complex.I * (y : ℂ))
        (by simp [Complex.mul_re]) (by simp [Complex.mul_re])) hC
        (by simpa [Complex.mul_im] using hy)
  refine ⟨?_, hleft, hright⟩
  have hrect (T : ℝ) (hT : 0 ≤ T) :
      (∫ t : ℝ in 0..1, quotient g (t : ℂ)) -
        (∫ t : ℝ in 0..1, quotient g ((t : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in 0..T, quotient g (1 + Complex.I * (y : ℂ))) -
        Complex.I * (∫ y : ℝ in 0..T, quotient g (Complex.I * (y : ℂ))) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn
      (quotient g) 0 ⟨1, T⟩
      (by
        intro z hz
        have hzr : z.re ∈ Icc (0 : ℝ) 1 := by
          simpa using (Complex.mem_reProdIm.mp hz).1
        exact (hc hzr.1 hzr.2).continuousWithinAt)
      (by
        intro z hz
        have hzr : z.re ∈ Ioo (0 : ℝ) 1 := by
          simpa using (Complex.mem_reProdIm.mp hz).1
        exact (quotient_differentiableAt hzr.1 hzr.2 (hd z hzr.1.le hzr.2.le)).differentiableWithinAt)
    simpa [smul_eq_mul, mul_comm Complex.I] using h
  have htop : Tendsto (fun T : ℝ =>
      ∫ t : ℝ in 0..1, quotient g ((t : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun T : ℝ => (2 * C) * Real.exp (-Real.pi * T)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      have ht := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := (2 * C) * Real.exp (-Real.pi * T))
        (f := fun t : ℝ => quotient g ((t : ℂ) + (T : ℂ) * Complex.I))
        (by
          intro t ht
          have ht' : t ∈ Ioc (0 : ℝ) 1 := by simpa using ht
          have hz := hb ((t : ℂ) + (T : ℂ) * Complex.I)
            (by simpa [Complex.mul_re] using ht'.1.le)
            (by simpa [Complex.mul_re] using ht'.2)
          exact (by simpa [Complex.mul_im] using
            quotient_decay hz hC (by simpa [Complex.mul_im] using hT)))
      simpa using ht
    · have he : Tendsto (fun T : ℝ => -Real.pi * T) atTop atBot :=
        (tendsto_const_mul_atBot_of_neg (neg_neg_of_pos Real.pi_pos)).2 tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp he).const_mul (2 * C)
  have hl := intervalIntegral_tendsto_integral_Ioi 0 hleft tendsto_id
  have hr := intervalIntegral_tendsto_integral_Ioi 0 hright tendsto_id
  have hlim := (((tendsto_const_nhds (x := ∫ t : ℝ in 0..1, quotient g (t : ℂ))).sub
    htop).add (hr.const_mul Complex.I)).sub
    (hl.const_mul Complex.I)
  have hzero : Tendsto (fun T : ℝ =>
      (∫ t : ℝ in 0..1, quotient g (t : ℂ)) -
        (∫ t : ℝ in 0..1, quotient g ((t : ℂ) + (T : ℂ) * Complex.I)) +
        Complex.I * (∫ y : ℝ in 0..T, quotient g (1 + Complex.I * (y : ℂ))) -
        Complex.I * (∫ y : ℝ in 0..T, quotient g (Complex.I * (y : ℂ)))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (hrect T hT).symm
  simpa using tendsto_nhds_unique hlim hzero

private theorem gamma_diff {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro n hn
  rw [hn] at hz
  simp at hz
  exact (not_lt_of_ge (Nat.cast_nonneg n)) hz

private theorem gamma_diffOn : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} :=
  fun _ hz => (gamma_diff hz).differentiableWithinAt

private theorem F_diff {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ F z := by
  have h := gamma_diffOn.analyticAt
    ((Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hz)
  have hs := (h.differentiableAt.csin).pow 2
  exact (hs.mul h.deriv.differentiableAt).div hs.cexp (Complex.exp_ne_zero _)

private theorem norm_gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with t ht
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp

private theorem F_bounded_strip {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b → ‖F z‖ ≤ C := by
  have hc : ContinuousOn Real.Gamma (Icc (a / 2) (b + a / 2)) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.mono
      (fun _ hx => (half_pos ha).trans_le hx.1)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  have hg {z : ℂ} (hlo : a / 2 ≤ z.re) (hhi : z.re ≤ b + a / 2) :
      ‖Complex.Gamma z‖ ≤ M' :=
    (norm_gamma_le ((half_pos ha).trans_le hlo)).trans
      ((le_abs_self _).trans ((hM _ ⟨hlo, hhi⟩).trans (le_max_left _ _)))
  let p (w : ℂ) := Complex.sin w ^ 2 / Complex.exp (Complex.sin w ^ 2)
  have hp : Continuous p := by
    exact (Complex.continuous_sin.pow 2).div (Complex.continuous_exp.comp
      (Complex.continuous_sin.pow 2)) (fun _ => Complex.exp_ne_zero _)
  obtain ⟨P, hP⟩ := (isCompact_closedBall (0 : ℂ) M').exists_bound_of_continuousOn hp.continuousOn
  refine ⟨max P 0 * (M' / (a / 2)), by positivity, ?_⟩
  intro z hz₀ hz₁
  have hstrip {w : ℂ} (hw : w ∈ Metric.closedBall z (a / 2)) :
      a / 2 ≤ w.re ∧ w.re ≤ b + a / 2 := by
    have h := (Complex.abs_re_le_norm (w - z)).trans
      (show ‖w - z‖ ≤ a / 2 from by simpa [dist_eq_norm] using hw)
    rw [Complex.sub_re, abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hd : DifferentiableOn ℂ Complex.Gamma (Metric.closedBall z (a / 2)) :=
    fun w hw => (gamma_diff ((half_pos ha).trans_le (hstrip hw).1)).differentiableWithinAt
  have hderiv := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos ha)
    (hd.diffContOnCl_ball (fun _ h => h)) (C := M')
    (fun w hw =>
      let h := hstrip (Metric.sphere_subset_closedBall hw)
      hg h.1 h.2)
  have hzG : Complex.Gamma z ∈ Metric.closedBall 0 M' := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using
      hg (show a / 2 ≤ z.re by linarith) (show z.re ≤ b + a / 2 by linarith)
  have hbound := (hP _ hzG).trans (le_max_left P 0)
  rw [show F z = p (Complex.Gamma z) * deriv Complex.Gamma z by
    unfold F p
    ring, norm_mul]
  exact mul_le_mul hbound hderiv (norm_nonneg _) (le_max_right _ _)

private noncomputable def weight (y : ℝ) : ℂ :=
  (Real.exp (2 * Real.pi * y) : ℂ) - 1

private theorem quotient_left {g : ℂ → ℂ} {y : ℝ} (hy : 0 < y) :
    quotient g (Complex.I * (y : ℂ)) = g (Complex.I * (y : ℂ)) / weight y := by
  have hi : (Complex.I * (y : ℂ)).im = y := by simp [Complex.mul_im]
  rw [quotient_eq, den_vertical]
  · rfl
  · intro h
    rw [h, Complex.zero_im] at hi
    linarith
  · intro h
    rw [h, Complex.one_im] at hi
    linarith

private theorem quotient_right {g : ℂ → ℂ} {y : ℝ} (hy : 0 < y) :
    quotient g (1 + Complex.I * (y : ℂ)) = g (1 + Complex.I * (y : ℂ)) / weight y := by
  have hi : (1 + Complex.I * (y : ℂ)).im = y := by simp [Complex.mul_im]
  rw [quotient_eq, den_vertical_one, den_vertical]
  · rfl
  · intro h
    rw [h, Complex.zero_im] at hi
    linarith
  · intro h
    rw [h, Complex.one_im] at hi
    linarith

private theorem linear_weight_integrable :
    IntegrableOn (fun y : ℝ => Complex.I * (y : ℂ) / weight y) (Ioi 0) := by
  have h : IntegrableOn (fun y : ℝ => quotient id (Complex.I * (y : ℂ))) (Ioi 0) := by
    apply integrable_decay (C := 2)
    · intro y _
      apply ContinuousAt.continuousWithinAt
      have hc : ContinuousAt (quotient id) (Complex.I * (y : ℂ)) := by
        apply quotient_continuousAt (fun _ => rfl) _ (by simp [Complex.mul_re])
          (by simp [Complex.mul_re]) differentiableAt_id
        intro he
        have := congrArg Complex.re he
        simp [Complex.mul_re] at this
      exact hc.comp (f := fun y : ℝ => Complex.I * (y : ℂ)) (by fun_prop)
    · intro y hy
      have hb : ‖id (Complex.I * (y : ℂ))‖ ≤
          1 * (1 + |(Complex.I * (y : ℂ)).im|) := by
        simp [Complex.mul_im]
      simpa [Complex.mul_im] using quotient_decay hb zero_le_one
        (by simpa [Complex.mul_im] using hy)
  refine h.congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with y hy
  exact quotient_left hy

private theorem den_complement {z : ℂ} (hz : den z ≠ 0) (hw : den (1 - z) ≠ 0)
    (v : ℂ) : v / den z + v / den (1 - z) = -v := by
  have he : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (1 - z)) =
      (Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * z))⁻¹ := by
    rw [show -(2 * (Real.pi : ℂ) * Complex.I) * (1 - z) =
      -(2 * (Real.pi : ℂ) * Complex.I) - (-(2 * (Real.pi : ℂ) * Complex.I) * z) by ring,
      Complex.exp_sub, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_div]
  change _ / (Complex.exp _ - 1) + _ / (Complex.exp _ - 1) = _
  rw [he]
  have hx : Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * z) ≠ 0 := Complex.exp_ne_zero _
  change Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * z) - 1 ≠ 0 at hz
  change Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (1 - z)) - 1 ≠ 0 at hw
  rw [he] at hw
  generalize Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * z) = X at hz hw hx ⊢
  have hX : X⁻¹ - 1 = -(X - 1) / X := by
    field_simp
    ring
  rw [hX, div_div_eq_mul_div]
  have hn : -(X - 1) ≠ 0 := neg_ne_zero.mpr hz
  field_simp
  ring

private noncomputable def vertical (f : ℂ → ℂ) (x : ℂ) (y : ℝ) : ℂ :=
  (f (x + Complex.I * (y : ℂ)) - f (x - Complex.I * (y : ℂ))) / weight y

private theorem finite_abel_plana_unit {f : ℂ → ℂ}
    (hd : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → DifferentiableAt ℂ f z)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 → ‖f z‖ ≤ C) :
    -Complex.I * (∫ y in Ioi (0 : ℝ), vertical f 1 y) -
      (-Complex.I * (∫ y in Ioi (0 : ℝ), vertical f 0 y)) =
      (f 0 + f 1) / 2 - ∫ t : ℝ in 0..1, f (t : ℂ) := by
  let u := f 1 - f 0
  let g (z : ℂ) := f z - f 0 - z * u
  let r (z : ℂ) := g (1 - z)
  have g₀ : g 0 = 0 := by simp [g]
  have g₁ : g 1 = 0 := by simp [g, u]
  have gd (z : ℂ) (hz₀ : 0 ≤ z.re) (hz₁ : z.re ≤ 1) : DifferentiableAt ℂ g z :=
    ((hd z hz₀ hz₁).sub_const _).sub (differentiableAt_id.mul_const _)
  let M := C + ‖f 0‖ + ‖u‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have gb (z : ℂ) (hz₀ : 0 ≤ z.re) (hz₁ : z.re ≤ 1) : ‖g z‖ ≤ M * (1 + |z.im|) := by
    have hn : ‖z‖ ≤ 1 + |z.im| := by
      exact (Complex.norm_le_abs_re_add_abs_im _).trans
        (add_le_add (by simpa [abs_of_nonneg hz₀] using hz₁) le_rfl)
    calc
      ‖g z‖ ≤ ‖f z - f 0‖ + ‖z * u‖ := norm_sub_le _ _
      _ ≤ C + ‖f 0‖ + (1 + |z.im|) * ‖u‖ := by
        rw [norm_mul]
        exact add_le_add ((norm_sub_le _ _).trans (add_le_add (hb z hz₀ hz₁) le_rfl))
          (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
      _ ≤ _ := by
        dsimp [M]
        nlinarith [mul_nonneg (add_nonneg hC (norm_nonneg (f 0))) (abs_nonneg z.im)]
  have hg := upper_rectangle g₀ g₁ gd hM gb
  have hr := upper_rectangle (g := r) (by simpa [r] using g₁) (by simpa [r] using g₀)
    (fun z hz₀ hz₁ => (gd (1 - z) (by simpa [Complex.sub_re] using sub_nonneg.mpr hz₁)
      (by simp [Complex.sub_re, hz₀])).comp z ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id))
    hM (fun z hz₀ hz₁ => by
      simpa [r, Complex.sub_im] using gb (1 - z)
        (by simpa [Complex.sub_re] using sub_nonneg.mpr hz₁) (by simp [Complex.sub_re, hz₀]))
  let A (y : ℝ) := quotient g (Complex.I * (y : ℂ))
  let B (y : ℝ) := quotient g (1 + Complex.I * (y : ℂ))
  let E (y : ℝ) := quotient r (Complex.I * (y : ℂ))
  let J (y : ℝ) := quotient r (1 + Complex.I * (y : ℂ))
  let W (y : ℝ) := (Complex.I * (y : ℂ) / weight y) * (2 * u)
  have hW : IntegrableOn W (Ioi 0) := linear_weight_integrable.mul_const _
  have hV₀ : (∫ y in Ioi (0 : ℝ), vertical f 0 y) =
      (∫ y in Ioi (0 : ℝ), A y) - (∫ y in Ioi (0 : ℝ), J y) +
        (∫ y in Ioi (0 : ℝ), W y) := by
    rw [← integral_sub hg.2.1 hr.2.2]
    change _ = (∫ y in Ioi (0 : ℝ), (A - J) y) + ∫ y in Ioi (0 : ℝ), W y
    rw [← MeasureTheory.integral_add (f := A - J) (g := W)
      (μ := volume.restrict (Ioi (0 : ℝ))) (hg.2.1.sub hr.2.2) hW]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with y hy
    dsimp [A, J, W, vertical]
    rw [quotient_left hy, quotient_right hy]
    simp only [r, g, zero_add, zero_sub]
    rw [show (1 : ℂ) - (1 + Complex.I * (y : ℂ)) = -(Complex.I * (y : ℂ)) by ring]
    ring
  have hV₁ : (∫ y in Ioi (0 : ℝ), vertical f 1 y) =
      (∫ y in Ioi (0 : ℝ), B y) - (∫ y in Ioi (0 : ℝ), E y) +
        (∫ y in Ioi (0 : ℝ), W y) := by
    rw [← integral_sub hg.2.2 hr.2.1]
    change _ = (∫ y in Ioi (0 : ℝ), (B - E) y) + ∫ y in Ioi (0 : ℝ), W y
    rw [← MeasureTheory.integral_add (f := B - E) (g := W)
      (μ := volume.restrict (Ioi (0 : ℝ))) (hg.2.2.sub hr.2.1) hW]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with y hy
    dsimp [B, E, W, vertical]
    rw [quotient_right hy, quotient_left hy]
    simp only [r, g]
    ring
  have hqc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun t : ℝ => quotient g (t : ℂ)) t := by
    exact (quotient_continuousAt (fun _ => g₀) (fun _ => g₁) (by simpa using ht.1)
      (by simpa using ht.2) (gd (t : ℂ) (by simpa using ht.1) (by simpa using ht.2))).comp
      (f := fun t : ℝ => (t : ℂ)) (by fun_prop)
  have hrc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContinuousAt (fun t : ℝ => quotient r ((1 : ℂ) - (t : ℂ))) t := by
    have h₀ : 0 ≤ ((1 : ℂ) - (t : ℂ)).re := by simpa [Complex.sub_re] using sub_nonneg.mpr ht.2
    have h₁ : ((1 : ℂ) - (t : ℂ)).re ≤ 1 := by simp [Complex.sub_re, ht.1]
    have hd' : DifferentiableAt ℂ r ((1 : ℂ) - (t : ℂ)) := by
      have hd'' : DifferentiableAt ℂ g (1 - (1 - (t : ℂ))) := by
        simpa only [sub_sub_cancel] using gd (t : ℂ) (by simpa using ht.1) (by simpa using ht.2)
      exact hd''.comp _ ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
    exact (quotient_continuousAt (fun _ => by simpa [r] using g₁)
      (fun _ => by simpa [r] using g₀) h₀ h₁ hd').comp
      (f := fun t : ℝ => (1 : ℂ) - (t : ℂ)) (by fun_prop)
  have hbase : (∫ t : ℝ in 0..1, quotient g (t : ℂ)) +
      (∫ t : ℝ in 0..1, quotient r (t : ℂ)) = -(∫ t : ℝ in 0..1, g (t : ℂ)) := by
    have hrev : (∫ t : ℝ in 0..1, quotient r ((1 : ℂ) - (t : ℂ))) =
        ∫ t : ℝ in 0..1, quotient r (t : ℂ) := by
      simpa [Complex.ofReal_sub] using intervalIntegral.integral_comp_sub_left
        (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ => quotient r (t : ℂ)) 1
    have hqint : IntervalIntegrable (fun t : ℝ => quotient g (t : ℂ)) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (fun t ht => (hqc t ht).continuousWithinAt)
    have hrint : IntervalIntegrable (fun t : ℝ => quotient r ((1 : ℂ) - (t : ℂ))) volume 0 1 :=
      ContinuousOn.intervalIntegrable_of_Icc (by norm_num) (fun t ht => (hrc t ht).continuousWithinAt)
    rw [← hrev, ← intervalIntegral.integral_add hqint hrint, ← intervalIntegral.integral_neg]
    simp only [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
      integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    have ht₀ : 0 < (t : ℂ).re := by simpa using ht.1
    have ht₁ : (t : ℂ).re < 1 := by simpa using ht.2
    have hw₀ : 0 < ((1 : ℂ) - (t : ℂ)).re := by simpa [Complex.sub_re] using sub_pos.mpr ht₁
    have hw₁ : ((1 : ℂ) - (t : ℂ)).re < 1 := by simpa [Complex.sub_re] using ht₀
    have hn {z : ℂ} (h₀ : 0 < z.re) (h₁ : z.re < 1) : z ≠ 0 ∧ z ≠ 1 := by
      constructor
      · rintro rfl
        simp at h₀
      · rintro rfl
        simp at h₁
    obtain ⟨hz₀, hz₁⟩ := hn ht₀ ht₁
    obtain ⟨hw₀', hw₁'⟩ := hn hw₀ hw₁
    change quotient g (t : ℂ) + quotient r (1 - (t : ℂ)) = -g (t : ℂ)
    rw [quotient_eq hz₀ hz₁, quotient_eq hw₀' hw₁']
    simp only [r, sub_sub_cancel]
    exact den_complement (den_ne ht₀.le ht₁.le hz₀ hz₁)
      (den_ne hw₀.le hw₁.le hw₀' hw₁') _
  have hfint : IntervalIntegrable (fun t : ℝ => f (t : ℂ)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
    intro t ht
    exact ((hd (t : ℂ) (by simpa using ht.1) (by simpa using ht.2)).continuousAt.comp
      (f := fun t : ℝ => (t : ℂ)) (by fun_prop)).continuousWithinAt
  have huit : IntervalIntegrable (fun t : ℝ => (t : ℂ) * u) volume 0 1 :=
    (show Continuous (fun t : ℝ => (t : ℂ) * u) by fun_prop).intervalIntegrable _ _
  have htrap : (∫ t : ℝ in 0..1, g (t : ℂ)) =
      (∫ t : ℝ in 0..1, f (t : ℂ)) - (f 0 + f 1) / 2 := by
    simp only [g]
    rw [intervalIntegral.integral_sub (hfint.sub intervalIntegrable_const) huit,
      intervalIntegral.integral_sub hfint intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, integral_id]
    simp [u, Algebra.smul_def]
    <;> ring
  rw [hV₀, hV₁]
  have hgEq := hg.1
  have hrEq := hr.1
  change (∫ t : ℝ in 0..1, quotient g (t : ℂ)) + Complex.I * (∫ y in Ioi (0 : ℝ), B y) -
    Complex.I * (∫ y in Ioi (0 : ℝ), A y) = 0 at hgEq
  change (∫ t : ℝ in 0..1, quotient r (t : ℂ)) + Complex.I * (∫ y in Ioi (0 : ℝ), J y) -
    Complex.I * (∫ y in Ioi (0 : ℝ), E y) = 0 at hrEq
  linear_combination -hgEq - hrEq + hbase - htrap

private theorem finite_abel_plana {a : ℝ} (ha : 0 < a) :
    OMA.S_mo_412913.I (a + 1) - OMA.S_mo_412913.I a =
      (F (a : ℂ) + F ((a + 1 : ℝ) : ℂ)) / 2 -
        ∫ t in a..a + 1, F (t : ℂ) := by
  let f (z : ℂ) := F ((a : ℂ) + z)
  obtain ⟨C, hC, hb⟩ := F_bounded_strip (b := a + 1) ha
  have hu := finite_abel_plana_unit (f := f)
    (fun z hz₀ _ => (F_diff (z := (a : ℂ) + z) (by simp [Complex.add_re]; linarith)).comp z
      ((differentiableAt_const (a : ℂ)).add differentiableAt_id))
    hC (fun z hz₀ hz₁ => hb ((a : ℂ) + z) (by simpa [Complex.add_re] using hz₀)
      (by simpa [Complex.add_re] using hz₁))
  have hshift : (∫ t : ℝ in 0..1, f (t : ℂ)) = ∫ t in a..a + 1, F (t : ℂ) := by
    simpa [f, Complex.ofReal_add] using intervalIntegral.integral_comp_add_left
      (a := (0 : ℝ)) (b := 1) (f := fun t : ℝ => F (t : ℂ)) a
  rw [hshift] at hu
  simpa only [f, vertical, weight, OMA.S_mo_412913.I, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat,
    add_zero, zero_add, zero_sub, sub_eq_add_neg, add_assoc] using hu

private theorem real_gamma_diff {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ Real.Gamma x :=
  (gamma_diff (z := (x : ℂ)) (by simpa using hx)).hasDerivAt.real_of_complex.differentiableAt

private theorem gamma_deriv_ofReal {x : ℝ} (hx : 0 < x) :
    deriv Complex.Gamma (x : ℂ) = ((deriv Real.Gamma x : ℝ) : ℂ) := by
  have hc := (gamma_diff (z := (x : ℂ)) (by simpa using hx)).hasDerivAt.comp_ofReal
  have hr : HasDerivAt (fun t : ℝ => Complex.Gamma (t : ℂ)) ((deriv Real.Gamma x : ℝ) : ℂ) x := by
    simpa only [Complex.Gamma_ofReal] using (real_gamma_diff hx).hasDerivAt.ofReal_comp
  exact hc.unique hr

private noncomputable def realWeight (t : ℝ) : ℝ :=
  Real.sin t ^ 2 / Real.exp (Real.sin t ^ 2)

private noncomputable def realF (x : ℝ) : ℝ :=
  realWeight (Real.Gamma x) * deriv Real.Gamma x

private theorem F_ofReal {x : ℝ} (hx : 0 < x) : F (x : ℂ) = (realF x : ℂ) := by
  rw [F, gamma_deriv_ofReal hx, Complex.Gamma_ofReal]
  push_cast [realF, realWeight]
  ring

private theorem realWeight_continuous : Continuous realWeight :=
  (Real.continuous_sin.pow 2).div (Real.continuous_exp.comp (Real.continuous_sin.pow 2))
    (fun _ => Real.exp_ne_zero _)

private theorem realWeight_le_one (t : ℝ) : realWeight t ≤ 1 := by
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  rw [one_mul]
  linarith [Real.add_one_le_exp (Real.sin t ^ 2)]

private theorem gamma_log_lower {x : ℝ} (hx : 1 < x) :
    Real.log (x - 1) * Real.Gamma x ≤ deriv Real.Gamma x := by
  have hx₀ : 0 < x := by linarith
  have hx₁ : 0 < x - 1 := sub_pos.mpr hx
  have hpos := Real.Gamma_pos_of_pos hx₀
  have hd : HasDerivAt (Real.log ∘ Real.Gamma) (deriv Real.Gamma x / Real.Gamma x) x :=
    (real_gamma_diff hx₀).hasDerivAt.log hpos.ne'
  have hs := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt
    (x := x - 1) (y := x) hx₁ hx₀ (by linarith) hd
  rw [slope_def_field, show x - (x - 1) = 1 by ring, div_one] at hs
  have hrec : Real.Gamma x = (x - 1) * Real.Gamma (x - 1) := by
    simpa only [sub_add_cancel] using Real.Gamma_add_one hx₁.ne'
  have hlog : Real.log (Real.Gamma x) - Real.log (Real.Gamma (x - 1)) = Real.log (x - 1) := by
    rw [hrec, Real.log_mul hx₁.ne' (Real.Gamma_pos_of_pos hx₁).ne', add_sub_cancel_right]
  change Real.log (Real.Gamma x) - Real.log (Real.Gamma (x - 1)) ≤ _ at hs
  rw [hlog] at hs
  exact (le_div_iff₀ hpos).mp hs

private theorem gamma_deriv_nonneg {x : ℝ} (hx : 2 ≤ x) : 0 ≤ deriv Real.Gamma x :=
  (mul_nonneg (Real.log_nonneg (by linarith)) (Real.Gamma_pos_of_pos (by linarith)).le).trans
    (gamma_log_lower (by linarith))

private theorem gamma_continuousOn {a b : ℝ} (ha : 0 < a) :
    ContinuousOn Real.Gamma (Icc a b) :=
  fun _ hx => (real_gamma_diff (ha.trans_le hx.1)).continuousAt.continuousWithinAt

private theorem realF_integral_le {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, realF t) ≤ Real.Gamma b := by
  have hc : ContinuousOn Real.Gamma [[a, b]] := by
    rw [uIcc_of_le hab]
    exact gamma_continuousOn (by linarith)
  have hsub : (∫ t in a..b, realF t) = ∫ u in Real.Gamma a..Real.Gamma b, realWeight u := by
    apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (f' := deriv Real.Gamma) (g := realWeight) hc
    · intro x hx
      rw [min_eq_left hab] at hx
      exact (real_gamma_diff (by linarith [hx.1])).hasDerivAt
    · intro x hx
      rw [min_eq_left hab] at hx
      exact gamma_deriv_nonneg (ha.trans hx.1.le)
  have hG : Real.Gamma a ≤ Real.Gamma b :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn ha (ha.trans hab) hab
  have hmono : (∫ u in Real.Gamma a..Real.Gamma b, realWeight u) ≤
      ∫ u in Real.Gamma a..Real.Gamma b, (1 : ℝ) :=
    intervalIntegral.integral_mono hG (realWeight_continuous.intervalIntegrable _ _)
      intervalIntegrable_const realWeight_le_one
  rw [intervalIntegral.integral_const] at hmono
  rw [hsub]
  exact hmono.trans (by
    simpa using sub_le_self (Real.Gamma b) (Real.Gamma_pos_of_pos (by linarith : 0 < a)).le)

private theorem gamma_hits {L : ℝ} (hL : 2 ≤ L) :
    ∃ b ≥ L, ∃ n : ℕ, Real.Gamma b = Real.pi / 2 + (n : ℝ) * Real.pi := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.Gamma L / Real.pi)
  let c := Real.pi / 2 + (n : ℝ) * Real.pi
  have hlow : Real.Gamma L ≤ c := by
    dsimp [c]
    linarith [(div_lt_iff₀ Real.pi_pos).mp hn, Real.pi_pos]
  obtain ⟨m, hm⟩ := exists_nat_gt (max L c)
  have hLm : L ≤ (m : ℝ) + 1 := by
    linarith [(le_max_left L c).trans_lt hm]
  have hhigh : c ≤ Real.Gamma ((m : ℝ) + 1) := by
    calc
      c ≤ (m : ℝ) := ((le_max_right L c).trans_lt hm).le
      _ ≤ Real.Gamma ((m : ℝ) + 1) := by
        rw [Real.Gamma_nat_eq_factorial]
        exact_mod_cast Nat.self_le_factorial m
  obtain ⟨b, hb, hcb⟩ :=
    intermediate_value_Icc hLm (gamma_continuousOn (by linarith : 0 < L))
      (show c ∈ Icc (Real.Gamma L) (Real.Gamma ((m : ℝ) + 1)) from ⟨hlow, hhigh⟩)
  exact ⟨b, hb.1, n, hcb⟩

private theorem realF_at_peak {b : ℝ} {n : ℕ}
    (hb : Real.Gamma b = Real.pi / 2 + (n : ℝ) * Real.pi) :
    realF b = deriv Real.Gamma b / Real.exp 1 := by
  have hs : Real.sin (Real.Gamma b) ^ 2 = 1 := by
    rw [hb, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one, ← pow_mul,
      Nat.mul_comm n 2, pow_mul]
    norm_num
  simp [realF, realWeight, hs, div_eq_mul_inv, mul_comm]

open OMA.S_mo_412913 in
private theorem no_limit : ¬ Filter.Tendsto OMA.S_mo_412913.I Filter.atTop (nhds (0 : ℂ)) := by
  intro h
  have hshift : Tendsto (fun x : ℝ => x + 1) atTop atTop := by
    apply tendsto_atTop.2
    intro x
    filter_upwards [eventually_ge_atTop x] with y hy
    linarith
  have hd : Tendsto (fun a : ℝ => I (a + 1) - I a) atTop (nhds (0 : ℂ)) := by
    simpa only [Function.comp_def, sub_zero] using (h.comp hshift).sub h
  obtain ⟨A, hA⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hd 1 zero_lt_one)
  let L := max (max (A + 1) 3) (Real.exp (4 * Real.exp 1) + 1)
  have h3 : 3 ≤ L := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨b, hb, n, hn⟩ := gamma_hits (L := L) (by linarith)
  let a := b - 1
  have hab : a + 1 = b := sub_add_cancel b 1
  have ha : 2 ≤ a := by dsimp [a]; linarith [h3.trans hb]
  have hAa : A ≤ a := by
    have hAL : A + 1 ≤ L := (le_max_left _ _).trans (le_max_left _ _)
    dsimp [a]
    linarith [hAL.trans hb]
  have h₀ : Real.exp (4 * Real.exp 1) ≤ b - 1 := by
    have hL₀ : Real.exp (4 * Real.exp 1) + 1 ≤ L := le_max_right _ _
    linarith [hL₀.trans hb]
  have hlog : 4 * Real.exp 1 ≤ Real.log (b - 1) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h₀
  have hab' : a ≤ b := by linarith
  have hb₂ : 2 ≤ b := ha.trans hab'
  have hGa : 0 ≤ realF a := by
    exact mul_nonneg (by unfold realWeight; positivity) (gamma_deriv_nonneg ha)
  have hGb : 1 ≤ Real.Gamma b := by
    simpa only [Real.Gamma_two] using Real.Gamma_strictMonoOn_Ici.monotoneOn
      (Set.mem_Ici.mpr (le_refl (2 : ℝ))) hb₂ hb₂
  have hpeak : 4 * Real.Gamma b ≤ realF b := by
    rw [realF_at_peak hn]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    calc
      4 * Real.Gamma b * Real.exp 1 = (4 * Real.exp 1) * Real.Gamma b := by ring
      _ ≤ Real.log (b - 1) * Real.Gamma b := mul_le_mul_of_nonneg_right hlog (by linarith)
      _ ≤ deriv Real.Gamma b := gamma_log_lower (by linarith)
  have hint := realF_integral_le ha hab'
  have hcast : (∫ t in a..b, F (t : ℂ)) = ((∫ t in a..b, realF t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab']
    intro t ht
    exact F_ofReal (by linarith [ht.1])
  have hstep := finite_abel_plana (a := a) (by linarith)
  rw [hab, F_ofReal (by linarith : 0 < a), F_ofReal (by linarith : 0 < b), hcast,
    ← Complex.ofReal_add, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_sub] at hstep
  have hre : (I b - I a).re = (realF a + realF b) / 2 - ∫ t in a..b, realF t := by
    exact congrArg Complex.re hstep
  have hlarge : 1 ≤ (I b - I a).re := by linarith
  have hsmall := hA a hAa
  rw [hab, dist_zero_right] at hsmall
  exact (not_lt_of_ge (hlarge.trans (Complex.re_le_norm _))) hsmall

end OMA.MO412913

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412913.main) :=
  OMA.MO412913.no_limit
