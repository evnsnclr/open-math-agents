import OMAStatements.S_mo_488320

-- Crux: ∀ (a r : ℝ), 0 < r →
--   (∫ t in Set.Icc a (a + r),
--     |Real.log (1 + |t|) - Real.log (1 + |a| + r)|) ≤ 6 * r.

open MeasureTheory Set Filter
open scoped NNReal ZeroAtInfty Topology ENNReal
open OMA.S_mo_488320

private noncomputable def profile (t : ℝ) : ℝ := Real.log (1 + |t|)

private theorem continuous_profile : Continuous profile := by
  unfold profile
  apply (continuous_const.add continuous_abs).log
  intro t
  exact ne_of_gt (by linarith [abs_nonneg t] : 0 < 1 + |t|)

private theorem interval_measure (a b : ℝ) (hab : a ≤ b) :
    (volume : Measure ℝ).real (Icc a b) = b - a := by
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem log_profile_bound (a r : ℝ) (hr : 0 < r) :
    (∫ t in Icc a (a + r), |profile t - Real.log (1 + |a| + r)|) ≤ 6 * r := by
  let c := Real.log (1 + |a| + r)
  change (∫ t in Icc a (a + r), |profile t - c|) ≤ 6 * r
  have hdist (t : ℝ) (ht : t ∈ Icc a (a + r)) : |t - a| ≤ r := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    linarith [ht.2]
  have hleft (t : ℝ) (ht : t ∈ Icc a (a + r)) : |t| ≤ |a| + r := by
    calc
      |t| = |(t - a) + a| := by rw [sub_add_cancel]
      _ ≤ |(t - a)| + |a| := abs_add_le _ _
      _ ≤ |a| + r := by linarith [hdist t ht]
  have hright (t : ℝ) (ht : t ∈ Icc a (a + r)) : |a| ≤ |t| + r := by
    calc
      |a| = |t + (-(t - a))| := by congr 1; ring
      _ ≤ |t| + |-(t - a)| := abs_add_le _ _
      _ ≤ |t| + r := by rw [abs_neg]; gcongr; exact hdist t ht
  have habs (t : ℝ) (ht : t ∈ Icc a (a + r)) :
      |profile t - c| = c - profile t := by
    rw [abs_of_nonpos]
    · ring
    · apply sub_nonpos.mpr
      exact Real.log_le_log (by positivity) (by linarith [hleft t ht])
  have hi : IntegrableOn (fun t => |profile t - c|) (Icc a (a + r)) :=
    (continuous_profile.sub continuous_const).abs.continuousOn.integrableOn_compact isCompact_Icc
  by_cases hfar : 2 * r ≤ 1 + |a|
  · calc
      (∫ t in Icc a (a + r), |profile t - c|) ≤ ∫ _ in Icc a (a + r), (2 : ℝ) := by
        apply setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Icc
        intro t ht
        rw [habs t ht]
        have hlog : c ≤ Real.log (3 * (1 + |t|)) :=
          Real.log_le_log (by positivity) (by linarith [hright t ht])
        rw [Real.log_mul (by norm_num) (by positivity)] at hlog
        have hlog3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
        unfold profile
        linarith
      _ ≤ 6 * r := by
        rw [setIntegral_const, interval_measure a (a + r) (by linarith)]
        change (a + r - a) * 2 ≤ 6 * r
        linarith
  · let R := 3 * r
    have hR : 0 < R := by dsimp [R]; positivity
    have hsize : 1 + |a| + r ≤ R := by dsimp [R]; linarith
    have hsub : Icc a (a + r) ⊆ Icc (-R) R := by
      intro t ht
      exact abs_le.mp ((hleft t ht).trans (by linarith))
    let H := fun t : ℝ => Real.log R - Real.log t
    have hInt : IntervalIntegrable Real.log volume (-R) R := intervalIntegral.intervalIntegrable_log'
    have hH : IntegrableOn H (Icc (-R) R) := by
      rw [integrableOn_Icc_iff_integrableOn_Ioc]
      exact (intervalIntegrable_const.sub hInt).1
    calc
      (∫ t in Icc a (a + r), |profile t - c|) ≤ ∫ t in Icc a (a + r), H t := by
        apply setIntegral_mono_on_ae hi (hH.mono_set hsub) measurableSet_Icc
        filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht0 ht
        rw [habs t ht]
        have hc : c ≤ Real.log R := Real.log_le_log (by positivity) hsize
        have htlog : Real.log t ≤ profile t := by
          rw [← Real.log_abs]
          exact Real.log_le_log (abs_pos.mpr ht0) (by linarith)
        dsimp [H]
        linarith
      _ ≤ ∫ t in Icc (-R) R, H t := by
        apply setIntegral_mono_set hH _ (Filter.Eventually.of_forall hsub)
        rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht0 ht
        change 0 ≤ Real.log R - Real.log t
        rw [sub_nonneg, ← Real.log_abs t]
        exact Real.log_le_log (abs_pos.mpr ht0) (abs_le.mpr ht)
      _ = 6 * r := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
        dsimp [H]
        rw [intervalIntegral.integral_sub intervalIntegrable_const hInt,
          intervalIntegral.integral_const, integral_log, Real.log_neg_eq_log]
        change (R - -R) * Real.log R - (R * Real.log R - -R * Real.log R - R + -R) = 6 * r
        dsimp [R]
        ring

private theorem rectangle_measure (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    (volume : Measure (ℝ × ℝ)).real (Icc a b ×ˢ Icc c d) = (b - a) * (d - c) := by
  change ((volume : Measure ℝ).prod volume).real _ = _
  rw [measureReal_prod_prod, interval_measure a b hab, interval_measure c d hcd]

private theorem integral_rectangle_fst (v : ℝ → ℝ) (a b c d : ℝ) (hcd : c ≤ d) :
    (∫ z in Icc a b ×ˢ Icc c d, v z.1) = (∫ t in Icc a b, v t) * (d - c) := by
  change (∫ z, v z.1 ∂((volume : Measure ℝ).prod volume).restrict
      (Icc a b ×ˢ Icc c d)) = _
  rw [← Measure.prod_restrict]
  simpa only [mul_one, setIntegral_const, interval_measure c d hcd, smul_eq_mul] using
    (integral_prod_mul (μ := (volume : Measure ℝ).restrict (Icc a b))
      (ν := (volume : Measure ℝ).restrict (Icc c d)) v (fun _ => (1 : ℝ)))

private noncomputable def input (z : ℝ × ℝ) : ℝ := profile z.1

private theorem input_bmo : IsBMO input := by
  have hf : Continuous input := continuous_profile.comp continuous_fst
  refine ⟨hf.locallyIntegrable, 12, ?_⟩
  intro x y r hr
  let S := square x y r
  let m := squareMean input x y r
  let c := Real.log (1 + |x| + r)
  let D := ∫ z in S, |input z - c|
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hvol : (volume : Measure (ℝ × ℝ)).real S = r ^ 2 := by
    dsimp [S, square]
    rw [rectangle_measure _ _ _ _ (by linarith) (by linarith)]
    ring
  have hD : D ≤ 6 * r ^ 2 := by
    dsimp [D, S, square, input]
    rw [integral_rectangle_fst (fun t => |profile t - c|) _ _ _ _ (by linarith),
      add_sub_cancel_left]
    exact (mul_le_mul_of_nonneg_right (log_profile_bound x r hr) hr.le).trans_eq (by ring)
  have hmc : r ^ 2 * |m - c| ≤ D := by
    have he : (∫ z in S, input z - c) = r ^ 2 * (m - c) := by
      rw [integral_sub (hf.continuousOn.integrableOn_compact hS)
        (integrableOn_const hS.measure_ne_top), setIntegral_const, hvol, smul_eq_mul]
      change (∫ z in S, input z) - r ^ 2 * c =
        r ^ 2 * ((∫ z in S, input z) / r ^ 2 - c)
      field_simp
    have hn := norm_integral_le_integral_norm (μ := volume.restrict S) (fun z => input z - c)
    simpa only [Real.norm_eq_abs, he, abs_mul, abs_of_nonneg (sq_nonneg r), D] using hn
  have hDInt : IntegrableOn (fun z => |input z - c|) S :=
    (hf.sub continuous_const).abs.continuousOn.integrableOn_compact hS
  have hConst : IntegrableOn (fun _ => |m - c|) S := integrableOn_const hS.measure_ne_top
  change (∫ z in S, |input z - m|) / r ^ 2 ≤ 12
  apply (div_le_iff₀ (by positivity : 0 < r ^ 2)).mpr
  calc
    (∫ z in S, |input z - m|) ≤ ∫ z in S, (|input z - c| + |m - c|) := by
      apply setIntegral_mono_on
        ((hf.sub continuous_const).abs.continuousOn.integrableOn_compact hS)
        (hDInt.add hConst) hS.measurableSet
      intro z _
      change |input z - m| ≤ |input z - c| + |m - c|
      calc
        |input z - m| = |(input z - c) + -(m - c)| := by congr 1; ring
        _ ≤ _ := by simpa only [abs_neg] using abs_add_le (input z - c) (-(m - c))
    _ = D + r ^ 2 * |m - c| := by
      rw [integral_add hDInt hConst, setIntegral_const, hvol, smul_eq_mul]
    _ ≤ 12 * r ^ 2 := by linarith

private noncomputable def cutoff (t : ℝ) : ℝ := max 0 (min 1 (2 - |t|))

private theorem continuous_cutoff : Continuous cutoff := by
  unfold cutoff
  exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private theorem cutoff_zero {t : ℝ} (ht : 2 ≤ |t|) : cutoff t = 0 := by
  exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr ht))

private theorem cutoff_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : cutoff t = 1 := by
  unfold cutoff
  rw [abs_of_nonneg ht.1, min_eq_left (by linarith [ht.2]), max_eq_right (by norm_num)]

private noncomputable def bump : C₀(ℝ, ℝ) where
  toFun := cutoff
  continuous_toFun := continuous_cutoff
  zero_at_infty' := by
    have h : cutoff =ᶠ[cocompact ℝ] (fun _ => 0) := by
      filter_upwards [isCompact_Icc (a := (-2 : ℝ)) (b := 2) |>.compl_mem_cocompact] with t ht
      exact cutoff_zero (le_of_not_ge fun h => ht (abs_le.mp h))
    exact tendsto_const_nhds.congr' h.symm

private theorem norm_bump : ‖bump‖ ≤ 1 := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  apply (BoundedContinuousFunction.norm_le (by norm_num)).mpr
  intro t
  change ‖cutoff t‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
  exact max_le (by norm_num) (min_le_left _ _)

private noncomputable def unitMeasure : Measure ℝ := volume.restrict (Icc 0 1)

private instance unitProbability : IsProbabilityMeasure unitMeasure := by
  constructor
  simp [unitMeasure, Real.volume_Icc]

private theorem unit_memLp (u : localLp 2) : MemLp u.val 2 unitMeasure := by
  simpa [unitMeasure] using (u.property 0 1)

private theorem unit_integrable (u : localLp 2) : Integrable u.val unitMeasure :=
  (unit_memLp u).integrable (by norm_num)

private noncomputable def average : localLp 2 →ₗ[ℝ] ℝ where
  toFun u := ∫ t, u.val t ∂unitMeasure
  map_add' u v := by
    change (∫ t, u.val t + v.val t ∂unitMeasure) =
      (∫ t, u.val t ∂unitMeasure) + ∫ t, v.val t ∂unitMeasure
    exact integral_add (unit_integrable u) (unit_integrable v)
  map_smul' a u := by
    change (∫ t, a * u.val t ∂unitMeasure) = a * (∫ t, u.val t ∂unitMeasure)
    exact integral_const_mul a u.val

private noncomputable def rankOne : localLp 2 →ₗ[ℝ] C₀(ℝ, ℝ) :=
  average.smulRight bump

private theorem rankOne_bounded : LocallyLpBounded rankOne := by
  refine ⟨0, 1, 1, by norm_num, by norm_num, ?_⟩
  intro u
  change ‖average u • bump‖ ≤ 1 * lpNorm u.val ((2 : ℝ≥0) : ℝ≥0∞) unitMeasure
  rw [one_mul, ENNReal.coe_two, norm_smul]
  calc
    ‖average u‖ * ‖bump‖ ≤ ‖average u‖ :=
      mul_le_of_le_one_right (norm_nonneg _) norm_bump
    _ ≤ lpNorm u.val 2 unitMeasure := by
      change ‖∫ t, u.val t ∂unitMeasure‖ ≤ lpNorm u.val 2 unitMeasure
      have hu := unit_memLp u
      have h := eLpNorm_le_eLpNorm_of_exponent_le (p := 1) (q := 2)
        (by norm_num) hu.aestronglyMeasurable
      apply (norm_integral_le_integral_norm (μ := unitMeasure) u.val).trans
      rw [← lpNorm_one_eq_integral_norm hu.aestronglyMeasurable,
        ← toReal_eLpNorm hu.aestronglyMeasurable, ← toReal_eLpNorm hu.aestronglyMeasurable]
      exact ENNReal.toReal_mono hu.eLpNorm_ne_top h

private noncomputable def output (z : ℝ × ℝ) : ℝ := profile z.1 * cutoff z.2

private theorem tensor_eq_output : tensorApply rankOne input = output := by
  classical
  funext z
  have hsec : (fun y => input (z.1, y)) ∈ localLp (2 : ℝ≥0) := by
    intro a b
    change MemLp (fun _ : ℝ => profile z.1) ((2 : ℝ≥0) : ℝ≥0∞)
      ((volume : Measure ℝ).restrict (Icc a b))
    exact memLp_const _
  unfold tensorApply
  rw [dif_pos hsec]
  change (∫ _ : ℝ, profile z.1 ∂unitMeasure) * cutoff z.2 = output z
  simp [output]

private theorem output_lower_bound (a : ℝ) (ha : 0 ≤ a) :
    profile a / 8 ≤
      (∫ z in square a 0 4, |output z - squareMean output a 0 4|) / 4 ^ 2 := by
  let m := squareMean output a 0 4
  let S := square a 0 4
  let osc := fun z => |output z - m|
  have ho : Continuous osc :=
    (((continuous_profile.comp continuous_fst).mul
      (continuous_cutoff.comp continuous_snd)).sub continuous_const).abs
  have hi : IntegrableOn osc S :=
    ho.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have lower (b : ℝ) (hb : 0 ≤ b) (hb' : b + 1 ≤ 4)
      (hpoint : ∀ z ∈ Icc a (a + 4) ×ˢ Icc b (b + 1), profile a / 2 ≤ osc z) :
      2 * profile a ≤ ∫ z in S, osc z := by
    let R := Icc a (a + 4) ×ˢ Icc b (b + 1)
    have hsub : R ⊆ S := by
      intro z hz
      exact ⟨hz.1, by constructor <;> linarith [hz.2.1, hz.2.2]⟩
    have hR : IsCompact R := isCompact_Icc.prod isCompact_Icc
    calc
      2 * profile a = ∫ _ in R, profile a / 2 := by
        rw [setIntegral_const, smul_eq_mul]
        dsimp [R]
        rw [rectangle_measure _ _ _ _ (by linarith) (by linarith)]
        ring
      _ ≤ ∫ z in R, osc z :=
        setIntegral_mono_on (integrableOn_const hR.measure_ne_top) (hi.mono_set hsub)
          hR.measurableSet hpoint
      _ ≤ ∫ z in S, osc z :=
        setIntegral_mono_set hi (Filter.Eventually.of_forall fun z => abs_nonneg _)
          (Filter.Eventually.of_forall hsub)
  have hlog (x : ℝ) (hx : a ≤ x) : profile a ≤ profile x := by
    unfold profile
    rw [abs_of_nonneg ha, abs_of_nonneg (ha.trans hx)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hIntegral : 2 * profile a ≤ ∫ z in S, osc z := by
    by_cases hm : m ≤ profile a / 2
    · apply lower 0 (by norm_num) (by norm_num)
      intro z hz
      have hy : cutoff z.2 = 1 := cutoff_one (by simpa using hz.2)
      have hx : profile a ≤ profile z.1 := hlog _ hz.1.1
      dsimp [osc, output]
      rw [hy, mul_one]
      linarith [le_abs_self (profile z.1 - m)]
    · apply lower 2 (by norm_num) (by norm_num)
      intro z hz
      have hy : cutoff z.2 = 0 := cutoff_zero (hz.2.1.trans (le_abs_self _))
      dsimp [osc, output]
      rw [hy, mul_zero]
      linarith [neg_le_abs (0 - m)]
  change profile a / 8 ≤ (∫ z in S, osc z) / 4 ^ 2
  linarith

private theorem output_not_bmo : ¬ IsBMO output := by
  rintro ⟨_, C, hC⟩
  let a := Real.exp (8 * C + 1)
  have ha : 0 < a := Real.exp_pos _
  have hlog : 8 * C + 1 ≤ profile a := by
    unfold profile
    rw [abs_of_nonneg ha.le, ← Real.log_exp (8 * C + 1)]
    exact Real.log_le_log ha (by linarith)
  have h := (output_lower_bound a ha.le).trans (hC a 0 4 (by norm_num))
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488320.main) := by
  intro h
  apply output_not_bmo
  exact tensor_eq_output ▸ h 2 (by norm_num) rankOne rankOne_bounded input input_bmo
