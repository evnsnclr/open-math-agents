import OMAStatements.S_mo_221196

-- Crux. For every α : ℝ with 1 ≤ α and α < 2, every μ : Measure ℝ
-- with IsProbabilityMeasure μ and (∀ u : ℝ, charFun μ u =
-- Complex.exp (Complex.ofReal (-|u| ^ α))), and every R : ℝ,
-- 0 < μ (Set.Iio R).
-- This supplies negative excursions that can overcome any fixed drift,
-- including when α = 1 and the drift and increments have the same scale.

open Filter MeasureTheory ProbabilityTheory Set OMA.S_mo_221196
open scoped ENNReal NNReal Topology

private theorem stableLaw_leftTail_pos (α : ℝ) (hα : 1 ≤ α) (h₂ : α < 2)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hchar : ∀ u : ℝ, charFun μ u = Complex.exp (Complex.ofReal (-|u| ^ α)))
    (R : ℝ) : 0 < μ (Iio R) := by
  by_contra! hz
  have hzero : μ (Iio R) = 0 := nonpos_iff_eq_zero.mp hz
  let M : ℝ := |R| + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hleft : μ (Iio (-M)) = 0 := by
    apply measure_mono_null (Iio_subset_Iio _ ) hzero
    dsimp [M]
    linarith [neg_abs_le R]
  letI : IsProbabilityMeasure (μ.map (fun x : ℝ ↦ -1 * x)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  have hsymm : μ.map (fun x : ℝ ↦ -1 * x) = μ := by
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_map_mul, hchar, hchar]
    simp
  have hright : μ (Ioi M) = 0 := by
    rw [← hsymm, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    have heq : (fun x : ℝ ↦ -1 * x) ⁻¹' Ioi M = Iio (-M) := by
      ext x
      simp only [mem_preimage, mem_Ioi, neg_mul, one_mul, mem_Iio]
      constructor <;> intro h <;> linarith
    rwa [heq]
  have hbound : ∀ᵐ x ∂μ, |x| ≤ M := by
    change μ {x : ℝ | x < -M} = 0 at hleft
    change μ {x : ℝ | M < x} = 0 at hright
    have hl : ∀ᵐ x ∂μ, -M ≤ x := by simpa [ae_iff, not_le] using hleft
    have hr : ∀ᵐ x ∂μ, x ≤ M := by simpa [ae_iff, not_le] using hright
    filter_upwards [hl, hr] with x hx hy using abs_le.mpr ⟨hx,hy⟩
  have hcos (u : ℝ) : (∫ x, Real.cos (u * x) ∂μ) = Real.exp (-|u| ^ α) := by
    have hi : Integrable (fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) μ := by
      refine (integrable_const (1 : ℝ)).mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, norm_one]
    have h := congrArg Complex.re (hchar u)
    rw [charFun_apply_real] at h
    have hre := integral_re hi
    change (∫ x, (Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)).re ∂μ) =
      (∫ x, Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) ∂μ).re at hre
    simpa only [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_re]
      using hre.trans h
  -- Bounded support forces a quadratic estimate at frequency zero.
  have hquad (u : ℝ) : 1 - Real.exp (-|u| ^ α) ≤ u ^ 2 * M ^ 2 / 2 := by
    have hi : Integrable (fun x : ℝ ↦ Real.cos (u * x)) μ :=
      (integrable_const (1 : ℝ)).mono (by fun_prop)
        (ae_of_all _ fun x ↦ by simpa only [Real.norm_eq_abs, abs_one] using Real.abs_cos_le_one (u * x))
    have hineq : ∀ᵐ x ∂μ, 1 - u ^ 2 * M ^ 2 / 2 ≤ Real.cos (u * x) := by
      filter_upwards [hbound] with x hx
      have hsq : x ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp hx]
      have hm := mul_le_mul_of_nonneg_left hsq (sq_nonneg u)
      exact le_trans (by nlinarith [mul_pow u x 2]) Real.one_sub_sq_div_two_le_cos
    have hi' := integral_mono_ae (integrable_const (1 - u ^ 2 * M ^ 2 / 2)) hi hineq
    simp only [integral_const, probReal_univ, one_smul, hcos] at hi'
    linarith
  have hpower (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1) :
      u ^ (α - 2) ≤ M ^ 2 * Real.exp 1 / 2 := by
    let x := u ^ α
    have hx : 0 ≤ x := Real.rpow_nonneg hu.le _
    have hx' : x ≤ 1 := by
      dsimp [x]
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hu.le hu' (by linarith : 0 ≤ α)
    have hexp : x * Real.exp (-1) ≤ 1 - Real.exp (-x) := by
      have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₁
      have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : -1 ≤ -x)) hx
      linarith
    have h := hexp.trans (by simpa only [abs_of_pos hu, x] using hquad u)
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos 1).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h'
    rw [Real.rpow_sub hu, Real.rpow_two, div_le_iff₀ (sq_pos_of_pos hu)]
    calc
      u ^ α = x := rfl
      _ ≤ (u ^ 2 * M ^ 2 / 2) * Real.exp 1 := h'
      _ = _ := by ring
  have hlarge :
      ∀ᶠ u : ℝ in 𝓝[>] 0, M ^ 2 * Real.exp 1 / 2 < u ^ (α - 2) :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h₂)).eventually_gt_atTop _
  have hsmall : ∀ᶠ u : ℝ in 𝓝[>] 0, u < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hpos : ∀ᶠ u : ℝ in 𝓝[>] 0, 0 < u := self_mem_nhdsWithin
  obtain ⟨u, h₁, h₂, h₃⟩ := (hlarge.and (hsmall.and hpos)).exists
  exact h₁.not_ge (hpower u h₃ h₂.le)

private theorem independent_reverse_increments {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℝ≥0 → Ω → ℝ}
    (hJ : HasIndepIncrements J P) {t : ℕ → ℝ≥0} (ht : Antitone t) :
    iIndepFun (fun n ω ↦ J (t n) ω - J (t (n + 1)) ω) P := by
  classical
  refine iIndepFun_iff_finset.2 fun s ↦ ?_
  obtain rfl | hs := s.eq_empty_or_nonempty
  · exact iIndepFun.of_subsingleton
  · let N := s.max' hs + 1
    -- Reverse the finite list of times to apply independent increments.
    let τ : Fin (N + 1) → ℝ≥0 := fun i ↦ t i.rev
    have hτ : Monotone τ := fun i j hij ↦ ht (Fin.rev_le_rev.mpr hij)
    let g : s → Fin N := fun i ↦ ⟨i.1, Nat.lt_succ_of_le (s.le_max' i.1 i.2)⟩
    have hg : Function.Injective g := fun i j h ↦ Subtype.ext (congrArg Fin.val h)
    have hi := (hJ N τ hτ).precomp (g := Fin.rev ∘ g) (Fin.rev_injective.comp hg)
    simp only [Function.comp_def, τ, Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev] at hi
    exact hi

private theorem sparse_times {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} {J : ℝ≥0 → Ω → ℝ}
    (hJ : IsSymmetricStableLevy P α J) :
    ∃ t : ℕ → ℝ≥0, (∀ n, 0 < t n) ∧ (∀ n, t n ≤ (2⁻¹ : ℝ≥0) ^ n) ∧
      (∀ n, t (n + 1) ≤ t n * 2⁻¹) ∧
      (∀ n, P {ω | (t n : ℝ) < J (t (n + 1)) ω} ≤ (2⁻¹ : ℝ≥0∞) ^ n) := by
  classical
  let r : ℕ → ℝ≥0 := fun k ↦ (2⁻¹ : ℝ≥0) ^ k
  have hr : Tendsto r atTop (𝓝 0) :=
    NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hrpos (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hJr : ∀ᵐ ω ∂P, Tendsto (fun k ↦ J (r k) ω) atTop (𝓝 0) := by
    filter_upwards [hJ.starts_at_zero, hJ.ae_cadlag] with ω hω hc
    have hr' : Tendsto r atTop (𝓝[Set.Ici (0 : ℝ≥0)] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun _ ↦ mem_Ici.mpr zero_le⟩
    simpa only [Function.comp_def, hω] using (hc.1 0).tendsto.comp hr'
  have hm : TendstoInMeasure P (fun k ↦ J (r k)) atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun k ↦ (hJ.measurable_at (r k)).aestronglyMeasurable) hJr
  -- Thin the times so the earlier value exceeds the later time with summable probability.
  have hchoose (n : ℕ) (s : ℝ≥0) (hs : 0 < s) :
      ∃ u : ℝ≥0, 0 < u ∧ u ≤ s * 2⁻¹ ∧
        P {ω | (s : ℝ) < J u ω} ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
    have hevent : ∀ᶠ k in atTop, r k < s * 2⁻¹ :=
      hr.eventually (Iio_mem_nhds (by positivity))
    have hmeasure := tendstoInMeasure_iff_norm.mp hm (s : ℝ) (by exact_mod_cast hs)
    have hhalf : (0 : ℝ≥0∞) < 2⁻¹ := by norm_num
    have hevent' : ∀ᶠ k in atTop, P {ω | (s : ℝ) ≤ ‖J (r k) ω - 0‖} <
        (2⁻¹ : ℝ≥0∞) ^ n := hmeasure.eventually (Iio_mem_nhds (ENNReal.pow_pos hhalf n))
    obtain ⟨k, hk, hk'⟩ := (hevent.and hevent').exists
    exact ⟨r k, hrpos k, hk.le, (measure_mono (fun ω hω ↦ by
      simpa only [Set.mem_setOf_eq, sub_zero, Real.norm_eq_abs] using
        (lt_of_lt_of_le (show (s : ℝ) < J (r k) ω from hω) (le_abs_self _)).le)).trans hk'.le⟩
  let next (n : ℕ) (s : {s : ℝ≥0 // 0 < s}) : {s : ℝ≥0 // 0 < s} :=
    ⟨(hchoose n s.1 s.2).choose, (hchoose n s.1 s.2).choose_spec.1⟩
  let seq : ℕ → {s : ℝ≥0 // 0 < s} := fun n ↦ Nat.rec ⟨1, zero_lt_one⟩ next n
  let t (n : ℕ) : ℝ≥0 := (seq n).1
  have ht (n : ℕ) : t (n + 1) ≤ t n * 2⁻¹ ∧
      P {ω | (t n : ℝ) < J (t (n + 1)) ω} ≤ (2⁻¹ : ℝ≥0∞) ^ n :=
    (hchoose n (seq n).1 (seq n).2).choose_spec.2
  refine ⟨t, fun n ↦ (seq n).2, ?_, fun n ↦ (ht n).1, fun n ↦ (ht n).2⟩
  intro n
  induction n with
  | zero => simp [t, seq]
  | succ n ih =>
    rw [pow_succ]
    exact (ht n).1.trans (mul_le_mul_of_nonneg_right ih (by positivity))

theorem OMA.solution : type_of% @OMA.S_mo_221196.main := by
  intro Ω mΩ P hP b α hα h₂ J hJ
  have hαpos : 0 < α := by linarith
  obtain ⟨t, htpos, htbound, hstep, hsmall⟩ := sparse_times hJ
  have hstep_lt (n : ℕ) : t (n + 1) < t n := by
    refine (hstep n).trans_lt ?_
    conv_rhs => rw [← mul_one (t n)]
    exact mul_lt_mul_of_pos_left (by norm_num) (htpos n)
  have htmono : Antitone t := antitone_nat_of_succ_le (fun n ↦ (hstep_lt n).le)
  have htle (n : ℕ) : t n ≤ 1 := (htmono (Nat.zero_le n)).trans (by simpa using htbound 0)
  let d (n : ℕ) : ℝ := (t n : ℝ) - (t (n + 1) : ℝ)
  have hd (n : ℕ) : 0 < d n := sub_pos.mpr (by exact_mod_cast hstep_lt n)
  have hdle (n : ℕ) : d n ≤ 1 := by
    have h₁ : (t n : ℝ) ≤ 1 := by exact_mod_cast htle n
    have h₂ : (0 : ℝ) ≤ t (n + 1) := NNReal.coe_nonneg _
    dsimp [d]
    linarith
  let a (n : ℕ) : ℝ := d n ^ (1 / α)
  have ha (n : ℕ) : 0 < a n := Real.rpow_pos_of_pos (hd n) _
  have hd_a (n : ℕ) : d n ≤ a n :=
    Real.self_le_rpow_of_le_one (hd n).le (hdle n) ((div_le_one hαpos).mpr hα)
  have hta (n : ℕ) : (t n : ℝ) / 2 ≤ a n := by
    have hs := hstep n
    have hs' : (t (n + 1) : ℝ) ≤ (t n : ℝ) * 2⁻¹ := by exact_mod_cast hs
    apply le_trans _ (hd_a n)
    dsimp [d]
    linarith
  let D (n : ℕ) (ω : Ω) := J (t n) ω - J (t (n + 1)) ω
  have hD (n : ℕ) : Measurable (D n) :=
    (hJ.measurable_at _).sub (hJ.measurable_at _)
  let Y (n : ℕ) (ω : Ω) := (a n)⁻¹ * D n ω
  have hY (n : ℕ) : Measurable (Y n) := (hD n).const_mul _
  let μ : Measure ℝ := P.map (fun ω ↦ J 1 ω - J 0 ω)
  have hμm : Measurable (fun ω ↦ J 1 ω - J 0 ω) :=
    (hJ.measurable_at 1).sub (hJ.measurable_at 0)
  letI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hμm.aemeasurable
  have hμ (u : ℝ) : charFun μ u = Complex.exp (Complex.ofReal (-|u| ^ α)) := by
    simpa [μ] using hJ.increment_charFun 0 1 zero_le u
  have hlaw (n : ℕ) : P.map (Y n) = μ := by
    letI : IsProbabilityMeasure (P.map (Y n)) := Measure.isProbabilityMeasure_map (hY n).aemeasurable
    apply Measure.ext_of_charFun
    funext u
    change charFun (P.map (fun ω ↦ (a n)⁻¹ * D n ω)) u = charFun μ u
    rw [charFun_map_mul_comp (hD n).aemeasurable, hμ]
    change charFun (P.map (fun ω ↦ J (t n) ω - J (t (n + 1)) ω)) ((a n)⁻¹ * u) = _
    rw [hJ.increment_charFun _ _ (hstep_lt n).le, abs_mul, abs_inv, abs_of_pos (ha n),
      Real.mul_rpow (inv_nonneg.mpr (ha n).le) (abs_nonneg u)]
    change Complex.exp (Complex.ofReal (-d n * (((a n)⁻¹) ^ α * |u| ^ α))) = _
    have hpow : ((a n)⁻¹) ^ α = (d n)⁻¹ := by
      have hscale : a n ^ α = d n := by
        dsimp [a]
        rw [← Real.rpow_mul (hd n).le, div_mul_cancel₀ _ hαpos.ne', Real.rpow_one]
      rw [← Real.rpow_neg_eq_inv_rpow, Real.rpow_neg (ha n).le, hscale]
    rw [hpow]
    congr 2
    field_simp [(hd n).ne']
  -- The same normalized cutoff compensates for the drift at every sampled time.
  let q : ℝ := -(2 * (|b| + 1))
  let E : ℕ → Set Ω := fun n ↦ Y n ⁻¹' Iio q
  have hE (n : ℕ) : MeasurableSet (E n) := (hY n) measurableSet_Iio
  have hp : 0 < μ (Iio q) := stableLaw_leftTail_pos α hα h₂ μ hμ q
  have hmE (n : ℕ) : P (E n) = μ (Iio q) := by
    rw [← hlaw n, Measure.map_apply (hY n) measurableSet_Iio]
  have hiY : iIndepFun Y P :=
    (independent_reverse_increments hJ.independent_increments htmono).comp
      (fun (n : ℕ) (x : ℝ) ↦ (a n)⁻¹ * x) (fun _ ↦ by fun_prop)
  have hiE : iIndepSet E P :=
    (iIndepSet_iff_meas_biInter hE).mpr fun s ↦
      hiY.measure_inter_preimage_eq_mul s (fun _ _ ↦ measurableSet_Iio)
  have hsumE : (∑' n, P (E n)) = ⊤ := by
    simp_rw [hmE]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hp.ne'
  have hfreq : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, ω ∈ E n := by
    have hfull : P (limsup E atTop) = P univ := by
      rw [measure_univ]
      exact measure_limsup_eq_one hE hiE hsumE
    have hmem : ∀ᵐ ω ∂P, ω ∈ limsup E atTop :=
      (ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hE).nullMeasurableSet).mpr hfull
    filter_upwards [hmem] with ω hω using mem_limsup_iff_frequently_mem.mp hω
  have hsumSmall : (∑' n, P {ω | (t n : ℝ) < J (t (n + 1)) ω}) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; simp)
      (ENNReal.tsum_le_tsum hsmall)
  have hevent := ae_eventually_notMem hsumSmall
  have htz : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num))
      (fun _ ↦ zero_le) htbound
  have ht0 : Tendsto (fun n ↦ (t n : ℝ≥0∞)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_coe.tendsto 0).comp htz
  filter_upwards [hfreq, hevent] with ω hωfreq hωevent
  have hneg : ∃ᶠ n in atTop, b * (t n : ℝ) + J (t n) ω < 0 := by
    refine (hωfreq.and_eventually hωevent).mono ?_
    rintro n ⟨hn, hn'⟩
    have hnD : D n ω < a n * q := (inv_mul_lt_iff₀ (ha n)).mp hn
    have hnegD : D n ω < -(|b| + 1) * (t n : ℝ) := hnD.trans_le (by
      dsimp [q]
      nlinarith [mul_le_mul_of_nonneg_left (hta n) (show 0 ≤ |b| + 1 by positivity)])
    have hb := mul_le_mul_of_nonneg_right (le_abs_self b) (NNReal.coe_nonneg (t n))
    have hJsmall : J (t (n + 1)) ω ≤ (t n : ℝ) := le_of_not_gt hn'
    dsimp [D] at hnegD
    linarith
  by_contra hne
  have hε : 0 < firstNegativeTime (fun t ω ↦ b * (t : ℝ) + J t ω) ω := pos_iff_ne_zero.mpr hne
  obtain ⟨n, hn, htn⟩ := (hneg.and_eventually (ht0.eventually (Iio_mem_nhds hε))).exists
  have hinf : firstNegativeTime (fun t ω ↦ b * (t : ℝ) + J t ω) ω ≤ (t n : ℝ≥0∞) :=
    sInf_le ⟨t n, ⟨htpos n, hn⟩, rfl⟩
  exact (not_lt_of_ge hinf) htn
