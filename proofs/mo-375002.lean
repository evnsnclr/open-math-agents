import OMAStatements.S_mo_375002

-- Crux: ∀ x y : ℝ, 1 < x → x < y →
--   OMA.S_mo_375002.logIntegral x < OMA.S_mo_375002.logIntegral y.

open Filter
open scoped Topology

open OMA.S_mo_375002 (cutoffs logIntegral margin)

private theorem logarithmicSeries_summable {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : ℕ => t ^ (k + 1) / ((k + 1 : ℕ) * (k + 1).factorial : ℝ)) := by
  have hs : Summable (fun k : ℕ => t ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
    (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial t)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hs
  have hk : (1 : ℝ) ≤ (↑(k + 1) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
  rw [mul_comm (↑(k + 1) : ℝ), ← div_div]
  exact div_le_self (by positivity) hk

private theorem logIntegral_lt {x y : ℝ} (hx : 1 < x) (hxy : x < y) :
    logIntegral x < logIntegral y := by
  have hxlog : 0 < Real.log x := Real.log_pos hx
  have hylog : 0 < Real.log y := Real.log_pos (hx.trans hxy)
  have hlog := Real.log_lt_log (by linarith : 0 < x) hxy
  have hloglog := Real.log_lt_log hxlog hlog
  have hs := (logarithmicSeries_summable hxlog.le).tsum_le_tsum
    (fun k => div_le_div_of_nonneg_right (pow_le_pow_left₀ hxlog.le hlog.le (k + 1))
      (by positivity)) (logarithmicSeries_summable hylog.le)
  unfold logIntegral
  exact add_lt_add_of_lt_of_le (add_lt_add_right hloglog _) hs

private theorem exists_nonzero_error_below_exp {r : ℝ} (hr : r < Real.exp 1) :
    ∃ x : ℝ, r < x ∧ 1 < x ∧ x < Real.exp 1 ∧
      0 < |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x| := by
  have hmax : max r 2 < Real.exp 1 := max_lt hr Real.exp_one_gt_two
  obtain ⟨u, hmu, hue⟩ := exists_between hmax
  obtain ⟨v, huv, hve⟩ := exists_between hue
  have hru : r < u := (le_max_left _ _).trans_lt hmu
  have hu₂ : 2 < u := (le_max_right _ _).trans_lt hmu
  have hv₂ : 2 < v := hu₂.trans huv
  have floor_two (x : ℝ) (hx : 2 < x) (hxe : x < Real.exp 1) : ⌊x⌋₊ = 2 := by
    apply (Nat.floor_eq_iff (by linarith : 0 ≤ x)).2
    constructor
    · simpa using hx.le
    · norm_num
      exact hxe.trans Real.exp_one_lt_three
  have hfloor : ⌊u⌋₊ = ⌊v⌋₊ := (floor_two u hu₂ hue).trans (floor_two v hv₂ hve).symm
  by_cases hu : (Nat.primeCounting ⌊u⌋₊ : ℝ) - logIntegral u = 0
  · refine ⟨v, hru.trans huv, by linarith, hve, abs_pos.mpr ?_⟩
    rw [← hfloor]
    intro hv
    have hli := logIntegral_lt (by linarith : 1 < u) huv
    linarith
  · exact ⟨u, hru, by linarith, hue, abs_pos.mpr hu⟩

private theorem eventually_mem_cutoffs {B y : ℝ} (hB : B ∈ cutoffs 1)
    (hey : Real.exp 1 < y) : ∀ᶠ n : ℕ in atTop, y ∈ cutoffs n := by
  have hy : 1 < y := (by linarith [Real.exp_one_gt_two] : 1 < Real.exp 1).trans hey
  have hy₀ : 0 < y := by linarith
  have hlog : 1 < Real.log y := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hey
  have hsqrt : 0 < Real.sqrt y := Real.sqrt_pos.2 hy₀
  have hden : 0 < 8 * Real.pi := by positivity
  let C : ℝ := max (logIntegral B) ((Nat.primeCounting ⌊B⌋₊ : ℝ) - logIntegral y)
  have hgrowth := (tendsto_pow_atTop_atTop_of_one_lt hlog).eventually_gt_atTop
    (C * (8 * Real.pi) / Real.sqrt y)
  filter_upwards [eventually_gt_atTop (0 : ℕ), hgrowth] with n hn hnLarge
  refine ⟨hy, fun x hyx => sub_pos.mpr ?_⟩
  have hlogyx := Real.log_le_log hy₀ hyx
  by_cases hBx : B ≤ x
  -- The exponent-one cutoff already controls the tail.
  · have htail : 0 < margin 1 x := hB.2 x hBx
    refine (sub_pos.mp htail).trans_le (div_le_div_of_nonneg_right ?_ hden.le)
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg x)
    simpa only [pow_one] using
      pow_le_pow_right₀ (hlog.le.trans hlogyx) (show 1 ≤ n from hn)
  -- On the bounded interval, use monotonicity of both terms in the error.
  · have hxB : x < B := lt_of_not_ge hBx
    have hli₁ : logIntegral y ≤ logIntegral x := by
      rcases hyx.lt_or_eq with h | rfl
      · exact (logIntegral_lt hy h).le
      · exact le_rfl
    have hli₂ : logIntegral x ≤ logIntegral B := (logIntegral_lt (hy.trans_le hyx) hxB).le
    have hp₁ : (0 : ℝ) ≤ Nat.primeCounting ⌊x⌋₊ := by positivity
    have hp₂ : (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ Nat.primeCounting ⌊B⌋₊ := by
      exact_mod_cast Nat.monotone_primeCounting (Nat.floor_mono hxB.le)
    have hC₁ : logIntegral B ≤ C := le_max_left _ _
    have hC₂ : (Nat.primeCounting ⌊B⌋₊ : ℝ) - logIntegral y ≤ C := le_max_right _ _
    have herror : |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x| ≤ C := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · linarith only [hC₁, hli₂, hp₁]
      · linarith only [hC₂, hli₁, hp₂]
    have hbig : C * (8 * Real.pi) < Real.sqrt y * Real.log y ^ n := by
      rw [mul_comm (Real.sqrt y)]
      exact (div_lt_iff₀ hsqrt).mp hnLarge
    have hproduct : Real.sqrt y * Real.log y ^ n ≤ Real.sqrt x * Real.log x ^ n :=
      mul_le_mul (Real.sqrt_le_sqrt hyx) (pow_le_pow_left₀ (Real.log_nonneg hy.le) hlogyx n)
        (pow_nonneg (Real.log_nonneg hy.le) n) (Real.sqrt_nonneg x)
    exact herror.trans_lt ((lt_div_iff₀ hden).2 (hbig.trans_le hproduct))

theorem OMA.solution : type_of% @OMA.S_mo_375002.main := by
  intro a ha
  obtain ⟨B, hB, _, _⟩ := (ha 1 Nat.one_pos).exists_between (lt_add_one (a 1))
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    obtain ⟨x, hrx, hx, hxe, herr⟩ := exists_nonzero_error_below_exp hr
    have hlog : Real.log x < 1 := by
      simpa only [Real.log_exp] using Real.log_lt_log (by linarith : 0 < x) hxe
    have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.2 (by linarith)
    have hden : 0 < 8 * Real.pi := by positivity
    let E : ℝ := |(Nat.primeCounting ⌊x⌋₊ : ℝ) - logIntegral x|
    have hE : 0 < E := herr
    have hsmall : ∀ᶠ n : ℕ in atTop, Real.log x ^ n < E * (8 * Real.pi) / Real.sqrt x :=
      (tendsto_order.1 (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.log_nonneg hx.le) hlog)).2
        _ (by positivity)
    filter_upwards [eventually_gt_atTop (0 : ℕ), hsmall] with n hn hnSmall
    have hneg : margin n x < 0 := by
      apply sub_neg.mpr
      apply (div_lt_iff₀ hden).2
      rw [mul_comm (Real.sqrt x)]
      exact (lt_div_iff₀ hsqrt).mp hnSmall
    apply hrx.trans_le
    refine (ha n hn).2 ?_
    intro z hz
    by_contra! hzx
    exact (not_lt_of_ge hneg.le) (hz.2 x hzx.le)
  · intro r hr
    obtain ⟨y, hey, hyr⟩ := exists_between hr
    filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_mem_cutoffs hB hey] with n hn hy
    exact ((ha n hn).1 hy).trans_lt hyr
