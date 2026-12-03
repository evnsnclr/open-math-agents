import OMAStatements.S_mo_284613

/- Crux (the uniform finite-block cancellation).
For every natural number m there are two sequences a,b : ℕ → ℂ such that,
for every natural number k < 2^m, each of a(k), b(k) is 1 or -1, and for
every complex number z with ‖z‖ = 1,
  ‖∑ k < 2^m, a(k) * z^k‖² + ‖∑ k < 2^m, b(k) * z^k‖² = 2 * 2^m.
The full two-polynomial identity is invariant under concatenating the
coefficient blocks as (a,b) and (a,-b).
-/

open MeasureTheory Set Filter Finset
open scoped FourierTransform Convolution ENNReal NNReal BigOperators
open scoped SchwartzMap

namespace MO284613

noncomputable section

private def phase (t : ℝ) : ℂ := Real.fourierChar (-t)

private theorem phase_add (s t : ℝ) : phase (s + t) = phase s * phase t := by
  simp [phase, AddChar.map_add_eq_mul, mul_comm]

private theorem phase_nat (k : ℕ) (t : ℝ) : phase ((k : ℝ) * t) = phase t ^ k := by
  unfold phase
  rw [← Circle.coe_pow, ← AddChar.map_nsmul_eq_pow]
  congr 2
  simp [nsmul_eq_mul]

private theorem phase_norm (t : ℝ) : ‖phase t‖ = 1 := Circle.norm_coe _

private theorem phase_exp (t : ℝ) :
    phase t = Complex.exp ((↑(-2 * Real.pi * t) : ℂ) * Complex.I) := by
  rw [phase, Real.fourierChar_apply]
  congr 2
  ring

private theorem phase_continuous : Continuous phase := by
  simp only [funext phase_exp]
  fun_prop

private theorem fourier_phase (f : ℝ → ℂ) (x : ℝ) :
    𝓕 f x = ∫ u, phase (u * x) * f u := by
  simp [Real.fourier_real_eq, phase, Circle.smul_def]

private theorem integrable_phase_mul {f : ℝ → ℂ} (hf : Integrable f) (x : ℝ) :
    Integrable (fun u => phase (u * x) * f u) := by
  apply hf.mono ((phase_continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable.mul hf.1)
  exact Eventually.of_forall fun u => by simp [phase_norm]

private def affinePull (a d : ℝ) (f : ℝ → ℂ) (u : ℝ) : ℂ := f ((u - a) / d)

private theorem fourier_affinePull (a d : ℝ) (hd : 0 < d) (f : ℝ → ℂ) (x : ℝ) :
    𝓕 (affinePull a d f) x = (d : ℂ) * phase (a * x) * 𝓕 f (d * x) := by
  let h : ℝ → ℂ := fun u => phase (u * x) * f ((u - a) / d)
  have hchange : (∫ v : ℝ, h (d * v + a)) = (d⁻¹ : ℝ) • ∫ u, h u := by
    rw [Measure.integral_comp_mul_left (fun v => h (v + a)), abs_of_pos (inv_pos.mpr hd)]
    rw [integral_add_right_eq_self]
  have hval (v : ℝ) : h (d * v + a) = phase (a * x) * (phase (v * (d * x)) * f v) := by
    dsimp [h]
    rw [show (d * v + a - a) / d = v by rw [add_sub_cancel_right]; field_simp]
    rw [show (d * v + a) * x = a * x + v * (d * x) by ring, phase_add, mul_assoc]
  rw [fourier_phase, fourier_phase]
  change (∫ u, h u) = (d : ℂ) * phase (a * x) * _
  calc
    _ = (d : ℝ) • ∫ v : ℝ, h (d * v + a) := by
      rw [hchange, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    _ = _ := by
      simp only [hval, integral_const_mul, Complex.real_smul, mul_assoc]

private theorem fourier_affinePull_norm (a d : ℝ) (hd : 0 < d) (f : ℝ → ℂ)
    (q : ℝ≥0∞) :
    eLpNorm (𝓕 (affinePull a d f)) q volume =
      (ENNReal.ofReal d * (ENNReal.ofReal d⁻¹) ^ (1 / q.toReal)) *
        eLpNorm (𝓕 f) q volume := by
  have he : eLpNorm (𝓕 (affinePull a d f)) q volume =
      eLpNorm ((d : ℂ) • (fun x => 𝓕 f (d * x))) q volume := by
    apply eLpNorm_congr_norm_ae
    exact Eventually.of_forall fun x => by
      simp [fourier_affinePull a d hd, phase_norm]
  have hem : MeasurableEmbedding (fun x : ℝ => d * x) :=
    (Homeomorph.mulLeft₀ d hd.ne').measurableEmbedding
  rw [he, eLpNorm_const_smul]
  change ‖(d : ℂ)‖ₑ * eLpNorm ((𝓕 f) ∘ (fun x : ℝ => d * x)) q volume = _
  rw [← hem.eLpNorm_map_measure, Real.map_volume_mul_left hd.ne',
    abs_of_pos (inv_pos.mpr hd),
    eLpNorm_smul_measure_of_ne_zero (by positivity : ENNReal.ofReal d⁻¹ ≠ 0)]
  simp only [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, mul_assoc,
    ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul]

private def interval (a d : ℝ) : Set ℝ := Ioc a (a + d / 2)

private def intervalFn (a d : ℝ) : ℝ → ℂ := (interval a d).indicator (fun _ => 1)

private theorem intervalFn_affine (a d : ℝ) (hd : 0 < d) :
    intervalFn a d = affinePull a d (intervalFn 0 1) := by
  funext u
  have h : (u - a) / d ∈ interval 0 1 ↔ u ∈ interval a d := by
    simp only [interval, Set.mem_Ioc, zero_add, lt_div_iff₀ hd, div_le_iff₀ hd]
    constructor <;> intro ⟨hl, hr⟩ <;> constructor <;> linarith
  by_cases hu : u ∈ interval a d <;> simp [intervalFn, affinePull, hu, h]

private theorem intervalFn_integrable (a d : ℝ) : Integrable (intervalFn a d) := by
  rw [intervalFn, interval, integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem fourier_cont {f : ℝ → ℂ} (hf : Integrable f) : Continuous (𝓕 f) := by
  exact
    (VectorFourier.fourierIntegral_continuous (e := Real.fourierChar) (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hf)

private theorem intervalFourier_decay (x : ℝ) (hx : x ≠ 0) :
    ‖𝓕 (intervalFn 0 1) x‖ ≤ |x|⁻¹ := by
  let c : ℂ := (↑(-2 * Real.pi * x) : ℂ) * Complex.I
  have hc : ‖c‖ = 2 * Real.pi * |x| := by
    simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hc₀ : c ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hc]
    positivity
  have he (u : ℝ) : phase (u * x) = Complex.exp (c * u) := by
    rw [phase_exp]
    congr 1
    push_cast
    dsimp [c]
    push_cast
    ring
  rw [fourier_phase, show (fun u => phase (u * x) * intervalFn 0 1 u) =
      (interval 0 1).indicator (fun u => phase (u * x)) by
        funext u
        by_cases hu : u ∈ interval 0 1 <;> simp [intervalFn, hu]]
  rw [interval, integral_indicator measurableSet_Ioc]
  simp only [zero_add]
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp_rw [he, integral_exp_mul_complex hc₀, norm_div, hc]
  have hunit (u : ℝ) : ‖Complex.exp (c * u)‖ = 1 := by rw [← he, phase_norm]
  have hnum : ‖Complex.exp (c * ((1 / 2 : ℝ) : ℂ)) - Complex.exp (c * (0 : ℝ))‖ ≤ 2 := by
    simpa only [hunit, one_add_one_eq_two] using norm_sub_le (Complex.exp (c * ((1 / 2 : ℝ) : ℂ)))
      (Complex.exp (c * (0 : ℝ)))
  have habs : 0 < |x| := abs_pos.mpr hx
  rw [div_le_iff₀ (by positivity)]
  apply hnum.trans
  rw [show |x|⁻¹ * (2 * Real.pi * |x|) = 2 * Real.pi by field_simp]
  linarith [Real.pi_gt_three]

private theorem intervalFourier_le_one (x : ℝ) : ‖𝓕 (intervalFn 0 1) x‖ ≤ 1 := by
  have he : (fun u => ‖phase (u * x) * intervalFn 0 1 u‖) =
      (Ioc (0 : ℝ) (1 / 2)).indicator (fun _ => (1 : ℝ)) := by
    funext u
    simp only [intervalFn, interval, zero_add]
    by_cases hu : u ∈ Ioc (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem hu]
      simp [phase_norm]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu]
      simp
  rw [fourier_phase]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [he, integral_indicator measurableSet_Ioc]
  norm_num [measureReal_def, Real.volume_Ioc]

private theorem intervalFourier_memLp (q : ℝ≥0∞) (hq : 1 < q) (hqt : q < ∞) :
    MemLp (𝓕 (intervalFn 0 1)) q volume := by
  have hr : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqt.ne).mpr hq
  have hcont := fourier_cont (intervalFn_integrable 0 1)
  rw [← integrable_norm_rpow_iff hcont.aestronglyMeasurable (by positivity) hqt.ne]
  have hdom : Integrable (fun x : ℝ => (1 + ‖x‖) ^ (-q.toReal)) volume :=
    integrable_one_add_norm (by simpa using hr)
  have hnonneg : 0 ≤ q.toReal := ENNReal.toReal_nonneg
  apply (hdom.const_mul ((2 : ℝ) ^ q.toReal)).mono'
    ((hcont.norm.rpow_const (fun _ => Or.inr hnonneg)).aestronglyMeasurable)
  filter_upwards with x
  have hb : ‖𝓕 (intervalFn 0 1) x‖ ≤ 2 / (1 + |x|) := by
    by_cases hx : |x| ≤ 1
    · exact (intervalFourier_le_one x).trans (by rw [le_div_iff₀ (by positivity)]; linarith)
    · have hx' : 1 < |x| := lt_of_not_ge hx
      have hne : x ≠ 0 := by intro he; simp [he] at hx'; linarith
      apply (intervalFourier_decay x hne).trans
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  refine (Real.rpow_le_rpow (norm_nonneg _) hb (by linarith)).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.norm_eq_abs,
    Real.rpow_neg (by positivity), div_eq_mul_inv]

private def signs : ℕ → ℕ → ℂ × ℂ
  | 0, _ => (1, 1)
  | m + 1, k =>
    if k < 2 ^ m then ((signs m k).1, (signs m k).1)
    else ((signs m (k - 2 ^ m)).2, -(signs m (k - 2 ^ m)).2)

private theorem signs_values (m k : ℕ) :
    ((signs m k).1 = 1 ∨ (signs m k).1 = -1) ∧
    ((signs m k).2 = 1 ∨ (signs m k).2 = -1) := by
  induction m generalizing k with
  | zero => simp [signs]
  | succ m ih =>
    by_cases hk : k < 2 ^ m
    · simpa [signs, hk] using And.intro (ih k).1 (ih k).1
    · have h := (ih (k - 2 ^ m)).2
      rcases h with h | h <;> simp [signs, hk, h]

private def poly (m : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (2 ^ m), c k * z ^ k

private theorem poly_split (m : ℕ) (z : ℂ) (a b : ℕ → ℂ) :
    poly (m + 1) (fun k => if k < 2 ^ m then a k else b (k - 2 ^ m)) z =
      poly m a z + z ^ (2 ^ m) * poly m b z := by
  unfold poly
  rw [pow_succ, mul_two, Finset.sum_range_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    simp only [if_pos (Finset.mem_range.mp hk)]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hn : ¬ 2 ^ m + k < 2 ^ m := by omega
    simp only [if_neg hn, Nat.add_sub_cancel_left, pow_add]
    ring

private theorem poly_energy (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    Complex.normSq (poly m (fun k => (signs m k).1) z) +
      Complex.normSq (poly m (fun k => (signs m k).2) z) = 2 * (2 : ℝ) ^ m := by
  induction m with
  | zero => norm_num [poly, signs]
  | succ m ih =>
    have h₁ : poly (m + 1) (fun k => (signs (m + 1) k).1) z =
        poly m (fun k => (signs m k).1) z + z ^ (2 ^ m) * poly m (fun k => (signs m k).2) z := by
      simpa only [signs, apply_ite, Prod.fst] using
        poly_split m z (fun k => (signs m k).1) (fun k => (signs m k).2)
    have h₂ : poly (m + 1) (fun k => (signs (m + 1) k).2) z =
        poly m (fun k => (signs m k).1) z - z ^ (2 ^ m) * poly m (fun k => (signs m k).2) z := by
      have h := poly_split m z (fun k => (signs m k).1) (fun k => -(signs m k).2)
      simpa only [signs, apply_ite, Prod.snd, poly, neg_mul, Finset.sum_neg_distrib,
        mul_neg, sub_eq_add_neg] using h
    rw [h₁, h₂, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul]
    have hz' : Complex.normSq (z ^ (2 ^ m : ℕ)) = 1 := by
      simp [Complex.normSq_eq_norm_sq, norm_pow, hz]
    rw [hz', one_mul, pow_succ]
    linarith

private theorem poly_signed_bound (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖poly m (fun k => (signs m k).1) z‖ ≤ Real.sqrt (2 * (2 : ℝ) ^ m) := by
  have h := poly_energy m z hz
  have hn := Complex.normSq_nonneg (poly m (fun k => (signs m k).2) z)
  rw [Real.le_sqrt (norm_nonneg _) (by positivity), ← Complex.normSq_eq_norm_sq]
  linarith

private def width (m : ℕ) : ℝ := (1 / 2) ^ ((m + 2) ^ 2 : ℕ)

private theorem width_pos (m : ℕ) : 0 < width m := by
  unfold width
  positivity

private theorem width_bound (m : ℕ) : width m * (2 : ℝ) ^ m ≤ 1 / 2 := by
  have he : m + 1 ≤ (m + 2) ^ 2 := by nlinarith
  calc
    _ ≤ ((1 / 2 : ℝ) ^ (m + 1)) * 2 ^ m := by
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).2 he) (by positivity)
    _ = _ := by rw [pow_succ, mul_comm (_ ^ m) _, mul_assoc, ← mul_pow]; norm_num

private abbrev Index := Σ m : ℕ, Fin (2 ^ m)

private def start (i : Index) : ℝ := i.1 + width i.1 * (i.2.val : ℝ)

private def band (i : Index) : Set ℝ := interval (start i) (width i.1)

private theorem band_hull (i : Index) : band i ⊆ Ioc (i.1 : ℝ) (i.1 + 1) := by
  intro u hu
  obtain ⟨hl, hr⟩ := hu
  have hd := width_pos i.1
  have hk : (i.2.val : ℝ) + 1 ≤ (2 : ℝ) ^ i.1 := by exact_mod_cast i.2.isLt
  have h := mul_le_mul_of_nonneg_left hk hd.le
  have hb := width_bound i.1
  change start i < u at hl
  change u ≤ start i + width i.1 / 2 at hr
  unfold start at hl hr
  have hnon : 0 ≤ width i.1 * (i.2.val : ℝ) := by positivity
  exact ⟨by linarith, by linarith⟩

private theorem band_disjoint : Pairwise (fun i j => Disjoint (band i) (band j)) := by
  have hlt {i j : Index} (h : i.1 < j.1) : Disjoint (band i) (band j) := by
    have hcast : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast h
    exact (Set.Ioc_disjoint_Ioc_of_le hcast).mono (band_hull i) (band_hull j)
  intro i j hij
  rcases lt_trichotomy i.1 j.1 with h | h | h
  · exact hlt h
  · obtain ⟨m, k⟩ := i
    obtain ⟨n, l⟩ := j
    change m = n at h
    subst n
    have hkl : k ≠ l := by rintro rfl; exact hij rfl
    have hordered (k l : Fin (2 ^ m)) (h : k < l) :
        Disjoint (band ⟨m, k⟩) (band ⟨m, l⟩) := by
      have hc : (k.val : ℝ) + 1 ≤ l.val := by exact_mod_cast h
      have hd := width_pos m
      have hm := mul_le_mul_of_nonneg_left hc hd.le
      apply Set.Ioc_disjoint_Ioc_of_le
      change (m : ℝ) + width m * (k.val : ℝ) + width m / 2 ≤
        (m : ℝ) + width m * (l.val : ℝ)
      linarith
    rcases lt_or_gt_of_ne hkl with h | h
    · exact hordered k l h
    · exact (hordered l k h).symm
  · exact (hlt h).symm

private def chosen (i : Index) : Set ℝ :=
  if (signs i.1 i.2.val).1 = 1 then band i else ∅

private theorem chosen_subset (i : Index) : chosen i ⊆ band i := by
  unfold chosen
  split <;> simp

private theorem chosen_measurable (i : Index) : MeasurableSet (chosen i) := by
  unfold chosen
  split
  · exact measurableSet_Ioc
  · exact MeasurableSet.empty

private def A : Set ℝ := ⋃ i, chosen i

private theorem A_measurable : MeasurableSet A := MeasurableSet.iUnion chosen_measurable

private theorem width_summable (r : ℝ) (hr : 0 < r) :
    (∑' m : ℕ, (2 : ℝ≥0∞) ^ m * ENNReal.ofReal (width m ^ r)) < ∞ := by
  obtain ⟨M, hM⟩ := exists_nat_ge (2 / r)
  have hMr : 2 ≤ M * r := (div_le_iff₀ hr).mp hM
  let g : ℕ → ℝ≥0∞ := fun m => 2 ^ m * ENNReal.ofReal (width m ^ r)
  have htail (m : ℕ) (hm : M ≤ m) : g m ≤ (2⁻¹ : ℝ≥0∞) ^ m := by
    have hmr : 2 ≤ m * r := hMr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hr.le)
    have he : (↑((m + 2) ^ 2 : ℕ) : ℝ) * r ≥ ↑(m + m : ℕ) := by
      push_cast
      have h₁ := mul_le_mul_of_nonneg_left hmr (Nat.cast_nonneg (α := ℝ) m)
      have h₂ := mul_le_mul_of_nonneg_right
        (show (m : ℝ) * m ≤ (m + 2) ^ 2 by nlinarith [Nat.cast_nonneg (α := ℝ) m]) hr.le
      nlinarith
    have hp : width m ^ r ≤ (1 / 2 : ℝ) ^ (m + m) := by
      rw [width, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) he
    change (2 : ℝ≥0∞) ^ m * ENNReal.ofReal (width m ^ r) ≤ _
    calc
      _ ≤ (2 : ℝ≥0∞) ^ m * ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + m)) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hp) _
      _ = _ := by
        rw [ENNReal.ofReal_pow (by norm_num),
          show ENNReal.ofReal (1 / 2 : ℝ) = 2⁻¹ by
            rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
            norm_num,
          pow_add, ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0)
            (by norm_num), one_pow, one_mul]
  change (∑' m, g m) < ∞
  calc
    _ ≤ ∑' m : ℕ, ((↑(Finset.range M) : Set ℕ).indicator g m + (2⁻¹ : ℝ≥0∞) ^ m) := by
      apply ENNReal.tsum_le_tsum
      intro m
      by_cases hm : m < M
      · rw [Set.indicator_of_mem (show m ∈ (↑(Finset.range M) : Set ℕ) by simpa)]
        exact le_self_add
      · rw [Set.indicator_of_notMem (show m ∉ (↑(Finset.range M) : Set ℕ) by
          simpa only [Finset.mem_coe, Finset.mem_range] using hm), zero_add]
        exact htail m (Nat.le_of_not_gt hm)
    _ < ∞ := by
      rw [ENNReal.tsum_add, ← sum_eq_tsum_indicator, ENNReal.tsum_geometric_two,
        ENNReal.add_lt_top, ENNReal.sum_lt_top]
      exact ⟨fun m _ => ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, by norm_num⟩

private theorem A_volume : volume A < ∞ := by
  rw [A, measure_iUnion
    (fun i j hij => (band_disjoint hij).mono (chosen_subset i) (chosen_subset j))
    chosen_measurable, ENNReal.tsum_sigma']
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun m => ?_) (width_summable 1 (by norm_num))
  calc
    _ ≤ ∑' _ : Fin (2 ^ m), ENNReal.ofReal (width m) := by
      apply ENNReal.tsum_le_tsum
      intro k
      refine (measure_mono (chosen_subset ⟨m, k⟩)).trans ?_
      rw [band, interval, Real.volume_Ioc, add_sub_cancel_left]
      exact ENNReal.ofReal_le_ofReal (by linarith [width_pos m])
    _ = _ := by simp [tsum_fintype, nsmul_eq_mul]

private def characteristic (s : Set ℝ) : ℝ → ℂ := s.indicator (fun _ => 1)

private theorem A_integrable : Integrable (characteristic A) := by
  rw [characteristic, integrable_indicator_iff A_measurable]
  exact integrableOn_const A_volume.ne

private theorem fourier_characteristic (s : Set ℝ) (hs : MeasurableSet s) (x : ℝ) :
    𝓕 (characteristic s) x = ∫ u in s, phase (u * x) := by
  rw [fourier_phase, ← integral_indicator hs]
  congr 1
  funext u
  by_cases hu : u ∈ s <;> simp [characteristic, hu]

private theorem A_fourier_tsum (x : ℝ) :
    𝓕 (characteristic A) x = ∑' i, 𝓕 (characteristic (chosen i)) x := by
  rw [fourier_characteristic A A_measurable]
  simp_rw [fourier_characteristic _ (chosen_measurable _)]
  apply integral_iUnion chosen_measurable
    (fun i j hij => (band_disjoint hij).mono (chosen_subset i) (chosen_subset j))
  apply (integrable_indicator_iff A_measurable).mp
  have he : A.indicator (fun u => phase (u * x)) =
      fun u => phase (u * x) * characteristic A u := by
    funext u
    by_cases hu : u ∈ A <;> simp [characteristic, hu]
  rw [he]
  exact integrable_phase_mul A_integrable x

private theorem dilation_factor (d : ℝ) (hd : 0 < d) (s : ℝ) :
    ENNReal.ofReal d * (ENNReal.ofReal d⁻¹) ^ s = ENNReal.ofReal (d ^ (1 - s)) := by
  rw [ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hd), ← ENNReal.ofReal_mul hd.le,
    Real.inv_rpow hd.le, Real.rpow_sub hd, Real.rpow_one, div_eq_mul_inv]

private theorem chosen_norm (q : ℝ≥0∞) (i : Index) :
    eLpNorm (𝓕 (characteristic (chosen i))) q volume ≤
      ENNReal.ofReal (width i.1 ^ (1 - 1 / q.toReal)) *
        eLpNorm (𝓕 (intervalFn 0 1)) q volume := by
  unfold chosen
  split
  · change eLpNorm (𝓕 (intervalFn (start i) (width i.1))) q volume ≤ _
    rw [intervalFn_affine _ _ (width_pos _), fourier_affinePull_norm _ _ (width_pos _),
      dilation_factor _ (width_pos _)]
  · have hz : 𝓕 (characteristic ∅) = (0 : ℝ → ℂ) := by
      funext x
      simp [fourier_phase, characteristic]
    rw [hz, eLpNorm_zero]
    exact zero_le

private theorem A_fourier_memLp (q : ℝ≥0∞) (hq : 1 < q) (hqt : q < ∞) :
    MemLp (𝓕 (characteristic A)) q volume := by
  have hb := intervalFourier_memLp q hq hqt
  have hpiece (i : Index) : MemLp (𝓕 (characteristic (chosen i))) q volume := by
    have hi : Integrable (characteristic (chosen i)) := by
      rw [characteristic, integrable_indicator_iff (chosen_measurable i)]
      exact integrableOn_const (ne_top_of_le_ne_top A_volume.ne
        (measure_mono (subset_iUnion chosen i)))
    exact ⟨(fourier_cont hi).aestronglyMeasurable, (chosen_norm q i).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hb.2)⟩
  letI : Fact (1 ≤ q) := ⟨hq.le⟩
  let f : Index → Lp ℂ q volume := fun i => (hpiece i).toLp _
  have hf (i : Index) : f i =ᵐ[volume] 𝓕 (characteristic (chosen i)) :=
    (hpiece i).coeFn_toLp
  have hs : ∑' i, ‖f i‖ₑ ≠ ∞ := by
    apply ne_of_lt
    have hr : 1 < q.toReal := by
      simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqt.ne).mpr hq
    have hr' : 0 < 1 - 1 / q.toReal := by
      rw [sub_pos, div_lt_one (by positivity)]
      exact hr
    calc
      _ ≤ ∑' i : Index, (ENNReal.ofReal (width i.1 ^ (1 - 1 / q.toReal)) *
          eLpNorm (𝓕 (intervalFn 0 1)) q volume) := by
        apply ENNReal.tsum_le_tsum
        intro i
        rw [Lp.enorm_def, eLpNorm_congr_ae (hf i)]
        exact chosen_norm q i
      _ < ∞ := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_sigma']
        simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact ENNReal.mul_lt_top (width_summable _ hr') hb.2
  apply MemLp.ae_eq ?_ (Lp.memLp (∑' i, f i))
  filter_upwards [Lp.coeFn_tsum hs, ae_all_iff.mpr hf] with x hx hx'
  rw [hx, A_fourier_tsum]
  exact tsum_congr hx'

private theorem integrable_affinePull {f : ℝ → ℂ} (hf : Integrable f)
    {a d : ℝ} (hd : 0 < d) : Integrable (affinePull a d f) := by
  have h := (hf.comp_mul_left' (inv_ne_zero hd.ne')).comp_add_right (-a)
  convert h using 1
  funext u
  simp [affinePull, div_eq_mul_inv, sub_eq_add_neg, mul_comm]

private theorem fourier_pairing {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 g x := by
  have hflip : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    ext
    simp
  have hs := VectorFourier.integral_bilin_fourierIntegral_eq_flip (L := innerₗ ℝ)
    (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar continuous_inner hf hg
  rw [hflip] at hs
  exact hs

private theorem fourier_projection {f b : ℝ → ℂ} (hf : Integrable f) (hb : Integrable b)
    (hbc : Continuous b) (hfb : Integrable (𝓕 b)) :
    (𝓕 b ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] 𝓕 f) =
      𝓕 (fun u => b u * f u) := by
  funext x
  let h : ℝ → ℂ := fun u => phase (u * x) * f u
  have hh (y : ℝ) : 𝓕 h (-y) = 𝓕 f (x - y) := by
    rw [fourier_phase, fourier_phase]
    congr 1
    funext u
    change phase (u * -y) * (phase (u * x) * f u) = _
    rw [← mul_assoc, ← phase_add]
    congr 2
    ring
  have hneg : Integrable (fun y : ℝ => 𝓕 b (-y)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hfb
  have hinv : 𝓕 (fun y : ℝ => 𝓕 b (-y)) = b := by
    rw [← Real.fourierInv_eq_fourier_comp_neg, hbc.fourierInv_fourier_eq hb hfb]
  change (∫ y, 𝓕 b y * 𝓕 f (x - y)) = _
  calc
    _ = ∫ y, 𝓕 h y * 𝓕 b (-y) := by
      rw [← integral_neg_eq_self (fun y : ℝ => 𝓕 b y * 𝓕 f (x - y)) volume]
      simp only [← hh, neg_neg, mul_comm]
    _ = ∫ u, h u * b u := by
      rw [fourier_pairing (integrable_phase_mul hf x) hneg, hinv]
    _ = _ := by
      rw [fourier_phase]
      congr 1
      funext u
      dsimp [h]
      ring

private def bump : ContDiffBump (1 / 4 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private def baseMap : 𝓢(ℝ, ℂ) :=
  (HasCompactSupport.comp_left bump.hasCompactSupport Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

private def base : ℝ → ℂ := baseMap

private theorem base_integrable : Integrable base := baseMap.integrable

private theorem base_continuous : Continuous base := baseMap.continuous

private theorem fourier_base_integrable : Integrable (𝓕 base) := by
  simpa only [base, ← SchwartzMap.fourier_coe] using (𝓕 baseMap).integrable

private theorem fourier_base_memLp : MemLp (𝓕 base) 4 volume := by
  simpa only [base, ← SchwartzMap.fourier_coe] using (𝓕 baseMap).memLp 4 volume

private theorem base_support {u : ℝ} (hu : base u ≠ 0) : u ∈ interval 0 1 := by
  have hm : u ∈ Function.support bump := by
    intro h
    apply hu
    change (bump u : ℂ) = 0
    simp [h]
  rw [bump.support_eq, Metric.mem_ball, Real.dist_eq] at hm
  change |u - 1 / 4| < 1 / 4 at hm
  obtain ⟨hl, hr⟩ := abs_lt.mp hm
  change 0 < u ∧ u ≤ 0 + 1 / 2
  constructor <;> linarith

private theorem fourier_base_pos : 0 < ‖𝓕 base 0‖ := by
  have hb : bump (1 / 4 : ℝ) = 1 := bump.one_of_mem_closedBall
    (Metric.mem_closedBall_self bump.rIn_pos.le)
  have h := integral_pos_of_integrable_nonneg_nonzero (μ := volume) bump.continuous
    (bump.continuous.integrable_of_hasCompactSupport bump.hasCompactSupport)
    bump.nonneg' (by rw [hb]; norm_num)
  have hp : phase 0 = 1 := by simp [phase_exp]
  rw [fourier_phase]
  simp only [mul_zero, hp, one_mul]
  change 0 < ‖∫ x, (bump x : ℂ)‖
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
  exact h

private def freq (m : ℕ) (c : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑ k ∈ range (2 ^ m), c k * affinePull (k : ℝ) 1 base u

private theorem freq_integrable (m : ℕ) (c : ℕ → ℂ) : Integrable (freq m c) := by
  apply integrable_finsetSum
  intro k hk
  exact (integrable_affinePull base_integrable zero_lt_one).const_mul _

private theorem freq_continuous (m : ℕ) (c : ℕ → ℂ) : Continuous (freq m c) := by
  apply continuous_finsetSum
  intro k hk
  exact continuous_const.mul (base_continuous.comp (by fun_prop))

private theorem fourier_freq (m : ℕ) (c : ℕ → ℂ) (x : ℝ) :
    𝓕 (freq m c) x = poly m c (phase x) * 𝓕 base x := by
  rw [fourier_phase]
  simp only [freq, Finset.mul_sum]
  rw [integral_finsetSum]
  · simp only [poly, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [show (fun u => phase (u * x) * (c k * affinePull (k : ℝ) 1 base u)) =
        fun u => c k * (phase (u * x) * affinePull (k : ℝ) 1 base u) by ext u; ring,
      integral_const_mul, ← fourier_phase, fourier_affinePull _ _ zero_lt_one]
    simp [phase_nat, mul_assoc]
  · intro k hk
    exact integrable_phase_mul ((integrable_affinePull base_integrable zero_lt_one).const_mul (c k)) x

private theorem poly_bound (m : ℕ) (c : ℕ → ℂ) (z : ℂ) (hz : ‖z‖ = 1)
    (hc : ∀ k, ‖c k‖ ≤ 1) : ‖poly m c z‖ ≤ (2 : ℝ) ^ m := by
  unfold poly
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (2 ^ m), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa [norm_pow, hz] using hc k
    _ = _ := by simp

private theorem freq_fourier_le (m : ℕ) (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) (x : ℝ) :
    ‖𝓕 (freq m c) x‖ ≤ (2 : ℝ) ^ m * ‖𝓕 base x‖ := by
  rw [fourier_freq, norm_mul]
  exact mul_le_mul_of_nonneg_right (poly_bound m c _ (phase_norm x) hc) (norm_nonneg _)

private theorem freq_fourier_integrable (m : ℕ) (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) :
    Integrable (𝓕 (freq m c)) := by
  apply (fourier_base_integrable.norm.const_mul ((2 : ℝ) ^ m)).mono'
    (fourier_cont (freq_integrable m c)).aestronglyMeasurable
  exact Eventually.of_forall (freq_fourier_le m c hc)

private theorem freq_fourier_memLp (m : ℕ) (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) :
    MemLp (𝓕 (freq m c)) 4 volume := by
  apply (fourier_base_memLp.norm.const_mul ((2 : ℝ) ^ m)).mono'
    (fourier_cont (freq_integrable m c)).aestronglyMeasurable
  exact Eventually.of_forall (freq_fourier_le m c hc)

private theorem affine_fourier_integrable {f : ℝ → ℂ} (hf : Integrable f)
    (hF : Integrable (𝓕 f)) {a d : ℝ} (hd : 0 < d) :
    Integrable (𝓕 (affinePull a d f)) := by
  have h := (hF.comp_mul_left' hd.ne').norm.const_mul d
  apply h.mono' (fourier_cont (integrable_affinePull hf hd)).aestronglyMeasurable
  exact Eventually.of_forall fun x => by simp [fourier_affinePull a d hd, phase_norm, abs_of_pos hd]

private def signed (m : ℕ) : ℕ → ℂ := fun k => (signs m k).1

private theorem signed_norm (m k : ℕ) : ‖signed m k‖ ≤ 1 := by
  rcases (signs_values m k).1 with h | h <;> simp [signed, h]

private def test (m : ℕ) (c : ℕ → ℂ) : ℝ → ℂ :=
  affinePull (m : ℝ) (width m) (freq m c)

private theorem test_continuous (m : ℕ) (c : ℕ → ℂ) : Continuous (test m c) :=
  (freq_continuous m c).comp (by fun_prop)

private theorem test_fourier_memLp (m : ℕ) (c : ℕ → ℂ) (hc : ∀ k, ‖c k‖ ≤ 1) :
    MemLp (𝓕 (test m c)) 4 volume := by
  have hd := width_pos m
  refine ⟨(fourier_cont (integrable_affinePull (freq_integrable m c) hd)).aestronglyMeasurable, ?_⟩
  rw [test, fourier_affinePull_norm _ _ hd, dilation_factor _ hd]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (freq_fourier_memLp m c hc).2

private theorem chosen_iff {i : Index} {u : ℝ} (hu : u ∈ band i) :
    u ∈ A ↔ signed i.1 i.2.val = 1 := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    have hji : j = i := by
      by_contra hne
      exact Set.disjoint_left.mp (band_disjoint hne) (chosen_subset j hj) hu
    subst j
    by_contra hn
    change (signs i.1 i.2.val).1 ≠ 1 at hn
    rw [chosen, if_neg hn] at hj
    exact hj
  · intro h
    change (signs i.1 i.2.val).1 = 1 at h
    exact Set.mem_iUnion.mpr ⟨i, by rwa [chosen, if_pos h]⟩

private theorem test_projection (m : ℕ) (u : ℝ) :
    (2 * characteristic A u - 1) * test m (signed m) u = test m (fun _ => 1) u := by
  simp only [test, affinePull, freq, div_one, Finset.mul_sum, one_mul]
  apply Finset.sum_congr rfl
  intro k hk
  let t : ℝ := (u - m) / width m - k
  change (2 * characteristic A u - 1) * (signed m k * base t) = base t
  by_cases ht : base t = 0
  · simp [ht]
  · let i : Index := ⟨m, ⟨k, Finset.mem_range.mp hk⟩⟩
    have hd := width_pos m
    have h : u ∈ band i := by
      have hts := base_support ht
      change 0 < (u - m) / width m - k ∧
        (u - m) / width m - k ≤ 0 + 1 / 2 at hts
      simp only [zero_add, sub_pos, sub_le_iff_le_add] at hts
      change (m : ℝ) + width m * k < u ∧ u ≤ (m : ℝ) + width m * k + width m / 2
      constructor
      · have hh := (lt_div_iff₀ hd).mp hts.1
        linarith
      · have hh := (div_le_iff₀ hd).mp hts.2
        linarith
    have he : u ∈ A ↔ signed m k = 1 := chosen_iff h
    rcases (signs_values m k).1 with hp | hn
    · change signed m k = 1 at hp
      norm_num [characteristic, he.mpr hp, hp]
    · change signed m k = -1 at hn
      have hnot : u ∉ A := by intro ha; have := he.mp ha; rw [hn] at this; norm_num at this
      simp [characteristic, hnot, hn]

private theorem signed_upper (m : ℕ) :
    eLpNorm (𝓕 (freq m (signed m))) 4 volume ≤
      ENNReal.ofReal (Real.sqrt (2 * (2 : ℝ) ^ m)) * eLpNorm (𝓕 base) 4 volume := by
  let a := Real.sqrt (2 * (2 : ℝ) ^ m)
  calc
    _ ≤ eLpNorm ((a : ℂ) • 𝓕 base) 4 volume := by
      apply eLpNorm_mono
      intro x
      rw [fourier_freq, norm_mul]
      change ‖poly m (signed m) (phase x)‖ * ‖𝓕 base x‖ ≤ ‖(a : ℂ) * 𝓕 base x‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (poly_signed_bound m _ (phase_norm _)) (norm_nonneg _)
    _ = _ := by
      rw [eLpNorm_const_smul]
      simp [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), a]

private theorem unsigned_lower :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ,
      ENNReal.ofReal (K * ((2 : ℝ) ^ m) ^ 3) ≤
        eLpNorm (𝓕 (freq m (fun _ => 1))) 4 volume ^ 4 := by
  let α := ‖𝓕 base 0‖ / 2
  have hα : 0 < α := half_pos fourier_base_pos
  let s : Set ℝ := {x | α < ‖𝓕 base x‖ ∧ (1 / 2 : ℝ) < (phase x).re}
  have hs : IsOpen s := by
    exact (isOpen_lt continuous_const (fourier_cont base_integrable).norm).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp phase_continuous))
  have hzero : (0 : ℝ) ∈ s := by
    change α < ‖𝓕 base 0‖ ∧ (1 / 2 : ℝ) < (phase 0).re
    constructor
    · dsimp [α]
      linarith [fourier_base_pos]
    · norm_num [phase_exp]
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hzero)
  refine ⟨(α / 2) ^ 4 * (ρ / 2), by positivity, ?_⟩
  intro m
  let N : ℝ := (2 : ℝ) ^ m
  have hN : 0 < N := by dsimp [N]; positivity
  have hN₁ : 1 ≤ N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
  let S := Ioc (0 : ℝ) ((ρ / 2) / N)
  have hs' {x : ℝ} (hx : x ∈ S) : x ∈ s := by
    apply hρs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
    have hh := (le_div_iff₀ hN).mp hx.2
    nlinarith [mul_le_mul_of_nonneg_left hN₁ hx.1.le]
  have hpoly {x : ℝ} (hx : x ∈ S) :
      N / 2 ≤ ‖poly m (fun _ => 1) (phase x)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp only [poly, one_mul, Complex.re_sum]
    calc
      _ = ∑ _ ∈ range (2 ^ m), (1 / 2 : ℝ) := by simp [N, div_eq_mul_inv]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← phase_nat]
        have hk' : (k : ℝ) ≤ N := by
          dsimp [N]
          exact_mod_cast (Finset.mem_range.mp hk).le
        have hn : 0 ≤ (k : ℝ) * x := mul_nonneg (by positivity) hx.1.le
        have hm : (k : ℝ) * x ≤ ρ / 2 :=
          (mul_le_mul_of_nonneg_right hk' hx.1.le).trans
          (by simpa only [mul_comm] using (le_div_iff₀ hN).mp hx.2)
        have hball : (k : ℝ) * x ∈ Metric.ball 0 ρ := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hn]
          linarith
        exact (hρs hball).2.le
  have hlow : eLpNorm (S.indicator (fun _ => α * (N / 2))) 4 volume ≤
      eLpNorm (𝓕 (freq m (fun _ => 1))) 4 volume := by
    apply eLpNorm_mono
    intro x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        fourier_freq, norm_mul]
      simpa only [mul_comm α] using
        mul_le_mul (hpoly hx) (hs' hx).1.le hα.le (norm_nonneg _)
    · simp [hx]
  have hpow := pow_le_pow_left₀ zero_le hlow (4 : ℕ)
  refine le_trans ?_ hpow
  rw [eLpNorm_indicator_const (by exact measurableSet_Ioc) (by norm_num) (by simp)]
  rw [mul_pow, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have he : (1 / (4 : ℝ≥0∞).toReal) * ((4 : ℕ) : ℝ) = 1 := by norm_num
  rw [he, ENNReal.rpow_one, show volume S = ENNReal.ofReal ((ρ / 2) / N) by
    simp [S, Real.volume_Ioc], ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change (α / 2) ^ 4 * (ρ / 2) * N ^ 3 ≤ (α * (N / 2)) ^ 4 * ((ρ / 2) / N)
  apply le_of_eq
  field_simp [hN.ne']
  <;> ring

private theorem projection_relation (m : ℕ) :
    𝓕 (test m (fun _ => 1)) =
      (2 : ℂ) • (𝓕 (test m (signed m)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
        𝓕 (characteristic A)) - 𝓕 (test m (signed m)) := by
  let b := test m (signed m)
  have hb : Integrable b := integrable_affinePull (freq_integrable _ _) (width_pos _)
  have hc : Continuous b := test_continuous _ _
  have hfb : Integrable (𝓕 b) :=
    affine_fourier_integrable (freq_integrable _ _)
      (freq_fourier_integrable _ _ (signed_norm m)) (width_pos _)
  have hmul : Integrable (fun u => b u * characteristic A u) := by
    have he : (fun u => b u * characteristic A u) = A.indicator b := by
      funext u
      by_cases hu : u ∈ A <;> simp [characteristic, hu]
    rw [he, integrable_indicator_iff A_measurable]
    exact hb.integrableOn
  rw [fourier_projection A_integrable hb hc hfb]
  funext x
  change 𝓕 (test m (fun _ => 1)) x =
    2 * 𝓕 (fun u => b u * characteristic A u) x - 𝓕 b x
  simp only [fourier_phase]
  rw [← integral_const_mul, ← integral_sub
      ((integrable_phase_mul hmul x).const_mul (2 : ℂ)) (integrable_phase_mul hb x)]
  congr 1
  funext u
  rw [← test_projection]
  change phase (u * x) * ((2 * characteristic A u - 1) * b u) = _
  ring

private theorem not_bounded_real :
    ¬ ∃ C : ℝ≥0, ∀ g : ℝ → ℂ, MemLp g 4 volume →
      MemLp (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] 𝓕 (characteristic A)) 4 volume ∧
      eLpNorm (g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] 𝓕 (characteristic A)) 4 volume ≤
        (C : ℝ≥0∞) * eLpNorm g 4 volume := by
  rintro ⟨C, hC⟩
  let D : ℝ≥0∞ := 2 * (C : ℝ≥0∞) + 1
  have hD : D < ∞ := by dsimp [D]; finiteness
  have hnorm (m : ℕ) : eLpNorm (𝓕 (freq m (fun _ => 1))) 4 volume ≤
      D * eLpNorm (𝓕 (freq m (signed m))) 4 volume := by
    let g := 𝓕 (test m (signed m))
    let h := g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] 𝓕 (characteristic A)
    have hg : MemLp g 4 volume := test_fourier_memLp _ _ (signed_norm _)
    obtain ⟨hh, hbound⟩ := hC g hg
    change MemLp h 4 volume at hh
    change eLpNorm h 4 volume ≤ (C : ℝ≥0∞) * eLpNorm g 4 volume at hbound
    have htest : eLpNorm (𝓕 (test m (fun _ => 1))) 4 volume ≤
        D * eLpNorm g 4 volume := by
      rw [projection_relation]
      change eLpNorm ((2 : ℂ) • h - g) 4 volume ≤ _
      refine (eLpNorm_sub_le (hh.const_smul (2 : ℂ)).1 hg.1 (by norm_num)).trans ?_
      rw [eLpNorm_const_smul, show ‖(2 : ℂ)‖ₑ = 2 by rw [← ofReal_norm, Complex.norm_two]; norm_num]
      calc
        _ ≤ 2 * ((C : ℝ≥0∞) * eLpNorm g 4 volume) + eLpNorm g 4 volume :=
          add_le_add (mul_le_mul_right hbound _) le_rfl
        _ = _ := by simp only [D, add_mul, mul_assoc, one_mul]
    dsimp [g, test] at htest
    rw [fourier_affinePull_norm _ _ (width_pos m), fourier_affinePull_norm _ _ (width_pos m),
      dilation_factor _ (width_pos m), mul_left_comm D] at htest
    have hscale : ENNReal.ofReal (width m ^ (1 - 1 / (4 : ℝ≥0∞).toReal)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (width_pos m) _)).ne'
    exact (ENNReal.mul_le_mul_iff_right hscale ENNReal.ofReal_ne_top).mp htest
  obtain ⟨K, hK, hlower⟩ := unsigned_lower
  let B := (eLpNorm (𝓕 base) 4 volume).toReal
  let L : ℝ := (D.toReal * B) ^ 4 * 4
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (L / K) (by norm_num : (1 : ℝ) < 2)
  let N : ℝ := (2 : ℝ) ^ m
  have hN : 0 < N := by dsimp [N]; positivity
  have hu : eLpNorm (𝓕 (freq m (fun _ => 1))) 4 volume ≤
      D * (ENNReal.ofReal (Real.sqrt (2 * N)) * eLpNorm (𝓕 base) 4 volume) :=
    (hnorm m).trans (mul_le_mul_right (signed_upper m) D)
  have hfin : D * (ENNReal.ofReal (Real.sqrt (2 * N)) * eLpNorm (𝓕 base) 4 volume) < ∞ :=
    ENNReal.mul_lt_top hD (ENNReal.mul_lt_top ENNReal.ofReal_lt_top fourier_base_memLp.2)
  have h := (hlower m).trans (pow_le_pow_left₀ zero_le hu (4 : ℕ))
  have hr := ENNReal.toReal_mono (by exact ENNReal.pow_ne_top hfin.ne) h
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hr
  rw [show (2 : ℝ) ^ m = N by rfl, ENNReal.toReal_ofReal (by positivity)] at hr
  change K * N ^ 3 ≤ (D.toReal * (Real.sqrt (2 * N) * B)) ^ 4 at hr
  have he : (Real.sqrt (2 * N)) ^ 4 = (2 * N) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, mul_pow (Real.sqrt (2 * N)), he] at hr
  have hKN : L < K * N := by
    have := (div_lt_iff₀ hK).mp hm
    simpa only [N, mul_comm] using this
  have hcontr := mul_lt_mul_of_pos_right hKN (show 0 < N ^ 2 by positivity)
  have he₁ : K * N * N ^ 2 = K * N ^ 3 := by ring
  have he₂ : L * N ^ 2 = D.toReal ^ 4 * ((2 * N) ^ 2 * B ^ 4) := by
    dsimp [L]
    ring
  rw [he₁, he₂] at hcontr
  exact (not_lt_of_ge hr) hcontr

private def line : OMA.S_mo_284613.Space 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x.ofLp default‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]

private theorem line_norm (f : ℝ → ℂ) (q : ℝ≥0∞) :
    eLpNorm (f ∘ line) q volume = eLpNorm f q volume := by
  have h : eLpNorm f q (Measure.map line volume) = eLpNorm (f ∘ line) q volume :=
    line.toHomeomorph.measurableEmbedding.eLpNorm_map_measure
  rw [line.measurePreserving.map_eq] at h
  exact h.symm

private theorem line_convolution (f g : ℝ → ℂ) :
    ((f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) ∘ line) =
      (f ∘ line) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (g ∘ line) := by
  funext x
  simp only [Function.comp_apply, convolution_def]
  rw [← line.measurePreserving.integral_comp line.toHomeomorph.measurableEmbedding]
  simp only [line.map_sub]

theorem result :
    ∃ (n : ℕ) (s : Set (OMA.S_mo_284613.Space n)),
      NullMeasurableSet s volume ∧ volume s < ∞ ∧
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → MemLp (OMA.S_mo_284613.indicatorFourier s) q volume) ∧
      ∃ p : ℝ≥0∞, 1 < p ∧ p < ∞ ∧
        ¬ OMA.S_mo_284613.convolutionBoundedOnLp (OMA.S_mo_284613.indicatorFourier s) p := by
  let s : Set (OMA.S_mo_284613.Space 1) := line ⁻¹' A
  have hs := (A_measurable.preimage line.continuous.measurable).nullMeasurableSet (μ := volume)
  have hF : OMA.S_mo_284613.indicatorFourier s = (𝓕 (characteristic A)) ∘ line := by
    have hchar : s.indicator (fun _ => (1 : ℂ)) = characteristic A ∘ line := by
      funext x
      by_cases hx : line x ∈ A
      · have hx' : x ∈ s := hx
        simp [characteristic, hx, hx']
      · have hx' : x ∉ s := hx
        simp [characteristic, hx, hx']
    rw [OMA.S_mo_284613.indicatorFourier, hchar]
    funext x
    exact Real.fourier_comp_linearIsometry line (characteristic A) x
  refine ⟨1, s, hs, ?_, ?_, 4, by norm_num, by simp, ?_⟩
  · rw [line.measurePreserving.measure_preimage A_measurable.nullMeasurableSet]
    exact A_volume
  · intro q hq hqt
    rw [hF]
    exact (A_fourier_memLp q hq hqt).comp_measurePreserving line.measurePreserving
  · rw [hF]
    rintro ⟨C, hC⟩
    apply not_bounded_real
    refine ⟨C, ?_⟩
    intro g hg
    obtain ⟨hm, hb⟩ := hC (g ∘ line) (hg.comp_measurePreserving line.measurePreserving)
    rw [← line_convolution, line_norm, line_norm] at hb
    rw [← line_convolution] at hm
    refine ⟨?_, hb⟩
    let h := g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] 𝓕 (characteristic A)
    have he : (h ∘ line) ∘ line.symm = h := by
      funext x
      exact congrArg h (line.apply_symm_apply x)
    change MemLp h 4 volume
    rw [← he]
    exact hm.comp_measurePreserving line.symm.measurePreserving

end

end MO284613

theorem OMA.solution : type_of% @OMA.S_mo_284613.main := by
  exact MO284613.result
