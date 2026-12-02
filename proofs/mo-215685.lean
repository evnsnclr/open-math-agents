import OMAStatements.S_mo_215685

/- Crux: For every real smooth compactly supported test function φ on Space 1
   and every positive real scale t, the L^(1/2) quasi-norm of dilate φ t for
   Lebesgue measure equals t times the L^(1/2) quasi-norm of φ. -/

open Filter MeasureTheory OMA.S_mo_215685
open scoped Distributions ENNReal Topology

private theorem dilate_half_norm (φ : Test 1) (t : Scale) :
    eLpNorm (dilate φ t : Space 1 → ℝ) (ENNReal.ofReal (1 / 2 : ℝ)) volume =
      ENNReal.ofReal t.val * eLpNorm (φ : Space 1 → ℝ) (ENNReal.ofReal (1 / 2 : ℝ)) volume := by
  have hfun : (dilate φ t : Space 1 → ℝ) =
      t.val⁻¹ • ((φ : Space 1 → ℝ) ∘ fun x : Space 1 => t.val⁻¹ • x) := by
    funext x
    change (t.val ^ (1 : ℕ))⁻¹ * φ (t.val⁻¹ • x) = t.val⁻¹ * φ (t.val⁻¹ • x)
    rw [pow_one]
  have hm : Measurable (fun x : Space 1 => t.val⁻¹ • x) := measurable_const_smul _
  have hmap : Measure.map (fun x : Space 1 => t.val⁻¹ • x) volume =
      ENNReal.ofReal t.val • (volume : Measure (Space 1)) := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero t.property.ne')]
    simp [abs_of_pos t.property]
  have hexp : (1 / ENNReal.ofReal (1 / 2 : ℝ)).toReal = (2 : ℝ) := by
    rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  rw [hfun, eLpNorm_const_smul, ← eLpNorm_map_measure
    φ.contDiff.continuous.aestronglyMeasurable hm.aemeasurable,
    hmap, eLpNorm_smul_measure_of_ne_top ENNReal.ofReal_ne_top, hexp,
    Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.2 t.property),
    ENNReal.ofReal_inv_of_pos t.property, smul_eq_mul]
  have ht : ENNReal.ofReal t.val ≠ 0 := (ENNReal.ofReal_pos.mpr t.property).ne'
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_two,
    ← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel ht ENNReal.ofReal_ne_top, one_mul]

private theorem convolution_dirac (φ : Test 1) (x : Space 1) :
    convolution φ (Distribution.delta (0 : Space 1)) x = φ x := by
  unfold OMA.S_mo_215685.convolution
  rw [Distribution.delta_apply]
  change φ (x - 0) = φ x
  rw [sub_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_215685.main) := by
  intro h
  let ρ : Dist 1 := Distribution.delta (0 : Space 1)
  let p : ℝ := 1 / 2
  have hc (φ : Test 1) : convolution φ ρ = (φ : Space 1 → ℝ) :=
    funext (convolution_dirac φ)
  have hmem (φ : Test 1) : MemLp (φ : Space 1 → ℝ) (ENNReal.ofReal p) volume :=
    φ.contDiff.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
  have hconv (φ : Test 1) :
      Tendsto (fun t : Scale =>
        eLpNorm (fun x => convolution (dilate φ t) ρ x - (0 : ℝ))
          (ENNReal.ofReal p) volume) smallScales (𝓝 0) := by
    simp only [sub_zero, hc]
    change Tendsto (fun t : Scale =>
      eLpNorm (dilate φ t : Space 1 → ℝ) (ENNReal.ofReal (1 / 2 : ℝ)) volume)
      smallScales (𝓝 0)
    simp only [dilate_half_norm]
    have ht : Tendsto (fun t : Scale => t.val) smallScales (𝓝 (0 : ℝ)) :=
      tendsto_comap
    have ht' : Tendsto (fun t : Scale => ENNReal.ofReal t.val) smallScales (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht
    have hconst := (ENNReal.continuous_mul_const (hmem φ).2.ne).continuousAt
      (x := (0 : ℝ≥0∞))
    simpa only [p, Function.comp_def, zero_mul] using hconst.tendsto.comp ht'
  have hHardy := (h 1 (by norm_num) p (by norm_num [p]) (by norm_num [p]) ρ 0
    (fun φ => hc φ ▸ hmem φ) (by simp) (fun φ _ => hconv φ)).1
  obtain ⟨_, φ, hφ, hrad⟩ := hHardy
  let K := eLpNorm (φ : Space 1 → ℝ) (ENNReal.ofReal p) volume
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num [p])).ne'
  have hK : K ≠ 0 := by
    intro hzero
    have hae := (eLpNorm_eq_zero_iff (hmem φ).1 hp0).mp hzero
    have hint := integral_congr_ae hae
    rw [normalized] at hφ
    rw [hφ, integral_zero'] at hint
    exact one_ne_zero hint
  let A := ∫⁻ x, radialMax φ ρ x ^ p ∂volume
  have hA : A ^ (2 : ℝ) ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hrad.ne).ne
  have hbound (t : Scale) : ENNReal.ofReal t.val * K ≤ A ^ (2 : ℝ) := by
    rw [← dilate_half_norm φ t, eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top]
    have hp : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by norm_num [p])
    rw [hp, show 1 / p = (2 : ℝ) by norm_num [p]]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    apply lintegral_mono
    intro x
    change ‖(dilate φ t) x‖ₑ ^ p ≤ radialMax φ ρ x ^ p
    rw [Real.enorm_eq_ofReal_abs, ← convolution_dirac (dilate φ t) x]
    exact ENNReal.rpow_le_rpow
      (le_iSup (fun s : Scale => ENNReal.ofReal |convolution (dilate φ s) ρ x|) t)
      (by norm_num [p])
  have hKpos : 0 < K.toReal := ENNReal.toReal_pos hK (hmem φ).2.ne
  let t : Scale := ⟨((A ^ (2 : ℝ)).toReal + 1) / K.toReal, by positivity⟩
  have hreal := ENNReal.toReal_mono hA (hbound t)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal t.property.le] at hreal
  change ((A ^ (2 : ℝ)).toReal + 1) / K.toReal * K.toReal ≤ (A ^ (2 : ℝ)).toReal at hreal
  rw [div_mul_cancel₀ _ hKpos.ne'] at hreal
  linarith
