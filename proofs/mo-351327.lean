import OMAStatements.S_mo_351327

/-
Crux. Let a, c : ℕ → ℕ be given by a(j) = 2 and c(j) = 2^j (j + 1) for every j : ℕ.
For every ha : ∀ j : ℕ, 1 < a(j) and every n : ℕ, the integral of ‖kernel a c n z‖
against solenoidHaar a ha is at least (1 / (4π)) times the sum of 1 / (j + 1) over
0 ≤ j < n + 1. The lower bound comes from disjoint intervals in the cylinder
of zero initial digits.
-/

open OMA.S_mo_351327
open MeasureTheory Filter
open scoped ENNReal

private abbrev binaryBase (_ : ℕ) : ℕ := 2

private theorem binaryBase_valid (j : ℕ) : 1 < binaryBase j := by
  change 1 < 2
  decide

private def binaryCutoff (n : ℕ) : ℕ := 2 ^ n * (n + 1)

private theorem binaryProduct (n : ℕ) : baseProduct binaryBase n = 2 ^ n := by
  simp [baseProduct, binaryBase]

private theorem binaryRatio : cutoffRatio binaryBase binaryCutoff = fun n : ℕ => (n : ℝ) + 1 := by
  funext n
  have hp : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [cutoffRatio, binaryCutoff, binaryProduct, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
  field_simp

private abbrev BinaryCoordinates := SolenoidCoordinates binaryBase

private noncomputable abbrev binaryDigitHaar :=
  Measure.infinitePi (digitMeasure binaryBase binaryBase_valid)

private noncomputable abbrev binaryHaar := solenoidHaar binaryBase binaryBase_valid

private noncomputable abbrev intervalHaar : Measure SolenoidInterval :=
  Measure.comap (Subtype.val : SolenoidInterval → ℝ) volume

-- The first n digits vanish on this cylinder.
private def zeroCylinder (n : ℕ) : Set (AdicDigits binaryBase) :=
  Set.pi (↑(Finset.range n) : Set ℕ) (fun j => ({(0 : Fin 2)} : Set (Fin (binaryBase j))))

private theorem zeroCylinder_measurable (n : ℕ) : MeasurableSet (zeroCylinder n) := by
  apply MeasurableSet.pi
  · exact (Finset.range n).countable_toSet
  · exact fun _ _ => measurableSet_singleton _

private theorem digitProbability (j : ℕ) :
    IsProbabilityMeasure (digitMeasure binaryBase binaryBase_valid j) := by
  unfold digitMeasure
  infer_instance

private theorem zeroCylinder_mass (n : ℕ) : binaryDigitHaar (zeroCylinder n) = ((2 : ℝ≥0∞)⁻¹) ^ n := by
  letI (j : ℕ) : IsProbabilityMeasure (digitMeasure binaryBase binaryBase_valid j) :=
    digitProbability j
  rw [zeroCylinder, Measure.infinitePi_pi _ (fun j _ => measurableSet_singleton _)]
  have hsingle (j : ℕ) : digitMeasure binaryBase binaryBase_valid j {(0 : Fin 2)} =
      (2 : ℝ≥0∞)⁻¹ := by
    unfold digitMeasure
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
    simp [binaryBase]
  simp only [hsingle, Finset.prod_const, Finset.card_range]

private theorem zeroCylinder_prefix {n : ℕ} {x : AdicDigits binaryBase} (hx : x ∈ zeroCylinder n) :
    digitPrefix binaryBase n x = 0 := by
  unfold digitPrefix
  apply Finset.sum_eq_zero
  intro j hj
  have hz : x j = (0 : Fin 2) := Set.mem_singleton_iff.mp (hx j hj)
  rw [hz]
  simp

private theorem binaryHaar_finite : IsFiniteMeasure binaryHaar := by
  letI (j : ℕ) : IsProbabilityMeasure (digitMeasure binaryBase binaryBase_valid j) :=
    digitProbability j
  haveI : IsFiniteMeasure intervalHaar := by
    constructor
    change Measure.comap (Subtype.val : SolenoidInterval → ℝ) volume Set.univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Ico).comap_apply, Set.image_univ,
      Subtype.range_coe, Real.volume_Ico]
    exact ENNReal.ofReal_lt_top
  change IsFiniteMeasure (intervalHaar.prod binaryDigitHaar)
  infer_instance

private theorem intervalHaar_mass {l r : ℝ} (hl : -(1 / 2 : ℝ) ≤ l) (hr : r < 1 / 2) :
    intervalHaar (Subtype.val ⁻¹' Set.Icc l r) = ENNReal.ofReal (r - l) := by
  change Measure.comap (Subtype.val : SolenoidInterval → ℝ) volume
    (Subtype.val ⁻¹' Set.Icc l r) = _
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ico).comap_apply,
    Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_eq_left.2, Real.volume_Icc]
  exact fun x hx => ⟨hl.trans hx.1, hx.2.trans_lt hr⟩

private theorem binaryHaar_box_mass (n : ℕ) {l r : ℝ} (hl : -(1 / 2 : ℝ) ≤ l)
    (hr : r < 1 / 2) (hlr : l ≤ r) :
    binaryHaar.real ((Subtype.val ⁻¹' Set.Icc l r) ×ˢ zeroCylinder n) =
      (r - l) / (2 : ℝ) ^ n := by
  letI (j : ℕ) : IsProbabilityMeasure (digitMeasure binaryBase binaryBase_valid j) :=
    digitProbability j
  change ((intervalHaar.prod binaryDigitHaar)
    ((Subtype.val ⁻¹' Set.Icc l r) ×ˢ zeroCylinder n)).toReal = _
  rw [Measure.prod_prod, intervalHaar_mass hl hr, zeroCylinder_mass, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hlr), ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp [div_eq_mul_inv, inv_pow]

private theorem binaryKernel_integrable (n : ℕ) :
    Integrable (fun z => ‖kernel binaryBase binaryCutoff n z‖) binaryHaar := by
  letI := binaryHaar_finite
  have hm (j : ℕ) : Measurable (fun z : BinaryCoordinates => (z.2 j).val) :=
    (measurable_of_countable _).comp ((measurable_pi_apply j).comp measurable_snd)
  have hprefix : Measurable (fun z : BinaryCoordinates => digitPrefix binaryBase n z.2) := by
    unfold digitPrefix
    exact Finset.measurable_fun_sum _ (fun j _ => measurable_const.mul (hm j))
  have hk (k : ℤ) : Measurable (blockCharacter binaryBase n k) := by
    unfold blockCharacter
    fun_prop
  have hker : Measurable (kernel binaryBase binaryCutoff n) := by
    unfold kernel
    exact Finset.measurable_fun_sum _ (fun k _ => hk k)
  refine Integrable.of_bound hker.norm.aestronglyMeasurable
    ((Finset.Icc (-(binaryCutoff n : ℤ)) (binaryCutoff n : ℤ)).card : ℝ)
    (Eventually.of_forall fun z => ?_)
  rw [norm_norm]
  unfold kernel
  calc
    _ ≤ ∑ k ∈ Finset.Icc (-(binaryCutoff n : ℤ)) (binaryCutoff n : ℤ),
        ‖blockCharacter binaryBase n k z‖ := norm_sum_le _ _
    _ = _ := by
      simp only [show ∀ k, ‖blockCharacter binaryBase n k z‖ = 1 from
        fun k => Complex.norm_exp_ofReal_mul_I _, Finset.sum_const, nsmul_eq_mul, mul_one]

-- Sum the geometric progression at the real phase x.
private noncomputable def wave (x : ℝ) : ℂ :=
  Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I)

private theorem wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  unfold wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem wave_nat_mul (x : ℝ) (m : ℕ) : wave ((m : ℝ) * x) = wave x ^ m := by
  unfold wave
  rw [← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem wave_norm (x : ℝ) : ‖wave x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem wave_sub_one_le {x : ℝ} (hx : 0 ≤ x) :
    ‖wave x - 1‖ ≤ 2 * Real.pi * x := by
  unfold wave
  rw [mul_comm _ Complex.I]
  simpa only [Real.norm_of_nonneg (show 0 ≤ 2 * Real.pi * x by positivity)]
    using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x))

private theorem one_le_wave_sub_one {x : ℝ} (j : ℕ)
    (hlo : (j : ℝ) + 1 / 4 ≤ x) (hhi : x ≤ (j : ℝ) + 3 / 4) :
    1 ≤ ‖wave x - 1‖ := by
  rw [norm_sub_rev]
  refine le_trans ?_ (Complex.re_le_norm (1 - wave x))
  rw [Complex.sub_re, Complex.one_re, wave, Complex.exp_ofReal_mul_I_re]
  have hcos : Real.cos (2 * Real.pi * x) ≤ 0 := by
    rw [show 2 * Real.pi * x = 2 * Real.pi * (x - j) + (j : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_nat_mul_two_pi]
    apply Real.cos_nonpos_of_pi_div_two_le_of_le
    · nlinarith [mul_nonneg (le_of_lt Real.pi_pos) (show 0 ≤ x - (j : ℝ) - 1 / 4 by linarith)]
    · nlinarith [mul_nonneg (le_of_lt Real.pi_pos) (show 0 ≤ (j : ℝ) + 3 / 4 - x by linarith)]
  linarith

private theorem wave_sum_norm_mul (c : ℕ) (x : ℝ) :
    ‖∑ k ∈ Finset.Icc (-(c : ℤ)) (c : ℤ), wave ((k : ℝ) * x)‖ * ‖wave x - 1‖ =
      ‖wave (((2 * c + 1 : ℕ) : ℝ) * x) - 1‖ := by
  have hshift :
      (∑ i ∈ Finset.range (2 * c + 1), wave ((((i : ℤ) - (c : ℤ) : ℤ) : ℝ) * x)) =
        ∑ k ∈ Finset.Icc (-(c : ℤ)) (c : ℤ), wave ((k : ℝ) * x) := by
    apply Finset.sum_bij (fun (i : ℕ) _ => (i : ℤ) - (c : ℤ))
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i hi k hk h
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨(k + (c : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
    · intro i hi
      rfl
  have hsum :
      (∑ k ∈ Finset.Icc (-(c : ℤ)) (c : ℤ), wave ((k : ℝ) * x)) =
        wave (-(c : ℝ) * x) * ∑ i ∈ Finset.range (2 * c + 1), wave x ^ i := by
    rw [← hshift, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    push_cast
    rw [← wave_nat_mul, ← wave_add]
    congr 1
    ring
  rw [← norm_mul, hsum, mul_assoc, geom_sum_mul, norm_mul, wave_norm, one_mul, ← wave_nat_mul]

private theorem wave_sum_lower (c j : ℕ) (x : ℝ) (hx : 0 ≤ x)
    (hlo : (j : ℝ) + 1 / 4 ≤ ((2 * c + 1 : ℕ) : ℝ) * x)
    (hhi : ((2 * c + 1 : ℕ) : ℝ) * x ≤ (j : ℝ) + 3 / 4) :
    ((2 * c + 1 : ℕ) : ℝ) / (2 * Real.pi * ((j : ℝ) + 1)) ≤
      ‖∑ k ∈ Finset.Icc (-(c : ℤ)) (c : ℤ), wave ((k : ℝ) * x)‖ := by
  let q : ℕ := 2 * c + 1
  let D : ℝ := ‖∑ k ∈ Finset.Icc (-(c : ℤ)) (c : ℤ), wave ((k : ℝ) * x)‖
  have hq : 0 < (q : ℝ) := by dsimp [q]; positivity
  have hD : 0 ≤ D := norm_nonneg _
  change (q : ℝ) / (2 * Real.pi * ((j : ℝ) + 1)) ≤ D
  have hmul : 1 ≤ D * (2 * Real.pi * x) := calc
    1 ≤ ‖wave ((q : ℝ) * x) - 1‖ := one_le_wave_sub_one j hlo hhi
    _ = D * ‖wave x - 1‖ := (wave_sum_norm_mul c x).symm
    _ ≤ D * (2 * Real.pi * x) := mul_le_mul_of_nonneg_left (wave_sub_one_le hx) hD
  have hupper : (q : ℝ) * x ≤ (j : ℝ) + 1 := hhi.trans (by linarith)
  have hscale := mul_le_mul_of_nonneg_left hmul hq.le
  have hscale' := mul_le_mul_of_nonneg_left hupper
    (show 0 ≤ D * (2 * Real.pi) by positivity)
  apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi * ((j : ℝ) + 1))).2
  calc
    (q : ℝ) = (q : ℝ) * 1 := (mul_one _).symm
    _ ≤ (q : ℝ) * (D * (2 * Real.pi * x)) := hscale
    _ = D * (2 * Real.pi) * ((q : ℝ) * x) := by ring
    _ ≤ D * (2 * Real.pi) * ((j : ℝ) + 1) := hscale'
    _ = D * (2 * Real.pi * ((j : ℝ) + 1)) := by ring

private theorem binaryLowerBound (n : ℕ) :
    (1 / (4 * Real.pi)) * (∑ j ∈ Finset.range (n + 1), (1 / ((j : ℝ) + 1))) ≤
      ∫ z, ‖kernel binaryBase binaryCutoff n z‖ ∂binaryHaar := by
  letI := binaryHaar_finite
  let A : ℝ := (2 : ℝ) ^ n
  let q : ℝ := ((2 * binaryCutoff n + 1 : ℕ) : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hqeq : q = 2 * A * ((n : ℝ) + 1) + 1 := by
    simp only [q, A, binaryCutoff, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
    ring
  -- The phase q · t / A ranges over the middle half of period j on each box.
  let lower (j : ℕ) : ℝ := ((j : ℝ) + 1 / 4) * A / q
  let upper (j : ℕ) : ℝ := ((j : ℝ) + 3 / 4) * A / q
  let box (j : ℕ) : Set BinaryCoordinates :=
    (Subtype.val ⁻¹' Set.Icc (lower j) (upper j)) ×ˢ zeroCylinder n
  let bound (j : ℕ) : ℝ := q / (2 * Real.pi * ((j : ℝ) + 1))
  let g (j : ℕ) : BinaryCoordinates → ℝ := (box j).indicator (fun _ => bound j)
  have hlo (j : ℕ) : 0 ≤ lower j := by dsimp [lower]; positivity
  have hhi (j : ℕ) (hj : j ∈ Finset.range (n + 1)) : upper j < 1 / 2 := by
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjn' : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hjn
    dsimp [upper]
    apply (div_lt_iff₀ hq).2
    rw [hqeq]
    nlinarith [mul_nonneg hA.le (sub_nonneg.mpr hjn')]
  have hlr (j : ℕ) : lower j ≤ upper j := by
    apply div_le_div_of_nonneg_right _ hq.le
    exact mul_le_mul_of_nonneg_right (by linarith) hA.le
  have hgap {i j : ℕ} (hij : i < j) : upper i < lower j := by
    have hcast : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hij)
    apply (div_lt_div_iff_of_pos_right hq).2
    exact mul_lt_mul_of_pos_right (by linarith) hA
  have hbox (j : ℕ) : MeasurableSet (box j) :=
    (measurable_subtype_coe measurableSet_Icc).prod (zeroCylinder_measurable n)
  have hpoint (j : ℕ) (z : BinaryCoordinates) (hz : z ∈ box j) :
      bound j ≤ ‖kernel binaryBase binaryCutoff n z‖ := by
    have hpre := zeroCylinder_prefix hz.2
    have htlo : lower j ≤ (z.1 : ℝ) := hz.1.1
    have hthi : (z.1 : ℝ) ≤ upper j := hz.1.2
    have hnorm :
        kernel binaryBase binaryCutoff n z =
          ∑ k ∈ Finset.Icc (-(binaryCutoff n : ℤ)) (binaryCutoff n : ℤ),
            wave ((k : ℝ) * ((z.1 : ℝ) / A)) := by
      unfold kernel
      apply Finset.sum_congr rfl
      intro k _
      simp only [blockCharacter, hpre, Nat.cast_zero, add_zero, binaryProduct,
        Nat.cast_pow, Nat.cast_ofNat]
      change wave ((k : ℝ) / A * (z.1 : ℝ)) = _
      congr 1
      ring
    rw [hnorm]
    apply wave_sum_lower (binaryCutoff n) j
    · exact div_nonneg ((hlo j).trans htlo) hA.le
    · rw [← mul_div_assoc, le_div_iff₀ hA]
      exact (div_le_iff₀ hq).1 htlo |>.trans_eq (mul_comm _ _)
    · rw [← mul_div_assoc, div_le_iff₀ hA]
      exact (mul_comm _ _).le.trans ((le_div_iff₀ hq).1 hthi)
  have hsingle {i j : ℕ} {z : BinaryCoordinates} (hi : z ∈ box i) (hj : z ∈ box j) :
      i = j := by
    rcases lt_trichotomy i j with hij | hij | hji
    · exact ((not_lt_of_ge (hj.1.1.trans hi.1.2)) (hgap hij)).elim
    · exact hij
    · exact ((not_lt_of_ge (hi.1.1.trans hj.1.2)) (hgap hji)).elim
  have hsum (z : BinaryCoordinates) :
      (∑ j ∈ Finset.range (n + 1), g j z) ≤ ‖kernel binaryBase binaryCutoff n z‖ := by
    by_cases h : ∃ j ∈ Finset.range (n + 1), z ∈ box j
    · obtain ⟨j, hj, hz⟩ := h
      rw [Finset.sum_eq_single_of_mem j hj (fun i _ hij =>
        Set.indicator_of_notMem (fun hi => hij (hsingle hi hz)) _)]
      change (box j).indicator (fun _ => bound j) z ≤ _
      rw [Set.indicator_of_mem hz]
      exact hpoint j z hz
    · rw [Finset.sum_eq_zero (fun j hj =>
        Set.indicator_of_notMem (fun hz => h ⟨j, hj, hz⟩) _)]
      exact norm_nonneg _
  have hint (j : ℕ) (_ : j ∈ Finset.range (n + 1)) : Integrable (g j) binaryHaar :=
    (integrable_const (bound j)).indicator (hbox j)
  calc
    _ = ∑ j ∈ Finset.range (n + 1), ∫ z, g j z ∂binaryHaar := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      change _ = ∫ z, (box j).indicator (fun _ => bound j) z ∂binaryHaar
      rw [integral_indicator_const _ (hbox j), smul_eq_mul]
      change _ = binaryHaar.real
        ((Subtype.val ⁻¹' Set.Icc (lower j) (upper j)) ×ˢ zeroCylinder n) * bound j
      rw [binaryHaar_box_mass n (by linarith [hlo j]) (hhi j hj) (hlr j)]
      change _ = (upper j - lower j) / A * bound j
      dsimp [upper, lower, bound]
      have hj' : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hq.ne', hA.ne', Real.pi_ne_zero, hj'] <;> ring
    _ = ∫ z, ∑ j ∈ Finset.range (n + 1), g j z ∂binaryHaar :=
      (integral_finsetSum _ hint).symm
    _ ≤ _ := integral_mono (integrable_finsetSum _ hint) (binaryKernel_integrable n) hsum

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351327.main) := by
  intro h
  have hc (n : ℕ) : 0 < binaryCutoff n := by unfold binaryCutoff; positivity
  have hm : StrictMono (cutoffRatio binaryBase binaryCutoff) := by
    rw [binaryRatio]
    intro i j hij
    exact add_lt_add_left (Nat.cast_lt.mpr hij) 1
  have ht : Tendsto (cutoffRatio binaryBase binaryCutoff) atTop atTop := by
    rw [binaryRatio]
    exact tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  obtain ⟨C, _, hC⟩ := h binaryBase binaryCutoff binaryBase_valid hc hm ht
  have hd : Tendsto
      (fun n : ℕ => (1 / (4 * Real.pi)) *
        (∑ j ∈ Finset.range (n + 1), (1 / ((j : ℝ) + 1)))) atTop atTop :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.comp
      (tendsto_atTop_mono (fun n : ℕ => Nat.le_succ n) tendsto_id)).const_mul_atTop
        (by positivity)
  obtain ⟨n, hn⟩ := (hd.eventually_gt_atTop C).exists
  exact (not_lt_of_ge ((binaryLowerBound n).trans (hC n))) hn
