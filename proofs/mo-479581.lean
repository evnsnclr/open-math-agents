import OMAStatements.S_mo_479581

/-
Crux. For every weight function w : ℕ → ℕ, let μ be the Bernoulli product
with coordinate odds 2^(-w i). For every probability measure ν on ℕ → Bool
mutually absolutely continuous with μ, and every bimeasurable bijection h
preserving ν such that for every x there is a finite set S outside which
h x and x agree, put f(x) = floor(log₂(dμ/dν(x))). For ν-almost every x,
for every finite S outside which h x and x agree,
  f(x) - f(h x) = ∑ i ∈ S, w i * ((h x i : bit) - (x i : bit)).
In the counterexample w is 2^j on block j. The correction by f makes
every weighted prefix sum modulo 2^k invariant under h. The independent
block parities make the masses of the uncorrected residues tend to zero.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace OMA.Mo479581

open OMA.S_mo_479581

noncomputable section

private def oddsOf (w : ℕ → ℕ) (i : ℕ) : ℝ := ((2 : ℝ) ^ w i)⁻¹

private theorem oddsOf_bounds (w : ℕ → ℕ) (i : ℕ) :
    0 < oddsOf w i ∧ oddsOf w i ≤ 1 := by
  unfold oddsOf
  exact ⟨by positivity, inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))⟩

private def param (w : ℕ → ℕ) (i : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨oddsOf w i / (1 + oddsOf w i), by
    have hp := (oddsOf_bounds w i).1
    have hd : 0 < 1 + oddsOf w i := by positivity
    exact ⟨div_nonneg hp.le hd.le, (div_le_one hd).2 (by linarith)⟩⟩

private noncomputable def bitMarginal (w : ℕ → ℕ) (i : ℕ) : Measure Bool :=
  bernoulliMeasure true false (param w i)

private instance (w : ℕ → ℕ) (i : ℕ) : IsProbabilityMeasure (bitMarginal w i) := by
  unfold bitMarginal
  infer_instance

private noncomputable def weighted (w : ℕ → ℕ) : Measure X :=
  Measure.infinitePi (bitMarginal w)

private instance (w : ℕ → ℕ) : IsProbabilityMeasure (weighted w) := by
  unfold weighted
  infer_instance

private def energy (w : ℕ → ℕ) (s : Finset ℕ) (x : X) : ℤ :=
  ∑ i ∈ s, if x i then (w i : ℤ) else 0

private theorem measurable_energy (w : ℕ → ℕ) (s : Finset ℕ) :
    Measurable (energy w s) := by
  unfold energy
  exact Finset.measurable_sum _ fun i _ =>
    (measurable_of_finite (fun b : Bool => if b then (w i : ℤ) else 0)).comp
      (measurable_pi_apply i)

private def pin (s : Finset ℕ) (a : s → Bool) (x : X) (i : ℕ) : Bool :=
  if hi : i ∈ s then a ⟨i, hi⟩ else x i

private def slice (s : Finset ℕ) (a : s → Bool) : Set X :=
  Set.pi (s : Set ℕ) (fun i => {pin s a (fun _ => false) i})

private theorem mem_slice (s : Finset ℕ) (a : s → Bool) (x : X) :
    x ∈ slice s a ↔ ∀ i : s, x i = a i := by
  simp only [slice, Set.mem_pi, Finset.mem_coe, Set.mem_singleton_iff]
  constructor
  · intro h i
    simpa [pin, i.2] using h i i.2
  · intro h i hi
    simpa [pin, hi] using h ⟨i, hi⟩

private theorem measurable_slice (s : Finset ℕ) (a : s → Bool) :
    MeasurableSet (slice s a) :=
  MeasurableSet.pi s.countable_toSet fun _ _ => measurableSet_singleton _

private theorem measurable_pin (s : Finset ℕ) (a : s → Bool) : Measurable (pin s a) := by
  apply measurable_pi_iff.2
  intro i
  by_cases hi : i ∈ s
  · simpa [pin, hi] using (measurable_const (a := a ⟨i, hi⟩) : Measurable (fun _ : X => _))
  · simpa [pin, hi] using (measurable_pi_apply i : Measurable (fun x : X => x i))

private theorem pin_mem_slice (s : Finset ℕ) (a : s → Bool) (x : X) :
    pin s a x ∈ slice s a := by
  rw [mem_slice]
  intro i
  simp [pin, i.2]

private theorem slice_mass (P : ℕ → Measure Bool) [∀ i, IsProbabilityMeasure (P i)]
    (s : Finset ℕ) (a : s → Bool) :
    Measure.infinitePi P (slice s a) =
      ∏ i ∈ s, P i {pin s a (fun _ => false) i} :=
  Measure.infinitePi_pi P fun _ _ => measurableSet_singleton _

private theorem pin_restrict (P : ℕ → Measure Bool) [∀ i, IsProbabilityMeasure (P i)]
    (s : Finset ℕ) (a : s → Bool)
    (hc : Measure.infinitePi P (slice s a) ≠ 0) :
    (Measure.infinitePi P).restrict (slice s a) =
      Measure.infinitePi P (slice s a) • (Measure.infinitePi P).map (pin s a) := by
  classical
  let μ := Measure.infinitePi P
  let c := μ (slice s a)
  have hc' : c ≠ ∞ := measure_ne_top μ _
  let F : ℕ → Bool → Bool := fun i b => if hi : i ∈ s then a ⟨i, hi⟩ else b
  have hF : ∀ i, Measurable (F i) := fun i => measurable_of_finite _
  letI : ∀ i, IsProbabilityMeasure ((P i).map (F i)) :=
    fun i => Measure.isProbabilityMeasure_map (hF i).aemeasurable
  have hmap : μ.map (pin s a) = Measure.infinitePi (fun i => (P i).map (F i)) :=
    Measure.infinitePi_map_pi P hF
  suffices h : c⁻¹ • μ.restrict (slice s a) = μ.map (pin s a) by
    rw [← h, smul_smul, ENNReal.mul_inv_cancel hc hc', one_smul]
  rw [hmap]
  apply Measure.eq_infinitePi
  intro t u hu
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.pi t.countable_toSet fun i _ => hu i)]
  by_cases h : ∀ i ∈ t, ∀ hi : i ∈ s, a ⟨i, hi⟩ ∈ u i
  · have hinter : Set.pi (t : Set ℕ) u ∩ slice s a =
        Set.pi ((s ∪ (t \ s) : Finset ℕ) : Set ℕ)
          (fun i => if i ∈ s then {pin s a (fun _ => false) i} else u i) := by
      ext x
      simp only [Set.mem_inter_iff, slice, Set.mem_pi, Finset.mem_coe, Finset.mem_union,
        Finset.mem_sdiff]
      constructor
      · rintro ⟨ht, hs⟩ i (hi | ⟨hi, his⟩)
        · simpa [hi] using hs i hi
        · simpa [his] using ht i hi
      · intro hx
        refine ⟨fun i hi => ?_, fun i hi => ?_⟩
        · by_cases his : i ∈ s
          · have he : x i = a ⟨i, his⟩ := by simpa [his, pin] using hx i (Or.inl his)
            simpa [he] using h i hi his
          · simpa [his] using hx i (Or.inr ⟨hi, his⟩)
        · simpa [hi] using hx i (Or.inl hi)
    have hpre : (pin s a) ⁻¹' Set.pi (t : Set ℕ) u = Set.pi ((t \ s : Finset ℕ) : Set ℕ) u := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_sdiff]
      constructor
      · rintro hx i ⟨hi, his⟩
        simpa [pin, his] using hx i hi
      · intro hx i hi
        by_cases his : i ∈ s
        · simpa [pin, his] using h i hi his
        · simpa [pin, his] using hx i ⟨hi, his⟩
    have hd : Disjoint s (t \ s) := Finset.disjoint_sdiff
    have hcyl :
        μ (Set.pi (t : Set ℕ) u ∩ slice s a) =
          c * μ (Set.pi ((t \ s : Finset ℕ) : Set ℕ) u) := by
      change Measure.infinitePi P _ =
        Measure.infinitePi P (slice s a) * Measure.infinitePi P _
      rw [hinter, Measure.infinitePi_pi P, Finset.prod_union hd, slice_mass,
        Measure.infinitePi_pi P fun i _ => hu i]
      · congr 1
        · apply Finset.prod_congr rfl
          intro i hi
          simp [hi]
        · apply Finset.prod_congr rfl
          intro i hi
          simp [(Finset.mem_sdiff.mp hi).2]
      · intro i _
        split_ifs
        · exact measurableSet_singleton _
        · exact hu i
    have hbox : (∏ i ∈ t, (P i).map (F i) (u i)) =
        μ (Set.pi ((t \ s : Finset ℕ) : Set ℕ) u) := by
      rw [← Measure.infinitePi_pi (fun i => (P i).map (F i)) (fun i _ => hu i),
        ← hmap, Measure.map_apply (measurable_pin s a)
          (MeasurableSet.pi t.countable_toSet fun i _ => hu i), hpre]
    change c⁻¹ * μ _ = _
    rw [hcyl, hbox, ← mul_assoc, ENNReal.inv_mul_cancel hc hc', one_mul]
  · push Not at h
    obtain ⟨i, hit, his, hi⟩ := h
    have hempty : Set.pi (t : Set ℕ) u ∩ slice s a = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hi ((mem_slice s a x).mp hx.2 ⟨i, his⟩ ▸ hx.1 i hit)
    have hz : (P i).map (F i) (u i) = 0 := by
      rw [Measure.map_apply (hF i) (hu i)]
      have he : (F i) ⁻¹' u i = ∅ := by
        ext b
        simp [F, his, hi]
      simp [he]
    rw [hempty, measure_empty, mul_zero, Finset.prod_eq_zero hit hz]

private def agreement (e : X → X) (s : Finset ℕ) : Set X :=
  {x | ∀ i ∉ s, e x i = x i}

private theorem measurable_agreement {e : X → X} (he : Measurable e) (s : Finset ℕ) :
    MeasurableSet (agreement e s) := by
  classical
  have : agreement e s = ⋂ i : {i // i ∉ s}, {x | e x i = x i} := by
    ext x
    simp [agreement, Subtype.forall]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_eq_fun ((measurable_pi_apply (↑i : ℕ)).comp he) (measurable_pi_apply _)

private theorem pin_comp (s : Finset ℕ) (a b : s → Bool) :
    pin s b ∘ pin s a = pin s b := by
  funext x i
  by_cases hi : i ∈ s <;> simp [pin, hi, Function.comp_def]

private theorem local_map (P : ℕ → Measure Bool) [∀ i, IsProbabilityMeasure (P i)]
    (e : X ≃ᵐ X) (s : Finset ℕ) (a b : s → Bool)
    (ha : Measure.infinitePi P (slice s a) ≠ 0) (hb : Measure.infinitePi P (slice s b) ≠ 0) :
    let A := slice s a ∩ e ⁻¹' slice s b ∩ agreement e s
    let B := e '' A
    let μ := Measure.infinitePi P
    (μ.restrict A).map e =
      (μ (slice s a) / μ (slice s b)) • μ.restrict B := by
  classical
  dsimp only
  let A := slice s a ∩ e ⁻¹' slice s b ∩ agreement e s
  let B := e '' A
  let μ := Measure.infinitePi P
  let ca := μ (slice s a)
  let cb := μ (slice s b)
  have hmA : MeasurableSet A :=
    ((measurable_slice s a).inter (e.measurable (measurable_slice s b))).inter
      (measurable_agreement e.measurable s)
  have hmB : MeasurableSet B := e.measurableEmbedding.measurableSet_image.mpr hmA
  have hAB : ∀ x ∈ A, pin s b x = e x := by
    intro x hx
    funext i
    by_cases hi : i ∈ s
    · have h := (mem_slice s b (e x)).mp hx.1.2 ⟨i, hi⟩
      simp [pin, hi, h]
    · simp [pin, hi, hx.2 i hi]
  have hmapA :
      (μ.restrict A).map e = ca • (μ.map (pin s b)).restrict B := by
    have hpin : (μ.restrict (slice s a)).map (pin s b) = ca • μ.map (pin s b) := by
      rw [pin_restrict P s a ha, Measure.map_smul,
        Measure.map_map (measurable_pin s b) (measurable_pin s a), pin_comp]
    ext U hU
    rw [Measure.map_apply e.measurable hU, Measure.restrict_apply (e.measurable hU),
      ← Measure.restrict_smul, ← hpin, Measure.restrict_apply hU,
      Measure.map_apply (measurable_pin s b) (hU.inter hmB),
      Measure.restrict_apply ((measurable_pin s b) (hU.inter hmB))]
    congr 1
    ext x
    constructor
    · intro hx
      exact ⟨⟨hAB x hx.2 ▸ hx.1, ⟨x, hx.2, hAB x hx.2 |>.symm⟩⟩, hx.2.1.1⟩
    · rintro ⟨⟨hxU, y, hyA, hy⟩, hxa⟩
      have hxy : x = y := by
        funext i
        by_cases hi : i ∈ s
        · exact ((mem_slice s a x).mp hxa ⟨i, hi⟩).trans
            (((mem_slice s a y).mp hyA.1.1 ⟨i, hi⟩).symm)
        · have hh := congrFun (hy.symm.trans (hAB y hyA).symm) i
          simpa [pin, hi] using hh
      subst y
      refine ⟨?_, hyA⟩
      change e x ∈ U
      rwa [hy]
  have hmapB : μ.restrict B = cb • (μ.map (pin s b)).restrict B := by
    have hsub : B ⊆ slice s b := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.1.2
    have hr : (μ.restrict (slice s b)).restrict B = μ.restrict B := by
      rw [Measure.restrict_restrict hmB, Set.inter_eq_left.mpr hsub]
    rw [← hr, pin_restrict P s b hb, Measure.restrict_smul]
  change (μ.restrict A).map e = (ca / cb) • μ.restrict B
  rw [hmapA, hmapB, smul_smul, ENNReal.div_mul_cancel hb (measure_ne_top μ _)]

private theorem marginal_real (w : ℕ → ℕ) (i : ℕ) (b : Bool) :
    (bitMarginal w i {b}).toReal =
      (if b then oddsOf w i else 1) / (1 + oddsOf w i) := by
  have hp := (oddsOf_bounds w i).1
  have hd : 0 < 1 + oddsOf w i := by positivity
  cases b
  · change (bernoulliMeasure true false (param w i)).real {false} = _
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem (param w i)
      (measurableSet_singleton _) (by simp) (by simp)]
    change 1 - oddsOf w i / (1 + oddsOf w i) = 1 / (1 + oddsOf w i)
    field_simp
    ring
  · change (bernoulliMeasure true false (param w i)).real {true} = _
    rw [bernoulliMeasure_real_apply_of_mem_of_notMem (param w i)
      (measurableSet_singleton _) (by simp) (by simp)]
    rfl

private theorem marginal_real_pos (w : ℕ → ℕ) (i : ℕ) (b : Bool) :
    0 < (bitMarginal w i {b}).toReal := by
  rw [marginal_real]
  have h := (oddsOf_bounds w i).1
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;> positivity

private theorem weighted_slice_ne_zero (w : ℕ → ℕ) (s : Finset ℕ) (a : s → Bool) :
    weighted w (slice s a) ≠ 0 := by
  change Measure.infinitePi (bitMarginal w) (slice s a) ≠ 0
  rw [slice_mass]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi h
  have hpos := marginal_real_pos w i (pin s a (fun _ => false) i)
  rw [h, ENNReal.toReal_zero] at hpos
  exact (lt_irrefl 0) hpos

private theorem marginal_log (w : ℕ → ℕ) (i : ℕ) (b : Bool) :
    Real.logb 2 (bitMarginal w i {b}).toReal =
      -Real.logb 2 (1 + oddsOf w i) - (if b then (w i : ℝ) else 0) := by
  rw [marginal_real]
  have hp := (oddsOf_bounds w i).1
  have hd : 0 < 1 + oddsOf w i := by positivity
  cases b
  · simp only [Bool.false_eq_true, if_false, Real.logb_div one_ne_zero hd.ne',
      Real.logb_one, zero_sub, sub_zero]
  · simp only [if_true, Real.logb_div hp.ne' hd.ne']
    have hlog : Real.logb 2 (oddsOf w i) = -(w i : ℝ) := by
      rw [oddsOf, Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    rw [hlog]
    ring

private theorem slice_log (w : ℕ → ℕ) (s : Finset ℕ) (a : s → Bool) :
    Real.logb 2 (weighted w (slice s a)).toReal =
      (∑ i ∈ s, -Real.logb 2 (1 + oddsOf w i)) -
        (energy w s (pin s a (fun _ => false)) : ℝ) := by
  change Real.logb 2 (Measure.infinitePi (bitMarginal w) (slice s a)).toReal = _
  rw [slice_mass, ENNReal.toReal_prod, Real.logb_prod _ _ (fun i _ =>
    (marginal_real_pos w i _).ne')]
  simp_rw [marginal_log, Finset.sum_sub_distrib]
  congr 1
  unfold energy
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  split_ifs <;> simp

private noncomputable def floorDensity (μ ν : Measure X) (x : X) : ℤ :=
  ⌊Real.logb 2 ((μ.rnDeriv ν x).toReal)⌋

private theorem measurable_floorDensity (μ ν : Measure X) : Measurable (floorDensity μ ν) := by
  unfold floorDensity
  exact Int.measurable_floor.comp
    ((Real.measurable_log.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal).div
      measurable_const)

private theorem energy_eq_on_slice (w : ℕ → ℕ) (s : Finset ℕ) (a : s → Bool)
    {x : X} (hx : x ∈ slice s a) :
    energy w s x = energy w s (pin s a (fun _ => false)) := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [(mem_slice s a x).mp hx ⟨i, hi⟩]
  simp [pin, hi]

private theorem floor_cocycle_local (w : ℕ → ℕ) (ν : Measure X) [IsProbabilityMeasure ν]
    (hν : ν ≪ weighted w) (e : X ≃ᵐ X) (he : MeasurePreserving e ν ν)
    (s : Finset ℕ) (a b : s → Bool) :
    ∀ᵐ x ∂ν, x ∈ slice s a ∩ e ⁻¹' slice s b ∩ agreement e s →
      floorDensity (weighted w) ν x - floorDensity (weighted w) ν (e x) =
        energy w s (e x) - energy w s x := by
  let μ := weighted w
  let A := slice s a ∩ e ⁻¹' slice s b ∩ agreement e s
  let B := e '' A
  let ca := μ (slice s a)
  let cb := μ (slice s b)
  let c := ca / cb
  have hmA : MeasurableSet A :=
    ((measurable_slice s a).inter (e.measurable (measurable_slice s b))).inter
      (measurable_agreement e.measurable s)
  have hmB : MeasurableSet B := e.measurableEmbedding.measurableSet_image.mpr hmA
  have ha := weighted_slice_ne_zero w s a
  have hb := weighted_slice_ne_zero w s b
  have hca : 0 < ca.toReal := ENNReal.toReal_pos ha (measure_ne_top μ _)
  have hcb : 0 < cb.toReal := ENNReal.toReal_pos hb (measure_ne_top μ _)
  have hc : c ≠ ∞ := ENNReal.div_ne_top (measure_ne_top μ _) hb
  have hcr : 0 < c.toReal := by
    rw [show c = ca / cb from rfl, ENNReal.toReal_div]
    positivity
  have hmap : (μ.restrict A).map e = c • μ.restrict B :=
    local_map (bitMarginal w) e s a b ha hb
  letI : IsFiniteMeasure μ := inferInstanceAs (IsFiniteMeasure (weighted w))
  letI : μ.HaveLebesgueDecomposition ν := Measure.haveLebesgueDecomposition_of_finiteMeasure
  letI : (μ.restrict B).HaveLebesgueDecomposition ν :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  have hrn := e.measurableEmbedding.rnDeriv_map (μ.restrict A) ν
  rw [he.map_eq, hmap] at hrn
  have hsm := he.quasiMeasurePreserving.ae_eq_comp
    (Measure.rnDeriv_smul_left_of_ne_top (μ.restrict B) ν hc)
  have hB := he.quasiMeasurePreserving.ae_eq_comp (μ.rnDeriv_restrict ν hmB)
  have hpos : ∀ᵐ x ∂ν, 0 < μ.rnDeriv ν x := Measure.rnDeriv_pos' (show ν ≪ μ from hν)
  filter_upwards [hrn, hsm, hB, μ.rnDeriv_restrict ν hmA,
    he.quasiMeasurePreserving.ae hpos,
    he.quasiMeasurePreserving.ae (μ.rnDeriv_ne_top ν)] with x h1 h2 h3 h4 h5 h6 hx
  have hBx : e x ∈ B := ⟨x, hx, rfl⟩
  change (c • μ.restrict B).rnDeriv ν (e x) = (μ.restrict A).rnDeriv ν x at h1
  change (c • μ.restrict B).rnDeriv ν (e x) = c * (μ.restrict B).rnDeriv ν (e x) at h2
  change (μ.restrict B).rnDeriv ν (e x) = B.indicator (μ.rnDeriv ν) (e x) at h3
  change (μ.restrict A).rnDeriv ν x = A.indicator (μ.rnDeriv ν) x at h4
  rw [Set.indicator_of_mem hBx] at h3
  rw [Set.indicator_of_mem hx] at h4
  have hprod : μ.rnDeriv ν x = c * μ.rnDeriv ν (e x) := by
    rw [← h4, ← h1, h2, h3]
  have hlog : Real.logb 2 c.toReal = ((energy w s (e x) - energy w s x : ℤ) : ℝ) := by
    rw [show c = ca / cb from rfl, ENNReal.toReal_div, Real.logb_div hca.ne' hcb.ne']
    change Real.logb 2 (weighted w (slice s a)).toReal -
      Real.logb 2 (weighted w (slice s b)).toReal = _
    rw [slice_log, slice_log, ← energy_eq_on_slice w s a hx.1.1,
      ← energy_eq_on_slice w s b hx.1.2, Int.cast_sub]
    ring
  have hlogx : Real.logb 2 (μ.rnDeriv ν x).toReal =
      Real.logb 2 (μ.rnDeriv ν (e x)).toReal +
        ((energy w s (e x) - energy w s x : ℤ) : ℝ) := by
    rw [hprod, ENNReal.toReal_mul, Real.logb_mul hcr.ne' (ENNReal.toReal_pos h5.ne' h6).ne',
      hlog, add_comm]
  unfold floorDensity
  change ⌊Real.logb 2 (μ.rnDeriv ν x).toReal⌋ -
    ⌊Real.logb 2 (μ.rnDeriv ν (e x)).toReal⌋ = _
  rw [hlogx, Int.floor_add_intCast]
  omega

private theorem floor_cocycle (w : ℕ → ℕ) (ν : Measure X) [IsProbabilityMeasure ν]
    (hν : ν ≪ weighted w) (e : X ≃ᵐ X) (he : MeasurePreserving e ν ν) :
    ∀ᵐ x ∂ν, ∀ s : Finset ℕ, (∀ i ∉ s, e x i = x i) →
      floorDensity (weighted w) ν x - floorDensity (weighted w) ν (e x) =
        energy w s (e x) - energy w s x := by
  have hall : ∀ᵐ x ∂ν, ∀ (s : Finset ℕ) (a b : s → Bool),
      x ∈ slice s a ∩ e ⁻¹' slice s b ∩ agreement e s →
      floorDensity (weighted w) ν x - floorDensity (weighted w) ν (e x) =
        energy w s (e x) - energy w s x := by
    refine ae_all_iff.mpr fun s => ae_all_iff.mpr fun a => ae_all_iff.mpr fun b => ?_
    exact floor_cocycle_local w ν hν e he s a b
  filter_upwards [hall] with x hx s hs
  exact hx s (fun i => x i) (fun i => e x i)
    ⟨⟨(mem_slice s _ x).2 fun _ => rfl, (mem_slice s _ (e x)).2 fun _ => rfl⟩, hs⟩

private def blockSize (j : ℕ) : ℕ := 2 ^ (2 ^ j - 1)

private abbrev BlockIndex := Σ j : ℕ, Fin (blockSize j)

private theorem blockSize_pos (j : ℕ) : 0 < blockSize j := by
  unfold blockSize
  positivity

private instance : Infinite BlockIndex :=
  Infinite.of_injective (fun j : ℕ => (⟨j, ⟨0, blockSize_pos j⟩⟩ : BlockIndex))
    (fun _ _ h => congrArg Sigma.fst h)

private noncomputable def blockEquiv : ℕ ≃ BlockIndex :=
  Classical.choice (inferInstance : Nonempty (ℕ ≃ BlockIndex))

private def counterWeight (i : ℕ) : ℕ := 2 ^ (blockEquiv i).1

private def initialCoords (k : ℕ) : Finset ℕ :=
  ((Finset.range k).sigma (fun j => (Finset.univ : Finset (Fin (blockSize j))))).map
    blockEquiv.symm.toEmbedding

private theorem mem_prefix (k i : ℕ) : i ∈ initialCoords k ↔ (blockEquiv i).1 < k := by
  constructor
  · intro hi
    obtain ⟨j, hj, hj'⟩ := Finset.mem_map.mp hi
    have hji : j = blockEquiv i := by
      apply blockEquiv.symm.injective
      simpa using hj'
    have hk := (Finset.mem_sigma.mp hj).1
    simpa [hji] using hk
  · intro hi
    exact Finset.mem_map.mpr ⟨blockEquiv i, Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_univ _⟩, blockEquiv.symm_apply_apply i⟩

private abbrev Blocks := (j : ℕ) → Fin (blockSize j) → Bool

private def groupBits (x : X) (j : ℕ) (r : Fin (blockSize j)) : Bool :=
  x (blockEquiv.symm ⟨j, r⟩)

private theorem measurable_groupBits : Measurable groupBits := by
  exact measurable_pi_iff.mpr fun j => measurable_pi_iff.mpr fun r =>
    measurable_pi_apply (blockEquiv.symm ⟨j, r⟩)

private def blockOdds (j : ℕ) : ℝ := ((2 : ℝ) ^ (2 ^ j : ℕ))⁻¹

private def blockParam (j : ℕ) : Set.Icc (0 : ℝ) 1 := param (fun _ => 2 ^ j) 0

private def blockMarginal (j : ℕ) : Measure Bool :=
  bernoulliMeasure true false (blockParam j)

private instance (j : ℕ) : IsProbabilityMeasure (blockMarginal j) := by
  unfold blockMarginal
  infer_instance

private def blockLaw (j : ℕ) : Measure (Fin (blockSize j) → Bool) :=
  Measure.infinitePi fun _ => blockMarginal j

private instance (j : ℕ) : IsProbabilityMeasure (blockLaw j) := by
  unfold blockLaw
  infer_instance

private def groupedLaw : Measure Blocks := Measure.infinitePi blockLaw

private instance : IsProbabilityMeasure groupedLaw := by
  unfold groupedLaw
  infer_instance

private theorem groupBits_map : (weighted counterWeight).map groupBits = groupedLaw := by
  have h := Measure.infinitePi_map_piCongrLeft (X := fun _ : BlockIndex => Bool)
    (fun i => blockMarginal i.1) blockEquiv
  have hm : (weighted counterWeight).map
      (MeasurableEquiv.piCongrLeft (fun _ : BlockIndex => Bool) blockEquiv) =
      Measure.infinitePi (fun i : BlockIndex => blockMarginal i.1) := h
  change (weighted counterWeight).map groupBits =
    Measure.infinitePi (fun j => Measure.infinitePi (fun _ : Fin (blockSize j) => blockMarginal j))
  rw [← Measure.infinitePi_map_piCurry (fun j (_ : Fin (blockSize j)) => blockMarginal j),
    ← hm, Measure.map_map (MeasurableEquiv.measurable _) (MeasurableEquiv.measurable _)]
  congr 1
  funext x j r
  change x (blockEquiv.symm ⟨j, r⟩) =
    MeasurableEquiv.piCongrLeft (fun _ : BlockIndex => Bool) blockEquiv x ⟨j, r⟩
  simpa only [Equiv.apply_symm_apply] using
    (MeasurableEquiv.piCongrLeft_apply_apply blockEquiv (β := fun _ => Bool) x
      (blockEquiv.symm ⟨j, r⟩)).symm

private def countBits {n : ℕ} (x : Fin n → Bool) : ℤ :=
  ∑ i, if x i then 1 else 0

private def blockSum (k : ℕ) (x : Blocks) : ℤ :=
  ∑ j ∈ Finset.range k, (2 : ℤ) ^ j * countBits (x j)

private theorem measurable_blockSum (k : ℕ) : Measurable (blockSum k) := by
  unfold blockSum
  exact Finset.measurable_sum _ fun j _ =>
    (measurable_of_finite (fun x : Fin (blockSize j) → Bool =>
      (2 : ℤ) ^ j * countBits x)).comp (measurable_pi_apply j)

private theorem prefix_energy (k : ℕ) (x : X) :
    energy counterWeight (initialCoords k) x = blockSum k (groupBits x) := by
  unfold energy initialCoords blockSum
  rw [Finset.sum_map, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [countBits, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  simp only [Equiv.coe_toEmbedding, counterWeight,
    Equiv.apply_symm_apply, groupBits, Nat.cast_pow, Nat.cast_ofNat]
  split_ifs with h <;> simp [h]

private theorem blockSum_succ (k : ℕ) (x : Blocks) :
    blockSum (k + 1) x = blockSum k x + (2 : ℤ) ^ k * countBits (x k) := by
  simp [blockSum, Finset.sum_range_succ]

private theorem block_independent (k : ℕ) :
    IndepFun (blockSum k) (fun x : Blocks => countBits (x k)) groupedLaw := by
  have hi : iIndepFun (fun (i : ℕ) (x : Blocks) => x i) groupedLaw :=
    iIndepFun_infinitePi (P := blockLaw) (X := fun _ y => y) fun _ => measurable_id
  have hd : Disjoint (Finset.range k) ({k} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr (Finset.notMem_range_self)
  have hind := hi.indepFun_finset (Finset.range k) {k} hd fun j => measurable_pi_apply j
  let f : ((j : Finset.range k) → Fin (blockSize j) → Bool) → ℤ :=
    fun y => ∑ j : Finset.range k, (2 : ℤ) ^ (j : ℕ) * countBits (y j)
  let g : ((j : ({k} : Finset ℕ)) → Fin (blockSize j) → Bool) → ℤ :=
    fun y => countBits (y ⟨k, Finset.mem_singleton_self k⟩)
  convert hind.comp (measurable_of_finite f) (measurable_of_finite g) using 1
  · exact funext fun x => (Finset.sum_attach (Finset.range k)
      (fun j => (2 : ℤ) ^ j * countBits (x j))).symm
  · rfl

private theorem counter_cluster : MapClusterPt 0 atTop (oddsOf counterWeight) := by
  have hj : Tendsto (fun i : ℕ => (blockEquiv i).1) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    obtain ⟨b, hb⟩ := (initialCoords k).finite_toSet.bddAbove
    filter_upwards [eventually_gt_atTop b] with i hi
    exact Nat.le_of_not_gt (fun h => (not_lt_of_ge (hb ((mem_prefix k i).2 h))) hi)
  have hw : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have ho : Tendsto (fun n : ℕ => ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num))
  exact (ho.comp (hw.comp hj)).mapClusterPt

private def oneBit {n : ℕ} (i : Fin n) (r : Fin n) : Bool := decide (r = i)

private theorem countBits_oneBit {n : ℕ} (i : Fin n) : countBits (oneBit i) = 1 := by
  simp [countBits, oneBit]

private theorem oneBit_injective (n : ℕ) : Function.Injective (@oneBit n) := by
  intro i r h
  have hi := congrFun h i
  simpa [oneBit, eq_comm] using hi

private def residueBound : ℝ≥0∞ := ENNReal.ofReal (5 / 6 : ℝ)

private theorem residueBound_lt_one : residueBound < 1 := by
  unfold residueBound
  norm_num

private theorem block_parity_bound (j : ℕ) (r : ℤ) :
    blockLaw j {x | countBits x % 2 = r} ≤ residueBound := by
  classical
  let n := blockSize j
  let p : ℝ := blockParam j
  let q : ℝ := 1 - p
  let P := blockLaw j
  have hn : 0 < n := blockSize_pos j
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : (2 : ℕ) ^ j - 1 + 1 = 2 ^ j := by
    have : 0 < (2 : ℕ) ^ j := by positivity
    omega
  have hn2 : (2 : ℝ) ^ ((2 : ℕ) ^ j) = 2 * n := by
    have h : (2 : ℕ) ^ ((2 : ℕ) ^ j) = 2 * n := by
      change (2 : ℕ) ^ ((2 : ℕ) ^ j) = 2 * 2 ^ ((2 : ℕ) ^ j - 1)
      rw [← pow_succ', he]
    exact_mod_cast h
  have hp : p = 1 / (2 * (n : ℝ) + 1) := by
    change (((2 : ℝ) ^ ((2 : ℕ) ^ j))⁻¹) /
      (1 + ((2 : ℝ) ^ ((2 : ℕ) ^ j))⁻¹) = _
    rw [hn2]
    field_simp
  have hp0 : 0 ≤ p := (blockParam j).2.1
  have hp1 : p ≤ 1 := (blockParam j).2.2
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hq1 : q ≤ 1 := by dsimp [q]; linarith
  have hnp : (1 : ℝ) / 3 ≤ n * p ∧ n * p ≤ 1 / 2 := by
    rw [hp, ← mul_div_assoc, mul_one]
    have hd : 0 < 2 * (n : ℝ) + 1 := by positivity
    exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by linarith)⟩
  have hqpow : (1 : ℝ) / 2 ≤ q ^ n := by
    have h := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ q by linarith) n
    dsimp [q] at h
    linarith [hnp.2]
  have hqpow' : (1 : ℝ) / 2 ≤ q ^ (n - 1) := by
    refine hqpow.trans ?_
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hq0 _) hq1
  have hmarg (b : Bool) : (blockMarginal j {b}).toReal = if b then p else q := by
    cases b
    · exact bernoulliMeasure_real_apply_of_notMem_of_mem (blockParam j)
        (measurableSet_singleton _) (by simp) (by simp)
    · exact bernoulliMeasure_real_apply_of_mem_of_notMem (blockParam j)
        (measurableSet_singleton _) (by simp) (by simp)
  have hzero : P.real {(fun _ : Fin n => false)} = q ^ n := by
    change (Measure.infinitePi (fun _ : Fin n => blockMarginal j) _).toReal = _
    rw [Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod]
    simp [hmarg]
  have hone (i : Fin n) : P.real {oneBit i} = p * q ^ (n - 1) := by
    change (Measure.infinitePi (fun _ : Fin n => blockMarginal j) _).toReal = _
    rw [Measure.infinitePi_singleton_of_fintype, ENNReal.toReal_prod,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
    simp only [hmarg, oneBit, decide_eq_true_eq, if_pos rfl]
    congr 1
    have hpw : ∏ x ∈ (Finset.univ : Finset (Fin n)) \ {i}, (if x = i then p else q) =
        q ^ ((Finset.univ : Finset (Fin n)) \ {i}).card :=
      Finset.prod_eq_pow_card fun x hx => by
        have hxi : x ≠ i := by simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hx).2
        rw [if_neg hxi]
    rw [hpw, Finset.card_sdiff]
    simp
  let E : Set (Fin n → Bool) := {x | countBits x % 2 = r}
  have hmE : MeasurableSet E := (measurable_of_finite (fun x : Fin n → Bool =>
    countBits x % 2)) (measurableSet_singleton r)
  have hcompl : 1 / 6 ≤ P.real Eᶜ := by
    by_cases hr : r = 0
    · let U : Set (Fin n → Bool) := ⋃ i : Fin n, {oneBit i}
      have hsub : U ⊆ Eᶜ := by
        intro x hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
        have hxi : x = oneBit i := hi
        simp [E, hxi, countBits_oneBit, hr]
      have hdisj : Pairwise (fun a b : Fin n => Disjoint ({oneBit a} : Set (Fin n → Bool)) {oneBit b}) :=
        fun _ _ h => Set.disjoint_singleton.mpr (fun h' => h (oneBit_injective n h'))
      have hu : P.real U = n * (p * q ^ (n - 1)) := by
        dsimp [U]
        rw [measureReal_iUnion_fintype hdisj (fun _ => measurableSet_singleton _)]
        simp [hone]
      have hpw : (1 : ℝ) / 3 * (1 / 2) ≤ (n * p) * q ^ (n - 1) :=
        mul_le_mul hnp.1 hqpow' (by norm_num) (by positivity)
      have hlow : 1 / 6 ≤ P.real U := by rw [hu, ← mul_assoc]; linarith
      exact hlow.trans (measureReal_mono hsub)
    · have hsub : ({(fun _ : Fin n => false)} : Set (Fin n → Bool)) ⊆ Eᶜ := by
        intro x hx
        have hxi : x = (fun _ : Fin n => false) := hx
        simp [E, hxi, countBits, Ne.symm hr]
      calc
        1 / 6 ≤ (1 : ℝ) / 2 := by norm_num
        _ ≤ P.real {(fun _ : Fin n => false)} := by rw [hzero]; exact hqpow
        _ ≤ P.real Eᶜ := measureReal_mono hsub
  have hmass := measureReal_add_measureReal_compl (μ := P) hmE
  have hpE : P.real E ≤ 5 / 6 := by
    rw [probReal_univ] at hmass
    linarith
  change P E ≤ ENNReal.ofReal (5 / 6 : ℝ)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P E)]
  exact ENNReal.ofReal_le_ofReal hpE

private theorem grouped_parity_bound (k : ℕ) (r : ℤ) :
    groupedLaw {x | countBits (x k) % 2 = r} ≤ residueBound := by
  let E : Set (Fin (blockSize k) → Bool) := {x | countBits x % 2 = r}
  have hm : MeasurableSet E :=
    (measurable_of_finite (fun x : Fin (blockSize k) → Bool => countBits x % 2))
      (measurableSet_singleton r)
  change groupedLaw ((fun x : Blocks => x k) ⁻¹' E) ≤ _
  rw [← Measure.map_apply (measurable_pi_apply k) hm]
  change (Measure.infinitePi blockLaw).map (fun x : Blocks => x k) E ≤ _
  rw [Measure.infinitePi_map_eval]
  exact block_parity_bound k r

private theorem residue_step (k : ℕ) (z : ℤ) :
    groupedLaw {x | blockSum (k + 1) x % (2 : ℤ) ^ (k + 1) = z % (2 : ℤ) ^ (k + 1)} ≤
      groupedLaw {x | blockSum k x % (2 : ℤ) ^ k = z % (2 : ℤ) ^ k} * residueBound := by
  let m : ℤ := 2 ^ k
  have hm : 0 < m := by dsimp [m]; positivity
  let I := {a : ℤ // a % m = z % m}
  let S (a : I) : Set Blocks := {x | blockSum k x = a}
  let T (a : I) : Set Blocks := {x | countBits (x k) % 2 = ((z - a) / m) % 2}
  have hS : ∀ a, MeasurableSet (S a) := fun a =>
    (measurable_blockSum k) (measurableSet_singleton (a : ℤ))
  have hd : Pairwise (fun (a b : I) => Disjoint (S a) (S b)) := by
    intro a b hab
    apply Set.disjoint_left.mpr
    intro x hxa hxb
    exact hab (Subtype.ext (hxa.symm.trans hxb))
  have hU : (⋃ a, S a) = {x | blockSum k x % m = z % m} := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
      change blockSum k x = a at ha
      simpa [ha] using a.2
    · intro hx
      exact Set.mem_iUnion.mpr ⟨⟨blockSum k x, hx⟩, rfl⟩
  have hsub : {x | blockSum (k + 1) x % (2 : ℤ) ^ (k + 1) =
      z % (2 : ℤ) ^ (k + 1)} ⊆ ⋃ a, S a ∩ T a := by
    intro x hx
    have hx' : blockSum k x + m * countBits (x k) ≡ z [ZMOD m * 2] := by
      change blockSum (k + 1) x % (2 : ℤ) ^ (k + 1) =
        z % (2 : ℤ) ^ (k + 1) at hx
      rw [blockSum_succ, pow_succ] at hx
      exact hx
    obtain ⟨d, hd'⟩ := hx'.dvd
    have hEq : z - blockSum k x = (countBits (x k) + 2 * d) * m := by
      calc
        _ = (z - (blockSum k x + m * countBits (x k))) + m * countBits (x k) := by ring
        _ = _ := by rw [hd']; ring
    have ha : blockSum k x ≡ z [ZMOD m] :=
      Int.modEq_of_dvd ⟨countBits (x k) + 2 * d, hEq.trans (mul_comm _ _)⟩
    refine Set.mem_iUnion.mpr ⟨⟨blockSum k x, ha⟩, rfl, ?_⟩
    change countBits (x k) % 2 = ((z - blockSum k x) / m) % 2
    rw [hEq, Int.mul_ediv_cancel _ hm.ne']
    omega
  calc
    _ ≤ groupedLaw (⋃ a, S a ∩ T a) := measure_mono hsub
    _ ≤ ∑' a, groupedLaw (S a ∩ T a) := measure_iUnion_le _
    _ ≤ ∑' a, groupedLaw (S a) * residueBound := by
      apply ENNReal.tsum_le_tsum
      intro a
      have hprod : groupedLaw (S a ∩ T a) = groupedLaw (S a) * groupedLaw (T a) :=
        (block_independent k).measure_inter_preimage_eq_mul
          {(a : ℤ)} {b : ℤ | b % 2 = ((z - a) / m) % 2}
          (measurableSet_singleton (a : ℤ))
          ((measurable_of_countable (fun b : ℤ => b % 2)) (measurableSet_singleton _))
      rw [hprod]
      exact mul_le_mul' le_rfl (grouped_parity_bound k _)
    _ = _ := by rw [ENNReal.tsum_mul_right, ← measure_iUnion hd hS, hU]

private theorem grouped_residue_bound (k : ℕ) (z : ℤ) :
    groupedLaw {x | blockSum k x % (2 : ℤ) ^ k = z % (2 : ℤ) ^ k} ≤ residueBound ^ k := by
  induction k with
  | zero => simpa using (prob_le_one : groupedLaw _ ≤ 1)
  | succ k ih =>
    rw [pow_succ]
    exact (residue_step k z).trans (mul_le_mul' ih le_rfl)

private theorem counter_residue_bound (k : ℕ) (z : ℤ) :
    weighted counterWeight {x | energy counterWeight (initialCoords k) x % (2 : ℤ) ^ k =
      z % (2 : ℤ) ^ k} ≤ residueBound ^ k := by
  simp_rw [prefix_energy]
  let E : Set Blocks := {x | blockSum k x % (2 : ℤ) ^ k = z % (2 : ℤ) ^ k}
  have hm : MeasurableSet E :=
    ((measurable_of_countable (fun b : ℤ => b % (2 : ℤ) ^ k)).comp (measurable_blockSum k))
      (measurableSet_singleton _)
  change weighted counterWeight (groupBits ⁻¹' E) ≤ _
  rw [← Measure.map_apply measurable_groupBits hm, groupBits_map]
  exact grouped_residue_bound k z

private theorem measure_zero_of_residue_bound (μ : Measure X) (A : Set X)
    (h : ∀ k, μ A ≤ residueBound ^ k) : μ A = 0 := by
  exact le_antisymm
    (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one residueBound_lt_one) h)
    bot_le

private theorem counter_atomless : NullSingletonClass (weighted counterWeight) := by
  constructor
  intro x
  apply measure_zero_of_residue_bound
  intro k
  refine (measure_mono (show {x} ⊆ {y | energy counterWeight (initialCoords k) y % (2 : ℤ) ^ k =
      energy counterWeight (initialCoords k) x % (2 : ℤ) ^ k} by simp)).trans ?_
  exact counter_residue_bound k _

private theorem energy_difference_mod (k : ℕ) (s : Finset ℕ) (x y : X)
    (hs : ∀ i ∉ s, y i = x i) :
    energy counterWeight s y - energy counterWeight s x ≡
      energy counterWeight (initialCoords k) y - energy counterWeight (initialCoords k) x
      [ZMOD (2 : ℤ) ^ k] := by
  let I := initialCoords k
  let d : ℕ → ℤ := fun i =>
    (if y i then (counterWeight i : ℤ) else 0) -
      (if x i then (counterWeight i : ℤ) else 0)
  have hz (i : ℕ) (hi : i ∉ s) : d i = 0 := by simp [d, hs i hi]
  have htail (i : ℕ) (hi : i ∉ I) : (2 : ℤ) ^ k ∣ d i := by
    have hj : k ≤ (blockEquiv i).1 := Nat.le_of_not_gt fun h => hi ((mem_prefix k i).2 h)
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le hj
    have hd : (2 : ℤ) ^ k ∣ (counterWeight i : ℤ) := by
      rw [counterWeight, Nat.cast_pow, Nat.cast_ofNat, hl, pow_add]
      exact dvd_mul_right _ _
    unfold d
    apply dvd_sub <;> split_ifs <;> simp_all
  simp only [energy, ← Finset.sum_sub_distrib]
  change (∑ i ∈ s, d i) ≡ (∑ i ∈ I, d i) [ZMOD (2 : ℤ) ^ k]
  let U := s ∪ I
  have hsU : (∑ i ∈ s, d i) = ∑ i ∈ U, d i :=
    Finset.sum_subset Finset.subset_union_left fun i _ hi => hz i hi
  have hIU : U.filter (· ∈ I) = I := by ext i; simp [U]
  rw [hsU, ← hIU, Finset.sum_filter]
  apply Int.ModEq.sum
  intro i _
  by_cases hi : i ∈ I
  · simp [hi]
  · simpa only [if_neg hi] using Int.modEq_zero_iff_dvd.mpr (htail i hi)

private def fixedResidue (ν : Measure X) (k : ℕ) (x : X) : ℤ :=
  (floorDensity (weighted counterWeight) ν x + energy counterWeight (initialCoords k) x) %
    (2 : ℤ) ^ k

private theorem measurable_fixedResidue (ν : Measure X) (k : ℕ) :
    Measurable (fixedResidue ν k) :=
  (measurable_of_countable (fun b : ℤ => b % (2 : ℤ) ^ k)).comp
    ((measurable_floorDensity _ _).add (measurable_energy _ _))

private theorem fixedResidue_invariant (ν : Measure X) [IsProbabilityMeasure ν]
    {H : Subgroup (Equiv.Perm X)} [ErgodicSMul H X ν]
    (hfull : ∀ h : H, InFullGroup h.val) (hν : ν ≪ weighted counterWeight)
    (k : ℕ) (h : H) :
    ∀ᵐ x ∂ν, fixedResidue ν k (h • x) = fixedResidue ν k x := by
  letI : MeasurableConstSMul H X := ⟨fun g => (hfull g).1⟩
  let e : X ≃ᵐ X := ⟨h.val, (hfull h).1, (hfull h⁻¹).1⟩
  have he : MeasurePreserving e ν ν := measurePreserving_smul h ν
  filter_upwards [floor_cocycle counterWeight ν hν e he] with x hx
  obtain ⟨g, hg, hgx⟩ := (hfull h).2 x
  have hs : ∀ i ∉ hg.toFinset, e x i = x i := by
    intro i hi
    have hgi : g i = i := by
      by_contra hn
      exact hi (hg.mem_toFinset.mpr hn)
    have hgis : g.symm i = i := by
      apply g.injective
      rw [g.apply_symm_apply, hgi]
    change h.val x i = x i
    rw [hgx i, hgis]
  have hco := hx hg.toFinset hs
  have hmod := energy_difference_mod k hg.toFinset x (e x) hs
  rw [← hco] at hmod
  change fixedResidue ν k (e x) = fixedResidue ν k x
  unfold fixedResidue
  symm
  apply Int.modEq_of_dvd
  convert hmod.dvd using 1 <;> ring

private theorem ergodic_int_constant {ν : Measure X} [IsProbabilityMeasure ν]
    {H : Subgroup (Equiv.Perm X)} [ErgodicSMul H X ν] (f : X → ℤ) (hm : Measurable f)
    (hi : ∀ h : H, ∀ᵐ x ∂ν, f (h • x) = f x) :
    ∃ z : ℤ, ∀ᵐ x ∂ν, f x = z := by
  by_contra! hn
  have hall : ∀ᵐ x ∂ν, ∀ z : ℤ, f x ≠ z := by
    refine ae_all_iff.mpr fun z => ?_
    let A := f ⁻¹' {z}
    have hconst := ErgodicSMul.aeconst_of_forall_preimage_smul_ae_eq
      (G := H) (μ := ν) (s := A) (hm (measurableSet_singleton z)) (fun h => by
        filter_upwards [hi h] with x hx
        change (f (h • x) = z) = (f x = z)
        rw [hx])
    rcases Filter.eventuallyConst_set.mp hconst with h | h
    · apply False.elim
      apply hn z
      filter_upwards [h] with x hx
      have hx' : f x = z := hx
      exact fun hn' => hn' hx'
    · exact h
  obtain ⟨x, hx⟩ := hall.exists
  exact hx _ rfl

private theorem counter_impossible (ν : Measure X) [IsProbabilityMeasure ν]
    (H : Subgroup (Equiv.Perm X)) [ErgodicSMul H X ν]
    (hfull : ∀ h : H, InFullGroup h.val) (hν : ν ≪ weighted counterWeight)
    (hμ : weighted counterWeight ≪ ν) : False := by
  choose z hz using fun k => ergodic_int_constant (fixedResidue ν k)
    (measurable_fixedResidue ν k) (fixedResidue_invariant ν hfull hν k)
  have hall : ∀ᵐ x ∂weighted counterWeight, ∀ k, fixedResidue ν k x = z k :=
    hμ (ae_all_iff.mpr hz)
  let A (a : ℤ) : Set X := {x |
    floorDensity (weighted counterWeight) ν x = a ∧ ∀ k, fixedResidue ν k x = z k}
  have hA (a : ℤ) : weighted counterWeight (A a) = 0 := by
    apply measure_zero_of_residue_bound
    intro k
    refine (measure_mono ?_).trans (counter_residue_bound k (z k - a))
    intro x hx
    have ha : floorDensity (weighted counterWeight) ν x = a := hx.1
    have hk := hx.2 k
    unfold fixedResidue at hk
    rw [ha] at hk
    have hm : a + energy counterWeight (initialCoords k) x ≡ z k [ZMOD (2 : ℤ) ^ k] := by
      change _ % _ = _ % _
      rw [← hk, Int.emod_emod]
    have hma := hm.sub (Int.ModEq.refl a)
    change energy counterWeight (initialCoords k) x ≡ z k - a [ZMOD (2 : ℤ) ^ k]
    simpa only [add_comm a, add_sub_cancel_right] using hma
  have hnull : weighted counterWeight (⋃ a, A a) = 0 := measure_iUnion_null hA
  have hcon : ∀ᵐ x ∂weighted counterWeight, x ∈ ⋃ a, A a :=
    hall.mono fun x hx => Set.mem_iUnion.mpr ⟨_, rfl, hx⟩
  have hempty : ∀ᵐ x ∂weighted counterWeight, x ∉ ⋃ a, A a := ae_iff.mpr (by simpa only [not_not, Set.setOf_mem_eq] using hnull)
  obtain ⟨x, hx, hx'⟩ := (hcon.and hempty).exists
  exact hx' hx

end

end OMA.Mo479581

open OMA.Mo479581 OMA.S_mo_479581

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479581.main) := by
  intro h
  obtain ⟨p, H, hfull, hν, hμ, herg⟩ :=
    h (oddsOf counterWeight) (oddsOf_bounds counterWeight) counter_cluster counter_atomless
  letI : IsProbabilityMeasure (bitProduct p) := by unfold bitProduct; infer_instance
  letI : ErgodicSMul H X (bitProduct p) := herg
  exact counter_impossible (bitProduct p) H hfull hν hμ
