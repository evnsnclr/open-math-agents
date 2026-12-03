import OMAStatements.S_mo_86789

/-
Crux, for any universe u:
  ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω),
    IsProbabilityMeasure P ∧
    ∃ (S : (n : ℕ) → Ω → Signs (n + 1)) (B : Ω → Path),
      (∀ n : ℕ, HasLaw (S n) (fairSigns (n + 1)) P) ∧
      AEMeasurable B P ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPath (n + 1) (S n ω)) atTop (𝓝 (B ω))
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal

namespace OMA
open S_mo_86789

private def signValue (b : Bool) : ℝ := if b then 1 else -1

private theorem walk_grid_diff {n : ℕ} (hn : 0 < n) (s : Fin n → Bool) (k : Fin n) :
    walkPath n s (meshPoint n k.succ) - walkPath n s (meshPoint n k.castSucc) =
      signValue (s k) / Real.sqrt (n : ℝ) := by
  classical
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (∑ j : Fin n, signValue (s j) *
      max 0 (min 1 ((n : ℝ) * ((k.succ : ℝ) / n) - (j : ℝ)))) / Real.sqrt (n : ℝ) -
    (∑ j : Fin n, signValue (s j) *
      max 0 (min 1 ((n : ℝ) * ((k.castSucc : ℝ) / n) - (j : ℝ)))) / Real.sqrt (n : ℝ) = _
  rw [← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, mul_div_cancel₀ _ hnR]
    rw [show (k : ℝ) + 1 - (k : ℝ) = 1 by ring, sub_self]
    simp
  · intro j _ hj
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_succ, mul_div_cancel₀ _ hnR]
    rcases lt_or_gt_of_ne hj with h | h
    · have hR : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [min_eq_left (show 1 ≤ (k : ℝ) + 1 - (j : ℝ) by linarith),
        min_eq_left (show 1 ≤ (k : ℝ) - (j : ℝ) by linarith), sub_self]
    · have hR : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      rw [max_eq_left (le_trans (min_le_right _ _) (by linarith)),
        max_eq_left (le_trans (min_le_right _ _) (by linarith)), sub_self]
  · simp

private theorem path_dist_prefix {m n : ℕ} (hm : m ≤ n) (s t : Fin n → Bool)
    (h : ∀ j : Fin n, m ≤ j.val → s j = t j) :
    dist (walkPath n s) (walkPath n t) ≤ (2 * (m : ℝ)) / Real.sqrt (n : ℝ) := by
  classical
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  by_cases hn : m + r = 0
  · simp [hn, walkPath]
  have hroot : 0 < Real.sqrt ((m + r : ℕ) : ℝ) := by positivity
  apply (ContinuousMap.dist_le (by positivity)).2
  intro x
  rw [Real.dist_eq]
  change |(∑ j : Fin (m + r), signValue (s j) *
      max 0 (min 1 ((↑(m + r) : ℝ) * x.val - (j : ℝ)))) / Real.sqrt ↑(m + r) -
      (∑ j : Fin (m + r), signValue (t j) *
      max 0 (min 1 ((↑(m + r) : ℝ) * x.val - (j : ℝ)))) / Real.sqrt ↑(m + r)| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hroot, ← Finset.sum_sub_distrib,
    Fin.sum_univ_add]
  have htail : (∑ j : Fin r, (signValue (s (Fin.natAdd m j)) *
      max 0 (min 1 ((↑(m + r) : ℝ) * x.val - (Fin.natAdd m j : ℝ))) -
      signValue (t (Fin.natAdd m j)) *
      max 0 (min 1 ((↑(m + r) : ℝ) * x.val - (Fin.natAdd m j : ℝ))))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [h (Fin.natAdd m j) (by simp), sub_self]
  rw [htail, add_zero]
  apply div_le_div_of_nonneg_right _ hroot.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin m, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      let c := max 0 (min 1 ((↑(m + r) : ℝ) * x.val - (Fin.castAdd r j : ℝ)))
      have hc0 : 0 ≤ c := le_max_left _ _
      have hc1 : c ≤ 1 := max_le zero_le_one (min_le_left _ _)
      change |signValue (s (Fin.castAdd r j)) * c -
        signValue (t (Fin.castAdd r j)) * c| ≤ 2
      cases s (Fin.castAdd r j) <;> cases t (Fin.castAdd r j) <;>
        simp [signValue, abs_le] <;> constructor <;> linarith
    _ = _ := by simp [mul_comm]

private theorem meshIntegral_prefix_diff {m n : ℕ} (hn : 0 < n) (hm : m ≤ n)
    {f : ℝ → ℝ} (hf : ∀ a b, IntervalIntegrable f volume a b)
    (s t : Fin n → Bool)
    (hp : ∀ j : Fin n, j.val < m → s j = true ∧ t j = false)
    (ht : ∀ j : Fin n, m ≤ j.val → s j = t j) :
    meshIntegral n f (walkPath n s) - meshIntegral n f (walkPath n t) =
      (2 * Real.sqrt (n : ℝ)) * ∫ x in (0 : ℝ)..((m : ℝ) / n), f x := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  let n := m + r
  have hroot : 0 < Real.sqrt (n : ℝ) := by positivity
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) / n
  let w : Fin n → ℝ := fun j ↦ (n : ℝ) * ∫ x in a j.val..a (j.val + 1), f x
  change meshIntegral n f (walkPath n s) - meshIntegral n f (walkPath n t) = _
  have hmesh (v : Fin n → Bool) :
      meshIntegral n f (walkPath n v) =
        ∑ j : Fin n, w j * (signValue (v j) / Real.sqrt (n : ℝ)) := by
    unfold meshIntegral
    apply Finset.sum_congr rfl
    intro j _
    rw [walk_grid_diff hn]
    rfl
  rw [hmesh, hmesh, ← Finset.sum_sub_distrib]
  change (∑ j : Fin (m + r), _) = _
  rw [Fin.sum_univ_add]
  have htail : (∑ j : Fin r,
    (w (Fin.natAdd m j) * (signValue (s (Fin.natAdd m j)) / Real.sqrt ↑n) -
      w (Fin.natAdd m j) * (signValue (t (Fin.natAdd m j)) / Real.sqrt ↑n))) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [ht (Fin.natAdd m j) (by simp), sub_self]
  rw [htail, add_zero]
  calc
    _ = ∑ j : Fin m, (2 * Real.sqrt (n : ℝ)) *
          ∫ x in a j.val..a (j.val + 1), f x := by
      apply Finset.sum_congr rfl
      intro j _
      obtain ⟨hs, ht⟩ := hp (Fin.castAdd r j) j.isLt
      rw [hs, ht]
      simp only [w, signValue, Bool.false_eq_true, if_false, if_true, Fin.val_castAdd]
      have hcoef : (n : ℝ) / Real.sqrt (n : ℝ) = Real.sqrt (n : ℝ) :=
        (div_eq_iff hroot.ne').2 (by nlinarith only [hsq])
      calc
        _ = (2 * ((n : ℝ) / Real.sqrt (n : ℝ))) *
            ∫ x in a j.val..a (j.val + 1), f x := by ring
        _ = _ := by rw [hcoef]
    _ = (2 * Real.sqrt (n : ℝ)) * ∑ j ∈ Finset.range m,
          ∫ x in a j..a (j + 1), f x := by
      rw [Finset.mul_sum]
      exact Fin.sum_univ_eq_sum_range (fun j ↦
        (2 * Real.sqrt (n : ℝ)) * ∫ x in a j..a (j + 1), f x) m
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals (fun j _ ↦ hf (a j) (a (j + 1)))]
      simp [a, n]

private theorem pulse_integrand (d c : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hc : ∀ k, 0 ≤ c k) (hs : Summable fun k ↦ c k ^ 2 * d k) :
    ∃ f : ℝ → ℝ, MemLp f 2 volume ∧ (∀ t, 0 ≤ f t) ∧
      ∀ k, c k * d k ≤ ∫ t in (0 : ℝ)..d k, f t := by
  let p : ℕ → ℝ → ℝ≥0∞ := fun k ↦
    (Set.Icc (0 : ℝ) (d k)).indicator fun _ ↦ ENNReal.ofReal (c k ^ 2)
  let g : ℝ → ℝ≥0∞ := fun t ↦ ∑' k, p k t
  have hp (k : ℕ) : Measurable (p k) := measurable_const.indicator measurableSet_Icc
  have hg : Measurable g := Measurable.ennreal_tsum hp
  have hfin : (∫⁻ t, g t) < ∞ := by
    change (∫⁻ t, ∑' k, p k t) < _
    rw [lintegral_tsum (fun k ↦ (hp k).aemeasurable)]
    simp_rw [p, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_zero,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact hs.tsum_ofReal_lt_top
  let f := fun t ↦ Real.sqrt (g t).toReal
  have hf : Measurable f := Real.continuous_sqrt.measurable.comp hg.ennreal_toReal
  have hnon (t : ℝ) : 0 ≤ f t := Real.sqrt_nonneg _
  have hm : MemLp f 2 volume := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    apply ENNReal.rpow_lt_top_of_nonneg (by positivity)
    refine ((lintegral_mono fun t ↦ ?_).trans_lt hfin).ne
    rw [show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num, ENNReal.rpow_two,
      Real.enorm_eq_ofReal_abs, abs_of_nonneg (hnon t), ← ENNReal.ofReal_pow (hnon t),
      Real.sq_sqrt ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  refine ⟨f, hm, hnon, fun k ↦ ?_⟩
  have hfi : IntervalIntegrable f volume 0 (d k) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hd k)]
    exact ((hm.mono_measure Measure.restrict_le_self).integrable (by norm_num))
  have hle : (fun _ : ℝ ↦ c k) ≤ᵐ[volume.restrict (Set.Icc 0 (d k))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_mono Measure.restrict_le_self (ae_lt_top hg hfin.ne)] with t ht hgt
    have hpt : p k t ≤ g t := ENNReal.le_tsum k
    have hct : c k ^ 2 ≤ (g t).toReal := by
      simpa [p, ht, ENNReal.toReal_ofReal (sq_nonneg (c k))] using
        ENNReal.toReal_mono hgt.ne hpt
    have hsqt : f t ^ 2 = (g t).toReal := Real.sq_sqrt ENNReal.toReal_nonneg
    nlinarith [hc k, hnon t]
  have hint := intervalIntegral.integral_mono_ae_restrict (hd k)
    (intervalIntegrable_const (c := c k)) hfi hle
  simpa [intervalIntegral.integral_const, mul_comm] using hint

private abbrev Signs (n : ℕ) := Fin n → Bool

private noncomputable def fairSigns (n : ℕ) : Measure (Signs n) :=
  (PMF.uniformOfFintype _).toMeasure

private instance (n : ℕ) : IsProbabilityMeasure (fairSigns n) := by
  unfold fairSigns
  infer_instance

private def prefixCount (k : ℕ) : ℕ := 2 ^ (k + 1)
private def blockRoot (k : ℕ) : ℕ := 2 ^ prefixCount k * prefixCount k
private def blockStart (k : ℕ) : ℕ := blockRoot k ^ 2
private def blockEnd (k : ℕ) : ℕ := blockStart k + 2 ^ prefixCount k
private def InBlock (k n : ℕ) : Prop := blockStart k ≤ n ∧ n < blockEnd k

private theorem prefixCount_pos (k : ℕ) : 0 < prefixCount k := by
  unfold prefixCount
  positivity

private theorem blockRoot_pos (k : ℕ) : 0 < blockRoot k :=
  Nat.mul_pos (by positivity) (prefixCount_pos k)

private theorem prefixCount_succ (k : ℕ) : prefixCount (k + 1) = 2 * prefixCount k := by
  simp [prefixCount, pow_succ, mul_comm]

private theorem prefixCount_le_blockStart (k : ℕ) : prefixCount k ≤ blockStart k := by
  calc
    prefixCount k ≤ blockRoot k := by
      unfold blockRoot
      exact Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < (2 : ℕ)) _)
    _ ≤ blockStart k := by
      simpa [blockStart, pow_two] using Nat.le_mul_of_pos_right (blockRoot k) (blockRoot_pos k)

private theorem blockEnd_le_twice (k : ℕ) : blockEnd k ≤ 2 * blockStart k := by
  have h : (2 : ℕ) ^ prefixCount k ≤ blockRoot k :=
    Nat.le_mul_of_pos_right _ (prefixCount_pos k)
  have h' : blockRoot k ≤ blockStart k := by
    simpa [blockStart, pow_two] using Nat.le_mul_of_pos_right (blockRoot k) (blockRoot_pos k)
  unfold blockEnd
  omega

private theorem blockStart_gap (k : ℕ) : 2 * blockStart k ≤ blockStart (k + 1) := by
  have h : 2 * blockRoot k ≤ blockRoot (k + 1) := by
    unfold blockRoot
    rw [prefixCount_succ]
    have he : (2 : ℕ) ^ prefixCount k ≤ 2 ^ (2 * prefixCount k) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    nlinarith
  unfold blockStart
  nlinarith [blockRoot_pos k]

private theorem blockStart_strictMono : StrictMono blockStart := by
  apply strictMono_nat_of_lt_succ
  intro k
  have h : 0 < blockStart k := pow_pos (blockRoot_pos k) _
  have := blockStart_gap k
  omega

private theorem block_unique {k l n : ℕ} (hk : InBlock k n) (hl : InBlock l n) : k = l := by
  have impossible {i j} (hij : i < j) (hi : InBlock i n) (hj : InBlock j n) : False := by
    have h := (blockEnd_le_twice i).trans ((blockStart_gap i).trans
      (blockStart_strictMono.monotone (show i + 1 ≤ j by omega)))
    exact (hi.2.not_ge (h.trans hj.1)).elim
  rcases lt_trichotomy k l with h | h | h
  · exact (impossible h hk hl).elim
  · exact h
  · exact (impossible h hl hk).elim

private noncomputable def blockAt (n : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ k, InBlock k n then some (Classical.choose h) else none

private theorem blockAt_eq {k n : ℕ} (h : InBlock k n) : blockAt n = some k := by
  unfold blockAt
  rw [dif_pos ⟨k, h⟩]
  exact congrArg some (block_unique (Classical.choose_spec (show ∃ k, InBlock k n from ⟨k, h⟩)) h)

private theorem blockAt_spec {k n : ℕ} (h : blockAt n = some k) : InBlock k n := by
  unfold blockAt at h
  split at h
  · rename_i he
    cases h
    exact Classical.choose_spec he
  · simp at h

private noncomputable def patternEquiv (k : ℕ) : Signs (prefixCount k) ≃ Fin (2 ^ prefixCount k) :=
  (Fintype.equivFin _).trans (finCongr (by simp [Fintype.card_fun]))

private noncomputable def blockIndex (k : ℕ) (p : Signs (prefixCount k)) : ℕ :=
  blockStart k + (patternEquiv k p).val

private theorem blockIndex_mem (k : ℕ) (p : Signs (prefixCount k)) :
    InBlock k (blockIndex k p) := by
  unfold InBlock blockIndex blockEnd
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (patternEquiv k p).isLt _⟩

private noncomputable def blockPattern (k n : ℕ) : Signs (prefixCount k) :=
  (patternEquiv k).symm ⟨(n - blockStart k) % (2 ^ prefixCount k), Nat.mod_lt _ (by positivity)⟩

private theorem blockPattern_index (k : ℕ) (p : Signs (prefixCount k)) :
    blockPattern k (blockIndex k p) = p := by
  unfold blockPattern blockIndex
  simp [Nat.mod_eq_of_lt (patternEquiv k p).isLt]

private noncomputable def pulseWidth (k : ℕ) : ℝ :=
  (prefixCount k : ℝ) / (2 * (blockRoot k : ℝ) ^ 2)

private noncomputable def pulseHeight (k : ℕ) : ℝ :=
  2 * (blockRoot k : ℝ) / (prefixCount k : ℝ)

private theorem pulse_area (k : ℕ) :
    pulseHeight k * pulseWidth k = 1 / (blockRoot k : ℝ) := by
  have hm : 0 < (prefixCount k : ℝ) := by exact_mod_cast prefixCount_pos k
  have hr : 0 < (blockRoot k : ℝ) := by exact_mod_cast blockRoot_pos k
  unfold pulseHeight pulseWidth
  field_simp

private theorem pulse_summable :
    Summable (fun k ↦ pulseHeight k ^ 2 * pulseWidth k) := by
  have he (k : ℕ) : pulseHeight k ^ 2 * pulseWidth k = (1 / 2 : ℝ) ^ k := by
    have hm : 0 < (prefixCount k : ℝ) := by exact_mod_cast prefixCount_pos k
    calc
      _ = pulseHeight k * (pulseHeight k * pulseWidth k) := by ring
      _ = 2 / prefixCount k := by
        rw [pulse_area, pulseHeight]
        have hr : 0 < (blockRoot k : ℝ) := by exact_mod_cast blockRoot_pos k
        field_simp
      _ = _ := by simp [prefixCount, pow_succ, div_pow]; field_simp
  simp_rw [he]
  exact summable_geometric_of_norm_lt_one (by norm_num)

private theorem block_mesh_bounds {k n : ℕ} (h : InBlock k n) :
    prefixCount k ≤ n + 1 ∧
      pulseWidth k ≤ (prefixCount k : ℝ) / (n + 1 : ℕ) ∧
      (blockRoot k : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
  have hnlo : blockStart k ≤ n + 1 := h.1.trans (Nat.le_succ _)
  have hnhi : n + 1 ≤ 2 * blockStart k := h.2.trans_le (blockEnd_le_twice k)
  have hl : (blockRoot k : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hnlo
  have hh : ((n + 1 : ℕ) : ℝ) ≤ 2 * (blockRoot k : ℝ) ^ 2 := by
    exact_mod_cast hnhi
  refine ⟨(prefixCount_le_blockStart k).trans hnlo, ?_, ?_⟩
  · exact div_le_div_of_nonneg_left (by positivity) (by positivity) hh
  · exact (Real.le_sqrt (by positivity) (by positivity)).2 hl

private theorem block_dist_bound {k n : ℕ} (h : InBlock k n) :
    (2 * (prefixCount k : ℝ)) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
  have hr : 0 < (blockRoot k : ℝ) := by exact_mod_cast blockRoot_pos k
  have hm : 0 < (prefixCount k : ℝ) := by exact_mod_cast prefixCount_pos k
  have hmr : (prefixCount k : ℝ) ^ 2 ≤ (blockRoot k : ℝ) := by
    have hp := (Nat.lt_two_pow_self (n := prefixCount k)).le
    exact_mod_cast (show prefixCount k ^ 2 ≤ blockRoot k by
      simpa [blockRoot, pow_two] using Nat.mul_le_mul_right (prefixCount k) hp)
  calc
    _ ≤ (2 * (prefixCount k : ℝ)) / (blockRoot k : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hr (block_mesh_bounds h).2.2
    _ ≤ (2 * (prefixCount k : ℝ)) / ((prefixCount k : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hmr
    _ = 2 / (prefixCount k : ℝ) := by field_simp
    _ = _ := by simp [prefixCount, pow_succ, div_pow]; field_simp

private theorem law_walkPath (n : ℕ) : HasLaw (walkPath n) (walkLaw n) (fairSigns n) :=
  ⟨Measurable.of_discrete.aemeasurable, rfl⟩

private theorem brownian_comp {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {B : Ω → Path} {g : Ω' → Ω} (hg : MeasurePreserving g Q P)
    (hB : IsBrownianOnUnit P B) : IsBrownianOnUnit Q (B ∘ g) := by
  have hlB : HasLaw B (P.map B) P := ⟨hB.1, rfl⟩
  refine ⟨(hlB.comp hg.hasLaw).aemeasurable, ?_, ?_, ?_⟩
  · exact hg.quasiMeasurePreserving.ae hB.2.1
  · intro n t ht
    let D := fun (i : Fin n) ω ↦ B ω (t i.succ) - B ω (t i.castSucc)
    have hl (i : Fin n) : HasLaw (D i)
        (gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ))) P :=
      hB.2.2.2 _ _ (ht (Fin.castSucc_le_succ i))
    have hD : AEMeasurable (fun ω i ↦ D i ω) P :=
      aemeasurable_pi_lambda _ (fun i ↦ (hl i).aemeasurable)
    have hl' (i : Fin n) : HasLaw (D i ∘ g)
        (gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ))) Q :=
      (hl i).comp hg.hasLaw
    have hJ := (hB.2.2.1 n t ht).hasLaw_infinitePi hl hD
    exact (iIndepFun_iff_hasLaw_Pi_infinitePi hl' (hJ.comp hg.hasLaw).aemeasurable).2
      (hJ.comp hg.hasLaw)
  · intro t s hts
    exact (hB.2.2.2 t s hts).comp hg.hasLaw

private def twist {m : ℕ} (b : Bool) (p u : Signs m) : Signs m :=
  fun i ↦ ((u i == p i) != b)

private theorem twist_twist {m : ℕ} (b : Bool) (p u : Signs m) :
    twist b p (twist b p u) = u := by
  funext i
  change ((((u i == p i) != b) == p i) != b) = u i
  cases b <;> cases p i <;> cases u i <;> rfl

private def replacePrefix {m n : ℕ} (s : Signs n) (u : Signs m) : Signs n :=
  fun i ↦ if h : i.val < m then u ⟨i.val, h⟩ else s i

private def prefixEquiv {m n : ℕ} (hm : m ≤ n) (b : Bool) (p : Signs m) :
    (Signs n × Signs m) ≃ (Signs n × Signs m) :=
  (show Function.Involutive (fun z : Signs n × Signs m ↦
      (replacePrefix z.1 (twist b p z.2), twist b p (z.1 ∘ Fin.castLE hm))) from by
    intro z
    apply Prod.ext
    · funext i
      by_cases hi : i.val < m
      · simp [replacePrefix, hi, twist_twist]
      · simp [replacePrefix, hi]
    · change twist b p (replacePrefix z.1 (twist b p z.2) ∘ Fin.castLE hm) = z.2
      have he : replacePrefix z.1 (twist b p z.2) ∘ Fin.castLE hm = twist b p z.2 := by
        funext i
        simp [Function.comp_def, replacePrefix, i.isLt]
      rw [he, twist_twist]).toPerm

private theorem measurePreserving_fairProd {m n : ℕ} (e : (Signs n × Signs m) ≃ (Signs n × Signs m)) :
    MeasurePreserving e ((fairSigns n).prod (fairSigns m))
      ((fairSigns n).prod (fairSigns m)) := by
  refine ⟨Measurable.of_discrete, Measure.ext_of_singleton fun a ↦ ?_⟩
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
    show (e : Signs n × Signs m → Signs n × Signs m) ⁻¹' {a} = {e.symm a} by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hx
        exact e.injective (hx.trans (e.apply_symm_apply a).symm)
      · intro hx
        simpa [hx] using e.apply_symm_apply a]
  have h (x : Signs n × Signs m) :
      ((fairSigns n).prod (fairSigns m)) {x} =
        (Fintype.card (Signs n) : ℝ≥0∞)⁻¹ * (Fintype.card (Signs m) : ℝ≥0∞)⁻¹ := by
    rw [← Prod.eta x, ← Set.singleton_prod_singleton, Measure.prod_prod]
    simp [fairSigns, PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply]
  rw [h, h]

private abbrev Seed := (k : ℕ) → Signs (prefixCount k)

private noncomputable def seedMeasure : Measure Seed :=
  Measure.infinitePi fun k ↦ fairSigns (prefixCount k)

private instance : IsProbabilityMeasure seedMeasure := by
  unfold seedMeasure
  infer_instance

private noncomputable def newSigns (b : Bool) (n : ℕ) (s : Signs (n + 1)) (u : Seed) :
    Signs (n + 1) :=
  match blockAt n with
  | none => s
  | some k => replacePrefix s (twist b (blockPattern k n) (u k))

private theorem newSigns_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {S : Ω → Signs (n + 1)}
    (hS : HasLaw S (fairSigns (n + 1)) P) (b : Bool) :
    HasLaw (fun z : Ω × Seed ↦ newSigns b n (S z.1) z.2)
      (fairSigns (n + 1)) (P.prod seedMeasure) := by
  have h₁ := hS.comp (measurePreserving_fst (μ := P) (ν := seedMeasure)).hasLaw
  cases hb : blockAt n with
  | none => simpa [newSigns, hb, Function.comp_def] using h₁
  | some k =>
    have hk := (block_mesh_bounds (blockAt_spec hb)).1
    have h₂ : HasLaw (fun z : Ω × Seed ↦ z.2 k)
        (fairSigns (prefixCount k)) (P.prod seedMeasure) :=
      (measurePreserving_eval_infinitePi (fun k ↦ fairSigns (prefixCount k)) k).hasLaw.comp
        (measurePreserving_snd (μ := P) (ν := seedMeasure)).hasLaw
    have hpair := (indepFun_iff_hasLaw_prodMk_prod h₁ h₂).1
      (indepFun_prod₀ hS.aemeasurable (measurable_pi_apply k).aemeasurable)
    have he := measurePreserving_fairProd (prefixEquiv hk b (blockPattern k n))
    have hf := (measurePreserving_fst (μ := fairSigns (n + 1))
      (ν := fairSigns (prefixCount k))).hasLaw.comp (he.hasLaw.comp hpair)
    simpa [newSigns, hb, prefixEquiv, Function.comp_def] using hf


private theorem newSigns_tendsto {B : Path} (S : (n : ℕ) → Signs (n + 1)) (u : Seed)
    (h : Tendsto (fun n ↦ walkPath (n + 1) (S n)) atTop (𝓝 B)) (b : Bool) :
    Tendsto (fun n ↦ walkPath (n + 1) (newSigns b n (S n) u)) atTop (𝓝 B) := by
  apply h.congr_dist
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hpow ε hε)
  refine eventually_atTop.2 ⟨blockStart K, fun n hn ↦ ?_⟩
  cases hb : blockAt n with
  | none => simpa [newSigns, hb] using hε
  | some k =>
    have hk := blockAt_spec hb
    have hKk : K ≤ k := by
      by_contra! hlt
      have hEnd := (blockEnd_le_twice k).trans ((blockStart_gap k).trans
        (blockStart_strictMono.monotone (show k + 1 ≤ K by omega)))
      exact hk.2.not_ge (hEnd.trans hn)
    have hdist := path_dist_prefix (block_mesh_bounds hk).1 (S n)
      (newSigns b n (S n) u) (fun j hj ↦ by
        simp [newSigns, hb, replacePrefix, not_lt.mpr hj])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hbound := hK k hKk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbound
    exact (hdist.trans (block_dist_bound hk)).trans_lt hbound

private theorem intervalIntegrable_of_memLp_two {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff, Set.uIoc]
  exact (hf.mono_measure Measure.restrict_le_self).integrable (by norm_num)

private theorem pulse_large {f : ℝ → ℝ} (hf : MemLp f 2 volume) (hnon : ∀ t, 0 ≤ f t)
    (hpulse : ∀ k, pulseHeight k * pulseWidth k ≤ ∫ t in (0 : ℝ)..pulseWidth k, f t)
    {k n : ℕ} (hk : InBlock k n) (s t : Signs (n + 1))
    (hp : ∀ j : Fin (n + 1), j.val < prefixCount k → s j = true ∧ t j = false)
    (ht : ∀ j : Fin (n + 1), prefixCount k ≤ j.val → s j = t j) :
    2 ≤ meshIntegral (n + 1) f (walkPath (n + 1) s) -
      meshIntegral (n + 1) f (walkPath (n + 1) t) := by
  obtain ⟨hm, hw, hr⟩ := block_mesh_bounds hk
  have hroot : 0 < (blockRoot k : ℝ) := by exact_mod_cast blockRoot_pos k
  have hmono := intervalIntegral.integral_mono_interval (le_refl (0 : ℝ))
    (show 0 ≤ pulseWidth k by unfold pulseWidth; positivity) hw
    (ae_of_all _ hnon) (intervalIntegrable_of_memLp_two hf 0 _)
  rw [meshIntegral_prefix_diff (Nat.succ_pos n) hm (intervalIntegrable_of_memLp_two hf) s t hp ht]
  calc
    2 = (2 * (blockRoot k : ℝ)) * (1 / (blockRoot k : ℝ)) := by field_simp
    _ ≤ (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) * (1 / (blockRoot k : ℝ)) := by gcongr
    _ ≤ _ := by
      gcongr
      rw [← pulse_area k]
      exact (hpulse k).trans hmono

private theorem newSigns_opposite {f : ℝ → ℝ} (hf : MemLp f 2 volume) (hnon : ∀ t, 0 ≤ f t)
    (hpulse : ∀ k, pulseHeight k * pulseWidth k ≤ ∫ t in (0 : ℝ)..pulseWidth k, f t)
    (S : (n : ℕ) → Signs (n + 1)) (u : Seed) (b : Bool) (k : ℕ) :
    ∃ n ≥ blockStart k,
      2 ≤ meshIntegral (n + 1) f (walkPath (n + 1) (newSigns b n (S n) u)) -
        meshIntegral (n + 1) f (walkPath (n + 1) (newSigns (!b) n (S n) u)) := by
  let p : Signs (prefixCount k) := fun i ↦ if b then !u k i else u k i
  let n := blockIndex k p
  have hn : InBlock k n := blockIndex_mem k p
  have ha := blockAt_eq hn
  have hpat : blockPattern k n = p := blockPattern_index k p
  refine ⟨n, hn.1, pulse_large hf hnon hpulse hn _ _ ?_ ?_⟩
  · intro j hj
    have hh (i : Fin (prefixCount k)) :
        twist b p (u k) i = true ∧ twist (!b) p (u k) i = false := by
      dsimp [twist, p]
      cases b <;> cases u k i <;> decide
    simpa [newSigns, ha, hpat, replacePrefix, hj] using hh ⟨j.val, hj⟩
  · intro j hj
    simp [newSigns, ha, replacePrefix, not_lt.mpr hj]

private theorem newPaths_not_both_convergent {f : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hnon : ∀ t, 0 ≤ f t)
    (hpulse : ∀ k, pulseHeight k * pulseWidth k ≤ ∫ t in (0 : ℝ)..pulseWidth k, f t)
    (S : (n : ℕ) → Signs (n + 1)) (u : Seed) (a b : ℝ)
    (ha : Tendsto (fun n ↦ meshIntegral (n + 1) f
      (walkPath (n + 1) (newSigns false n (S n) u))) atTop (𝓝 a))
    (hb : Tendsto (fun n ↦ meshIntegral (n + 1) f
      (walkPath (n + 1) (newSigns true n (S n) u))) atTop (𝓝 b)) : False := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (ha.sub hb) 1 zero_lt_one)
  obtain ⟨r, hr, hpos⟩ := newSigns_opposite hf hnon hpulse S u false M
  obtain ⟨s, hs, hneg⟩ := newSigns_opposite hf hnon hpulse S u true M
  have hr' := hM r (blockStart_strictMono.le_apply.trans hr)
  have hs' := hM s (blockStart_strictMono.le_apply.trans hs)
  simp only [Real.dist_eq, Pi.sub_apply, abs_lt] at hr' hs'
  simp only [Bool.not_false] at hpos
  simp only [Bool.not_true] at hneg
  linarith [hr'.2, hs'.1]

private noncomputable def fairBool : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

private instance : IsProbabilityMeasure fairBool := by
  unfold fairBool
  infer_instance

private theorem fairSigns_infinitePi (n : ℕ) :
    fairSigns n = Measure.infinitePi (fun _ : Fin n ↦ fairBool) := by
  apply Measure.ext_of_singleton
  intro f
  rw [Measure.infinitePi_eq_pi, Measure.pi_singleton]
  simp [fairSigns, fairBool, PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    Fintype.card_fun, ENNReal.inv_pow]

private theorem signValue_measurable : Measurable signValue :=
  Measurable.of_discrete

private theorem integral_signValue : ∫ x, signValue x ∂fairBool = 0 := by
  rw [fairBool, PMF.integral_eq_sum]
  norm_num [PMF.uniformOfFintype_apply, Fintype.sum_bool, signValue]

private theorem integral_sq_signValue : ∫ x, signValue x ^ 2 ∂fairBool = 1 := by
  have h (b : Bool) : signValue b ^ 2 = 1 := by cases b <;> norm_num [signValue]
  simp only [h, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

private noncomputable def RademacherMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ fairBool

private instance : IsProbabilityMeasure RademacherMeasure := by
  unfold RademacherMeasure
  infer_instance

private theorem rademacher_eval (i : ℕ) :
    MeasurePreserving (fun ω : ℕ → Bool ↦ ω i) RademacherMeasure fairBool :=
  measurePreserving_eval_infinitePi (fun _ : ℕ ↦ fairBool) i

private theorem rademacher_clt :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Bool) ↦ (Real.sqrt (n : ℝ))⁻¹ *
        ∑ k ∈ Finset.range n, signValue (ω k)) atTop
      (fun x : ℝ ↦ x) (fun _ ↦ RademacherMeasure) (gaussianReal 0 1) := by
  apply tendstoInDistribution_inv_sqrt_mul_sum
  · exact ⟨aemeasurable_id, Measure.map_id⟩
  · rw [← integral_signValue, ← (rademacher_eval 0).map_eq,
      integral_map (rademacher_eval 0).measurable.aemeasurable
        signValue_measurable.aestronglyMeasurable]
  · rw [← integral_sq_signValue, ← (rademacher_eval 0).map_eq,
      integral_map (rademacher_eval 0).measurable.aemeasurable
        (signValue_measurable.pow_const 2).aestronglyMeasurable]
    rfl
  · exact iIndepFun_infinitePi (X := fun _ : ℕ ↦ signValue) (fun _ ↦ signValue_measurable)
  · intro i
    have h (j : ℕ) : HasLaw (fun ω : ℕ → Bool ↦ signValue (ω j))
        (fairBool.map signValue) RademacherMeasure :=
      HasLaw.comp ⟨signValue_measurable.aemeasurable, rfl⟩ (rademacher_eval j).hasLaw
    exact (h i).identDistrib (h 0)

private theorem fairSigns_restrict {n : ℕ} (e : Fin n → ℕ) (he : Function.Injective e) :
    MeasurePreserving (fun ω : ℕ → Bool ↦ fun j : Fin n ↦ ω (e j))
      RademacherMeasure (fairSigns n) := by
  refine ⟨by fun_prop, ?_⟩
  rw [RademacherMeasure, Measure.map_infinitePi_infinitePi_of_inj he, fairSigns_infinitePi]

private theorem rademacher_scaled_clt (m : ℕ → ℕ) (v : ℝ≥0)
    (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun n ↦ (m n : ℝ) / (n + 1 : ℕ)) atTop (𝓝 (v : ℝ))) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Bool) ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ *
        ∑ k ∈ Finset.range (m n), signValue (ω k)) atTop
      (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x)
      (fun _ ↦ RademacherMeasure) (gaussianReal 0 1) := by
  let X (n : ℕ) (ω : ℕ → Bool) := (Real.sqrt (m n : ℝ))⁻¹ *
        ∑ k ∈ Finset.range (m n), signValue (ω k)
  let c (n : ℕ) := Real.sqrt ((m n : ℝ) / (n + 1 : ℕ))
  have hX : TendstoInDistribution X atTop id (fun _ ↦ RademacherMeasure) (gaussianReal 0 1) :=
    ⟨fun n ↦ rademacher_clt.forall_aemeasurable (m n), aemeasurable_id,
      rademacher_clt.tendsto.comp hm⟩
  have hc : TendstoInMeasure RademacherMeasure (fun n (_ : ℕ → Bool) ↦ c n)
      atTop (fun _ ↦ Real.sqrt (v : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (ae_of_all _ fun _ ↦ Real.continuous_sqrt.continuousAt.tendsto.comp hv)
  refine (hX.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : ℝ × ℝ ↦ p.2 * p.1) (by fun_prop) hc
    (fun _ ↦ aemeasurable_const)).congr (fun n ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  change c n * X n ω = _
  by_cases hn : m n = 0
  · simp [c, X, hn]
  · have hsqrt : Real.sqrt (m n : ℝ) ≠ 0 := by
      positivity
    dsimp [c, X]
    rw [Real.sqrt_div (by positivity)]
    field_simp

private theorem fairSigns_sum_clt {N : ℕ → ℕ} (m : ℕ → ℕ)
    (e : ∀ n, Fin (m n) → Fin (N n)) (he : ∀ n, Function.Injective (e n))
    (v : ℝ≥0) (hm : Tendsto m atTop atTop)
    (hv : Tendsto (fun n ↦ (m n : ℝ) / (n + 1 : ℕ)) atTop (𝓝 (v : ℝ))) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : Signs (N n)) ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ *
        ∑ k : Fin (m n), signValue (ω (e n k))) atTop
      (fun x : ℝ ↦ Real.sqrt (v : ℝ) * x)
      (fun n ↦ fairSigns (N n)) (gaussianReal 0 1) := by
  let f (n : ℕ) (s : Signs (N n)) :=
    (Real.sqrt (n + 1 : ℕ))⁻¹ * ∑ k : Fin (m n), signValue (s (e n k))
  have hf (n : ℕ) : Measurable (f n) := Measurable.of_discrete
  refine ⟨fun n ↦ (hf n).aemeasurable, by fun_prop, ?_⟩
  refine (rademacher_scaled_clt m v hm hv).tendsto.congr (fun n ↦ ?_)
  apply Subtype.ext
  symm
  let g (u : Signs (m n)) := (Real.sqrt (n + 1 : ℕ))⁻¹ *
    ∑ k : Fin (m n), signValue (u k)
  have hg : Measurable g := Measurable.of_discrete
  let j (u : Signs (N n)) : Signs (m n) := fun k ↦ u (e n k)
  have hj : Measurable j := Measurable.of_discrete
  have hp := fairSigns_restrict (fun j : Fin (N n) ↦ j.val) Fin.val_injective
  have he' : Function.Injective (fun k : Fin (m n) ↦ (e n k).val) :=
    Fin.val_injective.comp (he n)
  have hq := fairSigns_restrict (fun k : Fin (m n) ↦ (e n k).val) he'
  have hr := fairSigns_restrict (fun k : Fin (m n) ↦ k.val) Fin.val_injective
  change (fairSigns (N n)).map (g ∘ j) =
    RademacherMeasure.map (fun ω : ℕ → Bool ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ *
      ∑ k ∈ Finset.range (m n), signValue (ω k))
  rw [← hp.map_eq, Measure.map_map (hg.comp hj) hp.measurable,
    show (g ∘ j) ∘ (fun (ω : ℕ → Bool) (k : Fin (N n)) ↦ ω k) =
      g ∘ (fun (ω : ℕ → Bool) (k : Fin (m n)) ↦ ω (e n k)) from rfl,
    ← Measure.map_map hg hq.measurable, hq.map_eq, ← hr.map_eq,
    Measure.map_map hg hr.measurable]
  congr 1
  funext ω
  change (Real.sqrt (n + 1 : ℕ))⁻¹ * (∑ j : Fin (m n), signValue (ω j.val)) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ signValue (ω j)) (m n)]

private theorem fairSigns_project {n : ℕ} {ι : Type*} (e : ι → Fin n)
    (he : Function.Injective e) :
    (fairSigns n).map (fun s i ↦ s (e i)) = Measure.infinitePi (fun _ : ι ↦ fairBool) := by
  rw [fairSigns_infinitePi]
  exact Measure.map_infinitePi_infinitePi_of_inj he

private theorem independent_sign_blocks {n : ℕ} {ι : Type*} {m : ι → ℕ}
    (e : ∀ i, Fin (m i) → Fin n)
    (he : Function.Injective (fun p : Sigma (fun i ↦ Fin (m i)) ↦ e p.1 p.2))
    (f : ∀ i, Signs (m i) → ℝ) :
    iIndepFun (fun i (s : Signs n) ↦ f i (fun j ↦ s (e i j))) (fairSigns n) := by
  have hm (i : ι) : Measurable (fun (s : Signs n) (j : Fin (m i)) ↦ s (e i j)) :=
    Measurable.of_discrete
  refine iIndepFun.comp ?_ f (fun i ↦ Measurable.of_discrete)
  have hl (i : ι) :
      HasLaw (fun (s : Signs n) (j : Fin (m i)) ↦ s (e i j))
        (fairSigns (m i)) (fairSigns n) := by
    refine ⟨(hm i).aemeasurable, ?_⟩
    rw [fairSigns_infinitePi (m i)]
    apply fairSigns_project
    intro a b hab
    have h : (⟨i, a⟩ : Sigma (fun j ↦ Fin (m j))) = ⟨i, b⟩ := he hab
    exact eq_of_heq (Sigma.mk.inj h).2
  apply (iIndepFun_iff_hasLaw_Pi_infinitePi hl (measurable_pi_iff.2 hm).aemeasurable).2
  refine ⟨(measurable_pi_iff.2 hm).aemeasurable, ?_⟩
  let project (s : Signs n) (p : Sigma (fun i ↦ Fin (m i))) := s (e p.1 p.2)
  let curry := MeasurableEquiv.piCurry (fun (i : ι) (_ : Fin (m i)) ↦ Bool)
  change (fairSigns n).map (curry ∘ project) = _
  rw [← Measure.map_map curry.measurable Measurable.of_discrete,
    show (fairSigns n).map project = _ from fairSigns_project _ he]
  simpa [curry, fairSigns_infinitePi] using
    (Measure.infinitePi_map_piCurry (fun (i : ι) (_ : Fin (m i)) ↦ fairBool))

private theorem tendstoInDistribution_pi_of_indep {ι Ω' : Type*} [Fintype ι]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : ∀ n, ι → Ω n → ℝ} {Y : ι → Ω' → ℝ}
    (hX : ∀ n, iIndepFun (X n) (P n)) (hY : iIndepFun Y Q)
    (h : ∀ i, TendstoInDistribution (fun n ↦ X n i) atTop (Y i) P Q) :
    TendstoInDistribution (fun n ω i ↦ X n i ω) atTop (fun ω i ↦ Y i ω) P Q := by
  have hmX (n : ℕ) := fun i ↦ (h i).forall_aemeasurable n
  have hmY := fun i ↦ (h i).aemeasurable_limit
  refine ⟨fun n ↦ aemeasurable_pi_lambda _ (hmX n), aemeasurable_pi_lambda _ hmY, ?_⟩
  let ν (n : ℕ) (i : ι) : ProbabilityMeasure ℝ :=
    ⟨(P n).map (X n i), Measure.isProbabilityMeasure_map (hmX n i)⟩
  let ν' (i : ι) : ProbabilityMeasure ℝ :=
    ⟨Q.map (Y i), Measure.isProbabilityMeasure_map (hmY i)⟩
  have hh : Tendsto (fun n ↦ ProbabilityMeasure.pi (ν n)) atTop
      (𝓝 (ProbabilityMeasure.pi ν')) :=
    ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp
      (tendsto_pi_nhds.2 fun i ↦ (h i).tendsto)
  have hμ (n : ℕ) :
      (⟨(P n).map (fun ω i ↦ X n i ω),
        Measure.isProbabilityMeasure_map (aemeasurable_pi_lambda _ (hmX n))⟩ :
          ProbabilityMeasure (ι → ℝ)) = ProbabilityMeasure.pi (ν n) :=
    Subtype.ext ((hX n).map_fun_eq_pi_map (hmX n))
  have hν :
      (⟨Q.map (fun ω i ↦ Y i ω),
        Measure.isProbabilityMeasure_map (aemeasurable_pi_lambda _ hmY)⟩ :
          ProbabilityMeasure (ι → ℝ)) = ProbabilityMeasure.pi ν' :=
    Subtype.ext (hY.map_fun_eq_pi_map hmY)
  simpa only [hμ, hν] using hh

private def signAt {n : ℕ} (s : Signs n) (j : ℕ) : ℝ :=
  if h : j < n then signValue (s ⟨j, h⟩) else 0

private noncomputable def ramp (x : ℝ) := max 0 (min 1 x)

private theorem ramp_mono : Monotone ramp := fun _ _ h ↦ max_le_max le_rfl (min_le_min le_rfl h)

private theorem ramp_sub_max (x : ℝ) : ramp x = max 0 x - max 0 (x - 1) := by
  unfold ramp
  rcases le_total x 0 with hx | hx
  · rw [max_eq_left ((min_le_right (1 : ℝ) x).trans hx), max_eq_left hx,
      max_eq_left (show x - 1 ≤ 0 by linarith)]
    ring
  · rw [max_eq_right hx]
    rcases le_total x 1 with h | h
    · rw [min_eq_right h, max_eq_right hx, max_eq_left (by linarith)]
      ring
    · rw [min_eq_left h, max_eq_right zero_le_one, max_eq_right (by linarith)]
      ring

private theorem sum_ramp (n : ℕ) (v : Time) : ∑ j : Fin n, ramp (n * (v : ℝ) - j) = n * (v : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ ramp (n * (v : ℝ) - j)) n]
  simp_rw [ramp_sub_max, sub_sub]
  have hv := v.property
  change 0 ≤ (v : ℝ) ∧ (v : ℝ) ≤ 1 at hv
  have h_last : (n : ℝ) * (v : ℝ) - n ≤ 0 := by nlinarith
  have h_first : 0 ≤ (n : ℝ) * (v : ℝ) := mul_nonneg (Nat.cast_nonneg _) hv.1
  simpa [Nat.cast_succ, max_eq_left h_last, h_first, ← sub_sub] using
    (Finset.sum_range_sub' (fun j : ℕ ↦ max 0 ((n : ℝ) * (v : ℝ) - j)) n)

private theorem walkPath_lipschitz {n : ℕ} (hn : 0 < n) (u : Signs n) (s t : Time) (hst : s ≤ t) :
    |walkPath n u t - walkPath n u s| ≤ (n : ℝ) * ((t : ℝ) - s) / Real.sqrt n := by
  have habs (j : Fin n) : |signValue (u j)| = 1 := by cases u j <;> norm_num [signValue]
  have hnon (j : ℕ) :
      ramp (n * (s : ℝ) - j) ≤ ramp (n * (t : ℝ) - j) :=
    ramp_mono (by gcongr)
  change |(∑ j : Fin n, signValue (u j) * ramp (n * (t : ℝ) - j)) / Real.sqrt n -
    (∑ j : Fin n, signValue (u j) * ramp (n * (s : ℝ) - j)) / Real.sqrt n| ≤ _
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ j : Fin n, |signValue (u j) *
        (ramp (n * (t : ℝ) - j) - ramp (n * (s : ℝ) - j))| := by
      simp_rw [← mul_sub]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      simp_rw [abs_mul, habs, one_mul, abs_of_nonneg (sub_nonneg.mpr (hnon _))]
      rw [Finset.sum_sub_distrib, sum_ramp, sum_ramp, mul_sub]

private theorem walkPath_grid {n : ℕ} (hn : 0 < n) (u : Signs n) (k : Fin (n + 1)) :
    walkPath n u (meshPoint n k) = (∑ j ∈ Finset.range k.val, signAt u j) / Real.sqrt n := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (∑ j : Fin n, signValue (u j) * ramp (n * ((k : ℝ) / n) - j)) / Real.sqrt n = _
  rw [mul_div_cancel₀ _ hnR]
  have half (j : Fin n) : ramp ((k : ℝ) - (j : ℝ)) = if j.val < k.val then 1 else 0 := by
    by_cases h : j.val < k.val
    · have h' : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_iff.mpr h
      simp [ramp, h, min_eq_left (show 1 ≤ (k : ℝ) - (j : ℝ) by linarith)]
    · have h' : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.le_of_not_gt h
      simp [ramp, h, max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h'))]
  simp_rw [half]
  congr 1
  have hu (j : Fin n) : signValue (u j) = signAt u j := by simp [signAt, j.isLt]
  simp_rw [hu]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ signAt u j * (if j < k.val then 1 else 0)) n]
  simp_rw [mul_ite, mul_one, mul_zero]
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private noncomputable def gridIndex (n : ℕ) (t : Time) : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊

private theorem gridIndex_le (n : ℕ) (t : Time) : gridIndex n t ≤ n :=
  Nat.floor_le_of_le (by have := t.property.2; nlinarith)

private noncomputable def gridTime (n : ℕ) (t : Time) : Time :=
  meshPoint n ⟨gridIndex n t, Nat.lt_succ_of_le (gridIndex_le n t)⟩

private theorem gridTime_le {n : ℕ} (hn : 0 < n) (t : Time) : gridTime n t ≤ t := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  change (gridIndex n t : ℝ) / n ≤ (t : ℝ)
  rw [div_le_iff₀ hnR, mul_comm (t : ℝ)]
  exact Nat.floor_le (by have := t.property.1; positivity)

private theorem walkPath_grid_approx {n : ℕ} (hn : 0 < n) (u : Signs n) (t : Time) :
    |walkPath n u t - walkPath n u (gridTime n t)| ≤ (Real.sqrt n)⁻¹ := by
  refine (walkPath_lipschitz hn u _ _ (gridTime_le hn t)).trans ?_
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hfloor : (n : ℝ) * (t : ℝ) ≤ (gridIndex n t : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  change (n : ℝ) * ((t : ℝ) - (gridIndex n t : ℝ) / n) / Real.sqrt n ≤ _
  rw [← one_div, mul_sub, mul_div_cancel₀ _ hpos.ne']
  exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

private theorem tendsto_gridIndex_div (t : Time) :
    Tendsto (fun n : ℕ ↦ (gridIndex (n + 1) t : ℝ) / (n + 1 : ℕ)) atTop (𝓝 (t : ℝ)) := by
  have hi : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 1 : ℕ)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [sub_zero] using tendsto_const_nhds.sub hi)
    tendsto_const_nhds
  · exact Eventually.of_forall fun n ↦ by
      change ((t : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) ≤
        (gridIndex (n + 1) t : ℝ) / ((n + 1 : ℕ) : ℝ)
      rw [le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
      have h : ((n + 1 : ℕ) : ℝ) * (t : ℝ) ≤ (gridIndex (n + 1) t : ℝ) + 1 :=
        (Nat.lt_floor_add_one _).le
      nlinarith
  · exact Eventually.of_forall fun n ↦ gridTime_le (Nat.succ_pos n) t

private theorem gridIndex_mono (n : ℕ) : Monotone (gridIndex n) := by
  intro s t h
  apply Nat.floor_le_floor
  gcongr

private noncomputable def blockLength (n : ℕ) (s t : Time) :=
  gridIndex n t - gridIndex n s

private theorem tendsto_blockLength_div (s t : Time) (hst : s ≤ t) :
    Tendsto (fun n : ℕ ↦ (blockLength (n + 1) s t : ℝ) / (n + 1 : ℕ))
      atTop (𝓝 ((t : ℝ) - s)) := by
  simpa only [blockLength, Nat.cast_sub (gridIndex_mono _ hst), sub_div] using
    (tendsto_gridIndex_div t).sub (tendsto_gridIndex_div s)

private theorem tendsto_blockLength (s t : Time) (hst : s < t) :
    Tendsto (fun n : ℕ ↦ blockLength (n + 1) s t) atTop atTop := by
  have hpos : 0 < (t : ℝ) - s := sub_pos.mpr hst
  have hh := (tendsto_blockLength_div s t hst.le).eventually_const_lt
    (show ((t : ℝ) - s) / 2 < (t : ℝ) - s by linarith)
  refine tendsto_atTop.2 fun k ↦ ?_
  filter_upwards [hh, eventually_ge_atTop ⌈(k : ℝ) / (((t : ℝ) - s) / 2)⌉₊] with n hn hn'
  have hε : 0 < ((t : ℝ) - s) / 2 := by positivity
  have hk : (k : ℝ) / (((t : ℝ) - s) / 2) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn')
  have hk' := (div_le_iff₀ hε).1 hk
  have hnR : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hx := (lt_div_iff₀ hnR).1 hn
  exact_mod_cast (show (k : ℝ) ≤ (blockLength (n + 1) s t : ℝ) by push_cast at hx; nlinarith)

private noncomputable def blockEmbed (n : ℕ) (s t : Time) (hst : s ≤ t)
    (j : Fin (blockLength n s t)) : Fin n :=
  ⟨gridIndex n s + j.val, by
    have hj := j.isLt
    have hs := gridIndex_mono n hst
    have ht := gridIndex_le n t
    unfold blockLength at hj
    omega⟩

private theorem blockEmbed_injective (n : ℕ) (s t : Time) (hst : s ≤ t) :
    Function.Injective (blockEmbed n s t hst) := by
  intro a b h
  apply Fin.ext
  have hh := congrArg Fin.val h
  exact Nat.add_left_cancel hh

private theorem walkPath_grid_increment {n : ℕ} (hn : 0 < n) (u : Signs n) (s t : Time)
    (hst : s ≤ t) :
    walkPath n u (gridTime n t) - walkPath n u (gridTime n s) =
      (Real.sqrt n)⁻¹ * ∑ j : Fin (blockLength n s t), signValue (u (blockEmbed n s t hst j)) := by
  rw [gridTime, gridTime, walkPath_grid hn, walkPath_grid hn]
  dsimp only
  rw [← sub_div, ← Finset.sum_Ico_eq_sub _ (gridIndex_mono n hst)]
  rw [Finset.sum_Ico_eq_sum_range]
  have hh (j : Fin (blockLength n s t)) :
      signValue (u (blockEmbed n s t hst j)) = signAt u (gridIndex n s + j.val) := by
    have hij := (blockEmbed n s t hst j).isLt
    change signValue (u (blockEmbed n s t hst j)) = signAt u (blockEmbed n s t hst j).val
    simp only [signAt, dif_pos hij, Fin.eta]
  simp_rw [hh]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ signAt u (gridIndex n s + j)) (blockLength n s t)]
  simp [blockLength, div_eq_inv_mul, add_comm]

private theorem disjoint_blockEmbed {k n : ℕ} (t : Fin (k + 1) → Time) (ht : Monotone t) :
    Function.Injective (fun q : Sigma (fun i : Fin k ↦ Fin (blockLength n (t i.castSucc) (t i.succ))) ↦
      blockEmbed n (t q.1.castSucc) (t q.1.succ) (ht (Fin.castSucc_le_succ q.1)) q.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  have h : gridIndex n (t i.castSucc) + a.val = gridIndex n (t j.castSucc) + b.val :=
    congrArg Fin.val hab
  have ha := a.isLt
  have hb := b.isLt
  unfold blockLength at ha hb
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have hh := gridIndex_mono n (ht (show i.succ ≤ j.castSucc from Nat.succ_le_iff.mpr hij))
      omega
    · exact hij
    · have hh := gridIndex_mono n (ht (show j.succ ≤ i.castSucc from Nat.succ_le_iff.mpr hij))
      omega
  subst j
  have hab' : a = b := Fin.ext (Nat.add_left_cancel h)
  subst b
  rfl


private theorem tendstoInDistribution_of_uniform_dist
    {E Ω' : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X Y : ∀ n, Ω n → E} {Z : Ω' → E} {a : ℕ → ℝ}
    (hX : TendstoInDistribution X atTop Z P Q) (hY : ∀ n, AEMeasurable (Y n) (P n))
    (ha : Tendsto a atTop (𝓝 0)) (hd : ∀ n ω, dist (X n ω) (Y n ω) ≤ a n) :
    TendstoInDistribution Y atTop Z P Q := by
  refine ⟨hY, hX.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.2 ?_⟩
  intro f hb ⟨L, hL⟩
  have h := tendsto_iff_forall_lipschitz_integral_tendsto.1 hX.tendsto f hb ⟨L, hL⟩
  apply h.congr_dist
  have ht : Tendsto (fun n ↦ (L : ℝ) * a n) atTop (𝓝 0) := by simpa using ha.const_mul (L : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ ↦ dist_nonneg)
  intro n
  let g : BoundedContinuousFunction E ℝ := ⟨⟨f, hL.continuous⟩, hb⟩
  have hfx := hL.continuous.measurable.aestronglyMeasurable.comp_aemeasurable
    (hX.forall_aemeasurable n)
  have hfy := hL.continuous.measurable.aestronglyMeasurable.comp_aemeasurable (hY n)
  have hix : Integrable (fun ω ↦ f (X n ω)) (P n) :=
    ((integrable_map_measure g.continuous.measurable.aestronglyMeasurable
      (hX.forall_aemeasurable n)).1 (g.integrable _))
  have hiy : Integrable (fun ω ↦ f (Y n ω)) (P n) :=
    ((integrable_map_measure g.continuous.measurable.aestronglyMeasurable
      (hY n)).1 (g.integrable _))
  simp only [ProbabilityMeasure.coe_mk, Real.dist_eq]
  rw [integral_map (hX.forall_aemeasurable n) hL.continuous.measurable.aestronglyMeasurable,
    integral_map (hY n) hL.continuous.measurable.aestronglyMeasurable,
    ← integral_sub hix hiy, ← Real.norm_eq_abs]
  have hn := norm_integral_le_of_norm_le_const (μ := P n) (C := (L : ℝ) * a n)
    (f := fun ω ↦ f (X n ω) - f (Y n ω)) (ae_of_all _ fun ω ↦ by
      rw [← dist_eq_norm]
      exact (hL.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hd n ω) L.coe_nonneg))
  simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using hn

private theorem walk_joint_clt {k : ℕ} (t : Fin (k + 1) → Time) (ht : Monotone t) :
    TendstoInDistribution
      (fun (n : ℕ) (u : Signs (n + 1)) (i : Fin k) ↦
        walkPath (n + 1) u (t i.succ) - walkPath (n + 1) u (t i.castSucc)) atTop
      (fun (ω : Fin k → ℝ) i ↦ Real.sqrt ((t i.succ : ℝ) - t i.castSucc) * ω i)
      (fun n ↦ fairSigns (n + 1)) (Measure.pi fun _ : Fin k ↦ gaussianReal 0 1) := by
  let Q : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  let s (i : Fin k) := t i.castSucc
  let z (i : Fin k) := t i.succ
  have hsz (i : Fin k) : s i ≤ z i := ht (Fin.castSucc_le_succ i)
  let Y (i : Fin k) (ω : Fin k → ℝ) := Real.sqrt ((z i : ℝ) - s i) * ω i
  let X (n : ℕ) (i : Fin k) (u : Signs (n + 1)) :=
    walkPath (n + 1) u (gridTime (n + 1) (z i)) -
      walkPath (n + 1) u (gridTime (n + 1) (s i))
  have hY : iIndepFun Y Q := iIndepFun_pi (fun i ↦
    (show Measurable (fun x : ℝ ↦ Real.sqrt ((z i : ℝ) - s i) * x) from by fun_prop).aemeasurable)
  have hX (n : ℕ) : iIndepFun (X n) (fairSigns (n + 1)) := by
    simp only [X, walkPath_grid_increment (Nat.succ_pos n) _ _ _ (hsz _)]
    exact independent_sign_blocks (fun i ↦ blockEmbed (n + 1) (s i) (z i) (hsz i))
      (disjoint_blockEmbed t ht)
      (fun i u ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ * ∑ j : Fin (blockLength (n + 1) (s i) (z i)), signValue (u j))
  have hc (i : Fin k) :
      TendstoInDistribution (fun n ↦ X n i) atTop (Y i)
        (fun n ↦ fairSigns (n + 1)) Q := by
    have hy : Measurable (Y i) := by dsimp [Y]; fun_prop
    have hXi (n : ℕ) : Measurable (X n i) := Measurable.of_discrete
    have hp := (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) i)
    refine ⟨fun n ↦ (hXi n).aemeasurable, hy.aemeasurable, ?_⟩
    by_cases heq : s i = z i
    · have hx (n : ℕ) : X n i = fun _ ↦ 0 := by
        funext u
        simp only [X, heq, sub_self]
      have hz : Y i = fun _ ↦ 0 := by funext ω; simp [Y, heq]
      simp only [hx, hz, Measure.map_const, measure_univ, one_smul]
      exact tendsto_const_nhds
    · have hlt : s i < z i := lt_of_le_of_ne (hsz i) heq
      let v : ℝ≥0 := ⟨(z i : ℝ) - s i, sub_nonneg.mpr (hsz i)⟩
      have hh := (fairSigns_sum_clt
        (fun n ↦ blockLength (n + 1) (s i) (z i))
        (fun n ↦ blockEmbed (n + 1) (s i) (z i) (hsz i))
        (fun n ↦ blockEmbed_injective (n + 1) _ _ _)
        v (tendsto_blockLength _ _ hlt) (tendsto_blockLength_div _ _ (hsz i))).tendsto
      have hNth (n : ℕ) : X n i = fun u ↦ (Real.sqrt (n + 1 : ℕ))⁻¹ *
          ∑ j : Fin (blockLength (n + 1) (s i) (z i)),
            signValue (u (blockEmbed (n + 1) (s i) (z i) (hsz i) j)) :=
        funext fun u ↦ walkPath_grid_increment (Nat.succ_pos n) u _ _ (hsz i)
      have hLimit : Q.map (Y i) =
          (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt ((z i : ℝ) - s i) * x) := by
        rw [← hp.map_eq, Measure.map_map (by fun_prop) hp.measurable]
        rfl
      simp only [hNth, hLimit]
      exact hh
  refine tendstoInDistribution_of_uniform_dist (tendstoInDistribution_pi_of_indep hX hY hc)
    (fun n ↦ Measurable.of_discrete.aemeasurable)
    (a := fun n ↦ 2 * (Real.sqrt (n + 1 : ℕ))⁻¹) ?_ ?_
  · have h : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop := by
      exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    simpa using (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h)).const_mul (2 : ℝ)
  · intro n u
    rw [dist_eq_norm, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    simp only [Pi.sub_apply, Real.norm_eq_abs, X]
    have ha := walkPath_grid_approx (Nat.succ_pos n) u (z i)
    have hb := walkPath_grid_approx (Nat.succ_pos n) u (s i)
    rw [show (walkPath (n + 1) u (gridTime (n + 1) (z i)) -
        walkPath (n + 1) u (gridTime (n + 1) (s i))) -
        (walkPath (n + 1) u (z i) - walkPath (n + 1) u (s i)) =
        (walkPath (n + 1) u (s i) - walkPath (n + 1) u (gridTime (n + 1) (s i))) -
        (walkPath (n + 1) u (z i) - walkPath (n + 1) u (gridTime (n + 1) (z i))) by ring]
    exact (abs_sub _ _).trans (by linarith)

private theorem walk_increments_limit_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : (n : ℕ) → Ω → Signs (n + 1)}
    {B : Ω → Path} (hS : ∀ n, HasLaw (S n) (fairSigns (n + 1)) P)
    (hB : AEMeasurable B P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPath (n + 1) (S n ω)) atTop (𝓝 (B ω)))
    {k : ℕ} (t : Fin (k + 1) → Time) (ht : Monotone t) :
    HasLaw (fun ω (i : Fin k) ↦ B ω (t i.succ) - B ω (t i.castSucc))
      (Measure.pi fun i ↦ gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ))) P := by
  let G (x : Path) (i : Fin k) := x (t i.succ) - x (t i.castSucc)
  have hG : Continuous G :=
    continuous_pi fun i ↦ (continuous_eval_const (t i.succ)).sub
      (continuous_eval_const (t i.castSucc))
  let U (n : ℕ) (u : Signs (n + 1)) := G (walkPath (n + 1) u)
  let Z (ω : Fin k → ℝ) (i : Fin k) := Real.sqrt ((t i.succ : ℝ) - t i.castSucc) * ω i
  let Q : Measure (Fin k → ℝ) := Measure.pi fun _ : Fin k ↦ gaussianReal 0 1
  have hU (n : ℕ) : Measurable (U n) := Measurable.of_discrete
  have h1 := tendstoInDistribution_of_ae_tendsto
    (fun n ↦ (hU n).comp_aemeasurable (hS n).aemeasurable)
    (hG.measurable.comp_aemeasurable hB)
    (hlim.mono fun ω h ↦ (hG.tendsto (B ω)).comp h)
  have hwalk := walk_joint_clt t ht
  have h2 : TendstoInDistribution (fun n ↦ U n ∘ S n) atTop Z (fun _ ↦ P) Q := by
    refine ⟨h1.forall_aemeasurable, hwalk.aemeasurable_limit, ?_⟩
    refine hwalk.tendsto.congr (fun n ↦ Subtype.ext ?_)
    change (fairSigns (n + 1)).map (U n) = P.map (U n ∘ S n)
    rw [← AEMeasurable.map_map_of_aemeasurable (hU n).aemeasurable (hS n).aemeasurable,
      (hS n).map_eq]
  have hYZ : P.map (G ∘ B) = Q.map Z := tendstoInDistribution_unique _ h1 h2
  have hZi (i : Fin k) : HasLaw (fun ω ↦ Z ω i)
      (gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ))) Q := by
    have h := gaussianReal_const_mul
      (measurePreserving_eval (fun _ : Fin k ↦ gaussianReal 0 1) i).hasLaw
      (Real.sqrt ((t i.succ : ℝ) - t i.castSucc))
    have hnon : 0 ≤ (t i.succ : ℝ) - t i.castSucc :=
      sub_nonneg.mpr (ht (Fin.castSucc_le_succ i))
    have hvar :
        (⟨(Real.sqrt ((t i.succ : ℝ) - t i.castSucc)) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
          nndist (t i.succ : ℝ) (t i.castSucc : ℝ) := by
      ext
      simp [Real.sq_sqrt hnon, Real.dist_eq, abs_of_nonneg hnon]
    simp only [mul_zero, mul_one] at h
    rw [← hvar]
    exact h
  have hi : iIndepFun (fun i ω ↦ Z ω i) Q :=
    iIndepFun_pi fun i ↦
      (show Measurable (fun x : ℝ ↦ Real.sqrt ((t i.succ : ℝ) - t i.castSucc) * x)
        from by fun_prop).aemeasurable
  refine ⟨hG.measurable.comp_aemeasurable hB, ?_⟩
  change P.map (G ∘ B) = _
  rw [hYZ, hi.map_fun_eq_pi_map (fun i ↦ (hZi i).aemeasurable)]
  congr 1
  funext i
  exact (hZi i).map_eq

private theorem walk_limit_brownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {S : (n : ℕ) → Ω → Signs (n + 1)}
    {B : Ω → Path} (hS : ∀ n, HasLaw (S n) (fairSigns (n + 1)) P)
    (hB : AEMeasurable B P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPath (n + 1) (S n ω)) atTop (𝓝 (B ω))) :
    IsBrownianOnUnit P B := by
  refine ⟨hB, ?_, ?_, ?_⟩
  · filter_upwards [hlim] with ω hω
    let t₀ : Time := ⟨0, le_rfl, zero_le_one⟩
    have hcont : Continuous (fun x : Path ↦ x t₀) := continuous_eval_const t₀
    have h := (hcont.tendsto (B ω)).comp hω
    have hz (n : ℕ) : walkPath (n + 1) (S n ω) t₀ = 0 := by
      change (∑ j : Fin (n + 1), signValue (S n ω j) * ramp ((n + 1 : ℕ) * (t₀ : ℝ) - j)) /
        Real.sqrt (n + 1 : ℕ) = _
      have hzero (j : Fin (n + 1)) :
          ramp ((n + 1 : ℕ) * (t₀ : ℝ) - j) = 0 := by
        apply max_eq_left
        apply (min_le_right _ _).trans
        change ((n + 1 : ℕ) : ℝ) * 0 - (j : ℝ) ≤ 0
        simp
      simp only [hzero, mul_zero, Finset.sum_const_zero, zero_div]
    change Tendsto (fun n ↦ walkPath (n + 1) (S n ω) t₀) atTop (𝓝 (B ω t₀)) at h
    simp_rw [hz] at h
    exact (tendsto_const_nhds_iff.1 h).symm
  · intro k t ht
    have hl := walk_increments_limit_law hS hB hlim t ht
    have he (i : Fin k) := (measurePreserving_eval
      (fun i : Fin k ↦ gaussianReal 0 (nndist (t i.succ : ℝ) (t i.castSucc : ℝ))) i).hasLaw
    have hh (i : Fin k) := HasLaw.comp (he i) hl
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hh i).aemeasurable)).2
    change P.map (fun ω (i : Fin k) ↦ B ω (t i.succ) - B ω (t i.castSucc)) = _
    rw [hl.map_eq]
    congr 1
    funext i
    exact (hh i).map_eq.symm
  · intro s t hst
    let l : Fin 2 → Time := Fin.cases s (fun _ ↦ t)
    have hl : Monotone l := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · exact le_rfl
      · exact hst
      · exact ((by decide : ¬ ((1 : Fin 2) ≤ 0)) hab).elim
      · exact le_rfl
    have hh := walk_increments_limit_law hS hB hlim l hl
    have he := (measurePreserving_eval
      (fun i : Fin 1 ↦ gaussianReal 0 (nndist (l i.succ : ℝ) (l i.castSucc : ℝ))) 0).hasLaw
    exact HasLaw.comp he hh


open Set


private theorem subgaussian_signValue : HasSubgaussianMGF signValue 1 fairBool := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (a := -1) (b := 1) signValue_measurable.aemeasurable
    (ae_of_all _ fun b ↦ by cases b <;> norm_num [signValue]) integral_signValue
  convert h using 1
  ext
  norm_num [NNReal.coe_pow, NNReal.coe_div, Real.norm_eq_abs]

private theorem subgaussian_walk_increment {n : ℕ} (hn : 0 < n) (s t : Time) (hst : s ≤ t) :
    HasSubgaussianMGF (fun u : Signs n ↦ walkPath n u t - walkPath n u s)
      ⟨(t : ℝ) - s, sub_nonneg.mpr hst⟩ (fairSigns n) := by
  let d (j : Fin n) := ramp (n * (t : ℝ) - j) - ramp (n * (s : ℝ) - j)
  let w (j : Fin n) := d j / Real.sqrt n
  have hd (j : Fin n) : 0 ≤ d j := sub_nonneg.mpr (ramp_mono (by gcongr))
  have hd1 (j : Fin n) : d j ≤ 1 := by
    unfold d ramp
    have h : max 0 (min 1 ((n : ℝ) * (t : ℝ) - j)) ≤ 1 :=
      max_le zero_le_one (min_le_left _ _)
    linarith [le_max_left 0 (min 1 ((n : ℝ) * (s : ℝ) - j))]
  have hsum : ∑ j : Fin n, d j = (n : ℝ) * ((t : ℝ) - s) := by
    simp [d, Finset.sum_sub_distrib, sum_ramp, mul_sub]
  have hsw : ∑ j : Fin n, w j ^ 2 ≤ (t : ℝ) - s := by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [w, div_pow, Real.sq_sqrt hnR.le, ← Finset.sum_div]
    apply (div_le_iff₀ hnR).2
    rw [mul_comm, ← hsum]
    exact Finset.sum_le_sum (fun j _ ↦ by nlinarith [mul_nonneg (hd j) (sub_nonneg.mpr (hd1 j))])
  let X (j : Fin n) (u : Signs n) := w j * signValue (u j)
  let v (j : Fin n) : ℝ≥0 := ⟨w j ^ 2, sq_nonneg _⟩
  have hi : iIndepFun X (fairSigns n) := by
    rw [fairSigns_infinitePi]
    exact iIndepFun_infinitePi (X := fun j b ↦ w j * signValue b)
      (fun _ ↦ Measurable.of_discrete)
  have hX (j : Fin n) : HasSubgaussianMGF (X j) (v j) (fairSigns n) := by
    rw [fairSigns_infinitePi]
    have hj := measurePreserving_eval_infinitePi (fun _ : Fin n ↦ fairBool) j
    have hh : HasSubgaussianMGF signValue 1
        ((Measure.infinitePi (fun _ : Fin n ↦ fairBool)).map (fun u ↦ u j)) := by
      rw [hj.map_eq]
      exact subgaussian_signValue
    have hx := (HasSubgaussianMGF.of_map hj.measurable.aemeasurable hh).const_mul (w j)
    change HasSubgaussianMGF (X j) (v j * (1 : ℝ≥0))
      (Measure.infinitePi (fun _ : Fin n ↦ fairBool)) at hx
    simpa only [mul_one] using hx
  have h := HasSubgaussianMGF.sum_of_iIndepFun hi (s := Finset.univ) (fun j _ ↦ hX j)
  have heq (u : Signs n) : (∑ j : Fin n, X j u) = walkPath n u t - walkPath n u s := by
    change _ = (∑ j : Fin n, signValue (u j) * ramp (n * (t : ℝ) - j)) / Real.sqrt n -
      (∑ j : Fin n, signValue (u j) * ramp (n * (s : ℝ) - j)) / Real.sqrt n
    rw [← sub_div, ← Finset.sum_sub_distrib]
    simp only [X, w, d, div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hh := h.congr (ae_of_all _ heq)
  refine ⟨hh.integrable_exp_mul, fun r ↦ (hh.mgf_le r).trans ?_⟩
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by positivity))
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg r)
  change ((∑ j : Fin n, v j : ℝ≥0) : ℝ) ≤ (t : ℝ) - s
  rw [NNReal.coe_sum]
  exact hsw


/-- Nested grids give summable bounds for the failure of the increment tests. -/
private def resolution (k : ℕ) := 64 ^ k

private theorem resolution_pos (k : ℕ) : 0 < resolution k := by
  unfold resolution
  positivity

private theorem resolution_succ (k : ℕ) : resolution (k + 1) = 64 * resolution k := by
  simp [resolution, pow_succ, mul_comm]

private theorem gridIndex_parent (k : ℕ) (t : Time) :
    gridIndex (resolution (k + 1)) t / 64 = gridIndex (resolution k) t := by
  have hn : (0 : ℝ) ≤ resolution k := by positivity
  have ht := t.property.1
  have hnt : 0 ≤ (resolution k : ℝ) * (t : ℝ) := mul_nonneg hn ht
  have hnt' : 0 ≤ (resolution (k + 1) : ℝ) * (t : ℝ) := by positivity
  have hcast : (resolution (k + 1) : ℝ) * (t : ℝ) = 64 * ((resolution k : ℝ) * (t : ℝ)) := by
    rw [resolution_succ, Nat.cast_mul]
    norm_num
    ring
  apply Nat.le_antisymm
  · rw [Nat.div_le_iff_le_mul_add_pred (by decide)]
    have hh : gridIndex (resolution (k + 1)) t < (gridIndex (resolution k) t + 1) * 64 := by
      rw [gridIndex, Nat.floor_lt hnt', hcast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one _) (by norm_num : (0 : ℝ) < 64)).trans_eq (mul_comm _ _)
    omega
  · rw [Nat.le_div_iff_mul_le (by decide)]
    change gridIndex (resolution k) t * 64 ≤ ⌊(resolution (k + 1) : ℝ) * (t : ℝ)⌋₊
    rw [Nat.le_floor_iff hnt', hcast, Nat.cast_mul]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm _ (64 : ℝ)]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hnt) (by norm_num)

private def parentIndex (k : ℕ) (i : Fin (resolution (k + 1) + 1)) :
    Fin (resolution k + 1) :=
  ⟨i.val / 64, by
    have hi : i.val < 64 * resolution k + 1 := by
      simpa only [← resolution_succ] using i.isLt
    omega⟩

private theorem parentDist (k : ℕ) (i : Fin (resolution (k + 1) + 1)) :
    (meshPoint (resolution k) (parentIndex k i) : ℝ) ≤
        (meshPoint (resolution (k + 1)) i : ℝ) ∧
      (meshPoint (resolution (k + 1)) i : ℝ) -
        (meshPoint (resolution k) (parentIndex k i) : ℝ) ≤ (resolution k : ℝ)⁻¹ := by
  have hp : (0 : ℝ) < resolution k := by exact_mod_cast resolution_pos k
  change ((i.val / 64 : ℕ) : ℝ) / resolution k ≤ (i : ℝ) / resolution (k + 1) ∧
    (i : ℝ) / resolution (k + 1) - ((i.val / 64 : ℕ) : ℝ) / resolution k ≤ (resolution k : ℝ)⁻¹
  have he : ((64 * (i.val / 64) + i.val % 64 : ℕ) : ℝ) = (i.val : ℝ) := by
    exact_mod_cast Nat.div_add_mod i.val 64
  push_cast at he
  have hm : ((i.val % 64 : ℕ) : ℝ) < 64 := by exact_mod_cast Nat.mod_lt i.val (by decide : 0 < 64)
  have hm' : (0 : ℝ) ≤ (i.val % 64 : ℕ) := by positivity
  have hc : (resolution (k + 1) : ℝ) = 64 * (resolution k : ℝ) := by
    exact_mod_cast resolution_succ k
  rw [hc]
  rw [← div_div, div_le_div_iff_of_pos_right hp, ← sub_div, ← one_div,
    div_le_div_iff_of_pos_right hp, le_div_iff₀ (by norm_num : (0 : ℝ) < 64)]
  constructor <;> linarith

private noncomputable def coarseIncrement (k : ℕ) (i : Fin (resolution (k + 1) + 1)) (x : Path) : ℝ :=
  x (meshPoint (resolution (k + 1)) i) - x (meshPoint (resolution k) (parentIndex k i))

private theorem measureReal_abs_ge_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {v : ℝ≥0}
    (h : HasSubgaussianMGF Y v P) {e : ℝ} (he : 0 ≤ e) :
    P.real {ω | e ≤ |Y ω|} ≤ 2 * Real.exp (-e ^ 2 / (2 * (v : ℝ))) := by
  have hu : {ω | e ≤ |Y ω|} = {ω | e ≤ Y ω} ∪ {ω | e ≤ -Y ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, le_abs', le_neg]
    exact or_comm
  rw [hu]
  apply (measureReal_union_le _ _).trans
  have h₁ := h.measure_ge_le he
  have h₂ : P.real {ω | e ≤ -Y ω} ≤ Real.exp (-e ^ 2 / (2 * (v : ℝ))) := h.neg.measure_ge_le he
  linarith

private theorem exp_neg_le_inv_sq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ 4 / x ^ 2 := by
  have h : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have hsq : (x / 2) ^ 2 ≤ Real.exp (x / 2) ^ 2 := by gcongr <;> positivity
  rw [pow_two (Real.exp _), ← Real.exp_add, add_halves] at hsq
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos hx)]
  nlinarith

private theorem increment_tail_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {v : ℝ≥0}
    (h : HasSubgaussianMGF Y v P) {V a : ℝ} (hV : 0 < V) (hv : (v : ℝ) ≤ V)
    (ha : 0 < a) :
    P {ω | a < |Y ω|} ≤ ENNReal.ofReal (32 * V ^ 2 / a ^ 4) := by
  by_cases hvz : v = 0
  · subst v
    have hzero := h.ae_eq_zero_of_hasSubgaussianMGF_zero
    have hz : P {ω | a < |Y ω|} = 0 := by
      have hae : ∀ᵐ ω ∂P, ¬ a < |Y ω| := by
        filter_upwards [hzero] with ω hω
        simpa [hω] using ha.le
      simpa only [not_not] using (ae_iff.1 hae)
    simp [hz]
  have hvp : (0 : ℝ) < v := by exact_mod_cast pos_of_ne_zero hvz
  have hcomp : -a ^ 2 / (2 * (v : ℝ)) ≤ -(a ^ 2 / (2 * V)) := by
    rw [neg_div, neg_le_neg_iff]
    gcongr
  have hr : P.real {ω | a ≤ |Y ω|} ≤ 32 * V ^ 2 / a ^ 4 := calc
    _ ≤ 2 * Real.exp (-a ^ 2 / (2 * (v : ℝ))) := measureReal_abs_ge_of_subgaussian h ha.le
    _ ≤ 2 * Real.exp (-(a ^ 2 / (2 * V))) := by gcongr
    _ ≤ 2 * (4 / (a ^ 2 / (2 * V)) ^ 2) := by
      gcongr
      exact exp_neg_le_inv_sq (by positivity)
    _ = _ := by field_simp; ring
  have hrr := ENNReal.ofReal_le_ofReal hr
  rw [ofReal_measureReal] at hrr
  exact (measure_mono (show {ω | a < |Y ω|} ⊆ {ω | a ≤ |Y ω|} from fun w hw ↦ show a ≤ |Y w| from le_of_lt (show a < |Y w| from hw))).trans hrr

private theorem walk_coarse_tail (n k : ℕ) (i : Fin (resolution (k + 1) + 1))
    {m : ℝ} (hm : 0 < m) :
    fairSigns (n + 1) {u | m * (1 / 2 : ℝ) ^ k < |coarseIncrement k i (walkPath (n + 1) u)|} ≤
      ENNReal.ofReal (32 / m ^ 4 * (1 / 256 : ℝ) ^ k) := by
  obtain ⟨hle, hdist⟩ := parentDist k i
  have h := subgaussian_walk_increment (Nat.succ_pos n) _ _ hle
  have hV : (0 : ℝ) < (resolution k : ℝ)⁻¹ := by
    have := resolution_pos k
    positivity
  refine (increment_tail_bound h hV hdist (show 0 < m * (1 / 2 : ℝ) ^ k by positivity)).trans_eq ?_
  congr 1
  change 32 * (resolution k : ℝ)⁻¹ ^ 2 / (m * (1 / 2 : ℝ) ^ k) ^ 4 =
    32 / m ^ 4 * (1 / 256 : ℝ) ^ k
  simp only [resolution, Nat.cast_pow, Nat.cast_ofNat, mul_pow, ← inv_pow]
  rw [show (((64 : ℝ)⁻¹) ^ k) ^ 2 = (((64 : ℝ)⁻¹) ^ 2) ^ k by rw [← pow_mul, ← pow_mul, mul_comm],
    show (((1 / 2 : ℝ) ^ k) ^ 4) = ((1 / 2 : ℝ) ^ 4) ^ k by rw [← pow_mul, ← pow_mul, mul_comm]]
  rw [show (1 / 256 : ℝ) = ((64 : ℝ)⁻¹) ^ 2 / (1 / 2) ^ 4 by norm_num,
    div_pow]
  ring_nf
  norm_num
  rw [mul_assoc ((m ^ 4)⁻¹), ← mul_pow]
  norm_num

private def zeroTime : Time := ⟨0, by simp⟩
private def oneTime : Time := ⟨1, by simp⟩

private theorem walkPath_zero (n : ℕ) (u : Signs n) : walkPath n u zeroTime = 0 := by
  change (∑ j : Fin n, signValue (u j) * ramp (n * (0 : ℝ) - j)) / Real.sqrt n = _
  have hr (j : Fin n) : ramp (0 - (j : ℝ)) = 0 := by
    apply max_eq_left
    exact (min_le_right _ _).trans (by simp)
  simp only [mul_zero, hr, Finset.sum_const_zero, zero_div]

private theorem walk_terminal_tail (n : ℕ) {a : ℝ} (ha : 0 < a) :
    fairSigns (n + 1) {u | a < |walkPath (n + 1) u oneTime|} ≤ ENNReal.ofReal (32 / a ^ 4) := by
  have h := subgaussian_walk_increment (Nat.succ_pos n) zeroTime oneTime (by change (0 : ℝ) ≤ 1; norm_num)
  simpa only [walkPath_zero, sub_zero, one_pow, mul_one] using
    (increment_tail_bound h (V := 1) zero_lt_one (by change (1 : ℝ) - 0 ≤ 1; norm_num) ha)

private theorem walk_bad_level (n k : ℕ) {m : ℝ} (hm : 0 < m) :
    fairSigns (n + 1) {u | ∃ i, m * (1 / 2 : ℝ) ^ k < |coarseIncrement k i (walkPath (n + 1) u)|} ≤
      ENNReal.ofReal (2080 / m ^ 4 * (1 / 4 : ℝ) ^ k) := by
  rw [show {u | ∃ i, m * (1 / 2 : ℝ) ^ k < |coarseIncrement k i (walkPath (n + 1) u)|} =
    ⋃ i : Fin (resolution (k + 1) + 1), {u | m * (1 / 2 : ℝ) ^ k <
      |coarseIncrement k i (walkPath (n + 1) u)|} by ext; simp]
  apply (measure_iUnion_le _).trans
  rw [tsum_fintype]
  apply (Finset.sum_le_sum (fun i _ ↦ walk_coarse_tail n k i hm)).trans
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hcard : ((resolution (k + 1) + 1 : ℕ) : ℝ) ≤ 65 * (64 : ℝ) ^ k := by
    simp only [resolution, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [pow_succ (64 : ℝ)]
    have h : 1 ≤ (64 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith
  calc
    _ ≤ (65 * (64 : ℝ) ^ k) * (32 / m ^ 4 * (1 / 256 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      rw [show (1 / 4 : ℝ) = 64 * (1 / 256) by norm_num, mul_pow]
      ring

private theorem walk_bad_tail (n L : ℕ) {m : ℝ} (hm : 0 < m) :
    fairSigns (n + 1) {u | ∃ k ≥ L, ∃ i, m * (1 / 2 : ℝ) ^ k <
      |coarseIncrement k i (walkPath (n + 1) u)|} ≤
      ENNReal.ofReal ( (8320 / 3) / m ^ 4 * (1 / 4 : ℝ) ^ L) := by
  rw [show {u | ∃ k ≥ L, ∃ i, m * (1 / 2 : ℝ) ^ k <
      |coarseIncrement k i (walkPath (n + 1) u)|} =
    ⋃ j : ℕ, {u | ∃ i, m * (1 / 2 : ℝ) ^ (L + j) <
      |coarseIncrement (L + j) i (walkPath (n + 1) u)|} by
    ext u
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨k, hk, h⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
      exact ⟨j, h⟩
    · rintro ⟨j, h⟩
      exact ⟨L + j, Nat.le_add_right _ _, h⟩]
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum (fun j ↦ walk_bad_level n (L + j) hm)).trans
  have hs : Summable (fun j : ℕ ↦ 2080 / m ^ 4 * (1 / 4 : ℝ) ^ (L + j)) := by
    simp_rw [pow_add, ← mul_assoc]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs]
  refine le_of_eq (congrArg ENNReal.ofReal ?_)
  simp_rw [pow_add, ← mul_assoc]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

private def pathGood (m : ℕ) : Set Path :=
  {x | |x oneTime| ≤ (m : ℝ) + 1 ∧
    ∀ k i, |coarseIncrement k i x| ≤ ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ k}

private def pathGoodCut (m L : ℕ) : Set Path :=
  {x | |x oneTime| ≤ (m : ℝ) + 1 ∧
    ∀ k : Fin L, ∀ i, |coarseIncrement k.val i x| ≤ ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ k.val}

private theorem walk_bad_good (n m : ℕ) :
    fairSigns (n + 1) {u | walkPath (n + 1) u ∉ pathGood m} ≤
      ENNReal.ofReal (4096 / ((m : ℝ) + 1) ^ 4) := by
  rw [show {u | walkPath (n + 1) u ∉ pathGood m} =
    {u | (m : ℝ) + 1 < |walkPath (n + 1) u oneTime|} ∪
      {u | ∃ k ≥ 0, ∃ i, ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ k <
      |coarseIncrement k i (walkPath (n + 1) u)|} by
    ext
    simp only [mem_setOf_eq, mem_union, pathGood, not_and_or, not_le, not_forall, zero_le, true_and]]
  apply (measure_union_le _ _).trans
  apply (add_le_add (walk_terminal_tail n (by positivity))
    (walk_bad_tail n 0 (by positivity))).trans
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simp only [pow_zero, mul_one, ← add_div]
  gcongr
  norm_num

private theorem gridTime_parent (k : ℕ) (t : Time) :
    meshPoint (resolution k)
      (parentIndex k ⟨gridIndex (resolution (k + 1)) t,
        Nat.lt_succ_of_le (gridIndex_le _ _)⟩) = gridTime (resolution k) t := by
  congr 1
  apply Fin.ext
  exact gridIndex_parent k t

private theorem gridTime_tendsto (t : Time) :
    Tendsto (fun k ↦ gridTime (resolution k) t) atTop (𝓝 t) := by
  apply tendsto_subtype_rng.2
  have hres : Tendsto (fun k ↦ (resolution k : ℝ)) atTop atTop := by
    simpa only [resolution, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 64))
  have hinv := tendsto_inv_atTop_zero.comp hres
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun k ↦ (t : ℝ) - (resolution k : ℝ)⁻¹) atTop (𝓝 (t : ℝ)) by
      simpa using tendsto_const_nhds.sub hinv)
    tendsto_const_nhds
  · intro k
    have hp : (0 : ℝ) < resolution k := by exact_mod_cast resolution_pos k
    have hf := Nat.lt_floor_add_one ((resolution k : ℝ) * (t : ℝ))
    change (t : ℝ) - (resolution k : ℝ)⁻¹ ≤ (gridIndex (resolution k) t : ℝ) / resolution k
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne', mul_comm (t : ℝ)]
    linarith [show (resolution k : ℝ) * (t : ℝ) < (gridIndex (resolution k) t : ℝ) + 1 from hf]
  · exact fun k ↦ gridTime_le (resolution_pos k) t

private theorem pathGood_approx {x : Path} {m : ℕ} (h : x ∈ pathGood m) (t : Time) (k : ℕ) :
    dist (x (gridTime (resolution k) t)) (x t) ≤ 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ k := by
  have hstep (j : ℕ) :
      dist (x (gridTime (resolution j) t)) (x (gridTime (resolution (j + 1)) t)) ≤
        ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ j := by
    let i : Fin (resolution (j + 1) + 1) := ⟨gridIndex (resolution (j + 1)) t,
      Nat.lt_succ_of_le (gridIndex_le _ _)⟩
    have hh := h.2 j i
    rw [dist_comm, Real.dist_eq]
    change |x (meshPoint (resolution (j + 1)) i) - x (gridTime (resolution j) t)| ≤ _
    simpa only [coarseIncrement, i, gridTime_parent] using hh
  have hlim := (x.continuous.tendsto t).comp (gridTime_tendsto t)
  have hb := dist_le_of_le_geometric_of_tendsto (C := (m : ℝ) + 1) (1 / 2 : ℝ) (by norm_num) hstep hlim k
  exact hb.trans_eq (by ring)

private theorem pathGood_eval_bound {x : Path} {m : ℕ} (h : x ∈ pathGood m)
    (h0 : x zeroTime = 0) (t : Time) :
    |x t| ≤ 3 * ((m : ℝ) + 1) := by
  have hbase : |x (gridTime (resolution 0) t)| ≤ (m : ℝ) + 1 := by
    have hi : gridIndex 1 t ≤ 1 := gridIndex_le _ _
    change |x (gridTime 1 t)| ≤ (m : ℝ) + 1
    rcases (show gridIndex 1 t = 0 ∨ gridIndex 1 t = 1 by omega) with h | h
    · have he : gridTime 1 t = zeroTime := by
        apply Subtype.ext
        simp [gridTime, meshPoint, zeroTime, h]
      rw [he, h0, abs_zero]
      positivity
    · have he : gridTime 1 t = oneTime := by
        apply Subtype.ext
        simp [gridTime, meshPoint, oneTime, h]
      rw [he]
      exact ‹x ∈ pathGood m›.1
  have hb := pathGood_approx h t 0
  rw [dist_comm, Real.dist_eq, pow_zero, mul_one] at hb
  calc
    |x t| ≤ |x t - x (gridTime (resolution 0) t)| + |x (gridTime (resolution 0) t)| := by
      simpa only [sub_add_cancel] using abs_add_le (x t - x (gridTime (resolution 0) t)) (x (gridTime (resolution 0) t))
    _ ≤ _ := by linarith


private noncomputable def uniform01 : Measure ℝ := volume.restrict (Ico 0 1)

private instance : IsProbabilityMeasure uniform01 := by
  constructor
  simp [uniform01, Real.volume_Ico]

private noncomputable def uniformFin (n : ℕ) (hn : 0 < n) (u : ℝ) : Fin n :=
  ⟨min ⌊(n : ℝ) * u⌋₊ (n - 1), lt_of_le_of_lt (min_le_right _ _) (by omega)⟩

private theorem uniformFin_measurable (n : ℕ) (hn : 0 < n) : Measurable (uniformFin n hn) := by
  refine measurable_to_countable' ?_
  intro i
  rw [show uniformFin n hn ⁻¹' {i} = (fun u : ℝ ↦ min ⌊(n : ℝ) * u⌋₊ (n - 1)) ⁻¹' {i.val} by
    ext u
    exact Fin.val_inj.symm]
  exact (Measurable.min (Measurable.nat_floor (by fun_prop : Measurable (fun u : ℝ ↦ (n : ℝ) * u))) measurable_const)
    (measurableSet_singleton _)

private theorem uniformFin_val {n : ℕ} {hn : 0 < n} {u : ℝ} (hu : u ∈ Ico 0 1) :
    (uniformFin n hn u : ℕ) = ⌊(n : ℝ) * u⌋₊ := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ⌊(n : ℝ) * u⌋₊ < n :=
    (Nat.floor_lt (mul_nonneg hnr.le hu.1)).2 (by simpa using mul_lt_mul_of_pos_left hu.2 hnr)
  exact min_eq_left (by omega)

private theorem uniformFin_monotone (n : ℕ) (hn : 0 < n) : Monotone (uniformFin n hn) :=
  fun _ _ h ↦ min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))) le_rfl

private theorem uniformFin_map (n : ℕ) (hn : 0 < n) :
    uniform01.map (uniformFin n hn) = (@PMF.uniformOfFintype (Fin n) _ ⟨⟨0, hn⟩⟩).toMeasure := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  apply Measure.ext_of_singleton
  intro i
  rw [Measure.map_apply (uniformFin_measurable n hn) (measurableSet_singleton _), uniform01,
    Measure.restrict_apply (measurableSet_singleton _ |> (uniformFin_measurable n hn)),
    PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply, Fintype.card_fin]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hset : uniformFin n hn ⁻¹' {i} ∩ Ico (0 : ℝ) 1 =
      Ico ((i : ℝ) / n) (((i : ℝ) + 1) / n) := by
    ext u
    by_cases hu : u ∈ Ico (0 : ℝ) 1
    · simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, hu, and_true, mem_Ico]
      rw [← Fin.val_inj, uniformFin_val hu, Nat.floor_eq_iff (mul_nonneg hnr.le hu.1),
        div_le_iff₀ hnr, lt_div_iff₀ hnr]
      simp [mul_comm]
    · simp only [mem_inter_iff, hu, and_false, false_iff]
      intro hi
      exact hu ⟨(by positivity : 0 ≤ (i : ℝ) / n).trans hi.1,
        hi.2.trans_le ((div_le_iff₀ hnr).2 (by
          rw [one_mul]
          exact_mod_cast i.isLt))⟩
  rw [hset, Real.volume_Ico, ← sub_div, add_sub_cancel_left, one_div, ENNReal.ofReal_inv_of_pos hnr]
  · simp
  · exact measurableSet_singleton _

private noncomputable def uniformOn (α : Type*) [MeasurableSpace α] [Fintype α] [Nonempty α]
    [MeasurableSingletonClass α] (e : Fin (Fintype.card α) ≃ α) (u : ℝ) : α :=
  e (uniformFin (Fintype.card α) Fintype.card_pos u)

private theorem uniformOn_law {α : Type*} [MeasurableSpace α] [Fintype α] [Nonempty α]
    [MeasurableSingletonClass α] (e : Fin (Fintype.card α) ≃ α) :
    HasLaw (uniformOn α e) (PMF.uniformOfFintype α).toMeasure uniform01 := by
  have he : Measurable e := Measurable.of_discrete
  refine ⟨(he.comp (uniformFin_measurable _ _)).aemeasurable, ?_⟩
  change uniform01.map (e ∘ uniformFin (Fintype.card α) Fintype.card_pos) = _
  rw [← Measure.map_map he (uniformFin_measurable _ _), uniformFin_map]
  apply Measure.ext_of_singleton
  intro x
  rw [Measure.map_apply he (measurableSet_singleton _), show e ⁻¹' {x} = {e.symm x} by
    ext z
    exact e.apply_eq_iff_eq_symm_apply,
    PMF.toMeasure_apply_singleton, PMF.toMeasure_apply_singleton, PMF.uniformOfFintype_apply,
    PMF.uniformOfFintype_apply, Fintype.card_fin] <;> exact measurableSet_singleton _

open Classical in
private noncomputable def testCode {E : Type*} (T : ℕ → Set E) : ℕ → E → ℕ
  | 0, _ => 0
  | k + 1, x => 2 * testCode T k x + if x ∈ T k then 1 else 0

private theorem testCode_lt {E : Type*} (T : ℕ → Set E) (k : ℕ) (x : E) :
    testCode T k x < 2 ^ k := by
  induction k with
  | zero => simp [testCode]
  | succ k ih =>
    rw [testCode, pow_succ]
    split <;> omega

private theorem testCode_le_of_le {E : Type*} (T : ℕ → Set E) {x y : E} {a b : ℕ}
    (hab : a ≤ b) (h : testCode T b x ≤ testCode T b y) : testCode T a x ≤ testCode T a y := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b hab ih =>
    apply ih
    simp only [testCode] at h
    split at h <;> split at h <;> omega

private theorem testCode_mem_iff_of_eq {E : Type*} (T : ℕ → Set E) {x y : E} {k : ℕ}
    (h : testCode T (k + 1) x = testCode T (k + 1) y) : x ∈ T k ↔ y ∈ T k := by
  simp only [testCode] at h
  by_cases hx : x ∈ T k <;> by_cases hy : y ∈ T k <;> simp [hx, hy] at h ⊢ <;> omega

private noncomputable def sortedEquiv {α : Type*} [Fintype α] (f : α → ℕ) :
    Fin (Fintype.card α) ≃ α :=
  let e := (Fintype.equivFin α).symm
  (Tuple.sort (f ∘ e)).trans e

private theorem sortedEquiv_mono {α : Type*} [Fintype α] (f : α → ℕ) :
    Monotone (f ∘ sortedEquiv f) :=
  fun _ _ h ↦ Tuple.monotone_sort (f ∘ (Fintype.equivFin α).symm) h

private theorem below_prob_bounds {f : ℝ → ℕ} (hm : Monotone f)
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (j : ℕ) :
    (f u < j → u ≤ uniform01.real {v | f v < j}) ∧
      (j ≤ f u → uniform01.real {v | f v < j} ≤ u) := by
  have hh : uniform01.real (Ico (0 : ℝ) u) = u := by
    rw [measureReal_def, uniform01, Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.2 (Ico_subset_Ico_right hu.2.le), Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal hu.1]
  constructor
  · intro h
    rw [← hh]
    exact measureReal_mono fun v hv ↦ (hm hv.2.le).trans_lt h
  · intro h
    rw [← hh]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    exact measure_mono_ae (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with v hv hlt
      exact ⟨hv.1, lt_of_not_ge fun hvu ↦ (not_lt_of_ge (h.trans (hm hvu))) hlt⟩)

/-- Put the finite laws on a common uniform seed by sorting the first n tests.
Every fixed prefix of tests then stabilizes away from the limiting cut points. -/
private theorem rank_coupling {α : ℕ → Type*} [∀ n, MeasurableSpace (α n)]
    [∀ n, Fintype (α n)] [∀ n, Nonempty (α n)] [∀ n, MeasurableSingletonClass (α n)]
    {E : Type*} (X : ∀ n, α n → E) (T : ℕ → Set E)
    (hc : ∀ k j : ℕ, ∃ p : ℝ, Tendsto
      (fun n ↦ ((PMF.uniformOfFintype (α n)).toMeasure).real {x | testCode T k (X n x) < j})
        atTop (𝓝 p)) :
    ∃ S : (n : ℕ) → ℝ → α n,
      (∀ n, HasLaw (S n) (PMF.uniformOfFintype (α n)).toMeasure uniform01) ∧
      ∀ᵐ u ∂uniform01, ∀ k, ∃ N : ℕ, ∀ n ≥ N, X n (S n u) ∈ T k ↔ X N (S N u) ∈ T k := by
  classical
  let S (n : ℕ) := uniformOn (α n) (sortedEquiv (testCode T n ∘ X n))
  have hS (n : ℕ) : HasLaw (S n) (PMF.uniformOfFintype (α n)).toMeasure uniform01 :=
    uniformOn_law _
  refine ⟨S, hS, ?_⟩
  choose p hp using hc
  have hne : ∀ᵐ u ∂uniform01, ∀ k j, u ≠ p k j := by
    simp only [ae_all_iff]
    intro k j
    rw [ae_iff]
    simp [uniform01, Measure.restrict_apply]
  filter_upwards [hne, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ico] with u hu h01
  intro k
  let f (n : ℕ) (v : ℝ) := testCode T (k + 1) (X n (S n v))
  have hcomp (j : ℕ) :
      ∀ᶠ n in atTop, f n u < j ↔ u < p (k + 1) j := by
    have hp' (n : ℕ) :
        uniform01.real {v | f n v < j} =
          ((PMF.uniformOfFintype (α n)).toMeasure).real {x | testCode T (k + 1) (X n x) < j} := by
      rw [← (hS n).map_eq]
      simp only [measureReal_def]
      rw [Measure.map_apply_of_aemeasurable
        (hS n).aemeasurable MeasurableSet.of_discrete]
      rfl
    have hlim : Tendsto (fun n ↦ uniform01.real {v | f n v < j}) atTop (𝓝 (p (k + 1) j)) :=
      (hp (k + 1) j).congr fun n ↦ (hp' n).symm
    have hbound : ∀ᶠ n in atTop, (f n u < j → u ≤ uniform01.real {v | f n v < j}) ∧
        (j ≤ f n u → uniform01.real {v | f n v < j} ≤ u) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      apply below_prob_bounds ?_ h01
      intro a b hab
      apply testCode_le_of_le T hn
      exact sortedEquiv_mono (testCode T n ∘ X n) (uniformFin_monotone _ _ hab)
    rcases lt_or_gt_of_ne (hu (k + 1) j) with h | h
    · filter_upwards [hbound, hlim.eventually (eventually_gt_nhds h)] with n hb hl
      simp only [h, iff_true]
      exact lt_of_not_ge fun hge ↦ (not_le_of_gt hl) (hb.2 hge)
    · filter_upwards [hbound, hlim.eventually (eventually_lt_nhds h)] with n hb hl
      simp only [not_lt_of_ge h.le, iff_false]
      exact fun hlt ↦ (not_le_of_gt hl) (hb.1 hlt)
  have hf : ∀ᶠ n in atTop, ∀ j : Fin (2 ^ (k + 1)), f n u < j.val ↔ u < p (k + 1) j.val :=
    Filter.eventually_all.2 fun j ↦ hcomp j.val
  obtain ⟨N, hN⟩ := eventually_atTop.1 hf
  refine ⟨N, fun n hn ↦ testCode_mem_iff_of_eq T ?_⟩
  change f n u = f N u
  apply le_antisymm
  · by_contra! h
    let j : Fin (2 ^ (k + 1)) := ⟨f n u, testCode_lt T _ _⟩
    exact (lt_irrefl (f n u)) ((hN n hn j).2 ((hN N le_rfl j).1 h))
  · by_contra! h
    let j : Fin (2 ^ (k + 1)) := ⟨f N u, testCode_lt T _ _⟩
    exact (lt_irrefl (f N u)) ((hN N le_rfl j).2 ((hN n hn j).1 h))


private theorem mesh_mono (d : ℕ) : Monotone (meshPoint d) := by
  intro i j h
  change (i : ℝ) / d ≤ (j : ℝ) / d
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

private noncomputable def gridIncrements (K : ℕ) (x : Path) (i : Fin (resolution K)) : ℝ :=
  x (meshPoint (resolution K) i.succ) - x (meshPoint (resolution K) i.castSucc)

private noncomputable def gridGaussian (K : ℕ) (v : Fin (resolution K) → ℝ)
    (i : Fin (resolution K)) : ℝ :=
  Real.sqrt ((meshPoint (resolution K) i.succ : ℝ) - meshPoint (resolution K) i.castSucc) * v i

private noncomputable def stdProduct (K : ℕ) : Measure (Fin (resolution K) → ℝ) :=
  Measure.pi fun _ ↦ gaussianReal 0 1

private instance (K : ℕ) : IsProbabilityMeasure (stdProduct K) := by
  unfold stdProduct
  infer_instance

private theorem gridGaussian_continuous (K : ℕ) : Continuous (gridGaussian K) := by
  apply continuous_pi
  intro i
  change Continuous (fun v : Fin (resolution K) → ℝ ↦
    Real.sqrt ((meshPoint (resolution K) i.succ : ℝ) - meshPoint (resolution K) i.castSucc) * v i)
  fun_prop

private theorem grid_clt (K : ℕ) :
    TendstoInDistribution (fun n ↦ gridIncrements K ∘ walkPath (n + 1)) atTop
      (gridGaussian K) (fun n ↦ fairSigns (n + 1)) (stdProduct K) :=
  walk_joint_clt _ (mesh_mono _)

private noncomputable def gridSum (K : ℕ) (i : Fin (resolution K + 1))
    (v : Fin (resolution K) → ℝ) : ℝ :=
  ∑ j : Fin i.val, v (Fin.castLE (Nat.le_of_lt_succ i.isLt) j)

private theorem gridSum_continuous (K : ℕ) (i : Fin (resolution K + 1)) :
    Continuous (gridSum K i) := by
  unfold gridSum
  fun_prop

private theorem gridSum_gridIncrements (K : ℕ) (i : Fin (resolution K + 1)) (x : Path) :
    gridSum K i (gridIncrements K x) = x (meshPoint (resolution K) i) - x zeroTime := by
  let f (j : ℕ) := x (meshPoint (resolution K)
    ⟨min j (resolution K), Nat.lt_succ_of_le (min_le_right _ _)⟩)
  have hf0 : f 0 = x zeroTime := by
    dsimp only [f]
    apply congrArg x
    apply Subtype.ext
    simp [meshPoint, zeroTime]
  have hfi : f i.val = x (meshPoint (resolution K) i) := by
    dsimp only [f]
    apply congrArg x
    apply congrArg (meshPoint (resolution K))
    apply Fin.ext
    exact min_eq_left (Nat.le_of_lt_succ i.isLt)
  rw [← hfi, ← hf0, ← Finset.sum_range_sub f, ← Fin.sum_univ_eq_sum_range]
  unfold gridSum
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val < resolution K := j.isLt.trans_le (Nat.le_of_lt_succ i.isLt)
  apply congrArg₂ (· - ·)
  · apply congrArg x
    apply congrArg (meshPoint (resolution K))
    apply Fin.ext
    exact (min_eq_left (Nat.succ_le_of_lt hj)).symm
  · apply congrArg x
    apply congrArg (meshPoint (resolution K))
    apply Fin.ext
    exact (min_eq_left hj.le).symm

private theorem mesh_refine {k K : ℕ} (hk : k ≤ K) (i : Fin (resolution k + 1)) :
    ∃ j : Fin (resolution K + 1), meshPoint (resolution K) j = meshPoint (resolution k) i := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hfactor : resolution (k + l) = resolution k * resolution l := by simp [resolution, pow_add]
  let j : Fin (resolution (k + l) + 1) :=
    ⟨i.val * resolution l, Nat.lt_succ_of_le (hfactor ▸
      Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt))⟩
  refine ⟨j, Subtype.ext ?_⟩
  change ((i.val * resolution l : ℕ) : ℝ) / resolution (k + l) = (i : ℝ) / resolution k
  rw [hfactor, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by have := resolution_pos l; positivity)

private theorem scalar_walk_clt (a b : Time) (hab : a ≤ b) :
    TendstoInDistribution (fun n u ↦ walkPath (n + 1) u b - walkPath (n + 1) u a)
      atTop (fun w : Fin 1 → ℝ ↦ Real.sqrt ((b : ℝ) - a) * w 0)
      (fun n ↦ fairSigns (n + 1)) (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1) := by
  let t : Fin 2 → Time := Fin.cases a (fun _ ↦ b)
  have ht : Monotone t := by
    intro i j h
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · exact hab
    · exact ((by decide : ¬ ((1 : Fin 2) ≤ 0)) h).elim
    · exact le_rfl
  exact (walk_joint_clt t ht).continuous_comp (continuous_apply 0)

private theorem scalar_gaussian_law (a b : Time) (hab : a ≤ b) :
    (Measure.pi fun _ : Fin 1 ↦ gaussianReal 0 1).map
      (fun w : Fin 1 → ℝ ↦ Real.sqrt ((b : ℝ) - a) * w 0) =
      gaussianReal 0 ⟨(b : ℝ) - a, sub_nonneg.mpr hab⟩ := by
  have h := gaussianReal_const_mul (measurePreserving_eval
    (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).hasLaw (Real.sqrt ((b : ℝ) - a))
  have he : (⟨(Real.sqrt ((b : ℝ) - a)) ^ 2, sq_nonneg _⟩ : ℝ≥0) =
      ⟨(b : ℝ) - a, sub_nonneg.mpr hab⟩ := Subtype.ext (Real.sq_sqrt (sub_nonneg.mpr hab))
  refine h.map_eq.trans ?_
  rw [mul_zero, mul_one]
  exact congrArg (gaussianReal 0) he

/-- An event represented on every sufficiently fine grid by a continuity set
for the limiting law of the grid increments. -/
private def gridCylinder (A : Set Path) : Prop :=
  ∀ᶠ K in atTop, ∃ U : Set (Fin (resolution K) → ℝ), MeasurableSet U ∧
    ((stdProduct K).map (gridGaussian K)) (frontier U) = 0 ∧
    ∀ n u, walkPath (n + 1) u ∈ A ↔ gridIncrements K (walkPath (n + 1) u) ∈ U

private theorem gridCylinder_congr {A B : Set Path} (hA : gridCylinder A)
    (he : ∀ n u, walkPath (n + 1) u ∈ A ↔ walkPath (n + 1) u ∈ B) : gridCylinder B := by
  filter_upwards [hA] with K h
  obtain ⟨U, hU, hnull, hU'⟩ := h
  exact ⟨U, hU, hnull, fun n u ↦ (he n u).symm.trans (hU' n u)⟩

private theorem gridCylinder_univ : gridCylinder Set.univ :=
  Eventually.of_forall fun _ ↦ ⟨Set.univ, MeasurableSet.univ, by simp, by simp⟩

private theorem gridCylinder_compl {A : Set Path} (hA : gridCylinder A) : gridCylinder Aᶜ := by
  filter_upwards [hA] with K h
  obtain ⟨U, hU, hnull, hU'⟩ := h
  exact ⟨Uᶜ, hU.compl, by simpa only [frontier_compl], fun n u ↦ (hU' n u).not⟩

private theorem gridCylinder_inter {A B : Set Path} (hA : gridCylinder A) (hB : gridCylinder B) :
    gridCylinder (A ∩ B) := by
  filter_upwards [hA, hB] with K ha hb
  obtain ⟨U, hU, hnU, hpU⟩ := ha
  obtain ⟨V, hV, hnV, hpV⟩ := hb
  refine ⟨U ∩ V, hU.inter hV, ?_, fun n u ↦ and_congr (hpU n u) (hpV n u)⟩
  apply measure_mono_null (frontier_inter_subset _ _)
  exact measure_union_null (measure_mono_null inter_subset_left hnU)
    (measure_mono_null inter_subset_right hnV)

private theorem gridCylinder_union {A B : Set Path} (hA : gridCylinder A) (hB : gridCylinder B) :
    gridCylinder (A ∪ B) := by
  simpa only [← compl_union, compl_compl] using
    gridCylinder_compl (gridCylinder_inter (gridCylinder_compl hA) (gridCylinder_compl hB))

private theorem gridCylinder_biInter {ι : Type*} (s : Finset ι) (A : ι → Set Path)
    (h : ∀ i ∈ s, gridCylinder (A i)) : gridCylinder (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gridCylinder_univ
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact gridCylinder_inter (h _ (Finset.mem_insert_self _ _))
      (ih (fun j hj ↦ h _ (Finset.mem_insert_of_mem hj)))

private theorem gridCylinder_event (a b : Time) (hab : a ≤ b)
    (ha : ∀ᶠ K in atTop, ∃ i : Fin (resolution K + 1), meshPoint (resolution K) i = a)
    (hb : ∀ᶠ K in atTop, ∃ i : Fin (resolution K + 1), meshPoint (resolution K) i = b)
    (D : Set ℝ) (hD : MeasurableSet D) (hnull : volume (frontier D) = 0) :
    gridCylinder {x | x b - x a ∈ D} := by
  rcases eq_or_lt_of_le hab with rfl | hab'
  · by_cases hz : (0 : ℝ) ∈ D
    · exact gridCylinder_congr gridCylinder_univ (fun _ _ ↦ by simp [hz])
    · exact gridCylinder_congr (gridCylinder_compl gridCylinder_univ) (fun _ _ ↦ by simp [hz])
  · filter_upwards [ha, hb] with K ha' hb'
    obtain ⟨i, hi⟩ := ha'
    obtain ⟨j, hj⟩ := hb'
    let g (v : Fin (resolution K) → ℝ) := gridSum K j v - gridSum K i v
    have hgc : Continuous g := (gridSum_continuous _ _).sub (gridSum_continuous _ _)
    have heg (x : Path) : g (gridIncrements K x) = x b - x a := by
      simp only [g, gridSum_gridIncrements, hi, hj, sub_sub_sub_cancel_right]
    refine ⟨g ⁻¹' D, hgc.measurable hD, ?_, fun n u ↦ by rw [mem_preimage, heg]⟩
    have hh := (grid_clt K).continuous_comp hgc
    have hh' : TendstoInDistribution
        (fun n u ↦ walkPath (n + 1) u b - walkPath (n + 1) u a) atTop
        (g ∘ gridGaussian K) (fun n ↦ fairSigns (n + 1)) (stdProduct K) := by
      have he : (fun n u ↦ walkPath (n + 1) u b - walkPath (n + 1) u a) =
          (fun n ↦ g ∘ gridIncrements K ∘ walkPath (n + 1)) := by
        funext n u
        exact (heg _).symm
      rw [he]
      exact hh
    have hmap := tendstoInDistribution_unique _ hh' (scalar_walk_clt a b hab)
    rw [scalar_gaussian_law a b hab] at hmap
    apply measure_mono_null (hgc.frontier_preimage_subset D)
    rw [← Measure.map_apply hgc.measurable isClosed_frontier.measurableSet,
      Measure.map_map hgc.measurable (gridGaussian_continuous K).measurable, hmap]
    exact gaussianReal_absolutelyContinuous 0
      (show (⟨(b : ℝ) - a, sub_nonneg.mpr hab⟩ : ℝ≥0) ≠ 0 from
        fun h ↦ (sub_pos.mpr (show (a : ℝ) < (b : ℝ) from hab')).ne' (congrArg (fun r : ℝ≥0 ↦ (r : ℝ)) h)) hnull

private theorem mesh_eventually (k : ℕ) (i : Fin (resolution k + 1)) :
    ∀ᶠ K in atTop, ∃ j : Fin (resolution K + 1), meshPoint (resolution K) j = meshPoint (resolution k) i :=
  (eventually_ge_atTop k).mono fun _ hk ↦ mesh_refine hk i

private theorem mesh_zero : meshPoint (resolution 0) 0 = zeroTime := by
  apply Subtype.ext
  norm_num [meshPoint, resolution, zeroTime]

private theorem mesh_one : meshPoint (resolution 0) (Fin.last _) = oneTime := by
  apply Subtype.ext
  norm_num [meshPoint, resolution, oneTime]

private theorem gridCylinder_abs_increment {k l : ℕ}
    (i : Fin (resolution k + 1)) (j : Fin (resolution l + 1))
    (h : meshPoint (resolution k) i ≤ meshPoint (resolution l) j) {c : ℝ} (hc : 0 ≤ c) :
    gridCylinder {x | |x (meshPoint (resolution l) j) - x (meshPoint (resolution k) i)| ≤ c} := by
  have hnull : volume (frontier (Icc (-c) c)) = 0 := by
    rw [frontier_Icc (show -c ≤ c by linarith)]
    have he : ({-c, c} : Set ℝ) = {-c} ∪ {c} := by ext; simp [or_comm]
    rw [he, measure_union_null (measure_singleton _) (measure_singleton _)]
  exact gridCylinder_congr
    (gridCylinder_event _ _ h (mesh_eventually _ _) (mesh_eventually _ _)
      _ measurableSet_Icc hnull)
    (fun _ _ ↦ by simp only [mem_setOf_eq, mem_Icc, abs_le])

private theorem gridCylinder_eval (k : ℕ) (i : Fin (resolution k + 1)) (q : ℚ) :
    gridCylinder {x | x (meshPoint (resolution k) i) ≤ (q : ℝ)} := by
  have ha : zeroTime ≤ meshPoint (resolution k) i := (meshPoint _ _).property.1
  have h0 := mesh_eventually 0 0
  rw [mesh_zero] at h0
  exact gridCylinder_congr
    (gridCylinder_event _ _ ha h0 (mesh_eventually _ _) (Iic (q : ℝ))
      measurableSet_Iic (by simp [frontier_Iic]))
    (fun _ _ ↦ by simp [walkPath_zero])

private theorem gridCylinder_goodCut (m L : ℕ) : gridCylinder (pathGoodCut m L) := by
  have hterm : gridCylinder {x | |x oneTime| ≤ (m : ℝ) + 1} := by
    have h0 : meshPoint (resolution 0) 0 ≤ meshPoint (resolution 0) (Fin.last _) := mesh_mono _ (Fin.zero_le _)
    have h := gridCylinder_abs_increment 0 (Fin.last _) h0
      (show 0 ≤ (m : ℝ) + 1 by positivity)
    rw [mesh_zero, mesh_one] at h
    exact gridCylinder_congr h (fun _ _ ↦ by simp [walkPath_zero])
  have hcoarse (k : Fin L) (i : Fin (resolution (k.val + 1) + 1)) :
      gridCylinder {x | |coarseIncrement k.val i x| ≤ ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ k.val} :=
    gridCylinder_abs_increment _ _ (parentDist _ _).1 (by positivity)
  have h := gridCylinder_biInter (Finset.univ : Finset (Fin L))
    (fun k ↦ ⋂ i ∈ (Finset.univ : Finset (Fin (resolution (k.val + 1) + 1))),
      {x | |coarseIncrement k.val i x| ≤ ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ k.val})
    (fun k _ ↦ gridCylinder_biInter _ _ fun i _ ↦ hcoarse k i)
  exact gridCylinder_congr (gridCylinder_inter hterm h) (fun _ _ ↦ by simp [pathGoodCut])

private theorem gridCylinder_limit {A : Set Path} (h : gridCylinder A) :
    ∃ p : ℝ, Tendsto (fun n ↦ (fairSigns (n + 1)).real {u | walkPath (n + 1) u ∈ A})
      atTop (𝓝 p) := by
  obtain ⟨K, U, hU, hnull, he⟩ := h.exists
  let M := (stdProduct K).map (gridGaussian K)
  haveI : IsProbabilityMeasure M :=
    Measure.isProbabilityMeasure_map (gridGaussian_continuous K).measurable.aemeasurable
  have hs : Tendsto (fun n ↦ ((fairSigns (n + 1)).map (gridIncrements K ∘ walkPath (n + 1))) U)
      atTop (𝓝 (M U)) :=
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (grid_clt K).tendsto hnull
  refine ⟨(M U).toReal, ((ENNReal.tendsto_toReal (measure_ne_top M U)).comp hs).congr ?_⟩
  intro n
  change (((fairSigns (n + 1)).map (gridIncrements K ∘ walkPath (n + 1))) U).toReal = _
  rw [Measure.map_apply Measurable.of_discrete hU, measureReal_def]
  have he' : (gridIncrements K ∘ walkPath (n + 1)) ⁻¹' U =
      {u | walkPath (n + 1) u ∈ A} :=
    Set.ext fun u ↦ (he n u).symm
  rw [he']

private abbrev WalkTest := ℕ ⊕ (Σ k : ℕ, Fin (resolution k + 1) × ℚ)

private noncomputable def testAt (i : ℕ) : WalkTest :=
  (Encodable.decode i).getD (Sum.inl 0)

private theorem testAt_surjective : Function.Surjective testAt := fun a ↦
  ⟨Encodable.encode a, by simp [testAt]⟩

private def testSet : WalkTest → Set Path
  | Sum.inl m => pathGood m
  | Sum.inr ⟨k, i, q⟩ => {x | x (meshPoint (resolution k) i) ≤ (q : ℝ)}

private def testSetCut (L : ℕ) : WalkTest → Set Path
  | Sum.inl m => pathGoodCut m L
  | Sum.inr ⟨k, i, q⟩ => {x | x (meshPoint (resolution k) i) ≤ (q : ℝ)}

private theorem gridCylinder_testSetCut (L : ℕ) (a : WalkTest) :
    gridCylinder (testSetCut L a) := by
  rcases a with m | ⟨k, i, q⟩
  · exact gridCylinder_goodCut _ _
  · exact gridCylinder_eval _ _ _

private theorem gridCylinder_code {T : ℕ → Set Path} (hT : ∀ i, gridCylinder (T i)) (k j : ℕ) :
    gridCylinder {x | testCode T k x < j} := by
  induction k generalizing j with
  | zero =>
    by_cases hj : 0 < j
    · exact gridCylinder_congr gridCylinder_univ (fun _ _ ↦ by simp [testCode, hj])
    · exact gridCylinder_congr (gridCylinder_compl gridCylinder_univ) (fun _ _ ↦ by simp [testCode, hj])
  | succ k ih =>
    apply gridCylinder_congr (gridCylinder_union
      (gridCylinder_inter (hT k) (ih (j / 2)))
      (gridCylinder_inter (gridCylinder_compl (hT k)) (ih ((j + 1) / 2))))
    intro n u
    simp only [mem_union, mem_inter_iff, mem_compl_iff, mem_setOf_eq, testCode]
    by_cases h : walkPath (n + 1) u ∈ T k <;> simp [h] <;> omega

private theorem code_agrees {T U : ℕ → Set Path} (x : Path)
    (h : ∀ i, x ∈ T i ↔ x ∈ U i) (k : ℕ) : testCode T k x = testCode U k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hx : x ∈ T k
    · simp only [testCode, ih, if_pos hx, if_pos ((h k).1 hx)]
    · simp only [testCode, ih, if_neg hx, if_neg (fun hy ↦ hx ((h k).2 hy))]

private theorem measureReal_dist_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {A B D : Set α} (h : ∀ x ∉ D, x ∈ A ↔ x ∈ B) :
    dist (P.real A) (P.real B) ≤ P.real D := by
  rw [Real.dist_eq, abs_sub_le_iff]
  have hab : A ⊆ B ∪ D := fun x hx ↦ by
    by_cases hd : x ∈ D
    · exact Or.inr hd
    · exact Or.inl ((h x hd).1 hx)
  have hba : B ⊆ A ∪ D := fun x hx ↦ by
    by_cases hd : x ∈ D
    · exact Or.inr hd
    · exact Or.inl ((h x hd).2 hx)
  exact ⟨by linarith [(measureReal_mono (μ := P) hab).trans (measureReal_union_le B D)],
    by linarith [(measureReal_mono (μ := P) hba).trans (measureReal_union_le A D)]⟩

private theorem testSet_mem_iff_cut (L : ℕ) (x : Path)
    (hsmall : ∀ l ≥ L, ∀ i, |coarseIncrement l i x| ≤ (1 / 2 : ℝ) ^ l)
    (t : WalkTest) : x ∈ testSet t ↔ x ∈ testSetCut L t := by
  rcases t with m | ⟨k, i, q⟩
  · change x ∈ pathGood m ↔ x ∈ pathGoodCut m L
    refine ⟨fun h ↦ ⟨h.1, fun k i ↦ h.2 k.val i⟩, fun h ↦ ⟨h.1, ?_⟩⟩
    intro l i
    by_cases hl : l < L
    · exact h.2 ⟨l, hl⟩ i
    · exact (hsmall l (le_of_not_gt hl) i).trans (by
        calc
          (1 / 2 : ℝ) ^ l = 1 * (1 / 2 : ℝ) ^ l := (one_mul _).symm
          _ ≤ ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ l :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg m)) (by positivity))
  · rfl

set_option maxHeartbeats 1200000 in
/-- Truncating the increment tests gives finite grid events with uniformly small error. -/
private theorem walk_code_limit (k j : ℕ) :
    ∃ p : ℝ, Tendsto
      (fun n ↦ (fairSigns (n + 1)).real {u | testCode (testSet ∘ testAt) k (walkPath (n + 1) u) < j})
        atTop (𝓝 p) := by
  let a (n : ℕ) :=
    (fairSigns (n + 1)).real {u | testCode (testSet ∘ testAt) k (walkPath (n + 1) u) < j}
  let b (L n : ℕ) :=
    (fairSigns (n + 1)).real {u | testCode (testSetCut L ∘ testAt) k (walkPath (n + 1) u) < j}
  let c (L : ℕ) := (8320 / 3 : ℝ) * (1 / 4 : ℝ) ^ L
  have hlimit (L : ℕ) : ∃ p : ℝ, Tendsto (b L) atTop (𝓝 p) := by
    let T : ℕ → Set Path := testSetCut L ∘ testAt
    have hT (i : ℕ) : gridCylinder (T i) := gridCylinder_testSetCut L (testAt i)
    have h := gridCylinder_code (T := T) hT k j
    exact gridCylinder_limit (A := {x | testCode T k x < j}) h
  have hbound (L n : ℕ) : dist (a n) (b L n) ≤ c L := by
    let D := {u : Signs (n + 1) | ∃ l ≥ L, ∃ i, (1 / 2 : ℝ) ^ l <
      |coarseIncrement l i (walkPath (n + 1) u)|}
    have hD : (fairSigns (n + 1)).real D ≤ c L := by
      have h := walk_bad_tail n L (m := 1) zero_lt_one
      simp only [one_mul, one_pow, div_one] at h
      exact (ENNReal.toReal_mono (ENNReal.ofReal_ne_top) h).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hdist : dist (a n) (b L n) ≤ (fairSigns (n + 1)).real D := by
      dsimp only [a, b]
      apply measureReal_dist_le
      intro u hu
      let x := walkPath (n + 1) u
      have hsmall (l : ℕ) (hl : L ≤ l) (i : Fin (resolution (l + 1) + 1)) :
          |coarseIncrement l i x| ≤ (1 / 2 : ℝ) ^ l :=
        le_of_not_gt (fun hlt ↦ hu ⟨l, hl, i, hlt⟩)
      have he := code_agrees (T := testSet ∘ testAt) (U := testSetCut L ∘ testAt)
        x (fun k ↦ testSet_mem_iff_cut L x hsmall (testAt k)) k
      change testCode (testSet ∘ testAt) k x < j ↔ testCode (testSetCut L ∘ testAt) k x < j
      rw [he]
    exact hdist.trans hD
  have hc : Tendsto c atTop (𝓝 0) := by
    simpa [c] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (8320 / 3 : ℝ)
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.2
  intro e he
  obtain ⟨L, hL⟩ := (hc.eventually (eventually_lt_nhds (show 0 < e / 3 by positivity))).exists
  obtain ⟨p, hp⟩ := hlimit L
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hp.cauchySeq (e / 3) (by positivity)
  refine ⟨N, fun n hn m hm ↦ ?_⟩
  have h := dist_triangle4 (a n) (b L n) (b L m) (a m)
  rw [dist_comm (b L m) (a m)] at h
  linarith [hbound L n, hbound L m, hN n hn m hm]

private theorem stable_real_tendsto (z : ℕ → ℝ) (R : ℝ)
    (hR : ∀ᶠ n in atTop, |z n| ≤ R)
    (h : ∀ q : ℚ, ∃ N : ℕ, ∀ n ≥ N, z n ≤ (q : ℝ) ↔ z N ≤ (q : ℝ)) :
    ∃ a : ℝ, Tendsto z atTop (𝓝 a) := by
  have ht : ∀ᶠ n in atTop, z n ∈ Icc (-R) R := hR.mono (fun _ hn ↦ abs_le.1 hn)
  obtain ⟨a, _, φ, hφ, hsub⟩ := isCompact_Icc.tendsto_subseq' ht.frequently
  have hφ' := hφ.tendsto_atTop
  refine ⟨a, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro x hxa
    obtain ⟨q, hxq, hqa⟩ := exists_rat_btwn hxa
    obtain ⟨N, hN⟩ := h q
    obtain ⟨j, hj, hj'⟩ := ((hφ'.eventually (eventually_ge_atTop N)).and
      (hsub.eventually (eventually_gt_nhds hqa))).exists
    exact (eventually_ge_atTop N).mono fun n hn ↦ hxq.trans (lt_of_not_ge fun hc ↦
      (not_le.mpr hj') ((hN _ hj).2 ((hN _ hn).1 hc)))
  · intro x hax
    obtain ⟨q, haq, hqx⟩ := exists_rat_btwn hax
    obtain ⟨N, hN⟩ := h q
    obtain ⟨j, hj, hj'⟩ := ((hφ'.eventually (eventually_ge_atTop N)).and
      (hsub.eventually (eventually_lt_nhds haq))).exists
    exact (eventually_ge_atTop N).mono fun n hn ↦
      (((hN n hn).2 ((hN _ hj).1 hj'.le))).trans_lt hqx

private theorem stable_path_cauchy (x : ℕ → Path) (m : ℕ)
    (hg : ∀ᶠ n in atTop, x n ∈ pathGood m) (h0 : ∀ n, x n zeroTime = 0)
    (ht : ∀ k (i : Fin (resolution k + 1)) (q : ℚ), ∃ N : ℕ, ∀ n ≥ N,
      x n (meshPoint (resolution k) i) ≤ (q : ℝ) ↔ x N (meshPoint (resolution k) i) ≤ (q : ℝ)) :
    CauchySeq x := by
  apply Metric.cauchySeq_iff.2
  intro e he
  have hsmall : Tendsto (fun k : ℕ ↦ 2 * ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * ((m : ℝ) + 1))
  obtain ⟨k, hk⟩ := (hsmall.eventually (eventually_lt_nhds (show 0 < e / 4 by positivity))).exists
  have hgrid : ∀ i : Fin (resolution k + 1), ∃ a : ℝ,
      Tendsto (fun n ↦ x n (meshPoint (resolution k) i)) atTop (𝓝 a) := by
    intro i
    exact stable_real_tendsto _ _ (hg.mono fun n hn ↦ pathGood_eval_bound hn (h0 n) _) (ht k i)
  choose a ha using hgrid
  have hnear : ∀ᶠ n in atTop, ∀ i : Fin (resolution k + 1),
      dist (x n (meshPoint (resolution k) i)) (a i) < e / 8 :=
    Filter.eventually_all.2 fun i ↦ (Metric.tendsto_atTop.1 (ha i) (e / 8) (by positivity) |> eventually_atTop.2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.and hnear)
  refine ⟨N, fun n hn l hl ↦ lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ 3 * e / 4)).2 ?_) (by linarith)⟩
  intro t
  let i : Fin (resolution k + 1) := ⟨gridIndex (resolution k) t, Nat.lt_succ_of_le (gridIndex_le _ _)⟩
  have h₁ := pathGood_approx (hN n hn).1 t k
  have h₂ := pathGood_approx (hN l hl).1 t k
  change dist (x n (meshPoint (resolution k) i)) (x n t) ≤ _ at h₁
  change dist (x l (meshPoint (resolution k) i)) (x l t) ≤ _ at h₂
  have hmid := dist_triangle (x n (meshPoint (resolution k) i)) (a i) (x l (meshPoint (resolution k) i))
  rw [dist_comm (a i)] at hmid
  have h := dist_triangle4 (x n t) (x n (meshPoint (resolution k) i))
    (x l (meshPoint (resolution k) i)) (x l t)
  rw [dist_comm (x n t) (x n (meshPoint (resolution k) i))] at h
  linarith [(hN n hn).2 i, (hN l hl).2 i]

set_option maxHeartbeats 1200000 in
private theorem stable_path_good_ae {S : (n : ℕ) → ℝ → Signs (n + 1)}
    (hS : ∀ n, HasLaw (S n) (fairSigns (n + 1)) uniform01)
    (hstab : ∀ᵐ u ∂uniform01, ∀ k, ∃ N : ℕ, ∀ n ≥ N,
      walkPath (n + 1) (S n u) ∈ (testSet ∘ testAt) k ↔
        walkPath (N + 1) (S N u) ∈ (testSet ∘ testAt) k) :
    ∀ᵐ u ∂uniform01, ∃ m : ℕ, ∀ᶠ n in atTop, walkPath (n + 1) (S n u) ∈ pathGood m := by
  let A (m n : ℕ) := {u | walkPath (n + 1) (S n u) ∉ pathGood m}
  let F (m N : ℕ) := ⋂ n ≥ N, A m n
  let D := {u | ¬ ∃ m : ℕ, ∀ᶠ n in atTop, walkPath (n + 1) (S n u) ∈ pathGood m}
  suffices uniform01 D = 0 from ae_iff.2 this
  apply le_antisymm _ bot_le
  have hb (m : ℕ) : uniform01 D ≤ ENNReal.ofReal (4096 / ((m : ℝ) + 1) ^ 4) := by
    obtain ⟨k, hk⟩ := testAt_surjective (Sum.inl m)
    have hsub : D ≤ᵐ[uniform01] ⋃ N, F m N := by
      filter_upwards [hstab] with u hstable hu
      obtain ⟨N, hN⟩ := hstable k
      simp only [Function.comp_apply, hk, testSet] at hN
      change ¬ (∃ m : ℕ, ∀ᶠ n in atTop, walkPath (n + 1) (S n u) ∈ pathGood m) at hu
      have hnot : walkPath (N + 1) (S N u) ∉ pathGood m := by
        intro hgood
        apply hu
        refine ⟨m, eventually_atTop.2 ⟨N, ?_⟩⟩
        intro n hn
        exact (hN n hn).2 hgood
      refine mem_iUnion.2 ⟨N, mem_iInter.2 fun n ↦ mem_iInter.2 fun hn ↦ ?_⟩
      exact (hN n hn).not.2 hnot
    apply (measure_mono_ae hsub).trans
    have hmono : Monotone (F m) := fun i j hij u hu ↦
      mem_iInter.2 fun n ↦ mem_iInter.2 fun hn ↦ mem_iInter.1 (mem_iInter.1 hu n) (hij.trans hn)
    rw [hmono.measure_iUnion]
    apply iSup_le
    intro N
    apply (measure_mono (show F m N ⊆ A m N from
      fun _ hu ↦ mem_iInter.1 (mem_iInter.1 hu N) le_rfl)).trans
    have hA : uniform01 (A m N) =
        fairSigns (N + 1) {u | walkPath (N + 1) u ∉ pathGood m} := by
      rw [← (hS N).map_eq, Measure.map_apply_of_aemeasurable (hS N).aemeasurable MeasurableSet.of_discrete]
      rfl
    rw [hA]
    exact walk_bad_good N m
  have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (4096 / ((m : ℝ) + 1) ^ 4)) atTop (𝓝 0) := by
    have hadd : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop := by
      have hcast : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
      exact hcast.congr (fun m ↦ by rw [Nat.cast_add, Nat.cast_one])
    have hi := tendsto_inv_atTop_zero.comp hadd
    have hreal : Tendsto (fun m : ℕ ↦ 4096 / ((m : ℝ) + 1) ^ 4) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, inv_pow, zero_pow (by decide : 4 ≠ 0), mul_zero] using
        (hi.pow 4).const_mul (4096 : ℝ)
    have hh := ENNReal.continuous_ofReal.continuousAt (x := (0 : ℝ)).tendsto.comp hreal
    rw [ENNReal.ofReal_zero] at hh
    exact hh
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hb)

/-- Stabilized rational comparisons and the uniform grid error make the coupled paths Cauchy. -/
private theorem walk_coupling_real :
    ∃ (S : (n : ℕ) → ℝ → Signs (n + 1)) (B : ℝ → Path),
      (∀ n, HasLaw (S n) (fairSigns (n + 1)) uniform01) ∧ AEMeasurable B uniform01 ∧
        ∀ᵐ u ∂uniform01, Tendsto (fun n ↦ walkPath (n + 1) (S n u)) atTop (𝓝 (B u)) := by
  obtain ⟨S, hS, hstab⟩ := rank_coupling (fun n ↦ walkPath (n + 1)) (testSet ∘ testAt) walk_code_limit
  let B (u : ℝ) := limUnder atTop (fun n ↦ walkPath (n + 1) (S n u))
  have hlim : ∀ᵐ u ∂uniform01, Tendsto (fun n ↦ walkPath (n + 1) (S n u)) atTop (𝓝 (B u)) := by
    filter_upwards [hstab, stable_path_good_ae hS hstab] with u hstab' ⟨m, hm⟩
    apply tendsto_nhds_limUnder
    apply cauchySeq_tendsto_of_complete
    refine stable_path_cauchy _ m hm (fun n ↦ walkPath_zero _ _) ?_
    intro k i q
    obtain ⟨l, hl⟩ := testAt_surjective (Sum.inr ⟨k, i, q⟩)
    simpa only [Function.comp_apply, hl, testSet, mem_setOf_eq] using hstab' l
  refine ⟨S, B, hS, aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ ?_) hlim, hlim⟩
  have hw : Measurable (walkPath (n + 1)) := Measurable.of_discrete
  exact hw.comp_aemeasurable (hS n).aemeasurable

private theorem walk_coupling :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (S : (n : ℕ) → Ω → Signs (n + 1)) (B : Ω → Path),
        (∀ n, HasLaw (S n) (fairSigns (n + 1)) P) ∧ AEMeasurable B P ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPath (n + 1) (S n ω)) atTop (𝓝 (B ω)) := by
  obtain ⟨S, B, hS, hB, hlim⟩ := walk_coupling_real
  let e : ULift.{u} ℝ ≃ᵐ ℝ := MeasurableEquiv.ulift
  let P : Measure (ULift.{u} ℝ) := uniform01.map e.symm
  have hP : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map e.symm.measurable.aemeasurable
  have h : MeasurePreserving e P uniform01 := by
    refine ⟨e.measurable, ?_⟩
    rw [show P = uniform01.map e.symm from rfl, Measure.map_map e.measurable e.symm.measurable]
    simp [Function.comp_def]
  exact ⟨_, inferInstance, P, hP, fun n ↦ S n ∘ e, B ∘ e,
    fun n ↦ (hS n).comp h.hasLaw, hB.comp_quasiMeasurePreserving h.quasiMeasurePreserving,
    h.quasiMeasurePreserving.ae hlim⟩

private theorem base_coupling :
    ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω),
      IsProbabilityMeasure P ∧
      ∃ (S : (n : ℕ) → Ω → Signs (n + 1)) (B : Ω → Path),
        (∀ n, HasLaw (S n) (fairSigns (n + 1)) P) ∧ IsBrownianOnUnit P B ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ walkPath (n + 1) (S n ω)) atTop (𝓝 (B ω)) := by
  obtain ⟨Ω, mΩ, P, hP, S, B, hS, hB, hlim⟩ := walk_coupling
  letI : IsProbabilityMeasure P := hP
  exact ⟨Ω, mΩ, P, hP, S, B, hS, walk_limit_brownian hS hB hlim, hlim⟩

end OMA

open OMA S_mo_86789

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86789.main) := by
  intro h
  obtain ⟨Ω, mΩ, P, hP, S, B, hS, hB, hlim⟩ := base_coupling
  letI : IsProbabilityMeasure P := hP
  let Q := P.prod seedMeasure
  let C : Ω × Seed → Path := B ∘ Prod.fst
  let X (b : Bool) (n : ℕ) (z : Ω × Seed) : Path :=
    walkPath (n + 1) (newSigns b n (S n z.1) z.2)
  have hQ : IsProbabilityMeasure Q := by dsimp [Q]; infer_instance
  have hfst : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have hC : IsBrownianOnUnit Q C := brownian_comp hfst hB
  have hX (b : Bool) (n : ℕ) : HasLaw (X b n) (walkLaw (n + 1)) Q :=
    (law_walkPath _).comp (newSigns_hasLaw (hS n) b)
  have hlimX (b : Bool) : ∀ᵐ z ∂Q, Tendsto (fun n ↦ X b n z) atTop (𝓝 (C z)) :=
    (hfst.quasiMeasurePreserving.ae hlim).mono fun z hz ↦
      newSigns_tendsto (fun n ↦ S n z.1) z.2 hz b
  obtain ⟨f, hf, hnon, hpulse⟩ := pulse_integrand pulseWidth pulseHeight
    (fun k ↦ by unfold pulseWidth; positivity) (fun k ↦ by unfold pulseHeight; positivity)
    pulse_summable
  have hf' : MemLp f 2 (volume.restrict (Set.Icc 0 1)) :=
    hf.mono_measure Measure.restrict_le_self
  obtain ⟨I, _, hI⟩ := h Q (X false) C (hX false) hC (hlimX false) f hf'
  obtain ⟨J, _, hJ⟩ := h Q (X true) C (hX true) hC (hlimX true) f hf'
  have : ∀ᵐ z ∂Q, False := by
    filter_upwards [hI, hJ] with z hzI hzJ
    exact newPaths_not_both_convergent hf hnon hpulse (fun n ↦ S n z.1) z.2
      (I z) (J z) hzI hzJ
  exact this.exists.elim fun _ hfalse ↦ hfalse
