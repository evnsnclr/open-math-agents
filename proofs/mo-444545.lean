import OMAStatements.S_mo_444545

/-
Crux from Matsuda, Proposition 3.4.
For every type X with a Hausdorff topology and its Borel measurable space,
and every regular Borel measure μ on X, there exists a family P of subsets
of X such that
  (∀ K ∈ P, IsCompact K) ∧
  (∀ K ∈ P, ∀ L ∈ P, K ≠ L → Disjoint K L) ∧
  (∀ A : Set X, μ A < ∞ → {K ∈ P | (A ∩ K).Nonempty}.Countable) ∧
  (∀ A : Set X, MeasurableSet A → μ A < ∞ → μ (A \ ⋃₀ P) = 0).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators ComplexConjugate InnerProductSpace

namespace Work444545

private theorem sUnion_inter_pieces {X : Type*} {P : Set (Set X)} {A : Set X} :
    A ∩ ⋃₀ P = ⋃ K : {K ∈ P | (A ∩ K).Nonempty}, A ∩ K.1 := by
  ext x
  constructor
  · rintro ⟨hxA, hx⟩
    obtain ⟨K, hKP, hxK⟩ := mem_sUnion.mp hx
    let i : {K ∈ P | (A ∩ K).Nonempty} := ⟨K, hKP, x, hxA, hxK⟩
    exact mem_iUnion.mpr ⟨i, hxA, hxK⟩
  · intro hx
    obtain ⟨K, hxA, hxK⟩ := mem_iUnion.mp hx
    exact ⟨hxA, mem_sUnion.mpr ⟨K.1, K.2.1, hxK⟩⟩

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]

private theorem compactCore (μ : Measure X) [Measure.Regular μ] {K : Set X}
    (hK : IsCompact K) (hpos : 0 < μ K) :
    ∃ F ⊆ K, IsCompact F ∧ F.Nonempty ∧
      ∀ U : Set X, IsOpen U → (U ∩ F).Nonempty → 0 < μ (U ∩ F) := by
  -- Take the support of the restriction so each open set meeting it has positive mass.
  let ν := μ.restrict K
  have hfin := hK.measure_lt_top (μ := μ)
  have hν : ν.InnerRegularWRT IsCompact MeasurableSet :=
    Measure.InnerRegularCompactLTTop.innerRegular.restrict_of_measure_ne_top hfin.ne
  have hfull : ν ν.supportᶜ = 0 :=
    Measure.measure_compl_support_of_innerRegularWRT_isCompact_isOpen
      (fun _ hU r hr => hν hU.measurableSet r hr)
  have hsub : ν.support ⊆ K := by
    simpa only [hK.isClosed.closure_eq] using
      (Measure.support_restrict_subset (μ := μ) (s := K)).trans inter_subset_left
  have hn : ν ≠ 0 := by
    intro hz
    have : ν univ = μ K := by simp [ν]
    simp [hz] at this
    exact hpos.ne this
  refine ⟨ν.support, hsub, hK.of_isClosed_subset Measure.isClosed_support hsub,
    ?_, ?_⟩
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, compl_empty, Measure.measure_univ_eq_zero] at hfull
    exact hn hfull
  · rintro U hU ⟨x, hxU, hxF⟩
    have hp : 0 < ν U := (Measure.mem_support_iff_forall x).mp hxF U (hU.mem_nhds hxU)
    have hn : ν (U \ ν.support) = 0 :=
      measure_mono_null (fun _ hy => hy.2) hfull
    have heq : ν (U ∩ ν.support) = ν U := by
      rw [show U ∩ ν.support = U \ (U \ ν.support) by ext x; simp]
      apply measure_sdiff_null'
      rwa [inter_eq_right.mpr sdiff_subset]
    have hrestrict : ν (U ∩ ν.support) = μ (U ∩ ν.support) := by
      rw [Measure.restrict_apply (hU.measurableSet.inter Measure.isClosed_support.measurableSet),
        inter_eq_left.mpr (inter_subset_right.trans hsub)]
    rwa [← hrestrict, heq]

private theorem countablePieces (μ : Measure X) [Measure.Regular μ]
    {P : Set (Set X)} (hd : P.Pairwise Disjoint)
    (hP : ∀ K ∈ P, IsCompact K ∧
      ∀ U : Set X, IsOpen U → (U ∩ K).Nonempty → 0 < μ (U ∩ K))
    {A : Set X} (hA : μ A < ∞) :
    {K ∈ P | (A ∩ K).Nonempty}.Countable := by
  classical
  obtain ⟨U, hAU, hU, hu⟩ := A.exists_isOpen_lt_of_lt ∞ hA
  let I : Set (Set X) := {K ∈ P | (U ∩ K).Nonempty}
  have hcount : I.Countable := by
    let m : I → ℝ≥0∞ := fun K => μ (U ∩ K.1)
    have hm : ∀ K : I, 0 < m K := fun K => (hP K.1 K.2.1).2 U hU K.2.2
    have hsum : ∑' K, m K ≤ μ U := by
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun t => ?_
      change ∑ K ∈ t, μ (U ∩ K.1) ≤ μ U
      rw [← measure_biUnion_finset]
      · exact measure_mono (iUnion₂_subset fun _ _ => inter_subset_left)
      · intro K _ L _ hne
        exact (hd K.2.1 L.2.1 (fun e => hne (Subtype.ext e))).mono
          inter_subset_right inter_subset_right
      · exact fun K _ => hU.measurableSet.inter (hP K.1 K.2.1).1.isClosed.measurableSet
    apply Countable.to_set
    apply countable_univ_iff.mp
    apply (Summable.countable_support_ennreal (ne_top_of_le_ne_top hu.ne hsum)).mono
    exact fun K _ => (hm K).ne'
  apply hcount.mono
  intro K hK
  change K ∈ P ∧ (A ∩ K).Nonempty at hK
  exact ⟨hK.1, hK.2.mono (inter_subset_inter_left _ hAU)⟩

private theorem compactDecomposition (μ : Measure X) [Measure.Regular μ] :
    ∃ P : Set (Set X), P.Pairwise Disjoint ∧ (∀ K ∈ P, IsCompact K) ∧
      (∀ A : Set X, μ A < ∞ → {K ∈ P | (A ∩ K).Nonempty}.Countable) ∧
      ∀ A : Set X, MeasurableSet A → μ A < ∞ → μ (A \ ⋃₀ P) = 0 := by
  classical
  let good (K : Set X) : Prop := IsCompact K ∧ K.Nonempty ∧
    ∀ U : Set X, IsOpen U → (U ∩ K).Nonempty → 0 < μ (U ∩ K)
  let admissible : Set (Set (Set X)) := {P | P.Pairwise Disjoint ∧ ∀ K ∈ P, good K}
  -- A positive compact set in the remainder would extend a maximal family.
  obtain ⟨P, hP⟩ := zorn_subset admissible (by
    intro c hc hchain
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => subset_sUnion_of_mem hs⟩
    · intro K hK L hL hne
      obtain ⟨p, hp, hKp⟩ := mem_sUnion.mp hK
      obtain ⟨q, hq, hLq⟩ := mem_sUnion.mp hL
      rcases hchain.total hp hq with hpq | hqp
      · exact (hc hq).1 (hpq hKp) hLq hne
      · exact (hc hp).1 hKp (hqp hLq) hne
    · intro K hK
      obtain ⟨p, hp, hKp⟩ := mem_sUnion.mp hK
      exact (hc hp).2 K hKp)
  have hd : P.Pairwise Disjoint := hP.prop.1
  have hk : ∀ K ∈ P, IsCompact K := fun K hK => (hP.prop.2 K hK).1
  have hcount (A : Set X) (hA : μ A < ∞) :
      {K ∈ P | (A ∩ K).Nonempty}.Countable :=
    countablePieces μ hd (fun K hK => ⟨hk K hK, (hP.prop.2 K hK).2.2⟩) hA
  refine ⟨P, hd, hk, hcount, ?_⟩
  intro A hA ha
  have : Countable {K ∈ P | (A ∩ K).Nonempty} := (hcount A ha).to_subtype
  have hms : MeasurableSet (A ∩ ⋃₀ P) := by
    rw [sUnion_inter_pieces]
    exact MeasurableSet.iUnion fun K => hA.inter (hk K.1 K.2.1).isClosed.measurableSet
  have hmd : MeasurableSet (A \ ⋃₀ P) := by
    rw [← sdiff_inter_self_eq_sdiff]
    exact hA.diff (by rwa [inter_comm])
  by_contra hn
  have hfin : μ (A \ ⋃₀ P) ≠ ∞ := ((measure_mono sdiff_subset).trans_lt ha).ne
  obtain ⟨K, hKs, hK, hKp⟩ := hmd.exists_lt_isCompact_of_ne_top hfin (pos_iff_ne_zero.mpr hn)
  obtain ⟨F, hFK, hFc, hFn, hFo⟩ := compactCore μ hK hKp
  have hfdis (L : Set X) (hL : L ∈ P) : Disjoint F L :=
    disjoint_left.mpr fun _ hxF hxL => (hKs (hFK hxF)).2 (mem_sUnion.mpr ⟨L, hL, hxL⟩)
  have hins : insert F P ∈ admissible := by
    refine ⟨?_, ?_⟩
    · intro K hK L hL hne
      rcases mem_insert_iff.mp hK with rfl | hKP
      · exact hfdis L ((mem_insert_iff.mp hL).resolve_left (Ne.symm hne))
      · rcases mem_insert_iff.mp hL with rfl | hLP
        · exact (hfdis K hKP).symm
        · exact hd hKP hLP hne
    · intro K hK
      rcases mem_insert_iff.mp hK with rfl | hKP
      · exact ⟨hFc, hFn, hFo⟩
      · exact hP.prop.2 K hKP
  have hFP : F ∈ P := hP.le_of_ge hins (subset_insert F P) (mem_insert F P)
  obtain ⟨x, hx⟩ := hFn
  exact disjoint_left.mp (hfdis F hFP) hx hx


end Work444545

namespace Work444545

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}


private theorem existsExtendLpOne {A : Set X} (hA : MeasurableSet A)
    [IsFiniteMeasure (μ.restrict A)] :
    ∃ J : Lp ℂ 2 (μ.restrict A) →L[ℂ] Lp ℂ 1 μ,
      ∀ v : Lp ℂ 2 (μ.restrict A), (J v : X → ℂ) =ᵐ[μ] A.indicator v := by
  let ν := μ.restrict A
  let hmem (v : Lp ℂ 2 ν) : MemLp (A.indicator v) 1 μ :=
    (memLp_indicator_iff_restrict hA).mpr ((Lp.memLp v).mono_exponent (by norm_num))
  let L : Lp ℂ 2 ν →ₗ[ℂ] Lp ℂ 1 μ :=
    { toFun := fun v => (hmem v).toLp (A.indicator v)
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (v + w)), MemLp.coeFn_toLp (hmem v),
          MemLp.coeFn_toLp (hmem w),
          Lp.coeFn_add ((hmem v).toLp (A.indicator v)) ((hmem w).toLp (A.indicator w)),
          (ae_eq_restrict_iff_indicator_ae_eq hA).mp (Lp.coeFn_add v w)] with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, h₅]
        exact congrFun (indicator_add A (⇑v) (⇑w)) x
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (hmem (c • v)), MemLp.coeFn_toLp (hmem v),
          Lp.coeFn_smul c ((hmem v).toLp (A.indicator v)),
          (ae_eq_restrict_iff_indicator_ae_eq hA).mp (Lp.coeFn_smul c v)] with x h₁ h₂ h₃ h₄
        change (hmem (c • v)).toLp _ x = (c • (hmem v).toLp _) x
        rw [h₁, h₃, Pi.smul_apply, h₂, h₄]
        by_cases hx : x ∈ A <;> simp [hx] }
  let r : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal
  have hr : 0 ≤ r := by norm_num [r]
  let c := ν univ ^ r
  have hc : c ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hr (measure_ne_top ν univ)
  have hL (v : Lp ℂ 2 ν) : ‖L v‖ ≤ c.toReal * ‖v‖ := by
    change ‖(hmem v).toLp (A.indicator v)‖ ≤ _
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hA, Lp.norm_def]
    rw [← ENNReal.toReal_mul, mul_comm c]
    refine ENNReal.toReal_mono ?_ (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (by norm_num) (Lp.aestronglyMeasurable v))
    exact ENNReal.mul_ne_top (Lp.eLpNorm_ne_top v) hc
  refine ⟨L.mkContinuous c.toReal hL, fun v => ?_⟩
  change ((hmem v).toLp (A.indicator v) : X → ℂ) =ᵐ[μ] A.indicator v
  exact MemLp.coeFn_toLp (hmem v)

private def RepresentsOn (μ : Measure X) (ω : Lp ℂ 1 μ →L[ℂ] ℂ)
    (A : Set X) (f : X → ℂ) : Prop :=
  ∀ B : Set X, B ⊆ A → ∀ (hB : MeasurableSet B) (hfin : μ B ≠ ∞),
    ω (indicatorConstLp 1 hB hfin (1 : ℂ)) = ∫ x in B, f x ∂μ

private theorem finiteRepresentation (ω : Lp ℂ 1 μ →L[ℂ] ℂ)
    {A : Set X} (hA : MeasurableSet A) (hfin : μ A < ∞) :
    ∃ f : X → ℂ, Measurable f ∧ (∀ x, ‖f x‖ ≤ ‖ω‖) ∧ RepresentsOn μ ω A f := by
  classical
  let ν := μ.restrict A
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hfin⟩
  -- The finite measure permits zero extension from L² into the global L¹.
  obtain ⟨J, hJae⟩ := existsExtendLpOne (μ := μ) hA
  let ψ : Lp ℂ 2 ν →L[ℂ] ℂ := ω.comp J
  let v : Lp ℂ 2 ν := (InnerProductSpace.toDual ℂ (Lp ℂ 2 ν)).symm ψ
  let k : X → ℂ := (Lp.aestronglyMeasurable v).mk v
  have hk : Measurable k := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hvk : (v : X → ℂ) =ᵐ[ν] k := (Lp.aestronglyMeasurable v).ae_eq_mk
  let f : X → ℂ := fun x => conj (k x)
  have hf : Measurable f := Complex.continuous_conj.measurable.comp hk
  have hrep (w : Lp ℂ 2 ν) : ω (J w) = ∫ x, f x * w x ∂ν := by
    change ψ w = _
    rw [← InnerProductSpace.toDual_symm_apply, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hvk] with x hx
    change ⟪v x, w x⟫_ℂ = conj (k x) * w x
    rw [RCLike.inner_apply', hx]
  have hnorm (w : Lp ℂ 2 ν) : ‖J w‖ = ∫ x, ‖w x‖ ∂ν := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hJae w),
      eLpNorm_indicator_eq_eLpNorm_restrict hA, eLpNorm_one_eq_lintegral_enorm,
      integral_norm_eq_lintegral_enorm (Lp.aestronglyMeasurable w)]
  -- Testing with the conjugate phase bounds the density by the operator norm.
  let phase (x : X) : ℂ := conj (f x) / (‖f x‖ : ℂ)
  have hphase : Measurable phase := by
    exact (Complex.continuous_conj.measurable.comp hf).div
      (Complex.continuous_ofReal.measurable.comp hf.norm)
  have hphaseBound (x : X) : ‖phase x‖ ≤ 1 := by
    simp [phase, div_self_le_one]
  have hphaseMul (x : X) : f x * phase x = (‖f x‖ : ℂ) := by
    by_cases hx : f x = 0
    · simp [phase, hx]
    · have hn : (‖f x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hx)
      dsimp only [phase]
      rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rw [sq, mul_div_cancel_right₀ _ hn]
  have hfi : Integrable f ν := by
    have hi := memLp_one_iff_integrable.mp ((Lp.memLp v).mono_exponent (show (1 : ℝ≥0∞) ≤ 2 by norm_num))
    apply hi.norm.mono hf.aestronglyMeasurable
    filter_upwards [hvk] with x hx
    simp [f, hx]
  have hbound : ∀ᵐ x ∂ν, ‖f x‖ ≤ ‖ω‖ := by
    apply ae_le_of_forall_setIntegral_le hfi.norm (integrable_const ‖ω‖)
    intro B hB hBfin
    let q := B.indicator phase
    have hqBound (x : X) : ‖q x‖ ≤ 1 := by
      by_cases hx : x ∈ B <;> simp [q, hx, hphaseBound]
    have hq : MemLp q 2 ν := (memLp_top_of_bound
      (hphase.indicator hB).aestronglyMeasurable 1 (ae_of_all ν hqBound)).mono_exponent (by simp)
    let w := hq.toLp q
    have hw : (w : X → ℂ) =ᵐ[ν] q := MemLp.coeFn_toLp hq
    have hval : ω (J w) = (Complex.ofReal (∫ x in B, ‖f x‖ ∂ν)) := by
      rw [hrep, ← integral_complex_ofReal, ← integral_indicator hB]
      apply integral_congr_ae
      filter_upwards [hw] with x hx
      by_cases hxB : x ∈ B <;> simp [hx, q, hxB, hphaseMul]
    have hJ : ‖J w‖ ≤ ν.real B := by
      rw [hnorm, integral_congr_ae (show (fun x => ‖w x‖) =ᵐ[ν] fun x => ‖q x‖ from
        hw.mono fun x hx => congrArg norm hx)]
      calc
        (∫ x, ‖q x‖ ∂ν) ≤ ∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂ν := by
          apply integral_mono (memLp_one_iff_integrable.mp
            (hq.mono_exponent (by norm_num))).norm
            ((integrable_const (1 : ℝ)).indicator hB)
          intro x
          by_cases hx : x ∈ B <;> simp [q, hx, hphaseBound]
        _ = ν.real B := by rw [integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
    have hle := (ω.le_opNorm (J w)).trans (mul_le_mul_of_nonneg_left hJ (norm_nonneg ω))
    rw [hval, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg fun x => norm_nonneg (f x))] at hle
    simpa [setIntegral_const, smul_eq_mul, mul_comm] using hle
  let G : Set X := {x | ‖f x‖ ≤ ‖ω‖}
  have hG : MeasurableSet G := measurableSet_le hf.norm measurable_const
  let F := G.indicator f
  have hFF : F =ᵐ[ν] f := by
    filter_upwards [hbound] with x hx
    exact indicator_of_mem (show x ∈ G from hx) f
  refine ⟨F, hf.indicator hG, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ G
    · rw [show F x = G.indicator f x from rfl, indicator_of_mem hx]
      exact hx
    · rw [show F x = G.indicator f x from rfl, indicator_of_notMem hx, norm_zero]
      exact norm_nonneg ω
  · intro B hBA hB hBm
    let w : Lp ℂ 2 ν := indicatorConstLp 2 hB (measure_ne_top ν B) 1
    have hw : (w : X → ℂ) =ᵐ[ν] B.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
    have hJ : J w = indicatorConstLp 1 hB hBm (1 : ℂ) := by
      apply Lp.ext
      refine (hJae w).trans ?_
      refine ((ae_eq_restrict_iff_indicator_ae_eq hA).mp hw).trans ?_
      have he : A.indicator (B.indicator (fun _ => (1 : ℂ))) =
          B.indicator (fun _ => (1 : ℂ)) := by
        funext x
        by_cases hx : x ∈ A
        · exact indicator_of_mem hx _
        · rw [indicator_of_notMem hx, indicator_of_notMem (fun hxB => hx (hBA hxB))]
      rw [he]
      exact (indicatorConstLp_coeFn (p := 1) (hs := hB) (hμs := hBm) (c := (1 : ℂ))).symm
    rw [← hJ, hrep]
    have hνB : ν.restrict B = μ.restrict B := by
      rw [Measure.restrict_restrict hB, inter_eq_left.mpr hBA]
    calc
      (∫ x, f x * w x ∂ν) = ∫ x in B, f x ∂ν := by
        rw [← integral_indicator hB]
        apply integral_congr_ae
        filter_upwards [hw] with x hx
        by_cases hxB : x ∈ B <;> simp [hx, hxB]
      _ = ∫ x in B, F x ∂μ := by
        rw [← hνB]
        exact integral_congr_ae (ae_restrict_of_ae hFF.symm)


open OMA.S_mo_444545

private theorem measurable_indicator_of_inter {f : X → ℂ} {A : Set X}
    (hA : MeasurableSet A) (h : ∀ B : Set ℂ, MeasurableSet B →
      MeasurableSet (f ⁻¹' B ∩ A)) : Measurable (A.indicator f) := by
  classical
  intro B hB
  by_cases h0 : (0 : ℂ) ∈ B
  · have e : A.indicator f ⁻¹' B = (f ⁻¹' B ∩ A) ∪ Aᶜ := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx, h0]
    rw [e]
    exact (h B hB).union hA.compl
  · have e : A.indicator f ⁻¹' B = f ⁻¹' B ∩ A := by
      ext x
      by_cases hx : x ∈ A <;> simp [hx, h0]
    rw [e]
    exact h B hB

private theorem locallyMeasurable_mul_aestronglyMeasurable {f g : X → ℂ}
    (hf : LocallyMeasurable μ f) (hg : Integrable g μ) :
    AEStronglyMeasurable (fun x => f x * g x) μ := by
  classical
  let g₀ := hg.aestronglyMeasurable.mk g
  have heq : g =ᵐ[μ] g₀ := hg.aestronglyMeasurable.ae_eq_mk
  have hmeas : Measurable g₀ := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hint : Integrable g₀ μ := hg.congr heq
  -- The nonzero set of the measurable representative is a countable union of sets of finite measure.
  let A (n : ℕ) := {x | 1 / ((n : ℝ) + 1) < ‖g₀ x‖}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_lt measurable_const hmeas.norm
  have hAfin (n : ℕ) : μ (A n) < ∞ := hint.measure_norm_gt_lt_top (by positivity)
  let S := ⋃ n, A n
  have hS : Measurable (S.indicator f) := by
    apply measurable_indicator_of_inter (MeasurableSet.iUnion hA)
    intro B hB
    rw [inter_iUnion]
    exact MeasurableSet.iUnion fun n => hf B hB (A n) (hA n) (hAfin n)
  have hSM : AEStronglyMeasurable (fun x => S.indicator f x * g₀ x) μ :=
    (hS.mul hmeas).aestronglyMeasurable
  apply hSM.congr
  filter_upwards [heq] with x hx
  by_cases h : x ∈ S
  · rw [indicator_of_mem h, hx]
  · have hz : g₀ x = 0 := by
      by_contra hn
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hn)
      exact h (mem_iUnion.mpr ⟨n, hn⟩)
    simp [hx, hz]

private theorem globallyIntegrablePair (μ : Measure X) (f : X → ℂ)
    (hf : LocallyMeasurable μ f) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) :
    ∃ Φ : Lp ℂ 1 μ →L[ℂ] ℂ, ∀ g, Φ g = ∫ x, f x * g x ∂μ := by
  have hle (g : Lp ℂ 1 μ) (x : X) : ‖f x * g x‖ ≤ C * ‖g x‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have hgi (g : Lp ℂ 1 μ) : Integrable g μ :=
    memLp_one_iff_integrable.mp (Lp.memLp g)
  have hm (g : Lp ℂ 1 μ) : MemLp (fun x => f x * g x) 1 μ :=
    (Lp.memLp g).of_le_mul (locallyMeasurable_mul_aestronglyMeasurable hf (hgi g))
      (ae_of_all μ (hle g))
  let m (g : Lp ℂ 1 μ) := (hm g).toLp (fun x => f x * g x)
  have hcoe (g : Lp ℂ 1 μ) : (m g : X → ℂ) =ᵐ[μ] fun x => f x * g x :=
    MemLp.coeFn_toLp (hm g)
  let L : Lp ℂ 1 μ →ₗ[ℂ] Lp ℂ 1 μ :=
    { toFun := m
      map_add' := by
        intro g h
        apply Lp.ext
        filter_upwards [hcoe (g + h), hcoe g, hcoe h, Lp.coeFn_add g h,
          Lp.coeFn_add (m g) (m h)] with x h₁ h₂ h₃ h₄ h₅
        simp only [h₁, h₂, h₃, h₄, h₅, Pi.add_apply, mul_add]
      map_smul' := by
        intro c g
        apply Lp.ext
        change (m (c • g) : X → ℂ) =ᵐ[μ] (c • m g : Lp ℂ 1 μ)
        filter_upwards [hcoe (c • g), hcoe g, Lp.coeFn_smul c g,
          Lp.coeFn_smul c (m g)] with x h₁ h₂ h₃ h₄
        simp only [h₁, h₂, h₃, h₄, Pi.smul_apply, smul_eq_mul]
        ring }
  let M := L.mkContinuous C (by
    intro g
    change ‖m g‖ ≤ C * ‖g‖
    rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm g, ← integral_const_mul]
    apply integral_mono_ae (hgi (m g)).norm ((hgi g).norm.const_mul C)
    filter_upwards [hcoe g] with x hx
    rw [hx]
    exact hle g x)
  refine ⟨(L1.integralCLM' ℂ).comp M, fun g => ?_⟩
  change L1.integralCLM' ℂ (m g) = _
  rw [← L1.integral_eq' ℂ, L1.integral_eq_integral]
  exact integral_congr_ae (hcoe g)

private theorem boundedIntegrableOn {f : X → ℂ} (hf : Measurable f)
    {A : Set X} (hA : μ A < ∞) (C : ℝ) (hb : ∀ x, ‖f x‖ ≤ C) : IntegrableOn f A μ := by
  have : Fact (μ A < ∞) := ⟨hA⟩
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  exact ae_of_all _ hb

end Work444545

open Work444545 OMA.S_mo_444545

theorem OMA.solution : type_of% @OMA.S_mo_444545.main := by
  intro X _ _ _ _ _ μ _ ω
  classical
  obtain ⟨P, hd, hk, hc, hn⟩ := compactDecomposition μ
  have hKm (K : P) : MeasurableSet K.1 := (hk K.1 K.2).isClosed.measurableSet
  have hKfin (K : P) : μ K.1 < ∞ := (hk K.1 K.2).measure_lt_top
  choose u hu hub hur using fun K : P => finiteRepresentation ω (hKm K) (hKfin K)
  let f (x : X) := if hx : ∃ K : P, x ∈ K.1 then u hx.choose x else 0
  have hfPiece (K : P) {x : X} (hx : x ∈ K.1) : f x = u K x := by
    have h : ∃ K : P, x ∈ K.1 := ⟨K, hx⟩
    have heq : h.choose = K := by
      by_contra hne
      exact disjoint_left.mp (hd h.choose.2 K.2 (fun he => hne (Subtype.ext he))) h.choose_spec hx
    simp only [f, dif_pos h, heq]
  have hfZero {x : X} (hx : ¬ ∃ K : P, x ∈ K.1) : f x = 0 :=
    dif_neg hx
  have hb (x : X) : ‖f x‖ ≤ ‖ω‖ := by
    by_cases hx : ∃ K : P, x ∈ K.1
    · exact (congrArg norm (hfPiece hx.choose hx.choose_spec)).le.trans (hub hx.choose x)
    · rw [hfZero hx, norm_zero]
      exact norm_nonneg ω
  have hf : LocallyMeasurable μ f := by
    intro B hB A hA hAfin
    let I : Set (Set X) := {K ∈ P | (A ∩ K).Nonempty}
    have : Countable I := (hc A hAfin).to_subtype
    have hcover : MeasurableSet (A ∩ ⋃₀ P) := by
      rw [sUnion_inter_pieces]
      exact MeasurableSet.iUnion fun K : I => hA.inter (hKm ⟨K.1, K.2.1⟩)
    have hrest : MeasurableSet (A \ ⋃₀ P) := by
      rw [← sdiff_inter_self_eq_sdiff, inter_comm (⋃₀ P) A]
      exact hA.diff hcover
    let J (K : I) := (u ⟨K.1, K.2.1⟩ ⁻¹' B) ∩ (A ∩ K.1)
    have hJ (K : I) : MeasurableSet (J K) :=
      (hu ⟨K.1, K.2.1⟩ hB).inter (hA.inter (hKm ⟨K.1, K.2.1⟩))
    have hfJ : f ⁻¹' B ∩ A = (⋃ K, J K) ∪ (if (0 : ℂ) ∈ B then A \ ⋃₀ P else ∅) := by
      ext x
      constructor
      · rintro ⟨hxB, hxA⟩
        by_cases hx : ∃ K : P, x ∈ K.1
        · let K : I := ⟨hx.choose.1, hx.choose.2, x, hxA, hx.choose_spec⟩
          apply Or.inl
          apply mem_iUnion.mpr
          refine ⟨K, ?_, hxA, hx.choose_spec⟩
          change u hx.choose x ∈ B
          rwa [← hfPiece hx.choose hx.choose_spec]
        · have hz : (0 : ℂ) ∈ B := by simpa only [mem_preimage, hfZero hx] using hxB
          exact Or.inr (by simpa [hz, mem_sUnion] using (show x ∈ A ∧
            ¬ ∃ t ∈ P, x ∈ t from ⟨hxA, fun ⟨K, hK, hxK⟩ => hx ⟨⟨K, hK⟩, hxK⟩⟩))
      · rintro (hx | hx)
        · obtain ⟨K, hxB, hxA, hxK⟩ := mem_iUnion.mp hx
          exact ⟨by simpa only [mem_preimage, hfPiece ⟨K.1, K.2.1⟩ hxK] using hxB, hxA⟩
        · by_cases hz : (0 : ℂ) ∈ B
          · have hx' : x ∈ A \ ⋃₀ P := by simpa [hz] using hx
            have hout : ¬ ∃ K : P, x ∈ K.1 := fun ⟨K, hxK⟩ =>
              hx'.2 (mem_sUnion.mpr ⟨K.1, K.2, hxK⟩)
            exact ⟨by simpa only [mem_preimage, hfZero hout] using hz, hx'.1⟩
          · simp [hz] at hx
    rw [hfJ]
    exact (MeasurableSet.iUnion hJ).union (by split <;> [exact hrest; exact MeasurableSet.empty])
  refine ⟨f, hf, ⟨‖ω‖₊, ?_⟩, ?_⟩
  · have he : {x | (↑‖ω‖₊ : ℝ) < ‖f x‖} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun x => not_lt_of_ge (hb x)
    rw [he]
    exact ⟨fun A hA hfin => by simp, fun A hA hfin => by simp⟩
  have hindicator (A : Set X) (hA : MeasurableSet A) (hAfin : μ A < ∞) :
      ω (indicatorConstLp 1 hA hAfin.ne (1 : ℂ)) = ∫ x in A, f x ∂μ := by
    obtain ⟨v, hv, hvb, hvr⟩ := finiteRepresentation ω hA hAfin
    suffices he : f =ᵐ[μ.restrict A] v by
      exact (hvr A Subset.rfl hA hAfin.ne).trans (integral_congr_ae he.symm)
    have hset : (A ∩ ⋃₀ P : Set X) =ᵐ[μ] A := by
      apply ae_eq_set.mpr
      constructor
      · rw [sdiff_eq_empty.mpr inter_subset_left, measure_empty]
      · rw [inter_comm A (⋃₀ P), sdiff_inter_self_eq_sdiff]
        exact hn A hA hAfin
    rw [← Measure.restrict_congr_set hset]
    have : Countable {K ∈ P | (A ∩ K).Nonempty} := (hc A hAfin).to_subtype
    rw [sUnion_inter_pieces, ae_eq_restrict_iUnion_iff]
    intro K
    let L : P := ⟨K.1, K.2.1⟩
    let T := A ∩ K.1
    have hT : MeasurableSet T := hA.inter (hKm L)
    have hTf : μ T < ∞ := (measure_mono inter_subset_left).trans_lt hAfin
    have huEq : u L =ᵐ[μ.restrict T] v := by
      apply Integrable.ae_eq_of_forall_setIntegral_eq
        (u L) v (boundedIntegrableOn (hu L) hTf ‖ω‖ (hub L))
        (boundedIntegrableOn hv hTf ‖ω‖ hvb)
      intro B hB _
      rw [Measure.restrict_restrict hB]
      have hBT : μ (B ∩ T) ≠ ∞ := ((measure_mono inter_subset_right).trans_lt hTf).ne
      have hBTm := hB.inter hT
      exact (hur L (B ∩ T) (inter_subset_right.trans inter_subset_right) hBTm hBT).symm.trans
        (hvr (B ∩ T) (inter_subset_right.trans inter_subset_left) hBTm hBT)
    have hfEq : f =ᵐ[μ.restrict T] u L :=
      (ae_restrict_iff' hT).2 (ae_of_all _ fun x hx => hfPiece L hx.2)
    exact hfEq.trans huEq
  obtain ⟨Φ, hΦ⟩ := globallyIntegrablePair μ f hf ‖ω‖ hb
  intro g
  rw [← hΦ]
  apply Lp.induction (by norm_num : (1 : ℝ≥0∞) ≠ ∞) (fun g => ω g = Φ g) ?_ ?_ ?_ g
  · intro c A hA hAfin
    rw [Lp.simpleFunc.coe_indicatorConst, hΦ]
    have he : indicatorConstLp 1 hA hAfin.ne c =
        c • indicatorConstLp 1 hA hAfin.ne (1 : ℂ) := by
      apply Lp.ext
      filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hAfin.ne) (c := c),
        indicatorConstLp_coeFn (p := 1) (hs := hA) (hμs := hAfin.ne) (c := (1 : ℂ)),
        Lp.coeFn_smul c (indicatorConstLp 1 hA hAfin.ne (1 : ℂ))] with x h₁ h₂ h₃
      rw [h₁, h₃, Pi.smul_apply, h₂]
      by_cases hx : x ∈ A <;> simp [hx]
    calc
      ω (indicatorConstLp 1 hA hAfin.ne c) = c * ∫ x in A, f x ∂μ := by
        rw [he, map_smul, hindicator A hA hAfin, smul_eq_mul]
      _ = ∫ x, f x * indicatorConstLp 1 hA hAfin.ne c x ∂μ := by
        rw [← integral_const_mul, ← integral_indicator hA]
        apply integral_congr_ae
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hA)
          (hμs := hAfin.ne) (c := c)] with x hx
        by_cases hxA : x ∈ A <;> simp [hx, hxA, mul_comm]
  · intro u v hu hv _ h₁ h₂
    rw [map_add, map_add, h₁, h₂]
  · exact isClosed_eq ω.continuous Φ.continuous
