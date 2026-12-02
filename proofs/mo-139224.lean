import OMAStatements.S_mo_139224

/- Crux. For every measurable space X, measure ν on X, compact subset K of ℝ,
measurable function g : X → K, continuous function f : ℝ → ℝ, and complex vector
v ∈ L²(ν), the real continuous functional calculus f(M_g) of the multiplication
operator M_g acts on v as x ↦ f(g(x)) • v(x), ν-almost everywhere.
For the flattened coefficient d on (0,1), use K = {0} ∪ {2⁻ⁿ | n ∈ ℕ}.
-/

open MeasureTheory Set Filter
open scoped ENNReal CompactlySupported

noncomputable section

namespace OMA
open S_mo_139224

section Multiplication

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

private theorem smulMem (g : X → ℝ) (hm : AEStronglyMeasurable g ν) {C : ℝ}
    (hb : ∀ᵐ t ∂ν, ‖g t‖ ≤ C) (v : Lp ℂ 2 ν) :
    MemLp (fun t ↦ g t • v t) 2 ν := by
  apply (Lp.memLp v).of_le_mul (c := C) (hm.smul (Lp.aestronglyMeasurable v))
  filter_upwards [hb] with t ht
  change ‖g t • v t‖ ≤ C * ‖v t‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

private def mulOp (g : X → ℝ) (hm : AEStronglyMeasurable g ν) {C : ℝ}
    (hb : ∀ᵐ t ∂ν, ‖g t‖ ≤ C) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ (smulMem g hm hb v).toLp _
      map_add' := fun v w ↦ Lp.ext <| by
        filter_upwards [(smulMem g hm hb (v + w)).coeFn_toLp,
          (smulMem g hm hb v).coeFn_toLp, (smulMem g hm hb w).coeFn_toLp,
          Lp.coeFn_add v w,
          Lp.coeFn_add ((smulMem g hm hb v).toLp _) ((smulMem g hm hb w).toLp _)] with t h₁ h₂ h₃ h₄ h₅
        simp only [Pi.add_apply] at h₄ h₅
        simp only [h₁, h₄, h₅, h₂, h₃, smul_add]
      map_smul' := fun z v ↦ Lp.ext <| by
        filter_upwards [(smulMem g hm hb (z • v)).coeFn_toLp,
          (smulMem g hm hb v).coeFn_toLp, Lp.coeFn_smul z v,
          Lp.coeFn_smul z ((smulMem g hm hb v).toLp _)] with t h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply, Pi.smul_apply] at h₃ h₄ ⊢
        rw [h₁, h₃, h₄, h₂, smul_comm] }
    C fun v ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
      filter_upwards [(smulMem g hm hb v).coeFn_toLp, hb] with t ht hg
      change ‖(smulMem g hm hb v).toLp _ t‖ ≤ C * ‖v t‖
      rw [ht, norm_smul]
      exact mul_le_mul_of_nonneg_right hg (norm_nonneg _)

private theorem mulOp_apply (g : X → ℝ) (hm : AEStronglyMeasurable g ν) {C : ℝ}
    (hb : ∀ᵐ t ∂ν, ‖g t‖ ≤ C) (v : Lp ℂ 2 ν) :
    (mulOp g hm hb v : X → ℂ) =ᵐ[ν] fun t ↦ g t • v t :=
  (smulMem g hm hb v).coeFn_toLp

private theorem mulOp_selfAdjoint (g : X → ℝ) (hm : AEStronglyMeasurable g ν) {C : ℝ}
    (hb : ∀ᵐ t ∂ν, ‖g t‖ ≤ C) : IsSelfAdjoint (mulOp g hm hb) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro v w
  change inner ℂ (mulOp g hm hb v) w = inner ℂ v (mulOp g hm hb w)
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mulOp_apply g hm hb v, mulOp_apply g hm hb w] with t hv hw
  rw [hv, hw, inner_smul_left_eq_star_smul, inner_smul_right_eq_smul, starRingEnd_apply,
    star_trivial]

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

private def mulRepOp (g : X → K) (hg : Measurable g) (f : C(K, ℝ)) :
    Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν :=
  mulOp (f ∘ g) (f.continuous.measurable.comp hg).aestronglyMeasurable
    (ae_of_all ν fun t ↦ f.norm_coe_le_norm (g t))

private theorem mulRepOp_apply (g : X → K) (hg : Measurable g) (f : C(K, ℝ)) (v : Lp ℂ 2 ν) :
    (mulRepOp g hg f v : X → ℂ) =ᵐ[ν] fun t ↦ f (g t) • v t :=
  mulOp_apply _ _ _ _

private def mulRep (g : X → K) (hg : Measurable g) :
    C(K, ℝ) →⋆ₐ[ℝ] (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) where
  toFun := mulRepOp g hg
  map_one' := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    change (mulRepOp g hg 1 v : X → ℂ) =ᵐ[ν] v
    filter_upwards [mulRepOp_apply g hg 1 v] with t ht
    simpa using ht
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    change (mulRepOp g hg 0 v : X → ℂ) =ᵐ[ν] ⇑(0 : Lp ℂ 2 ν)
    filter_upwards [mulRepOp_apply g hg 0 v,
      (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := ν))] with t ht h₀
    simpa only [ContinuousMap.zero_apply, zero_smul, h₀, Pi.zero_apply] using ht
  map_mul' f h := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    change (mulRepOp g hg (f * h) v : X → ℂ) =ᵐ[ν] mulRepOp g hg f (mulRepOp g hg h v)
    filter_upwards [mulRepOp_apply g hg (f * h) v,
      mulRepOp_apply g hg f (mulRepOp g hg h v),
      mulRepOp_apply g hg h v] with t h₁ h₂ h₃
    simpa only [Function.comp_apply, ContinuousMap.mul_apply, mul_smul, h₂, h₃] using h₁
  map_add' f h := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    change (mulRepOp g hg (f + h) v : X → ℂ) =ᵐ[ν] ⇑(mulRepOp g hg f v + mulRepOp g hg h v)
    filter_upwards [mulRepOp_apply g hg (f + h) v,
      mulRepOp_apply g hg f v, mulRepOp_apply g hg h v,
      Lp.coeFn_add (mulRepOp g hg f v) (mulRepOp g hg h v)] with t h₁ h₂ h₃ h₄
    simp only [ContinuousMap.add_apply, add_smul, h₁, h₄, Pi.add_apply, h₂, h₃]
  commutes' r := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    rw [Algebra.algebraMap_eq_smul_one (A := Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν)]
    change (mulRepOp g hg (algebraMap ℝ C(K, ℝ) r) v : X → ℂ) =ᵐ[ν] ⇑(r • v)
    filter_upwards [mulRepOp_apply g hg (algebraMap ℝ C(K, ℝ) r) v,
      Lp.coeFn_smul r v] with t h₁ h₂
    simpa [h₂, Pi.smul_apply] using h₁
  map_star' f := by
    have hf : star f = f := by ext t; rfl
    change mulRepOp g hg (star f) = star (mulRepOp g hg f)
    rw [hf]
    exact (mulOp_selfAdjoint (f ∘ g) (f.continuous.measurable.comp hg).aestronglyMeasurable
      (ae_of_all ν fun t ↦ f.norm_coe_le_norm (g t))).symm

private theorem mulRep_apply (g : X → K) (hg : Measurable g) (f : C(K, ℝ)) (v : Lp ℂ 2 ν) :
    (mulRep g hg f v : X → ℂ) =ᵐ[ν] fun t ↦ f (g t) • v t :=
  mulRepOp_apply g hg f v

private theorem mulRep_continuous (g : X → K) (hg : Measurable g) :
    Continuous (mulRep (ν := ν) g hg) := by
  apply AddMonoidHomClass.continuous_of_bound (mulRep (ν := ν) g hg).toAlgHom.toLinearMap 1
  intro f
  simp only [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f)
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulRep_apply g hg f v] with t ht
  change ‖mulRep g hg f v t‖ ≤ ‖f‖ * ‖v t‖
  rw [ht, norm_smul]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

private theorem mulRep_spectrum_subset {S : Set ℝ} [CompactSpace S] (g : X → S)
    (hg : Measurable g) :
    spectrum ℝ (mulRep (ν := ν) g hg ((ContinuousMap.id ℝ).restrict S)) ⊆ S := by
  refine (AlgHom.spectrum_apply_subset (mulRep (ν := ν) g hg).toAlgHom _).trans ?_
  rw [ContinuousMap.spectrum_eq_range]
  rintro _ ⟨x, rfl⟩
  exact x.property

local instance lpOperatorCfc :
    ContinuousFunctionalCalculus ℝ (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

private theorem cfc_mulRep {S : Set ℝ} [CompactSpace S] (g : X → S) (hg : Measurable g)
    (f : ℝ → ℝ) (hf : Continuous f) (v : Lp ℂ 2 ν) :
    (cfc f (mulRep g hg ((ContinuousMap.id ℝ).restrict S)) v : X → ℂ) =ᵐ[ν]
      fun t ↦ f (g t) • v t := by
  let φ := mulRep (ν := ν) g hg
  let T := φ ((ContinuousMap.id ℝ).restrict S)
  have hT : IsSelfAdjoint T := by
    change star (φ _) = φ _
    rw [← map_star]
    rfl
  have hS : spectrum ℝ T ⊆ S := mulRep_spectrum_subset g hg
  have hφψ : φ = cfcHomSuperset hT hS := by
    apply ContinuousMap.UniqueHom.eq_of_continuous_of_map_id S φ (cfcHomSuperset hT hS)
    · exact mulRep_continuous g hg
    · exact cfcHomSuperset_continuous hT hS
    · exact (cfcHomSuperset_id hT hS).symm
  let F : C(ℝ, ℝ) := ⟨f, hf⟩
  have hc : cfc f T = φ (F.restrict S) := by
    rw [hφψ, cfc_apply f T hT hf.continuousOn]
    rfl
  change (cfc f T v : X → ℂ) =ᵐ[ν] _
  rw [hc]
  exact mulRep_apply g hg (F.restrict S) v

end Multiplication

private theorem noAC_of_countable_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} {S : Set ℝ}
    (hS : IsClosed S) (hSc : S.Countable) (hσ : spectrum ℝ T ⊆ S) (x : ℝ) :
    ¬ InAbsolutelyContinuousSpectrum T x := by
  rintro ⟨hT, h⟩
  obtain ⟨v, μ, ⟨hμ, hspec⟩, hac, hpos⟩ := h 1 zero_lt_one
  let _ := hμ
  have hnull : μ S = 0 := hac (hSc.measure_zero volume)
  have hcomp : μ Sᶜ = 0 := by
    by_contra! hnonzero
    obtain ⟨K, hKS, hK, hKpos⟩ := hS.isOpen_compl.exists_lt_isCompact (pos_iff_ne_zero.mpr hnonzero)
    obtain ⟨f, hone, hcompact, hsupp, hnonneg⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen hK hS.isOpen_compl hKS
    let F : ℝ →C_c ℝ := ⟨f, hcompact⟩
    have hfzero : ∀ t ∈ spectrum ℝ T, F t = 0 := by
      intro t ht
      exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hsupp hmem (hσ ht)
    have hcalc : cfc (fun t ↦ F t) T = 0 := by
      rw [cfc_congr (g := 0) hfzero, cfc_zero]
    have hzero : (∫ t, F t ∂μ) = 0 := by
      rw [hspec F, hcalc]
      simp [ContinuousLinearMap.reApplyInnerSelf]
    have hae := (integral_eq_zero_iff_of_nonneg (fun t ↦ (hnonneg t).1) F.integrable).mp hzero
    have hneg : ∀ᵐ t ∂μ, t ∉ K := by
      filter_upwards [hae] with t ht hk
      have hh : F t = 1 := hone hk
      exact one_ne_zero (hh.symm.trans ht)
    exact hKpos.ne' (by simpa using ae_iff.mp hneg)
  have hall : μ Set.univ = 0 := by
    rw [← Set.union_compl_self S]
    exact measure_union_null hnull hcomp
  exact hpos.ne' (measure_mono_null (Set.subset_univ _) hall)

private def intervalMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

private abbrev IntervalHilbert := Lp ℂ 2 intervalMeasure

private instance : IsFiniteMeasure intervalMeasure :=
  ⟨by simp [intervalMeasure, Real.volume_Ioo]⟩

private theorem ae_interval : ∀ᵐ x ∂intervalMeasure, x ∈ Ioo (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

private def clip (x : ℝ) : Icc (0 : ℝ) 1 :=
  ⟨max 0 (min 1 x), le_max_left .., max_le zero_le_one (min_le_left ..)⟩

private theorem measurable_clip : Measurable clip := by
  apply Measurable.subtype_mk
  fun_prop

private theorem clip_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : (clip x : ℝ) = x := by
  change max 0 (min 1 x) = x
  rw [min_eq_right hx.2.le, max_eq_right hx.1.le]

local instance : CompactSpace (Icc (0 : ℝ) 1) := isCompact_iff_compactSpace.mp isCompact_Icc

private def intervalA : IntervalHilbert →L[ℂ] IntervalHilbert :=
  mulRep clip measurable_clip ((ContinuousMap.id ℝ).restrict _)

private theorem intervalA_apply (v : IntervalHilbert) :
    (intervalA v : ℝ → ℂ) =ᵐ[intervalMeasure] fun x ↦ x • v x := by
  filter_upwards [mulRep_apply clip measurable_clip ((ContinuousMap.id ℝ).restrict _) v,
    ae_interval] with x h hx
  simpa only [intervalA, ContinuousMap.restrict_apply, ContinuousMap.id_apply, clip_eq hx] using h

private theorem intervalA_sa : IsSelfAdjoint intervalA := by
  change star (mulRep clip measurable_clip _) = mulRep clip measurable_clip _
  rw [← map_star]
  rfl

private def intervalOne : IntervalHilbert := (memLp_const (1 : ℂ)).toLp _

private theorem intervalOne_ae :
    (intervalOne : ℝ → ℂ) =ᵐ[intervalMeasure] fun _ ↦ 1 :=
  (memLp_const (1 : ℂ)).coeFn_toLp

local instance intervalCfc :
    ContinuousFunctionalCalculus ℝ (IntervalHilbert →L[ℂ] IntervalHilbert) IsSelfAdjoint :=
  lpOperatorCfc

private theorem interval_inner (f : ℝ → ℝ) (hf : Continuous f) :
    (cfc f intervalA).reApplyInnerSelf intervalOne = ∫ t, f t ∂intervalMeasure := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, L2.inner_def]
  have heq : (∫ t, inner ℂ ((cfc f intervalA) intervalOne t) (intervalOne t) ∂intervalMeasure) =
      ∫ t, (f t : ℂ) ∂intervalMeasure := by
    apply integral_congr_ae
    filter_upwards [cfc_mulRep clip measurable_clip f hf intervalOne,
      intervalOne_ae, ae_interval] with t ht ho hi
    change intervalOne t = 1 at ho
    change (cfc f intervalA) intervalOne t = f (clip t) • intervalOne t at ht
    rw [ht, ho, clip_eq hi, inner_smul_left_eq_star_smul, starRingEnd_apply,
      star_trivial, inner_self_eq_norm_sq_to_K]
    simp [Complex.real_smul]
  rw [heq, integral_complex_ofReal]
  rfl

private theorem interval_positive {ε : ℝ} (hε : 0 < ε) :
    0 < intervalMeasure (Ioo (0 - ε) (0 + ε)) := by
  have hmin : 0 < min ε 1 := lt_min hε zero_lt_one
  have hsub : Ioo 0 (min ε 1) ⊆ Ioo (0 - ε) (0 + ε) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · linarith [hx.1]
    · simpa using hx.2.trans_le (min_le_left ε 1)
  have hsub' : Ioo 0 (min ε 1) ⊆ Ioo 0 1 :=
    fun _ hx ↦ ⟨hx.1, hx.2.trans_le (min_le_right ε 1)⟩
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [intervalMeasure, Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub',
    Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr hmin

private def dyadicSet : Set ℝ := insert 0 (range fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)

private theorem dyadicCompact : IsCompact dyadicSet :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num)).isCompact_insert_range

private theorem dyadicCountable : dyadicSet.Countable := (countable_range _).insert _

local instance : CompactSpace dyadicSet := isCompact_iff_compactSpace.mp dyadicCompact

private def dyadicIndex (x : ℝ) : ℕ := ⌊Real.logb (1 / 2) x⌋₊

private theorem dyadicIndex_measurable : Measurable dyadicIndex := by
  apply Nat.measurable_floor.comp
  unfold Real.logb
  fun_prop

private def dyadic (x : ℝ) : ℝ := (1 / 2 : ℝ) ^ dyadicIndex x

private theorem dyadic_measurable : Measurable dyadic :=
  (measurable_of_countable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n).comp dyadicIndex_measurable

private def dyadicPoint (x : ℝ) : dyadicSet := ⟨dyadic x, Or.inr ⟨dyadicIndex x, rfl⟩⟩

private theorem dyadicPoint_measurable : Measurable dyadicPoint := dyadic_measurable.subtype_mk

private theorem dyadic_bounds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ≤ dyadic x ∧ dyadic x < 2 * x := by
  have hb₀ : 0 < (1 / 2 : ℝ) := by norm_num
  have hb₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hl := Real.logb_nonneg_of_base_lt_one hb₀ hb₁ hx.1 hx.2.le
  have hle := (Real.le_logb_iff_rpow_le_of_base_lt_one hb₀ hb₁ hx.1).mp (Nat.floor_le hl)
  rw [Real.rpow_natCast] at hle
  have hlt := (Real.logb_lt_iff_lt_rpow_of_base_lt_one hb₀ hb₁ hx.1).mp
    (Nat.lt_floor_add_one (Real.logb (1 / 2) x))
  rw [← Nat.cast_add_one, Real.rpow_natCast, pow_succ] at hlt
  exact ⟨hle, by unfold dyadic dyadicIndex; linarith⟩

private def intervalD : IntervalHilbert →L[ℂ] IntervalHilbert :=
  mulRep dyadicPoint dyadicPoint_measurable ((ContinuousMap.id ℝ).restrict _)

private theorem intervalD_apply (v : IntervalHilbert) :
    (intervalD v : ℝ → ℂ) =ᵐ[intervalMeasure] fun x ↦ dyadic x • v x :=
  mulRep_apply dyadicPoint dyadicPoint_measurable _ v

private theorem intervalD_spectrum : spectrum ℝ intervalD ⊆ dyadicSet :=
  mulRep_spectrum_subset dyadicPoint dyadicPoint_measurable

private def weight (x : ℝ) : ℝ := Real.sqrt (dyadic x / x)

private theorem weight_measurable : Measurable weight :=
  Real.continuous_sqrt.measurable.comp (dyadic_measurable.div measurable_id)

private theorem weight_bounds {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    1 ≤ weight x ∧ weight x ≤ 2 := by
  obtain ⟨hle, hlt⟩ := dyadic_bounds hx
  have h₁ : 1 ≤ dyadic x / x := (le_div_iff₀ hx.1).mpr (by simpa using hle)
  have h₂ : dyadic x / x < 2 := (div_lt_iff₀ hx.1).mpr hlt
  have hs := Real.sq_sqrt (zero_le_one.trans h₁)
  have hp := Real.sqrt_nonneg (dyadic x / x)
  change 1 ≤ √(dyadic x / x) ∧ √(dyadic x / x) ≤ 2
  constructor <;> nlinarith

private theorem weight_bound : ∀ᵐ x ∂intervalMeasure, ‖weight x‖ ≤ 2 := by
  filter_upwards [ae_interval] with x hx
  obtain ⟨hl, hu⟩ := weight_bounds hx
  simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hl)] using hu

private def intervalB : IntervalHilbert →L[ℂ] IntervalHilbert :=
  mulOp weight weight_measurable.aestronglyMeasurable weight_bound

private theorem intervalB_apply (v : IntervalHilbert) :
    (intervalB v : ℝ → ℂ) =ᵐ[intervalMeasure] fun x ↦ weight x • v x := mulOp_apply _ _ _ _

private theorem interval_bab : intervalB * intervalA * intervalB = intervalD := by
  ext v : 1
  apply Lp.ext
  change (intervalB (intervalA (intervalB v)) : ℝ → ℂ) =ᵐ[intervalMeasure] intervalD v
  filter_upwards [intervalB_apply (intervalA (intervalB v)), intervalA_apply (intervalB v),
    intervalB_apply v, intervalD_apply v, ae_interval] with x h₁ h₂ h₃ h₄ hx
  have hid : weight x * (x * weight x) = dyadic x := by
    calc
      _ = weight x ^ 2 * x := by ring
      _ = _ := by
        rw [weight, Real.sq_sqrt (div_nonneg (hx.1.le.trans (dyadic_bounds hx).1) hx.1.le),
          div_mul_cancel₀ _ hx.1.ne']
  rw [h₁, h₂, h₃, h₄, ← mul_smul x, ← mul_smul, hid]

private theorem intervalB_positive : (intervalB - 1).IsPositive := by
  let g : ℝ → ℝ := fun x ↦ Real.sqrt (weight x - 1)
  have hm : Measurable g :=
    Real.continuous_sqrt.measurable.comp (weight_measurable.sub_const 1)
  have hb : ∀ᵐ x ∂intervalMeasure, ‖g x‖ ≤ 1 := by
    filter_upwards [ae_interval] with x hx
    obtain ⟨hl, hu⟩ := weight_bounds hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_iff).mpr ⟨zero_le_one, by linarith⟩
  let S := mulOp g hm.aestronglyMeasurable hb
  have hS : IsSelfAdjoint S := mulOp_selfAdjoint g hm.aestronglyMeasurable hb
  have heq : intervalB - 1 = S * S := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    change (intervalB v - v : IntervalHilbert) =ᵐ[intervalMeasure] S (S v)
    filter_upwards [Lp.coeFn_sub (intervalB v) v, intervalB_apply v,
      mulOp_apply g hm.aestronglyMeasurable hb v,
      mulOp_apply g hm.aestronglyMeasurable hb (S v), ae_interval] with x h₀ h₁ h₂ h₃ hx
    change (intervalB v - v) x = _ at h₀
    change (S v) x = _ at h₂
    change (S (S v)) x = _ at h₃
    rw [h₀, Pi.sub_apply, h₁, h₃, h₂]
    calc
      _ = (weight x - 1) • v x := by rw [sub_smul, one_smul]
      _ = _ := by rw [← mul_smul, ← sq,
      show g x ^ 2 = weight x - 1 from Real.sq_sqrt (sub_nonneg.mpr (weight_bounds hx).1)]
  rw [heq]
  simpa only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint, hS.star_eq]
    using ContinuousLinearMap.isPositive_adjoint_comp_self S

section Blocks

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

private abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := E →L[ℂ] E

private def blockOp (a : Op E) (b : Op F) : Op (WithLp 2 (E × F)) :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ E F
  e.symm.toContinuousLinearMap.comp ((a.prodMap b).comp e.toContinuousLinearMap)

omit [CompleteSpace E] [CompleteSpace F] in
private theorem blockOp_apply (a : Op E) (b : Op F) (x : WithLp 2 (E × F)) :
    blockOp a b x = WithLp.toLp 2 (a (WithLp.ofLp x).1, b (WithLp.ofLp x).2) := rfl

private def block : (Op E × Op F) →⋆ₐ[ℂ] Op (WithLp 2 (E × F)) where
  toFun ab := blockOp ab.1 ab.2
  map_zero' := by ext x : 1; rfl
  map_one' := by ext x : 1; rfl
  map_mul' _ _ := by ext x : 1; rfl
  map_add' _ _ := by ext x : 1; rfl
  commutes' r := by ext x : 1; rfl
  map_star' ab := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    change inner ℂ (blockOp (star ab.1) (star ab.2) x) y =
      inner ℂ (star (blockOp ab.1 ab.2) x) y
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      blockOp_apply, WithLp.prod_inner_apply]

private theorem block_apply (a : Op E) (b : Op F) (x : WithLp 2 (E × F)) :
    block (a, b) x = WithLp.toLp 2 (a (WithLp.ofLp x).1, b (WithLp.ofLp x).2) := rfl

private theorem block_injective : Function.Injective (block (E := E) (F := F)) := by
  intro a b h
  apply Prod.ext
  · ext x : 1
    exact congrArg (fun T : Op (WithLp 2 (E × F)) ↦ (WithLp.ofLp (T (WithLp.toLp 2 (x, 0)))).1) h
  · ext x : 1
    exact congrArg (fun T : Op (WithLp 2 (E × F)) ↦ (WithLp.ofLp (T (WithLp.toLp 2 (0, x)))).2) h

private theorem block_sa {a : Op E} {b : Op F} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    IsSelfAdjoint (block (a, b)) :=
  (show IsSelfAdjoint (a, b) from Prod.ext ha.star_eq hb.star_eq).map block

open scoped ComplexOrder in
private theorem block_positive {a : Op E} {b : Op F} (ha : a.IsPositive) (hb : b.IsPositive) :
    (block (a, b)).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff' _).mpr ⟨block_sa ha.isSelfAdjoint hb.isSelfAdjoint, ?_⟩
  intro x
  rw [block_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp]
  exact add_nonneg (ha.inner_nonneg_left _) (hb.inner_nonneg_left _)

local instance prodOperatorCfc : ContinuousFunctionalCalculus ℝ (Op E × Op F) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

open scoped CStarAlgebra in
set_option maxHeartbeats 800000 in
private theorem block_cfc (a : Op E) (b : Op F) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (f : ℝ → ℝ) (hf : Continuous f) :
    cfc f (block (a, b)) = block (cfc f a, cfc f b) := by
  have hab : IsSelfAdjoint (a, b) := Prod.ext ha.star_eq hb.star_eq
  rw [← block.map_cfc f (a, b) hf.continuousOn (map_continuous block) hab (block_sa ha hb)]
  rw [cfc_map_prod (S := ℂ) f a b hf.continuousOn hab ha hb]

private theorem block_spectrum (a : Op E) (b : Op F) :
    spectrum ℝ (block (a, b)) ⊆ spectrum ℝ a ∪ spectrum ℝ b := by
  rw [← Prod.spectrum_eq]
  exact AlgHom.spectrum_apply_subset (block.restrictScalars ℝ).toAlgHom (a, b)

end Blocks

private abbrev FiniteHilbert := WithLp 2 (ℂ × ℂ)

private instance : FiniteDimensional ℂ FiniteHilbert :=
  FiniteDimensional.of_injective (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).toLinearMap
    (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).injective

private theorem finite_spectrum (T : Op FiniteHilbert) : (spectrum ℝ T).Finite := by
  let e := (Module.End.toContinuousLinearMap (𝕜 := ℂ) FiniteHilbert).symm
  have hc : (spectrum ℂ T).Finite := by
    rw [← AlgEquiv.spectrum_eq e]
    exact Module.End.finite_spectrum (e T)
  rw [← spectrum.preimage_algebraMap ℂ]
  exact hc.preimage (FaithfulSMul.algebraMap_injective ℝ ℂ).injOn

private def firstVector : FiniteHilbert := WithLp.toLp 2 (1, 0)

private def secondVector : FiniteHilbert := WithLp.toLp 2 (0, 1)

private def sumVector : FiniteHilbert := WithLp.toLp 2 (1, 1)

private def finiteA : Op FiniteHilbert := InnerProductSpace.rankOne ℂ firstVector firstVector

private def finiteB : Op FiniteHilbert := 1 + InnerProductSpace.rankOne ℂ sumVector sumVector

private theorem finiteA_sa : IsSelfAdjoint finiteA :=
  (InnerProductSpace.isPositive_rankOne_self firstVector).isSelfAdjoint

private theorem finiteB_positive : (finiteB - 1).IsPositive := by
  rw [finiteB, add_sub_cancel_left]
  exact InnerProductSpace.isPositive_rankOne_self sumVector

private theorem finite_not_commute : finiteA * finiteB ≠ finiteB * finiteA := by
  intro h
  have heq := congrArg (fun T : Op FiniteHilbert ↦ (WithLp.ofLp (T secondVector)).1) h
  norm_num [finiteA, finiteB, firstVector, secondVector, sumVector, mul_apply_eq_comp,
    InnerProductSpace.rankOne_apply, WithLp.prod_inner_apply, RCLike.inner_apply] at heq

private abbrev CounterexampleHilbert := WithLp 2 (IntervalHilbert × FiniteHilbert)

local instance counterexampleCfc :
    ContinuousFunctionalCalculus ℝ (Op CounterexampleHilbert) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

private def counterexampleA : Op CounterexampleHilbert := block (intervalA, finiteA)

private def counterexampleB : Op CounterexampleHilbert := block (intervalB, finiteB)

private theorem counterexample_ac : InAbsolutelyContinuousSpectrum counterexampleA 0 := by
  refine ⟨block_sa intervalA_sa finiteA_sa, ?_⟩
  intro ε hε
  refine ⟨WithLp.toLp 2 (intervalOne, 0), intervalMeasure, ⟨inferInstance, ?_⟩,
    Measure.restrict_le_self.absolutelyContinuous, interval_positive hε⟩
  intro f
  have hc := block_cfc intervalA finiteA intervalA_sa finiteA_sa (fun t ↦ f t) f.continuous
  change (∫ t, f t ∂intervalMeasure) =
    (cfc (fun t ↦ f t) counterexampleA).reApplyInnerSelf (WithLp.toLp 2 (intervalOne, 0))
  rw [counterexampleA]
  erw [hc]
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, block_apply, WithLp.prod_inner_apply,
    WithLp.ofLp_toLp, inner_zero_right, add_zero]
  exact (interval_inner (fun t ↦ f t) f.continuous).symm

private theorem counterexample_no_ac :
    ¬ InAbsolutelyContinuousSpectrum (counterexampleB * counterexampleA * counterexampleB) 0 := by
  have heq : counterexampleB * counterexampleA * counterexampleB =
      block (intervalD, finiteB * finiteA * finiteB) := by
    rw [counterexampleA, counterexampleB, ← map_mul, ← map_mul]
    change block (intervalB * intervalA * intervalB, _) = _
    rw [interval_bab]
    rfl
  have hf := finite_spectrum (finiteB * finiteA * finiteB)
  rw [heq]
  exact noAC_of_countable_spectrum (dyadicCompact.isClosed.union hf.isClosed)
    (dyadicCountable.union hf.countable)
    ((block_spectrum _ _).trans (union_subset_union intervalD_spectrum (Subset.rfl))) 0

private theorem counterexample_positive : (counterexampleB - (1 : ℝ) • (1 : Op CounterexampleHilbert)).IsPositive := by
  rw [one_smul, counterexampleB, ← map_one block, ← map_sub]
  exact block_positive intervalB_positive finiteB_positive

private theorem counterexample_not_commute :
    counterexampleA * counterexampleB ≠ counterexampleB * counterexampleA := by
  intro heq
  rw [counterexampleA, counterexampleB, ← map_mul, ← map_mul] at heq
  exact finite_not_commute (congrArg Prod.snd (block_injective heq))

section Lift

universe u

local instance liftedInner (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℂ (ULift.{u} H) where
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

open scoped ComplexOrder in
private theorem conjugate_positive (e : E ≃ₗᵢ[ℂ] F) {T : Op E} (hT : T.IsPositive) :
    (e.conjStarAlgEquiv T).IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff' _).mpr ⟨hT.isSelfAdjoint.map e.conjStarAlgEquiv, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  simpa only [e.conjStarAlgEquiv_apply_apply, e.symm_apply_apply, e.inner_map_map]
    using hT.inner_nonneg_left y

open scoped CStarAlgebra in
private theorem conjugate_ac (e : E ≃ₗᵢ[ℂ] F) {T : Op E} {x : ℝ}
    (h : InAbsolutelyContinuousSpectrum T x) :
    InAbsolutelyContinuousSpectrum (e.conjStarAlgEquiv T) x := by
  obtain ⟨hT, h⟩ := h
  have hT' := hT.map e.conjStarAlgEquiv
  refine ⟨hT', fun ε hε ↦ ?_⟩
  obtain ⟨y, μ, ⟨hμ, hspec⟩, hac, hpos⟩ := h ε hε
  refine ⟨e y, μ, ⟨hμ, ?_⟩, hac, hpos⟩
  intro f
  let φ := e.conjStarAlgEquiv.toStarAlgHom
  have hc := φ.map_cfc (fun t : ℝ ↦ f t) T f.continuous.continuousOn
    (map_continuous φ) hT hT'
  change (∫ t, f t ∂μ) = (cfc (fun t : ℝ ↦ f t) (φ T)).reApplyInnerSelf (e y)
  rw [hspec f, ← hc]
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, ContinuousLinearMap.reApplyInnerSelf_apply]
  change _ = RCLike.re (inner ℂ (e (cfc (fun t : ℝ ↦ f t) T (e.symm (e y)))) (e y))
  rw [e.symm_apply_apply, e.inner_map_map]

set_option maxHeartbeats 800000 in
private theorem lifted_counterexample
    (h : ∀ A B : Op (ULift.{u} CounterexampleHilbert), IsSelfAdjoint A →
      (∃ c : ℝ, 0 < c ∧ (B - c • (1 : Op (ULift.{u} CounterexampleHilbert))).IsPositive) →
      A * B ≠ B * A →
      (InAbsolutelyContinuousSpectrum A 0 ↔ InAbsolutelyContinuousSpectrum (B * A * B) 0)) : False := by
  let e : CounterexampleHilbert ≃ₗᵢ[ℂ] ULift.{u} CounterexampleHilbert :=
    (LinearIsometryEquiv.ulift ℂ CounterexampleHilbert).symm
  let φ := e.conjStarAlgEquiv
  have hA : IsSelfAdjoint (φ counterexampleA) := by
    have ha : IsSelfAdjoint counterexampleA := block_sa intervalA_sa finiteA_sa
    change star (φ counterexampleA) = φ counterexampleA
    calc
      _ = φ (star counterexampleA) := (φ.map_star' counterexampleA).symm
      _ = _ := congrArg (fun T : Op CounterexampleHilbert ↦ φ T) ha.star_eq
  have hB : (φ counterexampleB - (1 : ℝ) • 1).IsPositive := by
    simpa only [one_smul, map_sub, map_one] using
      conjugate_positive e (show (counterexampleB - 1).IsPositive from
        by simpa only [one_smul] using counterexample_positive)
  have hNC : φ counterexampleA * φ counterexampleB ≠ φ counterexampleB * φ counterexampleA := by
    intro heq
    apply counterexample_not_commute
    apply φ.injective
    change φ (counterexampleA * counterexampleB) = φ (counterexampleB * counterexampleA)
    rw [map_mul, map_mul]
    exact heq
  have hAC := (h _ _ hA ⟨1, zero_lt_one, hB⟩ hNC).mp (conjugate_ac e counterexample_ac)
  have hAC' : InAbsolutelyContinuousSpectrum (φ (counterexampleB * counterexampleA * counterexampleB)) 0 := by
    simpa only [map_mul] using hAC
  have hback := conjugate_ac e.symm hAC'
  rw [← e.symm_conjStarAlgEquiv] at hback
  exact counterexample_no_ac (by simpa only [φ, StarAlgEquiv.symm_apply_apply] using hback)

end Lift

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139224.main) := by
  intro h
  exact OMA.lifted_counterexample
    (@h (ULift OMA.CounterexampleHilbert) _ (OMA.liftedInner _) _)
