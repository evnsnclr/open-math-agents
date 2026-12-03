import OMAStatements.S_mo_320667

/-
Crux (one-dimensional weak regularity). There exists a real C > 0 such that
for every u, f in L²((0,1), ℝ), if for every smooth compactly supported real
φ on (0,1) the integral of u φ'' equals the integral of f φ, then there
exists v in L²((0,1), ℝ) such that for every such φ the integral of u φ'
equals minus the integral of v φ and the integral of v φ' equals minus the
integral of f φ, and ‖v‖₂ ≤ C (‖u‖₂ + ‖f‖₂).
-/

namespace OMA
open S_mo_320667 MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace Function
noncomputable section

private instance probabilityIntervalVolume : IsProbabilityMeasure intervalVolume :=
  ⟨by simp [intervalVolume, Real.volume_Ioo]⟩

private abbrev interval := S_mo_320667.unitInterval

private theorem test_deriv {φ : ℝ → ℝ} (h : IsTestFunction φ) : IsTestFunction (deriv φ) := by
  exact ⟨(contDiff_infty_iff_deriv.mp h.1).2, h.2.1.deriv, tsupport_deriv_subset.trans h.2.2⟩

private theorem test_iter {φ : ℝ → ℝ} (h : IsTestFunction φ) (n : ℕ) :
    IsTestFunction (iteratedDeriv n φ) := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [iteratedDeriv_succ]; exact test_deriv ih

private theorem test_memLp {φ : ℝ → ℝ} (h : IsTestFunction φ) :
    MemLp φ 2 intervalVolume :=
  h.1.continuous.memLp_of_hasCompactSupport h.2.1

private def testLp {φ : ℝ → ℝ} (h : IsTestFunction φ) : X₀ := (test_memLp h).toLp φ

private theorem testLp_ae {φ : ℝ → ℝ} (h : IsTestFunction φ) :
    (testLp h : ℝ → ℝ) =ᵐ[intervalVolume] φ := (test_memLp h).coeFn_toLp

private theorem inner_test {φ : ℝ → ℝ} (h : IsTestFunction φ) (v : X₀) :
    ⟪v, testLp h⟫_ℝ = ∫ x, v x * φ x ∂intervalVolume := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testLp_ae h] with x hx
  simp [hx, Real.inner_apply, mul_comm]

private theorem weak_iff_inner (u v : X₀) : IsWeakDerivative u v ↔
    ∀ (φ : ℝ → ℝ) (h : IsTestFunction φ),
      ⟪u, testLp (test_deriv h)⟫_ℝ = - ⟪v, testLp h⟫_ℝ := by
  simp only [inner_test, IsWeakDerivative]

private theorem isClosed_weakGraph (m : ℕ) :
    IsClosed {d : Fin (m+1) → X₀ | IsSobolevGraph d} := by
  change IsClosed {d : Fin (m+1) → X₀ | ∀ i : Fin m, IsWeakDerivative (d i.castSucc) (d i.succ)}
  simp only [weak_iff_inner, setOf_forall]
  apply isClosed_iInter
  intro i
  apply isClosed_iInter
  intro φ
  apply isClosed_iInter
  intro h
  exact isClosed_eq (by fun_prop) (by fun_prop)

private theorem test_zero : IsTestFunction (0 : ℝ → ℝ) := by
  refine ⟨contDiff_const, ?_, ?_⟩
  · change HasCompactSupport (fun _ : ℝ => (0 : ℝ))
    simp [HasCompactSupport, tsupport, Function.support]
  · change tsupport (fun _ : ℝ => (0 : ℝ)) ⊆ interval
    simp [tsupport, Function.support]

private theorem test_add {φ ψ : ℝ → ℝ} (hφ : IsTestFunction φ) (hψ : IsTestFunction ψ) :
    IsTestFunction (φ + ψ) :=
  ⟨hφ.1.add hψ.1, hφ.2.1.add hψ.2.1,
    (tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩

private theorem test_smul {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (c : ℝ) :
    IsTestFunction (c • φ) :=
  ⟨hφ.1.const_smul c, hφ.2.1.smul_left, (tsupport_smul_subset_right (fun _ => c) φ).trans hφ.2.2⟩

private theorem iter_test_add {φ ψ : ℝ → ℝ} (hφ : IsTestFunction φ)
    (hψ : IsTestFunction ψ) (n : ℕ) :
    iteratedDeriv n (φ + ψ) = iteratedDeriv n φ + iteratedDeriv n ψ := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [iteratedDeriv_succ, ih]
    ext x
    exact deriv_add (((test_iter hφ n).1.differentiable (by simp)) x)
      (((test_iter hψ n).1.differentiable (by simp)) x)

private def testSubmodule : Submodule ℝ (Fin 3 → X₀) where
  carrier := testGraphs
  zero_mem' := by
    refine ⟨0, test_zero, fun i => ?_⟩
    have he : iteratedDeriv (i : ℕ) (0 : ℝ → ℝ) = 0 := by
      ext x
      change iteratedDeriv (i : ℕ) (fun _ : ℝ => (0 : ℝ)) x = 0
      exact iteratedDeriv_const_zero
    rw [he]
    simpa only [Pi.zero_apply] using
      (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := intervalVolume))
  add_mem' := by
    rintro a b ⟨φ, hφ, ha⟩ ⟨ψ, hψ, hb⟩
    refine ⟨φ + ψ, test_add hφ hψ, fun i => ?_⟩
    rw [iter_test_add hφ hψ]
    exact (Lp.coeFn_add (a i) (b i)).trans ((ha i).add (hb i))
  smul_mem' := by
    rintro c a ⟨φ, hφ, ha⟩
    refine ⟨c • φ, test_smul hφ c, fun i => ?_⟩
    have he : iteratedDeriv (i : ℕ) (c • φ) = c • iteratedDeriv (i : ℕ) φ := by
      ext x
      exact iteratedDeriv_const_smul_field c φ
    rw [he]
    exact (Lp.coeFn_smul c (a i)).trans ((ha i).const_smul c)

private theorem test_integral_full {φ v : ℝ → ℝ} (h : IsTestFunction φ) :
    (∫ x, v x * φ x ∂intervalVolume) = ∫ x, v x * φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hx (h.2.2 hmem))
  simp [hz]

private theorem test_weak {φ ψ : ℝ → ℝ} (hφ : IsTestFunction φ) (hψ : IsTestFunction ψ) :
    (∫ x, φ x * deriv ψ x ∂intervalVolume) = -(∫ x, deriv φ x * ψ x ∂intervalVolume) := by
  rw [test_integral_full (test_deriv hψ), test_integral_full hψ]
  have integrable_mul : ∀ {f g : ℝ → ℝ}, IsTestFunction f → IsTestFunction g →
      Integrable (f * g) :=
    fun hf hg => (hf.1.continuous.mul hg.1.continuous).integrable_of_hasCompactSupport (HasCompactSupport.mul_right hf.2.1)
  apply integral_mul_deriv_eq_deriv_mul_of_integrable
  · exact fun x _ => ((hφ.1.differentiable (by simp)) x).hasDerivAt
  · exact fun x _ => ((hψ.1.differentiable (by simp)) x).hasDerivAt
  · exact integrable_mul hφ (test_deriv hψ)
  · exact integrable_mul (test_deriv hφ) hψ
  · exact integrable_mul hφ hψ

private theorem testGraphs_weak {d : Fin 3 → X₀} (hd : d ∈ testGraphs) :
    IsSobolevGraph d := by
  obtain ⟨φ, hφ, hd⟩ := hd
  intro i ψ hψ
  have h1 := hd i.castSucc
  have h2 := hd i.succ
  simp only [Fin.val_castSucc, Fin.val_succ, iteratedDeriv_succ] at h1 h2
  have e1 := integral_congr_ae (μ := intervalVolume) <| h1.mono fun x hx =>
    congrArg (· * deriv ψ x) hx
  have e2 := integral_congr_ae (μ := intervalVolume) <| h2.mono fun x hx =>
    congrArg (· * ψ x) hx
  rw [e1, e2]
  exact test_weak (test_iter hφ i) hψ

private theorem weak_of_closure {d : Fin 3 → X₀} (hd : d ∈ closure testGraphs) :
    IsSobolevGraph d := closure_minimal (fun _ h => testGraphs_weak h) (isClosed_weakGraph 2) hd

private abbrev GraphSpace := PiLp 2 (fun _ : Fin 3 => X₀)

-- The closure of the test graphs is a complete Hilbert space with the H² norm.
private def graphSubmodule : Submodule ℝ GraphSpace :=
  testSubmodule.topologicalClosure.comap (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => X₀)).toLinearMap

private theorem graphSubmodule_mem (d : GraphSpace) :
    d ∈ graphSubmodule ↔ (fun i => d i) ∈ closure testGraphs := by
  change (fun i => d i) ∈ (testSubmodule.topologicalClosure : Set (Fin 3 → X₀)) ↔ _
  rw [Submodule.topologicalClosure_coe]
  rfl

private instance graphComplete : CompleteSpace graphSubmodule := by
  haveI : IsClosed (graphSubmodule : Set GraphSpace) :=
    testSubmodule.isClosed_topologicalClosure.preimage (PiLp.homeomorph 2 _).continuous
  infer_instance

private def graphProj (i : Fin 3) : graphSubmodule →L[ℝ] X₀ :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => X₀) i).comp graphSubmodule.subtypeL

private theorem graph_range : Set.range (graphProj 0) = H0Two := by
  ext u
  constructor
  · rintro ⟨v, rfl⟩
    have hv := (graphSubmodule_mem v.val).mp v.property
    exact ⟨fun i => v.val i, rfl, weak_of_closure hv, hv⟩
  · rintro ⟨v, rfl, _, hv⟩
    exact ⟨⟨WithLp.toLp 2 v, (graphSubmodule_mem _).mpr hv⟩, rfl⟩

private def oneLp : X₀ := (memLp_const (1 : ℝ)).toLp fun _ => 1

private theorem oneLp_ae : (oneLp : ℝ → ℝ) =ᵐ[intervalVolume] fun _ => 1 :=
  (memLp_const (1 : ℝ)).coeFn_toLp

private theorem norm_of_bound (v : X₀) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂intervalVolume, ‖v x‖ ≤ C) : ‖v‖ ≤ C := by
  have hμ : measureUnivNNReal intervalVolume = 1 := by
    simp [measureUnivNNReal]
  simpa [hμ] using Lp.norm_le_of_ae_bound hC h

private theorem norm_oneLp : ‖oneLp‖ ≤ 1 := by
  apply norm_of_bound _ zero_le_one
  filter_upwards [oneLp_ae] with x hx
  simp [hx]

private theorem integral_norm_le (f : X₀) : ∫ x, ‖f x‖ ∂intervalVolume ≤ ‖f‖ := by
  let g : X₀ := (Lp.memLp f).norm.toLp fun x => ‖f x‖
  have hg : ‖g‖ = ‖f‖ := by
    rw [show ‖g‖ = (eLpNorm (fun x => ‖f x‖) 2 intervalVolume).toReal from Lp.norm_toLp _ _,
      eLpNorm_norm, Lp.norm_def]
  have hin : ⟪g, oneLp⟫_ℝ = ∫ x, ‖f x‖ ∂intervalVolume := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, oneLp_ae] with x hx hy
    change g x = ‖f x‖ at hx
    simp [Real.inner_apply, hx, hy]
  rw [← hin, ← hg]
  exact (real_inner_le_norm _ _).trans (by simpa using mul_le_mul_of_nonneg_left norm_oneLp (norm_nonneg g))

private theorem extend_integrable (f : X₀) : Integrable (interval.indicator (f : ℝ → ℝ)) := by
  have h : Integrable (f : ℝ → ℝ) intervalVolume := (Lp.memLp f).integrable (by norm_num)
  exact IntegrableOn.integrable_indicator h measurableSet_Ioo

-- Integrate the extension by zero and use that the interval has unit length.
private theorem exists_primitive (f : X₀) : ∃ g : X₀, IsWeakDerivative g f ∧ ‖g‖ ≤ ‖f‖ := by
  let e := interval.indicator (f : ℝ → ℝ)
  have he : Integrable e := extend_integrable f
  let F (x : ℝ) := ∫ y in (0 : ℝ)..x, e y
  have hb (x : ℝ) : ‖F x‖ ≤ ‖f‖ := by
    apply (intervalIntegral.norm_integral_le_integral_norm_uIoc).trans
    apply (setIntegral_le_integral he.norm (ae_of_all _ fun y => norm_nonneg (e y))).trans
    have heq : (∫ y, ‖e y‖) = ∫ y, ‖f y‖ ∂intervalVolume := by
      change _ = ∫ y in interval, ‖f y‖
      rw [← integral_indicator measurableSet_Ioo]
      congr 1
      ext x
      by_cases hx : x ∈ interval <;> simp [e, Set.indicator, hx]
    rw [heq]
    exact integral_norm_le f
  have hm : MemLp F 2 intervalVolume :=
    MemLp.of_bound (he.continuous_primitive 0).aestronglyMeasurable _ (ae_of_all _ hb)
  refine ⟨hm.toLp F, ?_, norm_of_bound _ (norm_nonneg _) ?_⟩
  · intro φ hφ
    have h₀ : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).1.false)
    have h₁ : φ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).2.false)
    have hAC : AbsolutelyContinuousOnInterval F 0 1 :=
      he.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral (by simp)
    have hφAC : AbsolutelyContinuousOnInterval φ 0 1 :=
      (hφ.1.of_le (show 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by simp)).contDiffOn.absolutelyContinuousOnInterval
    have hi := hAC.integral_mul_deriv_eq_deriv_mul hφAC
    simp only [h₀, h₁, mul_zero, sub_self, zero_sub] at hi
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hi
    have hag : deriv F =ᵐ[intervalVolume] f := by
      have hder := (LocallyIntegrable.ae_hasDerivAt_integral he.locallyIntegrable).filter_mono
        (ae_mono Measure.restrict_le_self : ae intervalVolume ≤ ae volume)
      filter_upwards [hder, indicator_ae_eq_restrict (μ := volume) (f := (f : ℝ → ℝ)) measurableSet_Ioo]
        with x hx hx'
      exact (hx 0).deriv.trans hx'
    have hl := integral_congr_ae (μ := intervalVolume) <| hm.coeFn_toLp.mono fun x hx =>
      congrArg (· * deriv φ x) hx
    have hr := integral_congr_ae (μ := intervalVolume) <| hag.mono fun x hx =>
      congrArg (· * φ x) hx
    rw [hl, ← hr]
    exact hi
  · filter_upwards [hm.coeFn_toLp] with x hx
    rw [hx]
    exact hb x

private theorem test_antiderivative {φ : ℝ → ℝ} (hφ : IsTestFunction φ)
    (hmass : ∫ x, φ x ∂intervalVolume = 0) :
    ∃ ψ : ℝ → ℝ, IsTestFunction ψ ∧ deriv ψ = φ := by
  classical
  by_cases hn : (tsupport φ).Nonempty
  · obtain ⟨a, ha⟩ := hφ.2.1.exists_isLeast hn
    obtain ⟨b, hb⟩ := hφ.2.1.exists_isGreatest hn
    have ha0 : 0 < a := (hφ.2.2 ha.1).1
    have hab : a ≤ b := ha.2 hb.1
    have hb1 : b < 1 := (hφ.2.2 hb.1).2
    let ψ (x : ℝ) := ∫ y in (0 : ℝ)..x, φ y
    have hD (x : ℝ) : HasDerivAt ψ (φ x) x :=
      intervalIntegral.integral_hasDerivAt_right (hφ.1.continuous.intervalIntegrable _ _)
        hφ.1.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hφ.1.continuous.continuousAt
    have he : deriv ψ = φ := funext fun x => (hD x).deriv
    have hs : Function.support ψ ⊆ Icc a b := by
      intro x hx
      by_contra hmem
      apply hx
      rcases not_and_or.mp (show ¬ (a ≤ x ∧ x ≤ b) from hmem) with h | h
      · have hxa : x < a := lt_of_not_ge h
        change ∫ y in (0 : ℝ)..x, φ y = 0
        calc
          _ = ∫ y in (0 : ℝ)..x, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro y hy
            apply image_eq_zero_of_notMem_tsupport
            exact fun hyt => (not_le_of_gt (max_lt ha0 hxa |>.trans_le' hy.2)) (ha.2 hyt)
          _ = 0 := by simp
      · have hbx : b < x := lt_of_not_ge h
        have h0x : 0 ≤ x := le_of_lt (ha0.trans_le hab |>.trans hbx)
        change ∫ y in (0 : ℝ)..x, φ y = 0
        rw [intervalIntegral.integral_of_le h0x,
          setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)]
        · have heq : (∫ x, φ x ∂intervalVolume) = ∫ x, φ x := by
            simpa only [one_mul] using test_integral_full (v := fun _ => (1 : ℝ)) hφ
          exact heq.symm.trans hmass
        · exact image_eq_zero_of_notMem_tsupport fun hyt =>
            hy ⟨ha0.trans_le (ha.2 hyt), (hb.2 hyt).trans hbx.le⟩
    have ht : tsupport ψ ⊆ Icc a b := closure_minimal hs isClosed_Icc
    exact ⟨ψ, ⟨contDiff_infty_iff_deriv.mpr ⟨fun x => (hD x).differentiableAt, he.symm ▸ hφ.1⟩,
      HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs,
      ht.trans fun x hx => ⟨ha0.trans_le hx.1, hx.2.trans_lt hb1⟩⟩, he⟩
  · have he : φ = 0 := funext fun x => image_eq_zero_of_notMem_tsupport (fun hx => hn ⟨x, hx⟩)
    subst φ
    exact ⟨0, test_zero, by ext x; exact deriv_const x 0⟩

private theorem exists_mass_one : ∃ φ : ℝ → ℝ, IsTestFunction φ ∧
    (∫ x, φ x ∂intervalVolume) = 1 := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let φ := b.normed volume
  have hφ : IsTestFunction φ := by
    refine ⟨b.contDiff_normed, b.hasCompactSupport_normed, ?_⟩
    rw [b.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    change 0 < x ∧ x < 1
    constructor <;> dsimp [b] at hx <;> linarith [hx.1, hx.2]
  refine ⟨φ, hφ, ?_⟩
  have heq : (∫ x, φ x ∂intervalVolume) = ∫ x, φ x := by
    simpa only [one_mul] using test_integral_full (v := fun _ => (1 : ℝ)) hφ
  exact heq.trans (b.integral_normed (μ := volume))

private theorem inner_one_test {φ : ℝ → ℝ} (hφ : IsTestFunction φ) :
    ⟪oneLp, testLp hφ⟫_ℝ = ∫ x, φ x ∂intervalVolume := by
  rw [inner_test]
  apply integral_congr_ae
  filter_upwards [oneLp_ae] with x hx
  simp [hx]

private theorem test_deriv_mass {φ : ℝ → ℝ} (hφ : IsTestFunction φ) :
    (∫ x, deriv φ x ∂intervalVolume) = 0 := by
  have h₀ : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).1.false)
  have h₁ : φ 1 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (hφ.2.2 h).2.false)
  have hi := intervalIntegral.integral_deriv_eq_sub
    (a := 0) (b := 1) (fun x _ => hφ.1.differentiable (by simp) x)
    ((test_deriv hφ).1.continuous.intervalIntegrable 0 1)
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    h₀, h₁, sub_self, intervalVolume, S_mo_320667.unitInterval] using hi

private theorem testLp_add {φ ψ : ℝ → ℝ} (hφ : IsTestFunction φ) (hψ : IsTestFunction ψ) :
    testLp (test_add hφ hψ) = testLp hφ + testLp hψ := by
  apply Lp.ext
  exact (testLp_ae (test_add hφ hψ)).trans <|
    ((Lp.coeFn_add _ _).trans ((testLp_ae hφ).add (testLp_ae hψ))).symm

private theorem testLp_smul {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (c : ℝ) :
    testLp (test_smul hφ c) = c • testLp hφ := by
  apply Lp.ext
  exact (testLp_ae (test_smul hφ c)).trans <|
    ((Lp.coeFn_smul _ _).trans ((testLp_ae hφ).const_smul c)).symm

private theorem testLp_deriv_add {φ ψ : ℝ → ℝ} (hφ : IsTestFunction φ) (hψ : IsTestFunction ψ) :
    testLp (test_deriv (test_add hφ hψ)) = testLp (test_deriv hφ) + testLp (test_deriv hψ) := by
  have he : deriv (φ + ψ) = deriv φ + deriv ψ := by
    simpa only [iteratedDeriv_one] using iter_test_add hφ hψ 1
  apply Lp.ext
  exact (testLp_ae (test_deriv (test_add hφ hψ))).trans <|
    (Filter.EventuallyEq.of_eq he).trans <|
    ((Lp.coeFn_add _ _).trans ((testLp_ae (test_deriv hφ)).add (testLp_ae (test_deriv hψ)))).symm

private theorem testLp_deriv_smul {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (c : ℝ) :
    testLp (test_deriv (test_smul hφ c)) = c • testLp (test_deriv hφ) := by
  have he : deriv (c • φ) = c • deriv φ := by
    ext x
    exact deriv_const_smul_field c φ
  apply Lp.ext
  exact (testLp_ae (test_deriv (test_smul hφ c))).trans <|
    (Filter.EventuallyEq.of_eq he).trans <|
    ((Lp.coeFn_smul _ _).trans ((testLp_ae (test_deriv hφ)).const_smul c)).symm

-- Removing the mass of a test function gives it a compactly supported primitive.
private theorem weak_second_regularity :
    ∃ C : ℝ, 0 < C ∧ ∀ u f : X₀,
      (∀ (φ : ℝ → ℝ), IsTestFunction φ →
        (∫ x, u x * deriv (deriv φ) x ∂intervalVolume) = ∫ x, f x * φ x ∂intervalVolume) →
      ∃ v : X₀, IsWeakDerivative u v ∧ IsWeakDerivative v f ∧ ‖v‖ ≤ C * (‖u‖ + ‖f‖) := by
  obtain ⟨η, hη, hηmass⟩ := exists_mass_one
  let C : ℝ := 1 + ‖testLp (test_deriv hη)‖ + ‖testLp hη‖
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro u f hu
  obtain ⟨g, hg, hgn⟩ := exists_primitive f
  let L (φ : ℝ → ℝ) := (∫ x, u x * deriv φ x ∂intervalVolume) + ∫ x, g x * φ x ∂intervalVolume
  let c := L η
  have hL_zero (φ : ℝ → ℝ) (hφ : IsTestFunction φ)
      (hm : (∫ x, φ x ∂intervalVolume) = 0) : L φ = 0 := by
    obtain ⟨ψ, hψ, hEq⟩ := test_antiderivative hφ hm
    rw [← hEq]
    dsimp [L]
    rw [hu ψ hψ, hg ψ hψ, add_neg_cancel]
  have hL (φ : ℝ → ℝ) (hφ : IsTestFunction φ) : L φ = c * (∫ x, φ x ∂intervalVolume) := by
    let m := ∫ x, φ x ∂intervalVolume
    let χ := φ + (-m) • η
    have hχ : IsTestFunction χ := test_add hφ (test_smul hη (-m))
    have hχm : (∫ x, χ x ∂intervalVolume) = 0 := by
      change (∫ x, φ x + (-m) • η x ∂intervalVolume) = 0
      rw [integral_add, integral_smul, hηmass, smul_eq_mul, mul_one]
      · exact add_neg_cancel m
      · exact (test_memLp hφ).integrable (by norm_num)
      · exact ((test_memLp hη).integrable (by norm_num)).smul (-m)
    have hz := hL_zero χ hχ hχm
    have hsplit : L χ = L φ + (-m) * L η := by
      unfold L
      rw [← inner_test (test_deriv hχ), ← inner_test hχ, ← inner_test (test_deriv hφ),
        ← inner_test hφ, ← inner_test (test_deriv hη), ← inner_test hη]
      change ⟪u, testLp (test_deriv (test_add hφ (test_smul hη (-m))))⟫_ℝ +
        ⟪g, testLp (test_add hφ (test_smul hη (-m)))⟫_ℝ = _
      rw [testLp_add hφ (test_smul hη (-m)), testLp_deriv_add hφ (test_smul hη (-m)),
        testLp_smul hη (-m), testLp_deriv_smul hη (-m)]
      simp only [inner_add_right, real_inner_smul_right]
      ring
    rw [hsplit] at hz
    change L φ = c * m
    dsimp [c]
    linarith
  refine ⟨g - c • oneLp, (weak_iff_inner _ _).mpr ?_, (weak_iff_inner _ _).mpr ?_, ?_⟩
  · intro φ hφ
    have h := hL φ hφ
    simp only [L, ← inner_test hφ, ← inner_test (test_deriv hφ), ← inner_one_test hφ] at h
    simp only [inner_sub_left, real_inner_smul_left]
    linarith
  · intro φ hφ
    rw [inner_sub_left, real_inner_smul_left, inner_one_test (test_deriv hφ),
      test_deriv_mass hφ, mul_zero, sub_zero]
    exact (weak_iff_inner _ _).mp hg φ hφ
  · have hc : |c| ≤ ‖u‖ * ‖testLp (test_deriv hη)‖ + ‖g‖ * ‖testLp hη‖ := by
      simp only [c, L, ← inner_test hη, ← inner_test (test_deriv hη)]
      exact (abs_add_le _ _).trans (add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _))
    calc
      ‖g - c • oneLp‖ ≤ ‖g‖ + ‖c • oneLp‖ := norm_sub_le _ _
      _ ≤ ‖g‖ + |c| := by
        rw [norm_smul, Real.norm_eq_abs]
        simpa using add_le_add_left (mul_le_mul_of_nonneg_left norm_oneLp (abs_nonneg c)) ‖g‖
      _ ≤ C * (‖u‖ + ‖f‖) := by
        dsimp [C]
        nlinarith [norm_nonneg u, norm_nonneg f, norm_nonneg (testLp hη),
          norm_nonneg (testLp (test_deriv hη)),
          mul_nonneg (norm_nonneg u) (norm_nonneg (testLp hη)),
          mul_nonneg (norm_nonneg f) (norm_nonneg (testLp (test_deriv hη))),
          mul_nonneg (sub_nonneg.mpr hgn) (norm_nonneg (testLp hη))]


private abbrev StrongGraph := {d : Fin 5 → X₀ // IsX₂Graph d}

private def testMoment (u : X₀) {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (n : ℕ) : ℝ :=
  ⟪u, testLp (test_iter hφ n)⟫_ℝ

private theorem testMoment_succ {u v : X₀} (h : IsWeakDerivative u v)
    {φ : ℝ → ℝ} (hφ : IsTestFunction φ) (n : ℕ) :
    testMoment u hφ (n + 1) = -testMoment v hφ n := by
  simpa only [testMoment, inner_test, iteratedDeriv_succ] using h _ (test_iter hφ n)

private theorem graph_inner (v w : graphSubmodule) :
    ⟪v, w⟫_ℝ = ∑ i : Fin 3, ⟪v.val i, w.val i⟫_ℝ := by
  exact PiLp.inner_apply v.val w.val

private theorem graphProj_norm (v : graphSubmodule) (i : Fin 3) : ‖graphProj i v‖ ≤ ‖v‖ :=
  PiLp.norm_apply_le v.val i

private theorem graph_weak (v : graphSubmodule) : IsSobolevGraph (fun i => v.val i) :=
  weak_of_closure ((graphSubmodule_mem _).mp v.property)

private theorem inner_test_ae {a b : X₀} {φ : ℝ → ℝ} (hφ : IsTestFunction φ)
    (hb : (b : ℝ → ℝ) =ᵐ[intervalVolume] φ) :
    ⟪a, b⟫_ℝ = ⟪a, testLp hφ⟫_ℝ := by
  rw [show b = testLp hφ from Lp.ext (hb.trans (testLp_ae hφ).symm)]

private theorem norm_le_sobolev (d : Fin 5 → X₀) (i : Fin 5) : ‖d i‖ ≤ sobolevNorm d := by
  unfold sobolevNorm
  apply Real.le_sqrt_of_sq_le
  exact Finset.single_le_sum (fun j _ => sq_nonneg ‖d j‖) (Finset.mem_univ i)

-- Two integrations by parts on each test graph identify the fourth-order form.
private theorem strong_to_form (d : StrongGraph) :
    ∃ v : graphSubmodule, graphProj 0 v = d.val 0 ∧
    ∃ f : X₀, (∀ w : graphSubmodule, ⟪v, w⟫_ℝ = ⟪f, graphProj 0 w⟫_ℝ) ∧
      ‖f‖ ≤ 3 * sobolevNorm d.val := by
  obtain ⟨v, hv⟩ : d.val 0 ∈ Set.range (graphProj 0) := graph_range ▸ d.property.2
  let f := d.val 0 - d.val 2 + d.val 4
  refine ⟨v, hv, f, ?_, ?_⟩
  · intro w
    rw [graph_inner]
    change ∑ i : Fin 3, ⟪v.val i, w.val i⟫_ℝ = ⟪f, w.val 0⟫_ℝ
    have hc : w.val ∈ (PiLp.homeomorph 2 (fun _ : Fin 3 => X₀)) ⁻¹' closure testGraphs :=
      (graphSubmodule_mem _).mp w.property
    change (fun i => w.val i) ∈ closure testGraphs at hc
    refine closure_minimal (t := {z : Fin 3 → X₀ |
      ∑ i : Fin 3, ⟪v.val i, z i⟫_ℝ = ⟪f, z 0⟫_ℝ}) ?_ ?_ hc
    · rintro z ⟨φ, hφ, hz⟩
      simp only [mem_setOf_eq, Fin.sum_univ_three]
      rw [inner_test_ae (test_iter hφ 0) (hz 0), inner_test_ae (test_iter hφ 1) (hz 1),
        inner_test_ae (test_iter hφ 2) (hz 2), inner_test_ae (test_iter hφ 0) (hz 0)]
      change testMoment (v.val 0) hφ 0 + testMoment (v.val 1) hφ 1 +
        testMoment (v.val 2) hφ 2 = testMoment f hφ 0
      have v01 : IsWeakDerivative (v.val 0) (v.val 1) := graph_weak v (0 : Fin 2)
      have v12 : IsWeakDerivative (v.val 1) (v.val 2) := graph_weak v (1 : Fin 2)
      have d01 : IsWeakDerivative (d.val 0) (d.val 1) := d.property.1 (0 : Fin 4)
      have d12 : IsWeakDerivative (d.val 1) (d.val 2) := d.property.1 (1 : Fin 4)
      have d23 : IsWeakDerivative (d.val 2) (d.val 3) := d.property.1 (2 : Fin 4)
      have d34 : IsWeakDerivative (d.val 3) (d.val 4) := d.property.1 (3 : Fin 4)
      change v.val 0 = d.val 0 at hv
      have v01' : IsWeakDerivative (d.val 0) (v.val 1) := by rw [← hv]; exact v01
      simp only [hv, f, testMoment, inner_add_left, inner_sub_left]
      have hh := fun n => testMoment_succ d01 hφ n
      have hj := fun n => testMoment_succ d12 hφ n
      simp only [testMoment] at hh hj
      have h1 := testMoment_succ v01' hφ 1
      have h2 := testMoment_succ v01' hφ 3
      have h3 := testMoment_succ v12 hφ 2
      have h4 := testMoment_succ d23 hφ 1
      have h5 := testMoment_succ d34 hφ 0
      simp only [testMoment] at h1 h2 h3 h4 h5
      linarith [hh 1, hh 3, hj 0, hj 2]
    · apply isClosed_eq _ (by fun_prop)
      exact continuous_finset_sum _ (fun i _ => by fun_prop)
  · calc
      ‖f‖ ≤ ‖d.val 0 - d.val 2‖ + ‖d.val 4‖ := norm_add_le _ _
      _ ≤ ‖d.val 0‖ + ‖d.val 2‖ + ‖d.val 4‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ 3 * sobolevNorm d.val := by
        linarith [norm_le_sobolev d.val 0, norm_le_sobolev d.val 2, norm_le_sobolev d.val 4]

private def ofTestGraph {φ : ℝ → ℝ} (hφ : IsTestFunction φ) : graphSubmodule :=
  ⟨WithLp.toLp 2 (fun i => testLp (test_iter hφ i)), (graphSubmodule_mem _).mpr <|
    subset_closure ⟨φ, hφ, fun i => testLp_ae (test_iter hφ i)⟩⟩

private theorem form_to_strong : ∃ C : ℝ, 0 < C ∧ ∀ (v : graphSubmodule) (f : X₀),
    (∀ w : graphSubmodule, ⟪v, w⟫_ℝ = ⟪f, graphProj 0 w⟫_ℝ) →
    ∃ d : StrongGraph, d.val 0 = graphProj 0 v ∧
      sobolevNorm d.val ≤ C * (‖v‖ + ‖f‖) := by
  obtain ⟨C, hC, hr⟩ := weak_second_regularity
  refine ⟨5 * (3 * C + 3), by positivity, ?_⟩
  intro v f h
  let g : X₀ := f - v.val 0 + v.val 2
  have h12 : IsWeakDerivative (v.val 1) (v.val 2) := graph_weak v (1 : Fin 2)
  have hg (φ : ℝ → ℝ) (hφ : IsTestFunction φ) :
      (∫ x, v.val 2 x * deriv (deriv φ) x ∂intervalVolume) = ∫ x, g x * φ x ∂intervalVolume := by
    have htest := h (ofTestGraph hφ)
    rw [graph_inner, Fin.sum_univ_three] at htest
    change testMoment (v.val 0) hφ 0 + testMoment (v.val 1) hφ 1 +
      testMoment (v.val 2) hφ 2 = testMoment f hφ 0 at htest
    have hw := testMoment_succ h12 hφ 0
    have hp : testMoment (v.val 2) hφ 2 = testMoment g hφ 0 := by
      simp only [g, testMoment, inner_sub_left, inner_add_left]
      simp only [testMoment] at htest hw
      linarith
    simpa only [testMoment, inner_test, iteratedDeriv_succ, iteratedDeriv_zero,
      show (2 : ℕ) = (0 + 1) + 1 from rfl] using hp
  obtain ⟨w, hw₁, hw₂, hwb⟩ := hr (v.val 2) g hg
  let d : Fin 5 → X₀ := ![v.val 0, v.val 1, v.val 2, w, g]
  have hd : IsX₂Graph d := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · exact graph_weak v (0 : Fin 2)
      · exact h12
      · exact hw₁
      · exact hw₂
    · rw [← graph_range]
      exact ⟨v, rfl⟩
  refine ⟨⟨d, hd⟩, rfl, ?_⟩
  have hnorm (i : Fin 3) : ‖v.val i‖ ≤ ‖v‖ := graphProj_norm v i
  have hgn : ‖g‖ ≤ ‖f‖ + 2 * ‖v‖ := by
    have h1 : ‖g‖ ≤ ‖f - v.val 0‖ + ‖v.val 2‖ := norm_add_le _ _
    linarith [norm_sub_le f (v.val 0), hnorm 0, hnorm 2]
  let M := (3 * C + 3) * (‖v‖ + ‖f‖)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hp := add_nonneg (norm_nonneg v) (norm_nonneg f)
  have h3 : 3 * (‖v‖ + ‖f‖) ≤ M :=
    mul_le_mul_of_nonneg_right (by linarith) hp
  have hvM : ‖v‖ ≤ M := le_trans (by linarith [norm_nonneg v, norm_nonneg f]) h3
  have hgM : ‖g‖ ≤ M := le_trans (by linarith [norm_nonneg v, norm_nonneg f]) h3
  have hwM : ‖w‖ ≤ M := by
    calc
      ‖w‖ ≤ C * (‖v.val 2‖ + ‖g‖) := hwb
      _ ≤ C * (3 * (‖v‖ + ‖f‖)) :=
        mul_le_mul_of_nonneg_left (by linarith [hnorm 2, hgn, norm_nonneg f]) hC.le
      _ = (3 * C) * (‖v‖ + ‖f‖) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_right (by linarith) hp
  have hdin (i : Fin 5) : ‖d i‖ ≤ M := by
    fin_cases i
    · exact (hnorm 0).trans hvM
    · exact (hnorm 1).trans hvM
    · exact (hnorm 2).trans hvM
    · exact hwM
    · exact hgM
  calc
    sobolevNorm d ≤ 5 * M := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc
        ∑ i, ‖d i‖ ^ 2 ≤ ∑ _i : Fin 5, M ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hdin i) _
        _ ≤ (5 * M) ^ 2 := by simp; nlinarith [sq_nonneg M]
    _ = _ := by dsimp [M]; ring

-- The resolvent minimizes the squared residual divided by t plus the squared graph norm.
section Hilbert
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem exists_resolvent (T : V →L[ℝ] E) (u : E) {t : ℝ} (ht : 0 < t) :
    ∃ v : V, ∀ w : V, ⟪u - T v, T w⟫_ℝ = t * ⟪v, w⟫_ℝ := by
  let B : V →L[ℝ] V →L[ℝ] ℝ :=
    (innerSL ℝ (E := E)).bilinearComp T T + t • innerSL ℝ (E := V)
  have hB (v w : V) : B v w = ⟪T v, T w⟫_ℝ + t * ⟪v, w⟫_ℝ := by
    rfl
  have hc : IsCoercive B := by
    refine ⟨t, ht, fun v => ?_⟩
    rw [hB, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖T v‖]
  let a : V := (InnerProductSpace.toDual ℝ V).symm ((innerSL ℝ u).comp T)
  let v : V := hc.continuousLinearEquivOfBilin.symm a
  refine ⟨v, fun w => ?_⟩
  have h := hc.continuousLinearEquivOfBilin_apply v w
  have hv : hc.continuousLinearEquivOfBilin v = a := by simp [v]
  rw [hv, hB] at h
  have ha : ⟪a, w⟫_ℝ = ⟪u, T w⟫_ℝ := by
    change InnerProductSpace.toDual ℝ V a w = _
    simp [a]
  rw [ha] at h
  rw [inner_sub_left]
  linarith

private def resolve (T : V →L[ℝ] E) (u : E) (t : ℝ) : V :=
  if ht : 0 < t then (exists_resolvent T u ht).choose else 0

private theorem resolve_spec (T : V →L[ℝ] E) (u : E) {t : ℝ} (ht : 0 < t) (w : V) :
    ⟪u - T (resolve T u t), T w⟫_ℝ = t * ⟪resolve T u t, w⟫_ℝ := by
  rw [resolve, dif_pos ht]
  exact (exists_resolvent T u ht).choose_spec w

private def residual (T : V →L[ℝ] E) (u : E) (t : ℝ) : E := u - T (resolve T u t)

private def energy (T : V →L[ℝ] E) (u : E) (t : ℝ) : ℝ :=
  ‖residual T u t‖ ^ 2 / t + ‖resolve T u t‖ ^ 2

private theorem energy_nonneg (T : V →L[ℝ] E) (u : E) {t : ℝ} (ht : 0 < t) :
    0 ≤ energy T u t := by unfold energy; positivity

private theorem energy_gap (T : V →L[ℝ] E) (u : E) {t : ℝ} (ht : 0 < t) (w : V) :
    ‖u - T w‖ ^ 2 / t + ‖w‖ ^ 2 =
      energy T u t + ‖T (w - resolve T u t)‖ ^ 2 / t + ‖w - resolve T u t‖ ^ 2 := by
  let v := resolve T u t
  have he : u - T w = residual T u t - T (w - v) := by
    dsimp [residual, v]
    rw [T.map_sub]
    abel
  have hww : ‖w‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪v, w - v⟫_ℝ + ‖w - v‖ ^ 2 := by
    rw [← norm_add_sq_real, show v + (w - v) = w by abel]
  rw [he, norm_sub_sq_real, hww]
  have h := resolve_spec T u ht (w - v)
  change ⟪residual T u t, T (w - v)⟫_ℝ = t * ⟪v, w - v⟫_ℝ at h
  rw [h]
  unfold energy
  change _ = ‖residual T u t‖ ^ 2 / t + ‖v‖ ^ 2 + ‖T (w - v)‖ ^ 2 / t + ‖w - v‖ ^ 2
  field_simp
  <;> ring

private theorem energy_le (T : V →L[ℝ] E) (u : E) {t : ℝ} (ht : 0 < t) (w : V) :
    energy T u t + ‖w - resolve T u t‖ ^ 2 ≤ ‖u - T w‖ ^ 2 / t + ‖w‖ ^ 2 := by
  rw [energy_gap T u ht]
  have : 0 ≤ ‖T (w - resolve T u t)‖ ^ 2 / t := by positivity
  linarith

private theorem energy_antitone (T : V →L[ℝ] E) (u : E) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    energy T u t + ‖resolve T u s - resolve T u t‖ ^ 2 ≤ energy T u s := by
  refine (energy_le T u (hs.trans_le hst) _).trans ?_
  exact add_le_add_left (div_le_div_of_nonneg_left (sq_nonneg _) hs hst) _

private theorem energy_slope (T : V →L[ℝ] E) (u : E) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) :
    (1 / s - 1 / t) * ‖residual T u s‖ ^ 2 ≤ energy T u s - energy T u t ∧
    energy T u s - energy T u t ≤ (1 / s - 1 / t) * ‖residual T u t‖ ^ 2 := by
  have h1 := energy_le T u (hs.trans_le hst) (resolve T u s)
  have h2 := energy_le T u hs (resolve T u t)
  change energy T u t + ‖resolve T u s - resolve T u t‖ ^ 2 ≤
    ‖residual T u s‖ ^ 2 / t + ‖resolve T u s‖ ^ 2 at h1
  change energy T u s + ‖resolve T u t - resolve T u s‖ ^ 2 ≤
    ‖residual T u t‖ ^ 2 / s + ‖resolve T u t‖ ^ 2 at h2
  constructor
  · nth_rw 1 [energy]
    simp only [div_eq_mul_inv] at h1 ⊢
    nlinarith [sq_nonneg ‖resolve T u s - resolve T u t‖]
  · nth_rw 2 [energy]
    simp only [div_eq_mul_inv] at h2 ⊢
    nlinarith [sq_nonneg ‖resolve T u t - resolve T u s‖]

private theorem scale_resolve_norm (T : V →L[ℝ] E) (hT : ∀ w, ‖T w‖ ≤ ‖w‖)
    (u : E) {t : ℝ} (ht : 0 < t) : t * ‖resolve T u t‖ ≤ ‖residual T u t‖ := by
  let v := resolve T u t
  by_cases hn : ‖v‖ = 0
  · change t * ‖v‖ ≤ _
    simp [hn]
  have hp : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)
  have h := resolve_spec T u ht v
  change ⟪residual T u t, T v⟫_ℝ = t * ⟪v, v⟫_ℝ at h
  rw [real_inner_self_eq_norm_sq] at h
  have hb := (real_inner_le_norm (residual T u t) (T v)).trans
    (mul_le_mul_of_nonneg_left (hT v) (norm_nonneg _))
  rw [h] at hb
  change t * ‖v‖ ≤ _
  exact (mul_le_mul_iff_left₀ hp).mp (by nlinarith only [hb])

private theorem residual_le (T : V →L[ℝ] E) (u : E) {t : ℝ} (ht : 0 < t) (d : V) (f : E)
    (hf : ∀ w, ⟪d, w⟫_ℝ = ⟪f, T w⟫_ℝ) :
    ‖residual T u t‖ ≤ ‖u - T d‖ + 2 * t * ‖f‖ := by
  let v := resolve T u t
  let r := residual T u t
  let e := u - T d
  let w := d - v
  have hw : T w = r - e := by
    simp only [w, r, e, residual, v, map_sub]
    abel
  have h := resolve_spec T u ht w
  change ⟪r, T w⟫_ℝ = t * ⟪v, w⟫_ℝ at h
  have hv : ⟪v, w⟫_ℝ = ⟪f, T w⟫_ℝ - ‖w‖ ^ 2 := by
    rw [← hf, ← real_inner_self_eq_norm_sq, ← inner_sub_left, show d - w = v by dsimp [w]; abel]
  rw [hv, hw, inner_sub_right, real_inner_self_eq_norm_sq] at h
  have hr := real_inner_le_norm r e
  have hf' := (real_inner_le_norm f (r - e)).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le r e) (norm_nonneg f))
  have hh : ‖r‖ * ‖r‖ ≤ ‖r‖ * ‖e‖ + t * (‖f‖ * (‖r‖ + ‖e‖)) := by
    nlinarith [mul_le_mul_of_nonneg_left hf' ht.le, mul_nonneg ht.le (sq_nonneg ‖w‖)]
  change ‖r‖ ≤ ‖e‖ + 2 * t * ‖f‖
  by_cases hre : ‖r‖ ≤ ‖e‖
  · exact hre.trans (le_add_of_nonneg_right (by positivity))
  apply (mul_le_mul_iff_left₀ (norm_nonneg e |>.trans_lt (lt_of_not_ge hre))).mp
  have hprod := mul_le_mul_of_nonneg_left (le_of_not_ge hre) (show 0 ≤ t * ‖f‖ by positivity)
  nlinarith only [hh, hprod]

end Hilbert

private theorem k_mono (u : X₀) : Monotone (fun t => kFunctional t u) := by
  intro s t hst
  unfold kFunctional
  refine le_iInf fun d => (iInf_le _ d).trans (ENNReal.ofReal_le_ofReal ?_)
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hst (Real.sqrt_nonneg _))

private def zeroStrongGraph : StrongGraph :=
  ⟨0, ⟨fun i φ hφ => by simp, by
    rw [← graph_range]
    exact ⟨0, map_zero _⟩⟩⟩

private theorem k_upper_zero (t : ℝ) (u : X₀) : kFunctional t u ≤ ENNReal.ofReal ‖u‖ := by
  calc
    kFunctional t u ≤ ENNReal.ofReal (‖u - zeroStrongGraph.val 0‖ +
        t * sobolevNorm zeroStrongGraph.val) := iInf_le _ zeroStrongGraph
    _ = _ := by simp [zeroStrongGraph, sobolevNorm]

-- Compare the K-functional with the residual, uniformly in the scale parameter.
private theorem k_lower_residual (u : X₀) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (‖residual (graphProj 0) u t‖ / 6) ≤ kFunctional t u := by
  unfold kFunctional
  refine le_iInf fun d => ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by norm_num)).mpr ?_)
  obtain ⟨v, hv, f, hf, hb⟩ := strong_to_form d
  have h := residual_le (graphProj 0) u ht v f hf
  rw [hv] at h
  have h' := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * t by positivity)
  nlinarith [norm_nonneg (u - d.val 0)]

private theorem k_upper_residual : ∃ A : ℝ, 0 ≤ A ∧ ∀ (u : X₀) (t : ℝ), 0 < t →
    kFunctional t u ≤ ENNReal.ofReal (A * ‖residual (graphProj 0) u t‖) := by
  obtain ⟨C, hC, hstrong⟩ := form_to_strong
  refine ⟨1 + 2 * C, by positivity, fun u t ht => ?_⟩
  let v := resolve (graphProj 0) u t
  let r := residual (graphProj 0) u t
  let f := t⁻¹ • r
  have hf (w : graphSubmodule) : ⟪v, w⟫_ℝ = ⟪f, graphProj 0 w⟫_ℝ := by
    have h := resolve_spec (graphProj 0) u ht w
    change ⟪r, graphProj 0 w⟫_ℝ = t * ⟪v, w⟫_ℝ at h
    dsimp only [f]
    rw [real_inner_smul_left, h]
    field_simp
  have htfn : t * ‖f‖ = ‖r‖ := by
    dsimp only [f]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
    field_simp
  have hvn : t * ‖v‖ ≤ ‖r‖ := scale_resolve_norm (graphProj 0) (fun w => graphProj_norm w 0) u ht
  obtain ⟨d, hd, hb⟩ := hstrong v f hf
  refine (iInf_le _ d).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [hd]
  change ‖r‖ + t * sobolevNorm d.val ≤ (1 + 2 * C) * ‖r‖
  have h := mul_le_mul_of_nonneg_left hb ht.le
  have h' := mul_le_mul_of_nonneg_left (add_le_add hvn htfn.le) hC.le
  nlinarith only [h, h']


private def dyad (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem dyad_pos (n : ℕ) : 0 < dyad n := by unfold dyad; positivity

private theorem dyad_succ (n : ℕ) : dyad (n + 1) = dyad n / 2 := by
  unfold dyad
  rw [pow_succ]
  ring

private theorem dyad_strict : StrictAnti dyad :=
  strictAnti_nat_of_succ_lt fun n => by rw [dyad_succ]; linarith [dyad_pos n]

private theorem dyad_zero : dyad 0 = 1 := pow_zero _

private theorem dyad_tendsto : Tendsto dyad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private def band (n : ℕ) : Set ℝ := Ioc (dyad (n + 1)) (dyad n)

private theorem band_disjoint : Pairwise (Disjoint on band) := by
  intro i j hij
  wlog h : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt h) hij.symm)).symm
  refine Set.disjoint_left.2 fun x hi hj => ?_
  exact (not_lt_of_ge (hj.2.trans (dyad_strict.antitone (Nat.succ_le_of_lt h)))) hi.1

private theorem band_union : ⋃ n, band n = Ioc 0 1 := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨(dyad_pos _).trans hn.1, hn.2.trans (dyad_zero ▸ dyad_strict.antitone (Nat.zero_le n))⟩
  · intro hx
    have h : ∃ n, dyad (n + 1) < x := by
      obtain ⟨n, hn⟩ := (dyad_tendsto.eventually (eventually_lt_nhds hx.1)).exists
      exact ⟨n, (dyad_strict (Nat.lt_succ_self n)).trans hn⟩
    refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
    generalize he : Nat.find h = n
    cases n with
    | zero => simpa only [dyad_zero] using hx.2
    | succ n =>
      exact le_of_not_gt (Nat.find_min h (show n < Nat.find h by rw [he]; exact Nat.lt_succ_self n))

private theorem band_volume (n : ℕ) : volume (band n) = ENNReal.ofReal (dyad n / 2) := by
  rw [band, Real.volume_Ioc, dyad_succ]
  congr 1
  ring

private def interpIntegrand (k : ℝ → ℝ≥0∞) (t : ℝ) := (k t / ENNReal.ofReal t) ^ 2

private def bandIntegral (k : ℝ → ℝ≥0∞) (n : ℕ) :=
  ∫⁻ t in band n, interpIntegrand k t

-- Monotonicity of the K-functional gives a constant bound on each dyadic interval.
private theorem band_upper (k : ℝ → ℝ≥0∞) (hk : Monotone k) (n : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (h : k (dyad n) ≤ ENNReal.ofReal B) :
    bandIntegral k n ≤ ENNReal.ofReal (2 * B ^ 2 / dyad n) := by
  have hd := dyad_pos n
  have hp : 0 < dyad n / 2 := by positivity
  unfold bandIntegral
  calc
    (∫⁻ t in band n, interpIntegrand k t) ≤
        ∫⁻ _ in band n, ENNReal.ofReal ((B / (dyad n / 2)) ^ 2) := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      have htd : dyad n / 2 ≤ t := by rw [← dyad_succ]; exact ht.1.le
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos hp]
      exact pow_le_pow_left' (ENNReal.div_le_div ((hk ht.2).trans h) (ENNReal.ofReal_le_ofReal htd)) _
    _ = _ := by
      rw [setLIntegral_const, band_volume, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      <;> ring

private theorem band_lower (k : ℝ → ℝ≥0∞) (hk : Monotone k) (n : ℕ) (B : ℝ)
    (hB : 0 ≤ B) (h : ENNReal.ofReal B ≤ k (dyad (n + 1))) :
    ENNReal.ofReal (B ^ 2 / (4 * dyad (n + 1))) ≤ bandIntegral k n := by
  have hd := dyad_pos n
  have hp : 0 < dyad n / 2 := by positivity
  unfold bandIntegral
  calc
    ENNReal.ofReal (B ^ 2 / (4 * dyad (n + 1))) =
        ∫⁻ _ in band n, ENNReal.ofReal ((B / dyad n) ^ 2) := by
      rw [setLIntegral_const, band_volume, dyad_succ, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      <;> ring
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ioc
      intro t ht
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos hd]
      exact pow_le_pow_left' (ENNReal.div_le_div (h.trans (hk ht.1.le)) (ENNReal.ofReal_le_ofReal ht.2)) _

private theorem integral_bands (k : ℝ → ℝ≥0∞) :
    (∫⁻ t in Ioc (0 : ℝ) 1, interpIntegrand k t) = ∑' n, bandIntegral k n := by
  rw [← band_union]
  exact lintegral_iUnion (fun _ => measurableSet_Ioc) band_disjoint _

private theorem tail_integral_lt_top (k : ℝ → ℝ≥0∞) {B : ℝ}
    (hB : 0 ≤ B) (hk : ∀ t, k t ≤ ENNReal.ofReal B) :
    (∫⁻ t in Ioi (1 : ℝ), interpIntegrand k t) < ⊤ := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have hi' : IntegrableOn (fun t : ℝ => B ^ 2 * t ^ (-2 : ℝ)) (Ioi 1) :=
    hi.const_mul _
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] fun t : ℝ => B ^ 2 * t ^ (-2 : ℝ) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      have ht' : 0 < t := zero_lt_one.trans ht
      positivity
  refine lt_of_le_of_lt (b := ENNReal.ofReal (∫ t in Ioi (1 : ℝ), B ^ 2 * t ^ (-2 : ℝ)))
    ?_ ENNReal.ofReal_lt_top
  rw [ofReal_integral_eq_lintegral_ofReal hi' hpos]
  apply setLIntegral_mono' measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := zero_lt_one.trans ht
  calc
    interpIntegrand k t ≤ (ENNReal.ofReal B / ENNReal.ofReal t) ^ 2 :=
      pow_le_pow_left' (ENNReal.div_le_div_right (hk t) _) _
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos ht', ← ENNReal.ofReal_pow (by positivity)]
      congr 1
      rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg ht'.le, Real.rpow_natCast]
      ring


section HilbertLimit
variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

private theorem dyad_energy_mono (T : V →L[ℝ] E) (u : E) :
    Monotone (fun n => energy T u (dyad n)) := by
  intro n m hnm
  have h := energy_antitone T u (dyad_pos m) (dyad_strict.antitone hnm)
  linarith [sq_nonneg ‖resolve T u (dyad m) - resolve T u (dyad n)‖]

private theorem dyad_energy_slope (T : V →L[ℝ] E) (u : E) (n : ℕ) :
    ‖residual T u (dyad (n + 1))‖ ^ 2 / dyad (n + 1) / 2 ≤
      energy T u (dyad (n + 1)) - energy T u (dyad n) ∧
    energy T u (dyad (n + 1)) - energy T u (dyad n) ≤
      ‖residual T u (dyad n)‖ ^ 2 / dyad n := by
  have heq : 1 / dyad (n + 1) - 1 / dyad n = 1 / dyad n := by
    rw [dyad_succ]
    field_simp
    <;> ring
  have h := energy_slope T u (dyad_pos (n + 1)) ((dyad_strict (Nat.lt_succ_self n)).le)
  rw [heq] at h
  refine ⟨?_, ?_⟩
  · convert h.1 using 1
    rw [dyad_succ]
    field_simp
    <;> ring
  · convert h.2 using 1
    ring

private theorem bounded_energy_of_range (T : V →L[ℝ] E) (v : V) (n : ℕ) :
    energy T (T v) (dyad n) ≤ ‖v‖ ^ 2 := by
  have h := energy_le T (T v) (dyad_pos n) v
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, zero_add] at h
  linarith [sq_nonneg ‖v - resolve T (T v) (dyad n)‖]

-- A bound on the increasing energies makes the resolvent graphs Cauchy.
private theorem range_of_bounded_energy (T : V →L[ℝ] E) (u : E) (M : ℝ)
    (hb : ∀ n : ℕ, energy T u (dyad n) ≤ M) : u ∈ Set.range T := by
  let F := fun n => energy T u (dyad n)
  let v := fun n => resolve T u (dyad n)
  let L := ⨆ n, F n
  have hbdd : BddAbove (Set.range F) := ⟨M, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  have hF : Tendsto F atTop (𝓝 L) := tendsto_atTop_ciSup (dyad_energy_mono T u) hbdd
  have hL (n : ℕ) : F n ≤ L := le_ciSup hbdd n
  have hgap : Tendsto (fun n => Real.sqrt (L - F n)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ fun n => L - F n) atTop (𝓝 0)
    have hsub : Tendsto (fun n => L - F n) atTop (𝓝 (L - L)) :=
      tendsto_const_nhds.sub hF
    simpa only [sub_self, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (L - L)).comp hsub
  have hc : CauchySeq v := cauchySeq_of_le_tendsto_0' _ (fun n m hnm => by
    rw [dist_comm, dist_eq_norm]
    apply Real.le_sqrt_of_sq_le
    have h := energy_antitone T u (dyad_pos m) (dyad_strict.antitone hnm)
    change F n + ‖v m - v n‖ ^ 2 ≤ F m at h
    linarith [hL m]) hgap
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hc
  have hM : 0 ≤ M := (energy_nonneg T u (dyad_pos 0)).trans (hb 0)
  have hz : Tendsto (fun n => Real.sqrt (dyad n * M)) atTop (𝓝 0) := by
    change Tendsto (Real.sqrt ∘ fun n => dyad n * M) atTop (𝓝 0)
    have hmul : Tendsto (fun n => dyad n * M) atTop (𝓝 (0 * M)) :=
      dyad_tendsto.mul tendsto_const_nhds
    simpa only [zero_mul, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 * M)).comp hmul
  have hr : Tendsto (fun n => ‖u - T (v n)‖) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun _ => norm_nonneg _) (fun n => ?_)
    apply Real.le_sqrt_of_sq_le
    rw [mul_comm (dyad n) M]
    apply (div_le_iff₀ (dyad_pos n)).mp
    have hn := hb n
    change ‖u - T (v n)‖ ^ 2 / dyad n + ‖v n‖ ^ 2 ≤ M at hn
    linarith [sq_nonneg ‖v n‖]
  have ht : Tendsto (fun n => ‖u - T (v n)‖) atTop (𝓝 ‖u - T w‖) :=
    (tendsto_const_nhds.sub ((T.continuous.tendsto w).comp hw)).norm
  have heq : ‖u - T w‖ = 0 := tendsto_nhds_unique ht hr
  exact ⟨w, (sub_eq_zero.mp (norm_eq_zero.mp heq)).symm⟩

end HilbertLimit

-- Successive differences of the energies telescope across the dyadic intervals.
private theorem lower_band_energy (u : X₀) (n : ℕ) :
    ENNReal.ofReal ((energy (graphProj 0) u (dyad (n + 2)) -
      energy (graphProj 0) u (dyad (n + 1))) / 144) ≤
    bandIntegral (fun t => kFunctional t u) n := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (band_lower _ (k_mono u) n _ (by positivity) (k_lower_residual u (dyad_pos (n + 1))))
  have h := (dyad_energy_slope (graphProj 0) u (n + 1)).2
  calc
    _ ≤ (‖residual (graphProj 0) u (dyad (n + 1))‖ ^ 2 / dyad (n + 1)) / 144 :=
      div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

private theorem upper_band_energy (A : ℝ) (hA : 0 ≤ A) (u : X₀)
    (hk : ∀ t : ℝ, 0 < t →
      kFunctional t u ≤ ENNReal.ofReal (A * ‖residual (graphProj 0) u t‖)) (n : ℕ) :
    bandIntegral (fun t => kFunctional t u) (n + 1) ≤
      ENNReal.ofReal (4 * A ^ 2 * (energy (graphProj 0) u (dyad (n + 1)) -
        energy (graphProj 0) u (dyad n))) := by
  refine (band_upper _ (k_mono u) (n + 1) _ (by positivity) (hk _ (dyad_pos _))).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hh := (dyad_energy_slope (graphProj 0) u n).1
  calc
    _ = 4 * A ^ 2 * (‖residual (graphProj 0) u (dyad (n + 1))‖ ^ 2 / dyad (n + 1) / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

private theorem telescope (F : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ Finset.range n, (F (j + 1) - F j)) = F n - F 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

set_option maxHeartbeats 800000 in
private theorem energy_bounded_of_bands (u : X₀)
    (h : (∑' n, bandIntegral (fun t => kFunctional t u) n) < ⊤) :
    ∃ M : ℝ, ∀ n : ℕ, energy (graphProj 0) u (dyad n) ≤ M := by
  let I := ∑' n, bandIntegral (fun t => kFunctional t u) n
  let F := fun n => energy (graphProj 0) u (dyad n)
  have hmono : Monotone F := dyad_energy_mono _ _
  refine ⟨F 1 + 144 * I.toReal, fun n => ?_⟩
  cases n with
  | zero => exact (hmono (Nat.zero_le 1)).trans (le_add_of_nonneg_right (by positivity))
  | succ n =>
    have hs : ENNReal.ofReal ((F (n + 1) - F 1) / 144) ≤ I := by
      calc
        ENNReal.ofReal ((F (n + 1) - F 1) / 144) =
            ∑ j ∈ Finset.range n, ENNReal.ofReal ((F (j + 2) - F (j + 1)) / 144) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg
            (sub_nonneg.mpr (hmono (Nat.le_succ (j + 1)))) (by norm_num)), ← Finset.sum_div]
          rw [show (∑ j ∈ Finset.range n, (F (j + 2) - F (j + 1))) = F (n + 1) - F 1 from
            telescope (fun j => F (j + 1)) n]
        _ ≤ ∑ j ∈ Finset.range n, bandIntegral (fun t => kFunctional t u) j :=
          Finset.sum_le_sum fun j _ => lower_band_energy u j
        _ ≤ I := ENNReal.sum_le_tsum _
    have ht := ENNReal.toReal_mono (show I ≠ ⊤ from h.ne) hs
    rw [ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr (hmono (Nat.le_add_left 1 n))) (by norm_num))] at ht
    change F (n + 1) ≤ _
    linarith

private theorem bands_lt_top_of_range (v : graphSubmodule) :
    (∑' n, bandIntegral (fun t => kFunctional t (graphProj 0 v)) n) < ⊤ := by
  let u := graphProj 0 v
  let F := fun n => energy (graphProj 0) u (dyad n)
  let J := bandIntegral (fun t => kFunctional t u)
  obtain ⟨A, hA, hk⟩ := k_upper_residual
  have hmono : Monotone F := dyad_energy_mono _ _
  have hJ : J 0 < ⊤ := (band_upper _ (k_mono u) 0 ‖u‖ (norm_nonneg u)
    (k_upper_zero _ _)).trans_lt ENNReal.ofReal_lt_top
  have hsum : (∑' n, J (n + 1)) ≤ ENNReal.ofReal (4 * A ^ 2 * ‖v‖ ^ 2) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun n => ?_
    calc
      ∑ j ∈ Finset.range n, J (j + 1) ≤
          ∑ j ∈ Finset.range n, ENNReal.ofReal (4 * A ^ 2 * (F (j + 1) - F j)) :=
        Finset.sum_le_sum fun j _ => upper_band_energy A hA u (hk u) j
      _ = ENNReal.ofReal (4 * A ^ 2 * (F n - F 0)) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity)
          (sub_nonneg.mpr (hmono (Nat.le_succ j)))), ← Finset.mul_sum, telescope]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by
        have h0 : 0 ≤ F 0 := energy_nonneg _ _ (dyad_pos 0)
        have hn : F n ≤ ‖v‖ ^ 2 := bounded_energy_of_range _ _ _
        linarith) (by positivity))
  change (∑' n, J n) < ⊤
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact ENNReal.add_lt_top.mpr ⟨hJ, hsum.trans_lt ENNReal.ofReal_lt_top⟩

private theorem interpolation_iff_graph_range (u : X₀) :
    u ∈ interpolationSpace ↔ u ∈ Set.range (graphProj 0) := by
  constructor
  · intro h
    change (∫⁻ t in Ioi (0 : ℝ), interpIntegrand (fun s => kFunctional s u) t) < ⊤ at h
    have hs : (∑' n, bandIntegral (fun t => kFunctional t u) n) < ⊤ := by
      rw [← integral_bands]
      exact (lintegral_mono_set fun _ hx => hx.1).trans_lt h
    obtain ⟨M, hM⟩ := energy_bounded_of_bands u hs
    exact range_of_bounded_energy _ _ M hM
  · rintro ⟨v, rfl⟩
    let k := fun t => kFunctional t (graphProj 0 v)
    change (∫⁻ t in Ioi (0 : ℝ), interpIntegrand k t) < ⊤
    have hs : (∫⁻ t in Ioc (0 : ℝ) 1, interpIntegrand k t) < ⊤ := by
      rw [integral_bands]
      exact bands_lt_top_of_range v
    have ht := tail_integral_lt_top k (norm_nonneg (graphProj 0 v)) (fun t => k_upper_zero t _)
    have hU : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
      ext t
      constructor
      · rintro (hm | hm)
        · exact hm.1
        · exact (show (0 : ℝ) < 1 from zero_lt_one).trans (show 1 < t from hm)
      · intro hm
        exact (le_or_gt t 1).elim (fun h => Or.inl ⟨hm, h⟩) (fun h => Or.inr h)
    rw [← hU]
    exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hs, ht⟩)

end
end OMA

theorem OMA.solution : type_of% @OMA.S_mo_320667.main := by
  apply Set.ext
  intro u
  rw [← OMA.graph_range]
  exact OMA.interpolation_iff_graph_range u
