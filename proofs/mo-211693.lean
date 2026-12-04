import OMAStatements.S_mo_211693

/-
Crux. Fix any universe u and let C be ULift.{u} of the circle ℝ/(2πℤ) with its
flat arclength metric g. Write A = SquareIntegrable g. For every real b with
b = 1 or b = (√2)⁻¹, there exist e : A and ℓ : A →L[ℝ] ℝ such that
  ‖e‖ = 1, ℓ e = 1,
  ∀ x : A, |ℓ x| ≤ ‖x‖ ∧ ENNReal.ofReal ((ℓ x)^2 / b^2) ≤ hOneEnergy g x,
  ∀ a : ℝ, hOneEnergy g (a • e) ≤ ENNReal.ofReal (a^2 / b^2).
The witnesses are the normalized constant and cosine and their L² coefficients.
-/

open OMA.S_mo_211693 MeasureTheory Set Filter Bundle
open scoped ENNReal ContDiff Manifold Topology Real InnerProductSpace
noncomputable section
universe u

/- The flat circle and its arclength measure. -/

private def period : ℝ := 2 * π

local instance : Fact (0 < period) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

private abbrev C := ULift.{u} (AddCircle period)
private abbrev E := Model 1
private abbrev I := 𝓘(ℝ, E)

private def coord : ℝ ≃ₗᵢ[ℝ] E where
  toFun x := EuclideanSpace.single 0 x
  invFun y := y 0
  left_inv x := by simp
  right_inv y := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  map_add' x y := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  map_smul' c x := by
    ext i
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  norm_map' x := PiLp.norm_single 2 _ _ _

private def q (v : E) : C.{u} := ⟨(coord.symm v : AddCircle period)⟩

private def flatChart (a : ℝ) : OpenPartialHomeomorph C.{u} E :=
  Homeomorph.ulift.toOpenPartialHomeomorph.trans
    ((AddCircle.openPartialHomeomorphCoe period a).symm.trans
      coord.toHomeomorph.toOpenPartialHomeomorph)

private theorem flatChart_symm (a : ℝ) : (flatChart a).symm = (q : E → C.{u}) := rfl

private theorem flatChart_target (a : ℝ) :
    (flatChart a : OpenPartialHomeomorph C.{u} E).target =
      coord.symm ⁻¹' Ioo a (a + period) := by
  simp [flatChart, OpenPartialHomeomorph.trans_target]

private def chartOrigin (x : C.{u}) : ℝ :=
  (AddCircle.equivIco period 0 x.down : ℝ) - period / 2

local instance flatCharted : ChartedSpace E C.{u} where
  atlas := range flatChart
  chartAt x := flatChart (chartOrigin x)
  mem_chart_source x := by
    let r : ℝ := AddCircle.equivIco period 0 x.down
    have hr : coord r ∈ (flatChart (chartOrigin x)).target := by
      rw [flatChart_target]
      simp only [mem_preimage, LinearIsometryEquiv.symm_apply_apply, mem_Ioo]
      dsimp [chartOrigin, r]
      constructor <;> linarith [Fact.out (p := 0 < period)]
    have hx : q (coord r) = x := by
      apply ULift.ext
      change (↑(coord.symm (coord r)) : AddCircle period) = x.down
      rw [LinearIsometryEquiv.symm_apply_apply]
      exact AddCircle.coe_equivIco
    have hmem := (flatChart (chartOrigin x)).map_target hr
    rwa [flatChart_symm, hx] at hmem
  chart_mem_atlas x := mem_range_self _

private theorem transition_translation (b : ℝ) {y : E}
    (hy : q y ∈ (flatChart b : OpenPartialHomeomorph C.{u} E).source) :
    (fun z : E => flatChart b (q z : C.{u})) =ᶠ[𝓝 y]
      fun z => z + (flatChart b (q y : C.{u}) - y) := by
  let c := flatChart b (q y : C.{u}) - y
  have he : q (flatChart b (q y : C.{u})) = q y := by
    rw [← flatChart_symm b]
    exact (flatChart b).left_inv hy
  have hc : (↑(coord.symm c) : AddCircle period) = 0 := by
    rw [show c = flatChart b (q y : C.{u}) - y from rfl, map_sub, AddCircle.coe_sub]
    exact sub_eq_zero.mpr (congrArg ULift.down he)
  have hm : ∀ᶠ z in 𝓝 y, z + c ∈ (flatChart b : OpenPartialHomeomorph C.{u} E).target :=
    (continuous_id.add continuous_const).continuousAt.eventually_mem
      ((flatChart b).open_target.mem_nhds (by simpa [c] using (flatChart b).map_source hy))
  filter_upwards [hm] with z hz
  have heq : q (z + c) = q z := by
    apply ULift.ext
    change (↑(coord.symm (z + c)) : AddCircle period) = ↑(coord.symm z)
    rw [map_add, AddCircle.coe_add, hc, add_zero]
  rw [← heq, ← flatChart_symm b]
  exact (flatChart b).right_inv hz

local instance flatManifold : IsManifold I (∞ : ℕ∞ω) C.{u} := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id,
    preimage_id, range_id, inter_univ]
  intro y hy
  have hq : q y ∈ (flatChart b : OpenPartialHomeomorph C.{u} E).source := hy.2
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (transition_translation b hq)).contDiffWithinAt

local instance : SecondCountableTopology C.{u} :=
  Homeomorph.ulift.secondCountableTopology

private theorem ext_flat (x : C.{u}) : (extChartAt I x : C.{u} → E) =
    flatChart (chartOrigin x) := rfl

private theorem ext_flat_symm (x : C.{u}) : ((extChartAt I x).symm : E → C.{u}) = q := rfl

private theorem q_ext_flat (x z : C.{u}) (h : z ∈ (chartAt E x).source) :
    q (extChartAt I x z) = z := (extChartAt I x).left_inv (by rwa [extChartAt_source])

private theorem flat_tangentChange (a b x : C.{u}) (ha : x ∈ (chartAt E a).source)
    (hb : x ∈ (chartAt E b).source) :
    tangentCoordChange I a b x = ContinuousLinearMap.id ℝ E := by
  have hq : q (extChartAt I a x) ∈
      (flatChart (chartOrigin b) : OpenPartialHomeomorph C.{u} E).source := by
    rw [q_ext_flat a x ha]
    exact hb
  rw [tangentCoordChange_def, ext_flat, ext_flat_symm, I.range_eq_univ, fderivWithin_univ]
  exact ((hasFDerivAt_id _).add_const _ |>.congr_of_eventuallyEq
    (transition_translation (chartOrigin b) hq)).fderiv

private theorem flat_tangentMap {x y : C.{u}} (hy : y ∈ (chartAt E x).source) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y =
      ContinuousLinearMap.id ℝ E := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy]
  exact flat_tangentChange y x y (mem_chart_source _ _) hy

private theorem flat_tangentInv {x y : C.{u}} (hy : y ∈ (chartAt E x).source) :
    (trivializationAt E (TangentSpace I) x).symmL ℝ y =
      ContinuousLinearMap.id ℝ E := by
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  exact flat_tangentChange x y y hy (mem_chart_source _ _)

private def flatInner (x : C.{u}) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (innerSL ℝ (E := E) : E →L[ℝ] E →L[ℝ] ℝ)

private def flatMetric : Metric 1 C.{u} where
  inner := flatInner
  symm _ v w := by
    let v' : E := v
    let w' : E := w
    have h : ⟪v', w'⟫_ℝ = ⟪w', v'⟫_ℝ := real_inner_comm _ _
    exact h
  pos _ v hv := by
    have h : (v : E) ≠ (0 : E) := hv
    exact (@real_inner_self_pos E _ _ _).2 h
  isVonNBounded _ := (riemannianMetricVectorSpace E).isVonNBounded 0
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) (∞ : ℕ∞ω) _ x
    let c : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ (E := E)
    have hc : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) (∞ : ℕ∞ω) (fun _ : C => c) x :=
      contMDiffAt_const
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
    ext v w
    have hbase : y ∈ (trivializationAt (E →L[ℝ] ℝ) (fun y : C => TangentSpace I y →L[ℝ] ℝ) x).baseSet := by
      rw [hom_trivializationAt]
      exact ⟨hy, Set.mem_univ _⟩
    simp only [c, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, flat_tangentInv hy, ContinuousLinearMap.id_apply]
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbase, hom_trivializationAt_apply]
    simp [ContinuousLinearMap.inCoordinates, flat_tangentInv hy,
      Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization]
    rfl

private theorem flat_q_deriv (y : E) :
    mfderiv I I (q : E → C.{u}) y = ContinuousLinearMap.id ℝ E := by
  let x : C.{u} := q y
  have hx : q y ∈ (flatChart (chartOrigin x) : OpenPartialHomeomorph C.{u} E).source :=
    mem_chart_source E x
  have hd : HasMFDerivAt I I (q : E → C.{u}) y (ContinuousLinearMap.id ℝ E) := by
    refine ⟨(Homeomorph.ulift.symm.continuous.comp
      ((AddCircle.continuous_mk' period).comp coord.symm.continuous)).continuousAt, ?_⟩
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id, ext_flat]
    exact (((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq
      (transition_translation (chartOrigin x) hx)).hasFDerivWithinAt
  exact hd.mfderiv

private def flatVolume : Measure C.{u} :=
  Measure.map (MeasurableEquiv.ulift.symm : AddCircle period → C.{u}) volume

private theorem flat_volume_chart (x : C.{u}) :
    volumeOnChart flatMetric x = flatVolume := by
  unfold volumeOnChart
  dsimp only
  rw [ext_flat_symm]
  have ht : (extChartAt I x).target = coord.symm ⁻¹' Ioo (chartOrigin x) (chartOrigin x + period) := by
    rw [extChartAt, OpenPartialHomeomorph.extend_target, I.range_eq_univ, inter_univ]
    exact flatChart_target (chartOrigin x)
  have hm : MeasurableSet (extChartAt I x).target := by
    rw [ht]
    exact measurableSet_Ioo.preimage coord.symm.continuous.measurable
  rw [restrict_withDensity hm]
  have hd : (fun y : E =>
      ENNReal.ofReal (Real.sqrt (Matrix.det (fun i j : Fin 1 =>
        (flatMetric : Metric 1 C.{u}).inner (q y)
          (mfderiv I I q y (EuclideanSpace.basisFun (Fin 1) ℝ i))
          (mfderiv I I q y (EuclideanSpace.basisFun (Fin 1) ℝ j)))))) = fun _ => 1 := by
    funext y
    rw [flat_q_deriv]
    erw [Matrix.det_fin_one]
    simp only [ContinuousLinearMap.id_apply, EuclideanSpace.basisFun_apply]
    change ENNReal.ofReal (Real.sqrt ⟪EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)⟫_ℝ) = 1
    simp [EuclideanSpace.inner_single_right]
  rw [hd, ← Pi.one_def, withDensity_one, ht]
  let a := chartOrigin x
  let p : ℝ → AddCircle period := (↑)
  change Measure.map ((ULift.up ∘ p) ∘ coord.symm)
      (volume.restrict (coord.symm ⁻¹' Ioo a (a + period))) = flatVolume
  have he : Measurable (coord.symm : E → ℝ) := coord.symm.continuous.measurable
  have hp : Measurable p := AddCircle.measurable_mk'
  have hu : Measurable (ULift.up : AddCircle period → C.{u}) :=
    MeasurableEquiv.ulift.symm.measurable
  rw [← Measure.map_map (hu.comp hp) he, ← Measure.restrict_map he measurableSet_Ioo,
    coord.symm.measurePreserving.map_eq, ← Measure.map_map hu hp]
  have hrs : (volume : Measure ℝ).restrict (Ioo a (a + period)) =
      volume.restrict (Ioc a (a + period)) := by
    apply Measure.restrict_congr_set
    filter_upwards [(volume : Measure ℝ).ae_ne (a + period)] with t ht
    apply propext
    change (a < t ∧ t < a + period) ↔ (a < t ∧ t ≤ a + period)
    exact and_congr_right fun _ => lt_iff_le_and_ne.trans (and_iff_left ht)
  rw [hrs, (AddCircle.measurePreserving_mk period a).map_eq]
  rfl

private theorem flat_volume_eq : riemannianVolume (flatMetric : Metric 1 C.{u}) = flatVolume := by
  simp [riemannianVolume, flat_volume_chart]

private theorem flat_q_smooth : ContMDiff I I (∞ : ℕ∞ω) (q : E → C.{u}) := by
  intro y
  rw [contMDiffAt_iff]
  refine ⟨(Homeomorph.ulift.symm.continuous.comp
    ((AddCircle.continuous_mk' period).comp coord.symm.continuous)).continuousAt, ?_⟩
  rw [extChartAt_model_space_eq_id, ext_flat]
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq
    (transition_translation (chartOrigin (q y : C.{u})) (mem_chart_source E (q y : C.{u})))).contDiffWithinAt

private def pull (f : C.{u} → ℝ) : ℝ → ℝ := f ∘ q ∘ coord

private theorem pull_smooth {f : C.{u} → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f) : ContDiff ℝ (∞ : ℕ∞ω) (pull f) :=
  contMDiff_iff_contDiff.mp (hf.comp (flat_q_smooth.comp
    coord.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contMDiff))

private theorem pull_deriv {f : C.{u} → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f) (t : ℝ) :
    deriv (pull f) t = mfderiv I 𝓘(ℝ, ℝ) f (q (coord t)) (coord 1) := by
  let L := coord.toContinuousLinearEquiv.toContinuousLinearMap
  have hc : HasMFDerivAt 𝓘(ℝ, ℝ) I (coord : ℝ → E) t L :=
    L.hasFDerivAt.hasMFDerivAt
  have hq : HasMFDerivAt I I (q : E → C.{u}) (coord t) (ContinuousLinearMap.id ℝ E) := by
    rw [← flat_q_deriv]
    exact (flat_q_smooth.mdifferentiable (by simp) _).hasMFDerivAt
  have h := ((hf.mdifferentiable (by simp) (q (coord t))).hasMFDerivAt.comp t (hq.comp t hc)).hasFDerivAt
  let df : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (q (coord t))
  let D : ℝ →L[ℝ] ℝ := df.comp ((ContinuousLinearMap.id ℝ E).comp L)
  have h' : HasFDerivAt (pull f) D t := h
  exact h'.hasDerivAt.deriv

private theorem inner_coord (a : ℝ) (x : C.{u}) :
    (flatMetric : Metric 1 C.{u}).inner x (coord a) (coord a) = a^2 := by
  change (innerSL ℝ (E := E)) (coord a) (coord a) = _
  simp [innerSL_apply_apply, real_inner_self_eq_norm_sq]

private theorem flat_dual {f : C.{u} → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f) (t : ℝ) :
    (⨆ v : TangentSpace I (q (coord t)),
      let dfv : ℝ := mfderiv I 𝓘(ℝ, ℝ) f (q (coord t)) v
      ENNReal.ofReal (dfv^2 / (flatMetric : Metric 1 C.{u}).inner (q (coord t)) v v)) =
      ENNReal.ofReal ((deriv (pull f) t)^2) := by
  apply le_antisymm
  · apply iSup_le
    intro v
    dsimp only
    obtain ⟨a, ha⟩ := coord.surjective (v : E)
    rw [← ha, inner_coord]
    have h : coord a = a • coord 1 := by simp [← map_smul]
    let D : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ, ℝ) f (q (coord t))
    change ENNReal.ofReal ((D (coord a))^2 / a^2) ≤ _
    rw [h, map_smul]
    have he : D (coord 1) = deriv (pull f) t := (pull_deriv hf t).symm
    rw [he]
    by_cases ha : a = 0
    · simp [ha]
    · apply le_of_eq
      congr 1
      simp only [smul_eq_mul]
      field_simp
  · apply le_iSup_of_le (coord 1 : E)
    rw [inner_coord, ← pull_deriv hf]
    simp

private theorem flat_smoothEnergy {f : C.{u} → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f) :
    smoothEnergy flatMetric f = ENNReal.ofReal
      (∫ t in (0 : ℝ)..period, (pull f t)^2 + (deriv (pull f) t)^2) := by
  unfold smoothEnergy
  rw [flat_volume_eq]
  unfold flatVolume
  rw [MeasurableEquiv.ulift.symm.measurableEmbedding.lintegral_map,
    ← AddCircle.lintegral_preimage period 0]
  simp only [zero_add]
  rw [intervalIntegral.integral_of_le (Fact.out (p := 0 < period)).le,
    ofReal_integral_eq_lintegral_ofReal]
  · apply setLIntegral_congr_fun measurableSet_Ioc
    intro t _
    change ENNReal.ofReal ((pull f t)^2) +
      (⨆ v : TangentSpace I (q (coord t) : C.{u}),
        let dfv : ℝ := mfderiv I 𝓘(ℝ, ℝ) f (q (coord t)) v
        ENNReal.ofReal (dfv^2 / (flatMetric : Metric 1 C.{u}).inner (q (coord t)) v v)) = _
    rw [flat_dual hf]
    exact (ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)).symm
  · apply Continuous.integrableOn_Icc
      (((pull_smooth hf).continuous.pow 2).add
        (((pull_smooth hf).continuous_deriv (by norm_num)).pow 2)) |>.mono_set
    exact Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem flat_integral (f : C.{u} → ℝ) :
    ∫ x, f x ∂riemannianVolume flatMetric = ∫ t in (0 : ℝ)..period, pull f t := by
  rw [flat_volume_eq]
  unfold flatVolume
  rw [MeasurableEquiv.ulift.symm.measurableEmbedding.integral_map,
    ← AddCircle.intervalIntegral_preimage period 0]
  simp only [zero_add]
  apply intervalIntegral.integral_congr
  intro t _
  change f (ULift.up (t : AddCircle period)) = f (q (coord t))
  simp [q]

local instance : IsFiniteMeasure (riemannianVolume (flatMetric : Metric 1 C.{u})) := by
  rw [flat_volume_eq]
  unfold flatVolume
  infer_instance

private theorem smooth_memLp {f : C.{u} → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f) :
    MemLp f 2 (riemannianVolume flatMetric) :=
  hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem flat_inner {f g : C.{u} → ℝ}
    (hf : MemLp f 2 (riemannianVolume flatMetric)) (hg : MemLp g 2 (riemannianVolume flatMetric)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ t in (0 : ℝ)..period, pull f t * pull g t := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, f x * g x ∂riemannianVolume flatMetric := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
      rw [hx, hy, real_inner_comm]
      rfl
    _ = _ := flat_integral _

/- Normalized eigenfunctions and their Fourier coefficient estimates. -/

private theorem interval_sq_ge {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hgn : (∫ t in (0 : ℝ)..period, (g t)^2) = 1) :
    (∫ t in (0 : ℝ)..period, f t * g t)^2 ≤ ∫ t in (0 : ℝ)..period, (f t)^2 := by
  let a := ∫ t in (0 : ℝ)..period, f t * g t
  have hn : 0 ≤ ∫ t in (0 : ℝ)..period, (f t - a*g t)^2 :=
    intervalIntegral.integral_nonneg (Fact.out (p := 0 < period)).le fun _ _ => sq_nonneg _
  have hid : (fun t => (f t - a*g t)^2) =
      fun t => (f t)^2 - (2*a)*(f t*g t) + a^2*(g t)^2 := by
    funext t
    ring
  have h₀ : IntervalIntegrable (fun t => (f t)^2) volume 0 period :=
    (hf.pow 2).intervalIntegrable _ _
  have h₁ : IntervalIntegrable (fun t => (2*a)*(f t*g t)) volume 0 period :=
    (continuous_const.mul (hf.mul hg)).intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t => a^2*(g t)^2) volume 0 period :=
    (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
  rw [hid, intervalIntegral.integral_add (h₀.sub h₁) h₂,
    intervalIntegral.integral_sub h₀ h₁, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hgn] at hn
  change 0 ≤ (∫ t in (0 : ℝ)..period, (f t)^2) - (2*a)*a + a^2*1 at hn
  linarith

private def cosOn (x : C.{u}) : ℝ := (fourier (T := period) 1 x.down).re

private theorem cosOn_q (t : ℝ) : cosOn (q (coord t) : C.{u}) = Real.cos t := by
  unfold cosOn q
  dsimp only
  rw [coord.symm_apply_apply, fourier_coe_apply]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : (2 : ℂ) * (π : ℂ) * Complex.I * (↑(1 : ℤ)) * (t : ℂ) / (period : ℂ) =
      (t : ℂ) * Complex.I := by
    unfold period
    push_cast
    field_simp
  rw [h, Complex.exp_ofReal_mul_I_re]

private theorem smooth_cosOn : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) (cosOn : C.{u} → ℝ) := by
  intro x
  rw [contMDiffAt_iff, extChartAt_model_space_eq_id, ext_flat_symm]
  refine ⟨(Complex.continuous_re.comp ((fourier (T := period) 1).continuous.comp
    Homeomorph.ulift.continuous)).continuousAt, ?_⟩
  have he : id ∘ (cosOn : C.{u} → ℝ) ∘ q = Real.cos ∘ coord.symm := by
    funext v
    simpa only [Function.comp_apply, id_eq, coord.apply_symm_apply] using (cosOn_q (coord.symm v))
  change ContDiffWithinAt ℝ (∞ : ℕ∞ω) (id ∘ (cosOn : C.{u} → ℝ) ∘ q) _ _
  rw [he]
  exact (Real.contDiff_cos.comp coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff).contDiffWithinAt

private def flatConstant (_ : C.{u}) : ℝ := 1 / Real.sqrt period
private def flatCosine (x : C.{u}) : ℝ := (1 / Real.sqrt π) * cosOn x

private theorem smooth_constant : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) (flatConstant : C.{u} → ℝ) :=
  contMDiff_const

private theorem smooth_cosine : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) (flatCosine : C.{u} → ℝ) :=
  contMDiff_const.mul smooth_cosOn

private theorem pull_cosine : pull (flatCosine : C.{u} → ℝ) = fun t => (1 / Real.sqrt π) * Real.cos t := by
  funext t
  unfold pull flatCosine
  rw [Function.comp_apply, Function.comp_apply, cosOn_q]

private theorem integral_constant_sq :
    (∫ t in (0 : ℝ)..period, (pull (flatConstant : C.{u} → ℝ) t)^2) = 1 := by
  have hp := Fact.out (p := 0 < period)
  change (∫ _ in (0 : ℝ)..period, (1 / Real.sqrt period)^2) = _
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, div_pow, Real.sq_sqrt hp.le]
  field_simp

private theorem integral_cosine_sq :
    (∫ t in (0 : ℝ)..period, (pull (flatCosine : C.{u} → ℝ) t)^2) = 1 := by
  simp only [pull_cosine, mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_cos_sq]
  simp only [period, Real.sin_two_pi, Real.sin_zero, mul_zero, sub_self, zero_add, sub_zero,
    div_pow, Real.sq_sqrt Real.pi_pos.le]
  field_simp

private def sineNorm (t : ℝ) : ℝ := (1 / Real.sqrt π) * Real.sin t

private theorem integral_sine_sq : (∫ t in (0 : ℝ)..period, (sineNorm t)^2) = 1 := by
  simp only [sineNorm, mul_pow]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq]
  simp only [period, Real.sin_two_pi, Real.sin_zero, zero_mul, sub_self, zero_add, sub_zero,
    div_pow, Real.sq_sqrt Real.pi_pos.le]
  field_simp

private theorem cosine_parts {f : C.{u} → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f) :
    (∫ t in (0 : ℝ)..period, pull f t * pull (flatCosine : C.{u} → ℝ) t) =
      -(∫ t in (0 : ℝ)..period, (deriv (pull f) t) * sineNorm t) := by
  have hc := pull_smooth hf
  rw [pull_cosine]
  have hs : Continuous sineNorm := continuous_const.mul Real.continuous_sin
  have hsv (t : ℝ) : HasDerivAt sineNorm ((1 / Real.sqrt π) * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul _
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hc.continuous.continuousOn hs.continuousOn
    (fun t _ => (hc.differentiable (by norm_num) t).hasDerivAt) (fun t _ => hsv t)
    ((hc.continuous_deriv (by norm_num)).intervalIntegrable _ _)
    ((continuous_const.mul Real.continuous_cos).intervalIntegrable _ _)]
  simp [sineNorm, period]

private theorem pull_energy_add {f : C.{u} → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f) :
    (∫ t in (0 : ℝ)..period, (pull f t)^2 + (deriv (pull f) t)^2) =
      (∫ t in (0 : ℝ)..period, (pull f t)^2) +
        ∫ t in (0 : ℝ)..period, (deriv (pull f) t)^2 := by
  have hc := pull_smooth hf
  have h₀ : IntervalIntegrable (fun t => (pull f t)^2) volume 0 period :=
    (hc.continuous.pow 2).intervalIntegrable _ _
  have h₁ : IntervalIntegrable (fun t => (deriv (pull f) t)^2) volume 0 period :=
    ((hc.continuous_deriv (by norm_num)).pow 2).intervalIntegrable _ _
  exact intervalIntegral.integral_add h₀ h₁

/- The scalar profiles attain the lower bounds. Between the two crossover points,
   the joint maximum is strictly less than the sum of the separate maxima. -/

private def w (b t : ℝ) : ℝ := min t (b^2 / t)
private def profile (b t : ℝ) : ℝ := w b t / (2*b)

private theorem log_ae_pos : ∀ᵐ t ∂logMeasure, 0 < t := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Ioi

private theorem profile_measurable (b : ℝ) : Measurable (profile b) :=
  (measurable_id.min (measurable_const.div measurable_id)).div_const _

private theorem w_pos {b t : ℝ} (hb : 0 < b) (ht : 0 < t) : 0 < w b t :=
  lt_min ht (div_pos (sq_pos_of_pos hb) ht)

private theorem w_left {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (h : t ≤ b) : w b t = t := by
  apply min_eq_left
  rw [le_div_iff₀ ht]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht.le hb.le)]

private theorem w_right {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (h : b ≤ t) : w b t = b^2 / t := by
  apply min_eq_right
  rw [div_le_iff₀ ht]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht.le hb.le)]

private theorem profile_pos {b t : ℝ} (hb : 0 < b) (ht : 0 < t) : 0 < profile b t :=
  div_pos (w_pos hb ht) (by positivity)

private theorem profile_lintegral {b : ℝ} (hb : 0 < b) :
    (∫⁻ t, ENNReal.ofReal (profile b t) ∂logMeasure) = 1 := by
  have hsplit : Ioi (0 : ℝ) = Ioc 0 b ∪ Ioi b := by
    ext t
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t b with h | h
      · exact Or.inl ⟨ht,h⟩
      · exact Or.inr h
    · exact fun h => h.elim And.left (hb.trans ·)
  have hdj : Disjoint (Ioc 0 b) (Ioi b) := disjoint_left.mpr fun _ hx hy => hy.not_ge hx.2
  unfold logMeasure
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_id.inv.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (profile_measurable b).ennreal_ofReal,
    hsplit, lintegral_union measurableSet_Ioi hdj]
  have h1 : (∫⁻ t in Ioc 0 b, ENNReal.ofReal t⁻¹ * ENNReal.ofReal (profile b t)) =
      ENNReal.ofReal (1 / 2) := by
    calc
      _ = ∫⁻ _ in Ioc 0 b, ENNReal.ofReal (1 / (2*b)) := by
        apply setLIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht.1.le), profile, w_left hb ht.1 ht.2]
        congr 1
        field_simp [ht.1.ne']
      _ = _ := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
          sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
  have h2 : (∫⁻ t in Ioi b, ENNReal.ofReal t⁻¹ * ENNReal.ofReal (profile b t)) =
      ENNReal.ofReal (1 / 2) := by
    let f : ℝ → ℝ := fun t => (b / 2) * t ^ (-2 : ℝ)
    have hi : IntegrableOn f (Ioi b) := (integrableOn_Ioi_rpow_of_lt (by norm_num) hb).const_mul _
    have hn : ∀ᵐ t ∂volume.restrict (Ioi b), 0 ≤ f t := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have := hb.trans ht
      exact mul_nonneg (by positivity) (Real.rpow_nonneg this.le _)
    calc
      _ = ∫⁻ t in Ioi b, ENNReal.ofReal (f t) := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        dsimp only
        have hp := hb.trans ht
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le), profile, w_right hb hp ht.le]
        congr 1
        dsimp [f]
        rw [Real.rpow_neg hp.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        field_simp
      _ = ENNReal.ofReal (∫ t in Ioi b, f t) := (ofReal_integral_eq_lintegral_ofReal hi hn).symm
      _ = _ := by
        rw [show f = fun t => (b / 2) * t ^ (-2 : ℝ) from rfl, integral_const_mul,
          integral_Ioi_rpow_of_lt (by norm_num) hb]
        congr 1
        norm_num
        rw [Real.rpow_neg hb.le, Real.rpow_one]
        field_simp
  simp only [Pi.mul_apply]
  rw [h1, h2, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private theorem profile_integrable {b : ℝ} (hb : 0 < b) : Integrable (profile b) logMeasure := by
  refine ⟨(profile_measurable b).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (log_ae_pos.mono fun _ ht => (profile_pos hb ht).le),
    profile_lintegral hb]
  exact ENNReal.one_lt_top

private theorem profile_integral {b : ℝ} (hb : 0 < b) : ∫ t, profile b t ∂logMeasure = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (log_ae_pos.mono fun _ ht => (profile_pos hb ht).le)
    (profile_measurable b).aestronglyMeasurable, profile_lintegral hb, ENNReal.toReal_one]

private structure Mode {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (H : A → ℝ≥0∞) (b : ℝ) where
  e : A
  l : A →L[ℝ] ℝ
  norm_e : ‖e‖ = 1
  l_e : l e = 1
  norm_l (x : A) : |l x| ≤ ‖x‖
  lower (x : A) : ENNReal.ofReal ((l x)^2 / b^2) ≤ H x
  upper (a : ℝ) : H (a • e) ≤ ENNReal.ofReal (a^2 / b^2)

private theorem inv_w {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (x : ℝ) :
    max (x^2 / t) (t * (x^2 / b^2)) = x^2 / w b t := by
  rcases le_or_gt t b with h | h
  · rw [w_left hb ht h, max_eq_left]
    apply (le_div_iff₀ ht).2
    have hh : t^2 ≤ b^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht.le hb.le)]
    have hmul := mul_le_mul_of_nonneg_right hh (sq_nonneg x)
    calc
      t * (x^2 / b^2) * t = (t^2*x^2) / b^2 := by ring
      _ ≤ x^2 := (div_le_iff₀ (sq_pos_of_pos hb)).2 (by simpa [mul_comm] using hmul)
  · rw [w_right hb ht h.le]
    have he : x^2 / (b^2 / t) = t * (x^2 / b^2) := by field_simp
    rw [he, max_eq_right]
    apply (div_le_iff₀ ht).2
    have hh : b^2 ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h.le) (add_nonneg ht.le hb.le)]
    have hmul := mul_le_mul_of_nonneg_right hh (sq_nonneg x)
    calc
      x^2 ≤ (t^2*x^2) / b^2 := (le_div_iff₀ (sq_pos_of_pos hb)).2 (by simpa [mul_comm] using hmul)
      _ = t * (x^2 / b^2) * t := by ring

private theorem scalar_profile_cost {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    max ((profile b t)^2 / t) (t * ((profile b t)^2 / b^2)) =
      profile b t * (1 / (2*b)) := by
  rw [inv_w hb ht, profile]
  field_simp [(w_pos hb ht).ne']

private theorem scalar_lower {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] {H : A → ℝ≥0∞} {b : ℝ} (hb : 0 < b) (m : Mode H b) :
    ENNReal.ofReal (1 / (2*b)) ≤ jEnergy H m.e := by
  unfold jEnergy
  refine le_iInf fun v => le_iInf fun hv => le_iInf fun _ => le_iInf fun hI => ?_
  let f : ℝ → ℝ := fun t => m.l (v t)
  have hf : Integrable f logMeasure := m.l.integrable_comp hv
  have hIf : ∫ t, f t ∂logMeasure = 1 := by
    unfold f
    rw [m.l.integral_comp_comm hv, hI, m.l_e]
  have habs : 1 ≤ ∫ t, |f t| ∂logMeasure := by
    simpa [hIf, Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := logMeasure) f)
  have hbound : ∀ᵐ t ∂logMeasure,
      ENNReal.ofReal |f t| ≤ ENNReal.ofReal (profile b t * (1/2)) +
        ENNReal.ofReal b * jIntegrand H t (v t) := by
    filter_upwards [log_ae_pos] with t ht
    have hp := profile_pos hb ht
    have hw := w_pos hb ht
    have hj : ENNReal.ofReal ((f t)^2 / w b t) ≤ jIntegrand H t (v t) := by
      rw [← inv_w hb ht, ENNReal.ofReal_max]
      unfold jIntegrand
      apply max_le_max
      · rw [← sq_abs (f t), ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_pow (abs_nonneg (f t))]
        exact ENNReal.div_le_div_right (pow_le_pow_left' (ENNReal.ofReal_le_ofReal (m.norm_l (v t))) 2) _
      · rw [ENNReal.ofReal_mul ht.le]
        exact mul_le_mul' le_rfl (m.lower (v t))
    calc
      _ ≤ ENNReal.ofReal (profile b t * (1/2) + b * ((f t)^2 / w b t)) := by
        apply ENNReal.ofReal_le_ofReal
        have hsq := sq_nonneg (|f t| - profile b t)
        have hw' : w b t = 2*b*profile b t := by
          unfold profile
          field_simp
        rw [← sq_abs (f t), hw']
        rw [show b * (|f t|^2 / (2*b*profile b t)) = |f t|^2 / (2*profile b t) by
          field_simp [hp.ne', hb.ne']]
        rw [← sub_le_iff_le_add']
        apply (le_div_iff₀ (by positivity : 0 < 2*profile b t)).2
        nlinarith
      _ = ENNReal.ofReal (profile b t * (1/2)) +
          ENNReal.ofReal b * ENNReal.ofReal ((f t)^2 / w b t) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hb.le]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul' le_rfl hj)
  have hm : Measurable (fun t => ENNReal.ofReal (profile b t * (1 / 2))) :=
    ((profile_measurable b).mul_const _).ennreal_ofReal
  have hhalf : (∫⁻ t, ENNReal.ofReal (profile b t * (1 / 2)) ∂logMeasure) =
      ENNReal.ofReal (1/2) := by
    have he : ∀ᵐ t ∂logMeasure, ENNReal.ofReal (profile b t * (1 / 2)) =
        ENNReal.ofReal (profile b t) * ENNReal.ofReal (1/2) :=
      log_ae_pos.mono fun _ ht => ENNReal.ofReal_mul (profile_pos hb ht).le
    rw [lintegral_congr_ae he, lintegral_mul_const _ (profile_measurable b).ennreal_ofReal,
      profile_lintegral hb, one_mul]
  have h : ENNReal.ofReal (1/2) + ENNReal.ofReal (1/2) ≤ ENNReal.ofReal (1/2) +
      ENNReal.ofReal b * ∫⁻ t, jIntegrand H t (v t) ∂logMeasure := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1/2 + 1/2 : ℝ) = 1 by norm_num,
      ← hhalf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left hm]
    refine le_trans (ENNReal.ofReal_le_ofReal habs) ?_
    rw [ofReal_integral_eq_lintegral_ofReal
      (by simpa [Real.norm_eq_abs] using hf.norm) (Eventually.of_forall fun _ => abs_nonneg _)]
    exact lintegral_mono_ae hbound
  have he : ENNReal.ofReal b * ENNReal.ofReal (1 / (2*b)) = ENNReal.ofReal (1/2) := by
    rw [← ENNReal.ofReal_mul hb.le]
    congr 1
    field_simp
  have hh := ENNReal.le_of_add_le_add_left ENNReal.ofReal_ne_top h
  rw [← he] at hh
  exact (ENNReal.mul_le_mul_iff_right ((ENNReal.ofReal_pos.mpr hb).ne') ENNReal.ofReal_ne_top).1 hh

private def pairedEnergy {A : Type*} (H : A → ℝ≥0∞) (x : WithLp 2 (A × A)) : ℝ≥0∞ :=
  H x.ofLp.1 + H x.ofLp.2

private theorem log_Ioo_pos {a b : ℝ} (ha : 0 < a) (hab : a < b) : logMeasure (Ioo a b) ≠ 0 := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal t⁻¹) := measurable_id.inv.ennreal_ofReal
  unfold logMeasure
  rw [withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr (show Ioo a b ⊆ Ioi (0 : ℝ) from fun _ ht => ha.trans ht.1)]
  apply ne_of_gt
  refine (lintegral_pos_iff_support hm).2 ?_
  have hs : Ioo a b ⊆ Function.support (fun t : ℝ => ENNReal.ofReal t⁻¹) :=
    fun t ht => (ENNReal.ofReal_pos.mpr (inv_pos.mpr (ha.trans ht.1))).ne'
  calc
    0 < (volume : Measure ℝ).restrict (Ioo a b) (Ioo a b) := by
      rw [Measure.restrict_apply_self, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    _ ≤ _ := measure_mono hs

private theorem pair_cost {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {H : A → ℝ≥0∞} {b₀ b₁ : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (m₀ : Mode H b₀) (m₁ : Mode H b₁) {t : ℝ} (ht : 0 < t) :
    let a := profile b₀ t
    let b := profile b₁ t
    jIntegrand (pairedEnergy H) t (WithLp.toLp 2 (a • m₀.e, b • m₁.e)) ≤
      ENNReal.ofReal (max ((a^2+b^2)/t) (t*(a^2/b₀^2+b^2/b₁^2))) := by
  dsimp only
  rw [ENNReal.ofReal_max]
  apply max_le_max
  · rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos ht]
    apply ENNReal.ofReal_le_ofReal
    rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity)]
    simp [norm_smul, m₀.norm_e, m₁.norm_e, Real.norm_eq_abs]
  · rw [ENNReal.ofReal_mul ht.le, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact mul_le_mul' le_rfl (add_le_add (m₀.upper _) (m₁.upper _))

private theorem joint_bound {b₀ b₁ t : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁) (ht : 0 < t) :
    let a := profile b₀ t
    let b := profile b₁ t
    max ((a^2+b^2)/t) (t*(a^2/b₀^2+b^2/b₁^2)) ≤ a*(1/(2*b₀))+b*(1/(2*b₁)) := by
  dsimp only
  rw [← scalar_profile_cost hb₀ ht, ← scalar_profile_cost hb₁ ht, add_div, mul_add]
  apply max_le
  · exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact add_le_add (le_max_right _ _) (le_max_right _ _)

private theorem joint_strict {b₀ b₁ t : ℝ} (hb₀ : 0 < b₀) (hb₁ : 0 < b₁)
    (ht : t ∈ Ioo b₁ b₀) :
    let a := profile b₀ t
    let b := profile b₁ t
    max ((a^2+b^2)/t) (t*(a^2/b₀^2+b^2/b₁^2)) < a*(1/(2*b₀))+b*(1/(2*b₁)) := by
  have hp := hb₁.trans ht.1
  dsimp only
  rw [← scalar_profile_cost hb₀ hp, ← scalar_profile_cost hb₁ hp, add_div, mul_add]
  have hdir {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (hlt : t < c) :
      t * (x^2 / c^2) < x^2 / t := by
    apply (lt_div_iff₀ hp).2
    rw [show t * (x^2/c^2)*t = t^2*x^2/c^2 by ring, div_lt_iff₀ (sq_pos_of_pos hc)]
    rw [mul_comm (x^2) (c^2)]
    apply mul_lt_mul_of_pos_right _ (sq_pos_of_pos hx)
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hp hc)]
  have hrev {c x : ℝ} (hc : 0 < c) (hx : 0 < x) (hlt : c < t) :
      x^2 / t < t * (x^2 / c^2) := by
    apply (div_lt_iff₀ hp).2
    rw [show t * (x^2/c^2)*t = t^2*x^2/c^2 by ring, lt_div_iff₀ (sq_pos_of_pos hc)]
    rw [mul_comm (x^2) (c^2)]
    apply mul_lt_mul_of_pos_right _ (sq_pos_of_pos hx)
    nlinarith [mul_pos (sub_pos.mpr hlt) (add_pos hp hc)]
  apply max_lt
  · exact add_lt_add_of_le_of_lt (le_max_left _ _)
      ((hrev hb₁ (profile_pos hb₁ hp) ht.1).trans_le (le_max_right _ _))
  · exact add_lt_add_of_lt_of_le
      ((hdir hb₀ (profile_pos hb₀ hp) ht.2).trans_le (le_max_left _ _)) (le_max_right _ _)

private theorem paired_profile_measure {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {H : A → ℝ≥0∞} {b₀ b₁ : ℝ} (m₀ : Mode H b₀) (m₁ : Mode H b₁) :
    aeStronglyMeasurableHOne (pairedEnergy H) (fun t =>
      WithLp.toLp 2 (profile b₀ t • m₀.e, profile b₁ t • m₁.e)) := by
  let h₀ := (profile_measurable b₀).stronglyMeasurable
  let h₁ := (profile_measurable b₁).stronglyMeasurable
  let F : ℝ × ℝ → WithLp 2 (A × A) := fun p => WithLp.toLp 2 (p.1 • m₀.e, p.2 • m₁.e)
  have hb (p : ℝ × ℝ) : pairedEnergy H (F p) ≤
      ENNReal.ofReal (p.1^2/b₀^2) + ENNReal.ofReal (p.2^2/b₁^2) :=
    add_le_add (m₀.upper _) (m₁.upper _)
  have hfin (p : ℝ × ℝ) : pairedEnergy H (F p) < ⊤ :=
    (hb p).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  refine ⟨fun k => ((h₀.approx k).pair (h₁.approx k)).map F, ?_, ?_⟩
  · intro k t
    exact hfin _
  · apply Eventually.of_forall
    intro t
    refine ⟨hfin (profile b₀ t, profile b₁ t), ?_⟩
    have ha := (h₀.tendsto_approx t).sub tendsto_const_nhds (b := profile b₀ t)
    have hc := (h₁.tendsto_approx t).sub tendsto_const_nhds (b := profile b₁ t)
    rw [sub_self] at ha hc
    have hlim₀ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((ha.pow 2).div_const (b₀^2))
    have hlim₁ := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hc.pow 2).div_const (b₁^2))
    have hlim := hlim₀.add hlim₁
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, ENNReal.ofReal_zero, zero_add] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le) ?_
    intro k
    simpa only [Function.comp_apply, pairedEnergy, SimpleFunc.coe_map, SimpleFunc.pair_apply, F,
      WithLp.ofLp_sub, WithLp.ofLp_toLp, Prod.fst_sub, Prod.snd_sub, ← sub_smul] using
      hb (h₀.approx k t - profile b₀ t, h₁.approx k t - profile b₁ t)

private theorem different_modes {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [CompleteSpace A] {H : A → ℝ≥0∞} {b₀ b₁ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ < b₀)
    (m₀ : Mode H b₀) (m₁ : Mode H b₁) :
    ∃ u : WithLp 2 (A × A), jEnergy (pairedEnergy H) u < ⊤ ∧
      jEnergy (pairedEnergy H) u < jEnergy H u.ofLp.1 + jEnergy H u.ofLp.2 := by
  have hb₀ := hb₁.trans hb
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ A A
  let u := WithLp.toLp 2 (m₀.e, m₁.e)
  let v : ℝ → WithLp 2 (A × A) :=
    fun t => WithLp.toLp 2 (profile b₀ t • m₀.e, profile b₁ t • m₁.e)
  have hi₀ : Integrable (fun t => profile b₀ t • m₀.e) logMeasure :=
    (profile_integrable hb₀).smul_const _
  have hi₁ : Integrable (fun t => profile b₁ t • m₁.e) logMeasure :=
    (profile_integrable hb₁).smul_const _
  have hv : Integrable v logMeasure := P.symm.toContinuousLinearMap.integrable_comp (hi₀.prodMk hi₁)
  have hIv : ∫ t, v t ∂logMeasure = u := by
    change (∫ t, P.symm (profile b₀ t • m₀.e, profile b₁ t • m₁.e) ∂logMeasure) = u
    rw [P.symm.integral_comp_comm, integral_pair hi₀ hi₁, integral_smul_const, integral_smul_const,
      profile_integral hb₀, profile_integral hb₁, one_smul, one_smul]
    rfl
  let cost : ℝ → ℝ≥0∞ := fun t => jIntegrand (pairedEnergy H) t (v t)
  let total : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (profile b₀ t * (1/(2*b₀))) + ENNReal.ofReal (profile b₁ t * (1/(2*b₁)))
  have htmeas (b : ℝ) : Measurable (fun t => ENNReal.ofReal (profile b t * (1/(2*b)))) :=
    ((profile_measurable b).mul_const _).ennreal_ofReal
  have htot : (∫⁻ t, total t ∂logMeasure) =
      ENNReal.ofReal (1/(2*b₀)) + ENNReal.ofReal (1/(2*b₁)) := by
    have Htot {b : ℝ} (hp : 0 < b) :
        (∫⁻ t, ENNReal.ofReal (profile b t * (1/(2*b))) ∂logMeasure) =
          ENNReal.ofReal (1/(2*b)) := by
      have he : ∀ᵐ t ∂logMeasure, ENNReal.ofReal (profile b t * (1/(2*b))) =
          ENNReal.ofReal (profile b t) * ENNReal.ofReal (1/(2*b)) :=
        log_ae_pos.mono fun _ ht => ENNReal.ofReal_mul (profile_pos hp ht).le
      rw [lintegral_congr_ae he, lintegral_mul_const _ (profile_measurable b).ennreal_ofReal,
        profile_lintegral hp, one_mul]
    exact (lintegral_add_left (htmeas b₀) _).trans (congrArg₂ (· + ·) (Htot hb₀) (Htot hb₁))
  have htfin : (∫⁻ t, total t ∂logMeasure) < ⊤ := by
    rw [htot]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩
  have hbound : cost ≤ᵐ[logMeasure] total := by
    filter_upwards [log_ae_pos] with t ht
    have h₀ := (profile_pos hb₀ ht).le
    have h₁ := (profile_pos hb₁ ht).le
    unfold total
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (pair_cost hb₀ hb₁ m₀ m₁ ht).trans (ENNReal.ofReal_le_ofReal (joint_bound hb₀ hb₁ ht))
  have hgap : (∫⁻ t, cost t ∂logMeasure) < ∫⁻ t, total t ∂logMeasure := by
    apply lintegral_strict_mono_of_ae_le_of_ae_lt_on
      ((htmeas b₀).add (htmeas b₁)).aemeasurable
      ((lintegral_mono_ae hbound).trans_lt htfin).ne hbound (log_Ioo_pos hb₁ hb)
    apply Eventually.of_forall
    intro t ht
    have hp := hb₁.trans ht.1
    have h₀ := (profile_pos hb₀ hp).le
    have h₁ := (profile_pos hb₁ hp).le
    change cost t < ENNReal.ofReal (profile b₀ t * (1/(2*b₀))) +
      ENNReal.ofReal (profile b₁ t * (1/(2*b₁)))
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact (pair_cost hb₀ hb₁ m₀ m₁ hp).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (add_pos (mul_pos (profile_pos hb₀ hp) (by positivity))
        (mul_pos (profile_pos hb₁ hp) (by positivity)))).2 (joint_strict hb₀ hb₁ ht))
  have hj : jEnergy (pairedEnergy H) u ≤ ∫⁻ t, cost t ∂logMeasure :=
    iInf_le_of_le v (iInf_le_of_le hv (iInf_le_of_le (paired_profile_measure m₀ m₁) (iInf_le _ hIv)))
  refine ⟨u, hj.trans_lt (hgap.trans htfin), hj.trans_lt (hgap.trans_le ?_)⟩
  rw [htot]
  exact add_le_add (scalar_lower hb₀ m₀) (scalar_lower hb₁ m₁)

/- Pass the coefficient bounds through the smooth approximation in hOneEnergy. -/

private abbrev FlatLp := SquareIntegrable (flatMetric : Metric 1 C.{u})

private theorem flat_hOne_lower (b : ℝ) (l : FlatLp.{u} →L[ℝ] ℝ)
    (hs : ∀ (f : C.{u} → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f),
      ENNReal.ofReal ((l ((smooth_memLp hf).toLp f))^2/b^2) ≤ smoothEnergy flatMetric f) :
    ∀ x : FlatLp.{u}, ENNReal.ofReal ((l x)^2/b^2) ≤ hOneEnergy flatMetric x := by
  intro x
  unfold hOneEnergy
  refine le_iInf fun f => le_iInf fun hf => le_iInf fun ht => le_iInf fun _ => ?_
  have hlim : Tendsto (fun k => ENNReal.ofReal ((l ((hf k).2.toLp (f k)))^2/b^2))
      atTop (𝓝 (ENNReal.ofReal ((l x)^2/b^2))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((((l.continuous.continuousAt (x := x)).tendsto.comp ht).pow 2).div_const _)
  rw [← hlim.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall fun k => hs (f k) (hf k).1)

private theorem flat_hOne_upper {f : C.{u} → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f) :
    hOneEnergy flatMetric ((smooth_memLp hf).toLp f) ≤ smoothEnergy flatMetric f := by
  have hz : smoothEnergy (flatMetric : Metric 1 C.{u}) (fun _ => 0) = 0 := by
    rw [flat_smoothEnergy contMDiff_const]
    have he : pull (fun _ : C.{u} => (0 : ℝ)) = fun _ => 0 := rfl
    simp [he]
  unfold hOneEnergy
  refine iInf_le_of_le (fun _ => f)
    (iInf_le_of_le (fun _ => ⟨hf, smooth_memLp hf⟩)
      (iInf_le_of_le tendsto_const_nhds (iInf_le_of_le ?_ ?_)))
  · intro ε hε
    refine ⟨0, fun i j _ _ => ?_⟩
    simp only [sub_self, hz]
    exact ENNReal.ofReal_pos.mpr hε
  · rw [liminf_const]

private theorem flat_smooth_smul {s : C.{u} → ℝ}
    (hs : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) s)
    (b : ℝ) (hn : (∫ t in (0 : ℝ)..period, (pull s t)^2) = 1)
    (hd : (∫ t in (0 : ℝ)..period, (deriv (pull s) t)^2) = 1/b^2-1)
    (a : ℝ) :
    smoothEnergy flatMetric (a • s) = ENNReal.ofReal (a^2/b^2) := by
  have hs' : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) (a • s) := contMDiff_const.mul hs
  rw [flat_smoothEnergy hs']
  have he : pull (a • s) = fun t => a * pull s t := rfl
  simp only [he, deriv_const_mul_field, mul_pow, ← mul_add]
  rw [intervalIntegral.integral_const_mul, pull_energy_add hs, hn, hd]
  congr 1
  ring

private def mode_from_smooth {s : C.{u} → ℝ}
    (hs : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) s)
    (b : ℝ) (hn : (∫ t in (0 : ℝ)..period, (pull s t)^2) = 1)
    (hd : (∫ t in (0 : ℝ)..period, (deriv (pull s) t)^2) = 1/b^2-1)
    (hl : ∀ (f : C.{u} → ℝ), ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) f →
      (∫ t in (0 : ℝ)..period, pull f t * pull s t)^2 / b^2 ≤
        ∫ t in (0 : ℝ)..period, (pull f t)^2+(deriv (pull f) t)^2) :
    Mode (hOneEnergy flatMetric) b := by
  let e := (smooth_memLp hs).toLp s
  let l : FlatLp.{u} →L[ℝ] ℝ := innerSL ℝ e
  have he : ⟪e, e⟫_ℝ = 1 := by simpa only [e, flat_inner, ← pow_two] using hn
  have hnorm : ‖e‖ = 1 := by
    have hsq : ‖e‖^2 = 1 := (real_inner_self_eq_norm_sq e).symm.trans he
    nlinarith [norm_nonneg e]
  refine ⟨e, l, hnorm, he, ?_, ?_, ?_⟩
  · intro x
    simpa only [l, innerSL_apply_apply, hnorm, one_mul] using abs_real_inner_le_norm e x
  · apply flat_hOne_lower
    intro f hf
    rw [flat_smoothEnergy hf]
    apply ENNReal.ofReal_le_ofReal
    rw [show l ((smooth_memLp hf).toLp f) = ⟪e, (smooth_memLp hf).toLp f⟫_ℝ from rfl,
      real_inner_comm, flat_inner]
    exact hl f hf
  · intro a
    have hs' : ContMDiff I 𝓘(ℝ, ℝ) (∞ : ℕ∞ω) (a • s) := contMDiff_const.mul hs
    have ha : (smooth_memLp hs').toLp (a • s) = a • e := MemLp.toLp_const_smul a (smooth_memLp hs)
    rw [← ha, ← flat_smooth_smul hs b hn hd a]
    exact flat_hOne_upper hs'

private def constant_mode : Mode (hOneEnergy (flatMetric : Metric 1 C.{u})) 1 := by
  apply mode_from_smooth smooth_constant 1 integral_constant_sq
  · change (∫ t in (0 : ℝ)..period, (deriv (fun _ : ℝ => 1 / Real.sqrt period) t)^2) = _
    simp
  · intro f hf
    have hc := pull_smooth hf
    simp only [one_pow, div_one]
    rw [pull_energy_add hf]
    exact (interval_sq_ge hc.continuous (pull_smooth smooth_constant).continuous integral_constant_sq)
      |>.trans (le_add_of_nonneg_right (intervalIntegral.integral_nonneg
        (Fact.out (p := 0 < period)).le fun _ _ => sq_nonneg _))

private theorem cosine_crossover_sq : ((Real.sqrt 2)⁻¹ : ℝ)^2 = 1/2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private def cosine_mode :
    Mode (hOneEnergy (flatMetric : Metric 1 C.{u})) (Real.sqrt 2)⁻¹ := by
  apply mode_from_smooth smooth_cosine _ integral_cosine_sq
  · rw [cosine_crossover_sq]
    norm_num
    have he (t : ℝ) : deriv (pull (flatCosine : C.{u} → ℝ)) t = -sineNorm t := by
      rw [pull_cosine, deriv_const_mul_field, Real.deriv_cos, sineNorm, mul_neg]
    simpa only [he, neg_sq] using integral_sine_sq
  · intro f hf
    have hc := pull_smooth hf
    have h₀ := interval_sq_ge hc.continuous (pull_smooth smooth_cosine).continuous integral_cosine_sq
    have h₁ := interval_sq_ge (hc.continuous_deriv (by norm_num))
      (continuous_const.mul Real.continuous_sin : Continuous sineNorm) integral_sine_sq
    rw [cosine_parts hf, neg_sq] at h₀ ⊢
    rw [cosine_crossover_sq, pull_energy_add hf]
    change (∫ t in (0 : ℝ)..period, deriv (pull f) t * sineNorm t)^2 ≤ _ at h₁
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211693.main) := by
  intro h
  have h₂ : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h₁ : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hflat := @h 1 C _ _ _ _ _ _ _ _ flatMetric
  obtain ⟨u, hfin, hlt⟩ := different_modes (inv_pos.mpr h₂) (inv_lt_one_of_one_lt₀ h₁)
    constant_mode cosine_mode
  exact hlt.ne (hflat u hfin)
