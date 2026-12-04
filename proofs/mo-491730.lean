import OMAStatements.S_mo_491730

/- Crux. Identify the Euclidean plane E real-linearly and isometrically with ℂ.
Let b be the smooth bump centered at 0 with inner radius 1/4 and outer
radius 1/2. Give E the metric whose value at z is the Euclidean inner
product divided by ‖z‖² + b(‖z‖²). For every pair of affinely parametrized
geodesics z, w on [0,1], if for all t ∈ [0,1] we have ‖z(t)‖² > 1/2,
‖w(t)‖² > 1/2, and z(t) / w(t) ∈ Complex.slitPlane, then there exist
A, B ∈ ℂ such that for every t ∈ [0,1],
Complex.log (z(t) / w(t)) = A + (t : ℂ) * B. -/

open OMA.S_mo_491730 Set Manifold Filter
open scoped ContDiff ENNReal Topology RealInnerProductSpace ComplexConjugate

namespace CollarCounterexample

noncomputable section

private abbrev Plane := Model 2

private def toComplex : Plane ≃ₗᵢ[ℝ] ℂ :=
  (Complex.isometryOfOrthonormal (EuclideanSpace.basisFun (Fin 2) ℝ)).symm

private def radiusSq (x : Plane) : ℝ := ‖x‖ ^ 2

private def bump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def denom (x : Plane) : ℝ := radiusSq x + bump (radiusSq x)

private lemma denom_pos (x : Plane) : 0 < denom x := by
  by_cases hx : x = 0
  · subst x
    have h : bump (0 : ℝ) = 1 := bump.one_of_mem_closedBall (by
      simp [bump])
    simp [denom, radiusSq, h]
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hx) _) bump.nonneg

private def scale (x : Plane) : ℝ := (denom x)⁻¹

private lemma scale_contDiff : ContDiff ℝ ∞ scale := by
  have h : ContDiff ℝ ∞ radiusSq := contDiff_norm_sq ℝ
  exact (h.add (bump.contDiff.comp h)).inv (fun x => (denom_pos x).ne')

private def baseInner : Plane →L[ℝ] Plane →L[ℝ] ℝ := innerSL ℝ

private lemma metricCLM_contDiff : ContDiff ℝ ∞ (fun y : Plane => scale y • baseInner) := by
  let L : ℝ →L[ℝ] Plane →L[ℝ] Plane →L[ℝ] ℝ :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight baseInner
  change ContDiff ℝ ∞ (L ∘ scale)
  exact (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := ℝ)
    (F := Plane →L[ℝ] Plane →L[ℝ] ℝ) L).comp scale_contDiff

private def metric : SmoothMetric 2 Plane where
  inner x := scale x • baseInner
  symm x v w := by
    change scale x * (@inner ℝ Plane _ v w) = scale x * (@inner ℝ Plane _ w v)
    exact congrArg (fun z : ℝ => scale x * z) (real_inner_comm (F := Plane) w v)
  pos x v hv := by
    change 0 < scale x * (@inner ℝ Plane _ v v)
    exact mul_pos (inv_pos.mpr (denom_pos x)) (real_inner_self_pos.mpr (show (v : Plane) ≠ 0 from hv))
  isVonNBounded x := by
    change Bornology.IsVonNBounded ℝ {v : Plane | scale x * ⟪v, v⟫ < 1}
    refine (NormedSpace.isVonNBounded_ball ℝ Plane (Real.sqrt (denom x))).subset ?_
    intro v hv
    change scale x * ⟪v, v⟫ < 1 at hv
    rw [real_inner_self_eq_norm_sq, scale, inv_mul_lt_iff₀ (denom_pos x), mul_one] at hv
    rw [Metric.mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
    exact hv
  contMDiff := by
    intro x
    apply (Bundle.contMDiffAt_section x).2
    apply metricCLM_contDiff.contMDiff.contMDiffAt.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    ext v w
    simp only [hom_trivializationAt_apply]
    have hy : y ∈ (trivializationAt Plane (TangentSpace (𝓘(ℝ, Plane))) x).baseSet := by
      change y ∈ (chartAt Plane x).source
      simp [chartAt_self_eq]
    have hf := inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : Plane => ℝ)
      (ϕ := scale y • baseInner) (v := v) (w := w) hy hy
      (mem_univ y)
    refine hf.trans ?_
    have hs (z : Plane) :
        ((trivializationAt Plane (TangentSpace (𝓘(ℝ, Plane))) x).symm y z : Plane) = z := by
      have hh := (Bundle.Trivialization.symmL_apply (R := ℝ) _ hy z).symm
      exact hh.trans (congrArg (fun L : Plane →L[ℝ] Plane => L z)
        (TangentBundle.symmL_model_space x y))
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    change (scale y • baseInner)
      ((trivializationAt Plane (TangentSpace (𝓘(ℝ, Plane))) x).symm y v)
      ((trivializationAt Plane (TangentSpace (𝓘(ℝ, Plane))) x).symm y w) = _
    exact congrArg₂ (fun v w : Plane => (scale y • baseInner) v w) (hs v) (hs w)

private lemma scale_eq {x : Plane} (hx : 1 / 2 < radiusSq x) :
    scale x = (radiusSq x)⁻¹ := by
  have h : bump (radiusSq x) = 0 := bump.zero_of_le_dist (by
    simpa [bump, Real.dist_eq, abs_of_nonneg (le_trans (by norm_num) hx.le)] using hx.le)
  simp [scale, denom, h]

private lemma coordinate_metric (p x v w : Plane) :
    coordinateMetric metric p x v w = scale x * ⟪v, w⟫ := by
  have hchart : (⇑(extChartAt (𝓘(ℝ, Plane)) p).symm : Plane → Plane) = id := by
    rw [extChartAt_model_space_eq_id]
    rfl
  unfold coordinateMetric
  simp only [hchart, mfderiv_eq_fderiv, fderiv_id]
  rfl

private lemma coordinate_deriv {x : Plane} (hx : 1 / 2 < radiusSq x) (p v w u : Plane) :
    fderiv ℝ (fun y => coordinateMetric metric p y v w) x u =
      -(radiusSq x ^ 2)⁻¹ * (2 * ⟪x, u⟫) * ⟪v, w⟫ := by
  have hpos : 0 < radiusSq x := lt_trans (by norm_num) hx
  have hR : HasFDerivAt radiusSq (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hi := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hR
  have heq : (fun y => coordinateMetric metric p y v w) =ᶠ[𝓝 x]
      fun y => (radiusSq y)⁻¹ * ⟪v, w⟫ := by
    have hopen : IsOpen {y : Plane | 1 / 2 < radiusSq y} :=
      isOpen_lt continuous_const ((continuous_norm.pow 2 : Continuous radiusSq))
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [coordinate_metric, scale_eq hy]
  rw [((hi.mul_const ⟪v, w⟫).congr_of_eventuallyEq heq).fderiv]
  simp [mul_assoc]
  ring

private lemma coordinate_accel {x : Plane} (hx : 1 / 2 < radiusSq x) (v : Plane) :
    radiusSq x • toComplex.symm (toComplex v ^ 2 / toComplex x) =
      (2 * ⟪x, v⟫) • v - radiusSq v • x := by
  have hn : radiusSq x ≠ 0 := ne_of_gt (lt_trans (by norm_num) hx)
  apply toComplex.injective
  simp only [map_smul, map_sub, LinearIsometryEquiv.apply_symm_apply]
  rw [← toComplex.inner_map_map]
  rw [show radiusSq v = Complex.normSq (toComplex v) by
    simp [radiusSq, Complex.normSq_eq_norm_sq]]
  rw [div_eq_mul_inv, Complex.inv_def]
  have hR : ((Complex.normSq (toComplex x) : ℝ) : ℂ) = (radiusSq x : ℂ) := by
    simp [radiusSq, Complex.normSq_eq_norm_sq]
  rw [Complex.ofReal_inv, hR]
  simp only [Complex.real_smul]
  rw [show (radiusSq x : ℂ) * (toComplex v ^ 2 * (conj (toComplex x) *
      (radiusSq x : ℂ)⁻¹)) = toComplex v ^ 2 * conj (toComplex x) by
    have hnc : (radiusSq x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    field_simp [hnc]]
  rw [Complex.inner]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.normSq_apply, pow_two] <;> ring

-- In the collar the Euler–Lagrange equation becomes z″ = (z′)² / z.
private lemma equation_iff (p x v a : Plane) (hx : 1 / 2 < radiusSq x) :
    (∀ w : Plane,
      coordinateMetric metric p x a w +
          fderiv ℝ (fun y => coordinateMetric metric p y v w) x v =
          (1 / 2 : ℝ) * fderiv ℝ (fun y => coordinateMetric metric p y v v) x w) ↔
    toComplex a = toComplex v ^ 2 / toComplex x := by
  have hR : radiusSq x ≠ 0 := ne_of_gt (lt_trans (by norm_num) hx)
  let b := toComplex.symm (toComplex v ^ 2 / toComplex x)
  have hab (w : Plane) :
      radiusSq x * ⟪a - b, w⟫ =
        radiusSq x * ⟪a, w⟫ - (2 * ⟪x, v⟫) * ⟪v, w⟫ +
          radiusSq v * ⟪x, w⟫ := by
    rw [← real_inner_smul_left, smul_sub, inner_sub_left, coordinate_accel hx v]
    simp [real_inner_smul_left, inner_sub_left]
    ring
  have heq (w : Plane) :
      (coordinateMetric metric p x a w +
          fderiv ℝ (fun y => coordinateMetric metric p y v w) x v =
          (1 / 2 : ℝ) * fderiv ℝ (fun y => coordinateMetric metric p y v v) x w) ↔
        ⟪a - b, w⟫ = 0 := by
    rw [coordinate_metric, scale_eq hx, coordinate_deriv hx, coordinate_deriv hx,
      real_inner_self_eq_norm_sq]
    constructor
    · intro h
      field_simp [hR] at h
      apply (mul_eq_zero.mp (show radiusSq x * ⟪a - b, w⟫ = 0 by
        rw [hab]
        change _ - _ + ‖v‖ ^ 2 * _ = _
        linear_combination h)).resolve_left hR
    · intro h
      have hh := hab w
      rw [h, mul_zero] at hh
      change 0 = _ - _ + ‖v‖ ^ 2 * _ at hh
      field_simp [hR]
      linear_combination -hh
  simp only [heq]
  constructor
  · intro h
    have hzero := (inner_self_eq_zero (𝕜 := ℝ)).mp (h (a - b))
    rw [sub_eq_zero.mp hzero]
    exact toComplex.apply_symm_apply _
  · intro h w
    have : a = b := toComplex.injective (h.trans (toComplex.apply_symm_apply _).symm)
    simp [this]

private lemma time_subset : Ioo (0 : ℝ) 1 ⊆ timeInterval := Ioo_subset_Icc_self

private lemma interior_contDiffAt {γ : ℝ → Plane}
    (h : ContDiffOn ℝ ∞ γ timeInterval) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ γ t :=
  (h t (time_subset ht)).contDiffAt (Icc_mem_nhds ht.1 ht.2)

private lemma deriv_toComplex {γ : ℝ → Plane} {t : ℝ}
    (h : DifferentiableAt ℝ γ t) :
    deriv (toComplex ∘ γ) t = toComplex (deriv γ t) := by
  let L := toComplex.toContinuousLinearEquiv.toContinuousLinearMap
  exact (L.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

private lemma deriv_deriv_toComplex {γ : ℝ → Plane}
    (h : ContDiffOn ℝ ∞ γ timeInterval) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv (toComplex ∘ γ)) t = toComplex (deriv (deriv γ) t) := by
  have hev : deriv (toComplex ∘ γ) =ᶠ[𝓝 t] toComplex ∘ deriv γ := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact deriv_toComplex ((interior_contDiffAt h hu).differentiableAt (by simp))
  rw [hev.deriv_eq]
  have h2 : (1 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by
    exact WithTop.coe_le_coe.mpr le_top
  exact deriv_toComplex (((interior_contDiffAt h ht).derivWithin h2).differentiableAt one_ne_zero)

private lemma geodesic_iff {γ : ℝ → Plane}
    (hs : ContDiffOn ℝ ∞ γ timeInterval)
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 < radiusSq (γ t)) :
    IsGeodesic metric γ ↔
      ∀ t ∈ Ioo (0 : ℝ) 1, deriv (deriv (toComplex ∘ γ)) t =
        deriv (toComplex ∘ γ) t ^ 2 / (toComplex ∘ γ) t := by
  unfold IsGeodesic
  rw [and_iff_right hs.contMDiffOn]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro ht
  simp only [extChartAt_self_eq, modelWithCornersSelf_coe, Function.id_comp]
  rw [deriv_deriv_toComplex hs ht,
    deriv_toComplex ((interior_contDiffAt hs ht).differentiableAt (by simp))]
  exact equation_iff _ _ _ _ (hr t ht)

private lemma nonzero_of_radius {x : Plane} (h : 1 / 2 < radiusSq x) : toComplex x ≠ 0 := by
  intro hx
  have hz : x = 0 := toComplex.injective (hx.trans (map_zero toComplex).symm)
  norm_num [hz, radiusSq] at h

private lemma const_logDeriv {γ : ℝ → Plane} (hg : IsGeodesic metric γ)
    (hr : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / 2 < radiusSq (γ t)) :
    ∃ c : ℂ, ∀ t ∈ Ioo (0 : ℝ) 1,
      deriv (toComplex ∘ γ) t / (toComplex ∘ γ) t = c := by
  let z : ℝ → ℂ := toComplex ∘ γ
  have hs := hg.1.contDiffOn
  have hz (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : z t ≠ 0 :=
    nonzero_of_radius (hr t ht)
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u => deriv z u / z u) 0 t := by
    have hzt : ContDiffAt ℝ ∞ z t :=
      toComplex.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp t
        (interior_contDiffAt hs ht)
    have h₁ := (hzt.differentiableAt (by simp)).hasDerivAt
    have h2 : (1 : ℕ∞ω) + 1 ≤ (∞ : ℕ∞ω) := by
      exact WithTop.coe_le_coe.mpr le_top
    have h₂ := ((hzt.derivWithin h2).differentiableAt one_ne_zero).hasDerivAt
    have hh := h₂.div h₁ (hz t ht)
    have hacc : deriv (deriv z) t * z t = deriv z t * deriv z t := by
      rw [← pow_two]
      exact (eq_div_iff (hz t ht)).mp ((geodesic_iff hs hr).mp hg t ht)
    change HasDerivAt (fun u => deriv z u / z u) _ t at hh
    simpa only [hacc, sub_self, zero_div] using hh
  exact isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hder t ht).deriv)

private def relativeLog (γ η : ℝ → Plane) (t : ℝ) : ℂ :=
  Complex.log (toComplex (γ t) / toComplex (η t))

private lemma affine_log {γ η : ℝ → Plane}
    (hg : IsGeodesic metric γ) (he : IsGeodesic metric η)
    (hγ : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (γ t))
    (hη : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (η t))
    (hslit : ∀ t ∈ timeInterval, toComplex (γ t) / toComplex (η t) ∈ Complex.slitPlane) :
    ∃ a b : ℂ, ∀ t ∈ timeInterval, relativeLog γ η t = a + (t : ℂ) * b := by
  obtain ⟨c, hc⟩ := const_logDeriv hg (fun t ht => hγ t (time_subset ht))
  obtain ⟨d, hd⟩ := const_logDeriv he (fun t ht => hη t (time_subset ht))
  let z : ℝ → ℂ := toComplex ∘ γ
  let w : ℝ → ℂ := toComplex ∘ η
  have hz (t : ℝ) (ht : t ∈ timeInterval) : z t ≠ 0 := nonzero_of_radius (hγ t ht)
  have hw (t : ℝ) (ht : t ∈ timeInterval) : w t ≠ 0 := nonzero_of_radius (hη t ht)
  have hder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (relativeLog γ η) (c - d) t := by
    have tg := time_subset ht
    have hzt : DifferentiableAt ℝ z t :=
      toComplex.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t
        ((interior_contDiffAt hg.1.contDiffOn ht).differentiableAt (by simp))
    have hwt : DifferentiableAt ℝ w t :=
      toComplex.toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt.comp t
        ((interior_contDiffAt he.1.contDiffOn ht).differentiableAt (by simp))
    have hh := (Complex.hasDerivAt_log (hslit t tg)).scomp t
      (hzt.hasDerivAt.div hwt.hasDerivAt (hw t tg))
    change HasDerivAt (relativeLog γ η)
      (((deriv z t * w t - z t * deriv w t) / w t ^ 2) * (z t / w t)⁻¹) t at hh
    convert hh using 1
    rw [← hc t ht, ← hd t ht]
    change deriv z t / z t - deriv w t / w t = _
    field_simp [hz t tg, hw t tg]
  let linear : ℝ → ℂ := fun t => (t : ℂ) * (c - d)
  have hl (t : ℝ) : HasDerivAt linear (c - d) t := by
    simpa [linear] using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (c - d)
  have hF (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun u => relativeLog γ η u - linear u) 0 t := by
    change HasDerivAt (relativeLog γ η - linear) 0 t
    simpa only [sub_self] using (hder t ht).sub (hl t)
  obtain ⟨a, ha⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun t ht => (hF t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hF t ht).deriv)
  refine ⟨a, c - d, fun t ht => ?_⟩
  have hcγ : ContinuousOn z timeInterval :=
    toComplex.continuous.comp_continuousOn hg.1.continuousOn
  have hcη : ContinuousOn w timeInterval :=
    toComplex.continuous.comp_continuousOn he.1.continuousOn
  have hlog : ContinuousOn (relativeLog γ η) timeInterval :=
    (hcγ.div hcη hw).clog hslit
  have hcl : t ∈ closure (Ioo (0 : ℝ) 1) := by
    rwa [closure_Ioo zero_ne_one]
  have hf : ContinuousWithinAt (fun u => relativeLog γ η u - linear u) (Ioo 0 1) t :=
    ((hlog t ht).sub (hl t).continuousAt.continuousWithinAt).mono time_subset
  have h := hf.eq_const_of_mem_closure hcl ha
  change relativeLog γ η t - linear t = a at h
  exact (sub_eq_iff_eq_add.mp h)

private lemma log_interpolate {γ η : ℝ → Plane}
    (hg : IsGeodesic metric γ) (he : IsGeodesic metric η)
    (hγ : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (γ t))
    (hη : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (η t))
    (hslit : ∀ t ∈ timeInterval, toComplex (γ t) / toComplex (η t) ∈ Complex.slitPlane)
    {r t u : ℝ} (hr : r ∈ timeInterval) (ht : t ∈ timeInterval) (hu : u ∈ timeInterval)
    (hrt : r ≠ t) :
    relativeLog γ η u =
      relativeLog γ η r + (((u - r) / (t - r) : ℝ) : ℂ) *
        (relativeLog γ η t - relativeLog γ η r) := by
  obtain ⟨a, b, h⟩ := affine_log hg he hγ hη hslit
  rw [h u hu, h r hr, h t ht, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_sub]
  have hn : (t : ℂ) - (r : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hrt (Complex.ofReal_injective h).symm)
  field_simp [hn]
  ring

private lemma zero_mem_time : (0 : ℝ) ∈ timeInterval :=
  ⟨le_rfl, zero_le_one⟩

private lemma one_mem_time : (1 : ℝ) ∈ timeInterval :=
  ⟨zero_le_one, le_rfl⟩

private def semicircle (a : ℝ) (t : ℝ) : Plane :=
  toComplex.symm (Complex.exp ((t : ℂ) * ((a : ℂ) * Complex.I)))

private lemma semicircle_complex (a t : ℝ) :
    (toComplex ∘ semicircle a) t = Complex.exp ((t : ℂ) * ((a : ℂ) * Complex.I)) :=
  toComplex.apply_symm_apply _

private lemma semicircle_radius (a t : ℝ) : radiusSq (semicircle a t) = 1 := by
  simp [radiusSq, semicircle, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private lemma semicircle_diff (a : ℝ) : ContDiff ℝ ∞ (semicircle a) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ) * ((a : ℂ) * Complex.I)) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact toComplex.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    ((Complex.contDiff_exp : ContDiff ℝ ∞ Complex.exp).comp h)

private lemma semicircle_deriv (a t : ℝ) :
    HasDerivAt (toComplex ∘ semicircle a)
      (((a : ℂ) * Complex.I) * (toComplex ∘ semicircle a) t) t := by
  let c : ℂ := (a : ℂ) * Complex.I
  have h : HasDerivAt (fun u : ℝ => (u : ℂ) * c) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const c
  have hE := (Complex.hasDerivAt_exp ((t : ℂ) * c)).scomp t h
  simpa only [Function.comp_def, semicircle, LinearIsometryEquiv.apply_symm_apply,
    smul_eq_mul] using hE

private lemma semicircle_geodesic (a : ℝ) : IsGeodesic metric (semicircle a) := by
  have hR (t : ℝ) : 1 / 2 < radiusSq (semicircle a t) := by
    rw [semicircle_radius]
    norm_num
  apply (geodesic_iff (semicircle_diff a).contDiffOn (fun t _ => hR t)).2
  intro t ht
  let z := toComplex ∘ semicircle a
  let c : ℂ := (a : ℂ) * Complex.I
  have he : deriv z = fun u => c * z u :=
    funext fun u => (semicircle_deriv a u).deriv
  have hh := (semicircle_deriv a t).const_mul c
  change HasDerivAt (fun u => c * z u) (c * (c * z t)) t at hh
  change deriv (deriv z) t = deriv z t ^ 2 / z t
  rw [he, hh.deriv]
  field_simp [nonzero_of_radius (hR t)]

private lemma good_near {S : Set ℝ} {Γ : ℝ × ℝ → Plane} {η : ℝ → Plane} {a : ℝ}
    (hΓ : ContinuousOn Γ (S ×ˢ timeInterval)) (hη : Continuous η)
    (ha : a ∈ S) (he : ∀ t ∈ timeInterval, Γ (a, t) = η t)
    (hR : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (η t)) :
    ∀ᶠ s in 𝓝[S] a, ∀ t ∈ timeInterval,
      1 / 2 < radiusSq (Γ (s, t)) ∧
        toComplex (Γ (s, t)) / toComplex (η t) ∈ Complex.slitPlane := by
  let aS : S := ⟨a, ha⟩
  rw [← eventually_nhds_subtype_iff S aS]
  let : CompactSpace timeInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  have hG : Continuous (fun p : S × timeInterval => Γ (p.1, p.2)) :=
    hΓ.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨p.1.property, p.2.property⟩)
  have hE : Continuous (fun p : S × timeInterval => toComplex (η p.2)) :=
    toComplex.continuous.comp (hη.comp (continuous_subtype_val.comp continuous_snd))
  let P (s : S) (t : timeInterval) : Prop :=
    1 / 2 < radiusSq (Γ (s, t)) ∧
      toComplex (Γ (s, t)) / toComplex (η t) ∈ Complex.slitPlane
  have hnear : ∀ᶠ s in 𝓝 aS, ∀ t ∈ (univ : Set timeInterval), P s t := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have h₁ : ∀ᶠ p : S × timeInterval in 𝓝 (aS, t),
        (1 / 2 : ℝ) < radiusSq (Γ (p.1, p.2)) := by
      have hc : Continuous (fun p : S × timeInterval => radiusSq (Γ (p.1, p.2))) :=
        (continuous_norm.pow 2 : Continuous radiusSq).comp hG
      apply ContinuousAt.eventually_lt continuousAt_const (hc.continuousAt (x := (aS, t)))
      change 1 / 2 < radiusSq (Γ (a, t))
      rw [he t t.property]
      exact hR t t.property
    have hnon := nonzero_of_radius (hR t t.property)
    have h₂ : ∀ᶠ p : S × timeInterval in 𝓝 (aS, t),
        toComplex (Γ (p.1, p.2)) / toComplex (η p.2) ∈ Complex.slitPlane := by
      have hc := ((toComplex.continuous.comp hG).continuousAt (x := (aS, t))).div
        hE.continuousAt hnon
      apply hc (Complex.isOpen_slitPlane.mem_nhds _)
      change toComplex (Γ (a, t)) / toComplex (η t) ∈ Complex.slitPlane
      rw [he t t.property, div_self hnon]
      exact Complex.one_mem_slitPlane
    exact h₁.and h₂
  exact hnear.mono fun s hs t ht => hs ⟨t, ht⟩ (mem_univ _)

-- Differentiate the interpolation identity in the variation parameter.
private lemma no_conjugate {η : ℝ → Plane} (hη : IsGeodesic metric η)
    (hc : Continuous η) (hR : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (η t)) :
    NoConjugatePairExceptEndpoints metric η := by
  rintro r hr t ht hrt ⟨ε, hε, Γ, hΓ, h0, hr0, ht0, u, hu, hne⟩
  exfalso
  have huI : u ∈ timeInterval := ⟨hr.1.trans hu.1, hu.2.trans ht.2⟩
  have hzero : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  have hnb := Ioo_mem_nhds hzero.1 hzero.2
  have hnear := good_near hΓ.1.continuousOn hc hzero h0 hR
  rw [nhdsWithin_eq_nhds.mpr hnb] at hnear
  let f (v s : ℝ) := relativeLog (fun x => Γ (s, x)) η v
  have hder (v : ℝ) (hv : v ∈ timeInterval) : HasDerivAt (f v)
      (toComplex (variationField (n := 2) Γ v) / toComplex (η v)) 0 := by
    have hslice : ContDiffOn ℝ ∞ (fun s => Γ (s, v)) (Ioo (-ε) ε) :=
      hΓ.1.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun s hs => ⟨hs, hv⟩)
    have hd : DifferentiableAt ℝ (fun s => Γ (s, v)) 0 :=
      ((hslice 0 hzero).contDiffAt hnb).differentiableAt (by simp)
    have hvd : variationField (n := 2) Γ v = deriv (fun s => Γ (s, v)) 0 := by
      change mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, Plane)) (fun s => Γ (s, v)) 0 1 = _
      rw [mfderiv_eq_fderiv]
      rfl
    let L := toComplex.toContinuousLinearEquiv.toContinuousLinearMap
    have hG := L.hasFDerivAt.comp_hasDerivAt 0 hd.hasDerivAt
    change HasDerivAt (fun s => toComplex (Γ (s, v)))
      (toComplex (deriv (fun s => Γ (s, v)) 0)) 0 at hG
    have hn := nonzero_of_radius (hR v hv)
    have hq : HasDerivAt (fun s => toComplex (Γ (s, v)) / toComplex (η v))
        (toComplex (deriv (fun s => Γ (s, v)) 0) / toComplex (η v)) 0 := by
      simpa only [div_eq_mul_inv] using hG.mul_const (toComplex (η v))⁻¹
    have hsl : toComplex (Γ (0, v)) / toComplex (η v) ∈ Complex.slitPlane := by
      rw [h0 v hv, div_self hn]
      exact Complex.one_mem_slitPlane
    have hh := (Complex.hasDerivAt_log hsl).scomp 0 hq
    change HasDerivAt (f v)
      (_ * (toComplex (Γ (0, v)) / toComplex (η v))⁻¹) 0 at hh
    rw [h0 v hv, div_self hn, inv_one, mul_one] at hh
    simpa only [hvd] using hh
  have heq : f u =ᶠ[𝓝 (0 : ℝ)]
      (fun s => f r s + (((u - r) / (t - r) : ℝ) : ℂ) * (f t s - f r s)) := by
    filter_upwards [hnear, hnb] with s hs hS
    exact log_interpolate (hΓ.2 s hS) hη (fun v hv => (hs v hv).1) hR
      (fun v hv => (hs v hv).2) hr ht huI hrt.ne
  have hrd : HasDerivAt (f r) 0 0 := by
    have hh := hder r hr
    rw [hr0] at hh
    change HasDerivAt (f r) (toComplex (0 : Plane) / toComplex (η r)) 0 at hh
    simpa only [map_zero, zero_div] using hh
  have htd : HasDerivAt (f t) 0 0 := by
    have hh := hder t ht
    rw [ht0] at hh
    change HasDerivAt (f t) (toComplex (0 : Plane) / toComplex (η t)) 0 at hh
    simpa only [map_zero, zero_div] using hh
  have hud := hrd.add ((htd.sub hrd).const_mul (((u - r) / (t - r) : ℝ) : ℂ))
  have hz : deriv (f u) 0 = 0 := by
    rw [heq.deriv_eq]
    change HasDerivAt (fun s => f r s + (((u - r) / (t - r) : ℝ) : ℂ) * (f t s - f r s))
      (0 + (((u - r) / (t - r) : ℝ) : ℂ) * (0 - 0)) 0 at hud
    simpa only [sub_self, mul_zero, add_zero] using hud.deriv
  have hz' := (hder u huI).deriv.symm.trans hz
  have hzu : toComplex (variationField (n := 2) Γ u) = 0 :=
    (div_eq_zero_iff.mp hz').resolve_right (nonzero_of_radius (hR u huI))
  exact hne (toComplex.injective (hzu.trans (map_zero toComplex).symm))

private lemma same_slice {η γ : ℝ → Plane} (hη : IsGeodesic metric η)
    (hγ : IsGeodesic metric γ) (hR : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (η t))
    (hgood : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (γ t) ∧
        toComplex (γ t) / toComplex (η t) ∈ Complex.slitPlane)
    (h0 : γ 0 = η 0) (h1 : γ 1 = η 1) :
    ∀ t ∈ timeInterval, γ t = η t := by
  intro t ht
  have ha := log_interpolate hγ hη (fun u hu => (hgood u hu).1) hR
    (fun u hu => (hgood u hu).2) zero_mem_time one_mem_time ht zero_ne_one
  have hnon (v : ℝ) (hv : v ∈ timeInterval) := nonzero_of_radius (hR v hv)
  have ha0 : relativeLog γ η 0 = 0 := by
    simp [relativeLog, h0, div_self (hnon 0 zero_mem_time)]
  have ha1 : relativeLog γ η 1 = 0 := by
    simp [relativeLog, h1, div_self (hnon 1 one_mem_time)]
  rw [ha0, ha1, sub_self, mul_zero, add_zero] at ha
  have hexp := congrArg Complex.exp ha
  rw [relativeLog, Complex.exp_log (Complex.slitPlane_ne_zero (hgood t ht).2),
    Complex.exp_zero] at hexp
  exact toComplex.injective (((div_eq_iff (hnon t ht)).mp hexp).trans (one_mul _))

-- The slices equal to the initial geodesic form a clopen subset of the parameter interval.
private lemma isolated_variation {η : ℝ → Plane} {Γ : ℝ × ℝ → Plane}
    (hη : IsGeodesic metric η) (hc : Continuous η)
    (hR : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (η t))
    (hΓ : IsGeodesicVariation metric timeInterval Γ)
    (hend : ∀ s ∈ timeInterval, Γ (s, 0) = η 0 ∧ Γ (s, 1) = η 1)
    (hstart : ∀ t ∈ timeInterval, Γ (0, t) = η t) :
    ∀ s ∈ timeInterval, ∀ t ∈ timeInterval, Γ (s, t) = η t := by
  let A : Set timeInterval := {s | ∀ t ∈ timeInterval, Γ (s, t) = η t}
  have hG := hΓ.1.continuousOn
  have hcl : IsClosed A := by
    have heq : A = ⋂ t : timeInterval, {s : timeInterval | Γ (s, t) = η t} := by
      ext s
      simp only [A, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h t => h t t.property, fun h t ht => h ⟨t, ht⟩⟩
    rw [heq]
    exact isClosed_iInter fun t => isClosed_eq
      (hG.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun s => ⟨s.property, t.property⟩)) continuous_const
  have hop : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hn := good_near hG hc s.property hs hR
    have hev := (eventually_nhds_subtype_iff timeInterval s _).2 hn
    exact hev.mono fun v hv => same_slice hη (hΓ.2 v v.property) hR hv
      (hend v v.property).1 (hend v v.property).2
  let : PreconnectedSpace timeInterval :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hne : A.Nonempty := ⟨⟨0, zero_mem_time⟩, hstart⟩
  have huniv := (isClopen_iff.mp ⟨hcl, hop⟩).resolve_left hne.ne_empty
  intro s hs
  have hmem : (⟨s, hs⟩ : timeInterval) ∈ A := by rw [huniv]; exact mem_univ _
  exact hmem

-- The pinned theorem is polymorphic in the universe of the manifold.
universe u

private abbrev LiftPlane := ULift.{u} Plane

private def down : LiftPlane.{u} ≃ₜ Plane := Homeomorph.ulift

private noncomputable instance liftChart : ChartedSpace Plane LiftPlane.{u} :=
  down.isOpenEmbedding.singletonChartedSpace

private instance liftManifold : IsManifold (𝓘(ℝ, Plane)) ∞ LiftPlane.{u} :=
  down.isOpenEmbedding.isManifold_singleton

private instance liftContractible : ContractibleSpace LiftPlane.{u} :=
  down.contractibleSpace

private lemma down_smooth : ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ, Plane)) ∞ (down : LiftPlane.{u} → Plane) :=
  contMDiff_isOpenEmbedding down.isOpenEmbedding

private lemma lift_chart_eq (x : LiftPlane.{u}) :
    chartAt Plane x = down.isOpenEmbedding.toOpenPartialHomeomorph down := rfl

private lemma lift_chart_source (x : LiftPlane.{u}) : (chartAt Plane x).source = univ := by
  rw [lift_chart_eq]
  simp

private lemma lift_ext (x : LiftPlane.{u}) : ⇑(extChartAt (𝓘(ℝ, Plane)) x) = down := rfl

private lemma downChart_symm :
    ⇑(down.isOpenEmbedding.toOpenPartialHomeomorph (down : LiftPlane.{u} → Plane)).symm = down.symm := by
  funext y
  apply down.injective
  rw [down.apply_symm_apply]
  exact down.isOpenEmbedding.toOpenPartialHomeomorph_right_inv down (down.surjective y)

private lemma lift_ext_symm (x : LiftPlane.{u}) : ⇑(extChartAt (𝓘(ℝ, Plane)) x).symm = down.symm :=
  downChart_symm

private lemma up_smooth :
    ContMDiff (𝓘(ℝ, Plane)) (𝓘(ℝ, Plane)) ∞ (down.symm : Plane → LiftPlane.{u}) := by
  have h := contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, Plane)) (n := ∞)
    (down : LiftPlane.{u} ≃ₜ Plane).isOpenEmbedding
  rw [down.surjective.range_eq, downChart_symm, contMDiffOn_univ] at h
  exact h

private lemma lift_tangent_symm (x y : LiftPlane.{u}) :
    ((trivializationAt Plane (TangentSpace (𝓘(ℝ, Plane))) x).symmL ℝ y :
      Plane →L[ℝ] Plane) = (1 : Plane →L[ℝ] Plane) := by
  have hy : y ∈ (chartAt Plane x).source := by rw [lift_chart_source]; exact mem_univ _
  rw [TangentBundle.symmL_trivializationAt_eq_core hy]
  have heq : achart Plane x = achart Plane y := Subtype.ext rfl
  rw [heq]
  apply ContinuousLinearMap.ext
  intro v
  exact (tangentBundleCore (𝓘(ℝ, Plane)) LiftPlane.{u}).coordChange_self
    (achart Plane y) y (mem_achart_source Plane y) v

private lemma lift_mfderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → LiftPlane.{u}) (t : E) :
    (mfderiv (𝓘(ℝ, E)) (𝓘(ℝ, Plane)) f t : E →L[ℝ] Plane) = fderiv ℝ (down ∘ f) t := by
  have hw : writtenInExtChartAt (𝓘(ℝ, E)) (𝓘(ℝ, Plane)) t f = down ∘ f := by
    rw [writtenInExtChartAt, lift_ext, extChartAt_model_space_eq_id]
    rfl
  have hd : MDifferentiableAt (𝓘(ℝ, E)) (𝓘(ℝ, Plane)) f t ↔
      DifferentiableAt ℝ (down ∘ f) t := by
    rw [mdifferentiableAt_iff, hw]
    simp only [extChartAt_self_eq, modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ, id_eq]
    exact ⟨And.right, fun h => ⟨down.symm.continuous.continuousAt.comp h.continuousAt, h⟩⟩
  rw [mfderiv, hd, hw]
  simp only [extChartAt_self_eq, modelWithCornersSelf_coe, range_id, fderivWithin_univ, id_eq]
  by_cases hh : DifferentiableAt ℝ (down ∘ f) t
  · erw [if_pos hh]
  · erw [if_neg hh, fderiv_zero_of_not_differentiableAt hh]
    rfl

private def liftMetric : SmoothMetric 2 LiftPlane.{u} where
  inner x := metric.inner (down x)
  symm x := metric.symm (down x)
  pos x := metric.pos (down x)
  isVonNBounded x := metric.isVonNBounded (down x)
  contMDiff := by
    intro x
    apply (Bundle.contMDiffAt_section x).2
    apply (metricCLM_contDiff.contMDiff.comp down_smooth).contMDiffAt.congr_of_eventuallyEq
    apply Filter.Eventually.of_forall
    intro y
    ext v w
    simp only [hom_trivializationAt_apply]
    have hy : y ∈ (trivializationAt Plane (TangentSpace (𝓘(ℝ, Plane))) x).baseSet := by
      change y ∈ (chartAt Plane x).source
      rw [lift_chart_source]
      exact mem_univ _
    have hf := inCoordinates_apply_eq₂ (F₃ := ℝ) (E₃ := fun _ : LiftPlane.{u} => ℝ)
      (ϕ := (metric.inner (down y) : TangentSpace (𝓘(ℝ, Plane)) y →L[ℝ]
        TangentSpace (𝓘(ℝ, Plane)) y →L[ℝ] ℝ)) (v := v) (w := w) hy hy (mem_univ y)
    refine hf.trans ?_
    have hs (z : Plane) :
        ((trivializationAt Plane (TangentSpace (𝓘(ℝ, Plane))) x).symm y z : Plane) = z := by
      have hh := (Bundle.Trivialization.symmL_apply (R := ℝ) _ hy z).symm
      exact hh.trans (congrArg (fun L : Plane →L[ℝ] Plane => L z) (lift_tangent_symm x y))
    simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.linearMapAt_trivialization,
      LinearMap.id_coe, id_eq]
    change (metric.inner (down y))
      ((trivializationAt Plane (TangentSpace (𝓘(ℝ, Plane))) x).symm y v)
      ((trivializationAt Plane (TangentSpace (𝓘(ℝ, Plane))) x).symm y w) = _
    exact congrArg₂ (fun v w : Plane => metric.inner (down y) v w) (hs v) (hs w)

private lemma lift_coordinateMetric (p : LiftPlane.{u}) (x v w : Plane) :
    coordinateMetric liftMetric p x v w = coordinateMetric metric (down p) x v w := by
  rw [coordinate_metric]
  let f : Plane → LiftPlane.{u} := (extChartAt (𝓘(ℝ, Plane)) p).symm
  have hf : down ∘ f = id := by
    rw [show f = down.symm from lift_ext_symm p]
    exact funext down.{u}.apply_symm_apply
  let D : Plane →L[ℝ] Plane := mfderiv (𝓘(ℝ, Plane)) (𝓘(ℝ, Plane)) f x
  have hD : D = ContinuousLinearMap.id ℝ Plane := by
    change (mfderiv (𝓘(ℝ, Plane)) (𝓘(ℝ, Plane)) f x : Plane →L[ℝ] Plane) = _
    rw [lift_mfderiv, hf, fderiv_id]
  have hx : down (f x) = x := congrFun hf x
  change metric.inner (down (f x)) (D v) (D w) = _
  rw [hx, hD, ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply]
  rfl

private lemma lift_geodesic_iff {γ : ℝ → LiftPlane.{u}} :
    IsGeodesic liftMetric γ ↔ IsGeodesic metric (down ∘ γ) := by
  unfold IsGeodesic
  have hs : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Plane)) ∞ γ timeInterval ↔
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Plane)) ∞ (down ∘ γ) timeInterval :=
    ⟨fun h => down_smooth.comp_contMDiffOn h, fun h => up_smooth.comp_contMDiffOn h⟩
  rw [hs]
  apply and_congr_right
  intro _
  simp only [lift_ext, extChartAt_self_eq, modelWithCornersSelf_coe,
    lift_coordinateMetric, Function.comp_def, id_eq]

private lemma lift_variation {S : Set ℝ} {Γ : ℝ × ℝ → LiftPlane.{u}}
    (h : IsGeodesicVariation liftMetric S Γ) : IsGeodesicVariation metric S (down ∘ Γ) :=
  ⟨down_smooth.comp_contMDiffOn h.1, fun s hs => lift_geodesic_iff.mp (h.2 s hs)⟩

private lemma lift_field (Γ : ℝ × ℝ → LiftPlane.{u}) (t : ℝ) :
    (variationField (n := 2) Γ t : Plane) = (variationField (n := 2) (down ∘ Γ) t : Plane) := by
  unfold variationField
  rw [lift_mfderiv]
  rw [mfderiv_eq_fderiv]
  rfl

private lemma lift_no_conjugate {γ : ℝ → LiftPlane.{u}}
    (h : NoConjugatePairExceptEndpoints metric (down ∘ γ)) :
    NoConjugatePairExceptEndpoints liftMetric γ := by
  intro r hr t ht hrt
  rintro ⟨ε, hε, Γ, hΓ, h0, hr0, ht0, u, hu, hne⟩
  apply h r hr t ht hrt
  refine ⟨ε, hε, down ∘ Γ, lift_variation hΓ, fun v hv => congrArg down (h0 v hv), ?_, ?_,
    u, hu, ?_⟩
  · rw [← lift_field]
    exact hr0
  · rw [← lift_field]
    exact ht0
  · rw [← lift_field]
    exact hne

private lemma semicircle_speed (a t : ℝ) : ‖deriv (semicircle a) t‖ = |a| := by
  calc
    ‖deriv (semicircle a) t‖ = ‖deriv (toComplex ∘ semicircle a) t‖ := by
      rw [deriv_toComplex ((semicircle_diff a).differentiable (by simp) t), toComplex.norm_map]
    _ = |a| := by
      rw [(semicircle_deriv a t).deriv, norm_mul, norm_mul, Complex.norm_I,
        Complex.norm_real, Real.norm_eq_abs, semicircle_complex]
      simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private def liftCurve (a : ℝ) : ℝ → LiftPlane.{u} := down.symm ∘ semicircle a

private lemma down_liftCurve (a : ℝ) : down ∘ (liftCurve a : ℝ → LiftPlane.{u}) = semicircle a :=
  funext fun t => down.{u}.apply_symm_apply (semicircle a t)

private lemma liftCurve_geodesic (a : ℝ) : IsGeodesic liftMetric (liftCurve.{u} a) := by
  rw [lift_geodesic_iff, down_liftCurve]
  exact semicircle_geodesic a

open Bundle in
private lemma semicircle_length (a : ℝ) :
    geodesicLength liftMetric (liftCurve.{u} a) =
      geodesicLength liftMetric (liftCurve.{u} (-a)) := by
  let : RiemannianBundle (fun x : LiftPlane.{u} => TangentSpace (𝓘(ℝ, Plane)) x) :=
    ⟨liftMetric.toRiemannianMetric⟩
  simp only [geodesicLength, pathELength_eq_lintegral_mfderiv_Ioo]
  apply MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo
  intro t _
  have h (b : ℝ) : ‖mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, Plane)) (liftCurve.{u} b) t 1‖ = |b| := by
    let v := mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, Plane)) (liftCurve.{u} b) t 1
    have hv : (v : Plane) = deriv (semicircle b) t := by
      change (mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, Plane)) (liftCurve.{u} b) t : ℝ →L[ℝ] Plane) 1 = _
      rw [lift_mfderiv, down_liftCurve]
      rfl
    have hh : ‖v‖ ^ 2 = scale (semicircle b t) * (@inner ℝ Plane _ v v) := by
      rw [← real_inner_self_eq_norm_sq]
      change (metric.inner (down (liftCurve.{u} b t)) v) v = _
      have hbase := congrFun (down_liftCurve.{u} b) t
      change down (liftCurve.{u} b t) = _ at hbase
      rw [hbase]
      rfl
    have hR : 1 / 2 < radiusSq (semicircle b t) := by
      rw [semicircle_radius]
      norm_num
    have he : (@inner ℝ Plane _ v v) = |b| ^ 2 := by
      rw [hv, real_inner_self_eq_norm_sq, semicircle_speed]
    rw [scale_eq hR, semicircle_radius, inv_one, one_mul, he] at hh
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hh
  exact enorm_eq_iff_norm_eq.mpr ((h a).trans ((h (-a)).trans (abs_neg a)).symm)

private lemma same_start : semicircle Real.pi 0 = semicircle (-Real.pi) 0 := by
  simp [semicircle]

private lemma same_end : semicircle Real.pi 1 = semicircle (-Real.pi) 1 := by
  simp only [semicircle, Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul,
    Complex.exp_pi_mul_I, Complex.exp_neg_pi_mul_I]

private lemma different_midpoints :
    semicircle (-Real.pi) (1 / 2) ≠ semicircle Real.pi (1 / 2) := by
  intro h
  have hh := congrArg toComplex h
  change (toComplex ∘ semicircle (-Real.pi)) (1 / 2) =
    (toComplex ∘ semicircle Real.pi) (1 / 2) at hh
  rw [semicircle_complex, semicircle_complex] at hh
  push_cast at hh
  rw [show ((1 : ℂ) / 2) * ((-(Real.pi : ℂ)) * Complex.I) =
      -(Real.pi : ℂ) / 2 * Complex.I by ring,
    show ((1 : ℂ) / 2) * ((Real.pi : ℂ) * Complex.I) =
      (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_neg_pi_div_two_mul_I, Complex.exp_pi_div_two_mul_I] at hh
  have hi := congrArg Complex.im hh
  norm_num at hi

end
end CollarCounterexample

open CollarCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_491730.main) := by
  intro original
  have hR (a : ℝ) : ∀ t ∈ timeInterval, 1 / 2 < radiusSq (semicircle a t) := by
    intro t _
    rw [semicircle_radius]
    norm_num
  have hnc (a : ℝ) : NoConjugatePairExceptEndpoints liftMetric (liftCurve a : ℝ → LiftPlane) := by
    apply lift_no_conjugate
    rw [down_liftCurve]
    exact no_conjugate (semicircle_geodesic _) (semicircle_diff _).continuous (hR _)
  obtain ⟨Γ, hΓ, hends, hbdry⟩ := original (n := 2) (M := LiftPlane) liftMetric
    (liftCurve Real.pi) (liftCurve (-Real.pi)) (liftCurve_geodesic _) (liftCurve_geodesic _)
    (semicircle_length Real.pi) (hnc _) (hnc _)
    (congrArg down.symm same_start) (congrArg down.symm same_end)
  have hm : (1 / 2 : ℝ) ∈ timeInterval := by norm_num [timeInterval]
  have hboundary (t : ℝ) (ht : t ∈ timeInterval) :
      down (Γ (0, t)) = semicircle Real.pi t ∧ down (Γ (1, t)) = semicircle (-Real.pi) t :=
    ⟨congrArg down (hbdry t ht).1, congrArg down (hbdry t ht).2⟩
  have hfixed (s : ℝ) (hs : s ∈ timeInterval) :
      down (Γ (s, 0)) = semicircle Real.pi 0 ∧ down (Γ (s, 1)) = semicircle Real.pi 1 :=
    ⟨congrArg down (hends s hs).1, congrArg down (hends s hs).2⟩
  have hall := isolated_variation (semicircle_geodesic _) (semicircle_diff _).continuous
    (hR _) (lift_variation hΓ) hfixed (fun t ht => (hboundary t ht).1)
  exact different_midpoints ((hboundary _ hm).2.symm.trans (hall 1 one_mem_time _ hm))
