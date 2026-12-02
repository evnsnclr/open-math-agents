import OMAStatements.S_mo_259537

/- Crux. For every r > 0 and D ≥ 0, there is a smooth real function f
with topological support contained in (0,r) such that
|∫ t, (1 + |t|^(1/4)) f'(t)| > D * sqrt (∫ t, f(t)^2).
The substitution t ↦ t/s^4 makes the two sides scale as s and s². -/

open Filter Function MeasureTheory Set
open scoped Manifold ContDiff BigOperators Topology

namespace OMA.Mo259537

private noncomputable def weight (t : ℝ) : ℝ := 1 + |t| ^ (1 / 4 : ℝ)

private theorem weight_continuous : Continuous weight :=
  continuous_const.add (continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num)))

private theorem one_le_weight (t : ℝ) : 1 ≤ weight t := by
  unfold weight
  have : 0 ≤ |t| ^ (1 / 4 : ℝ) := by positivity
  linarith

private noncomputable def bump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem bump_smooth : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff

private theorem bump_support : tsupport (bump : ℝ → ℝ) = Icc 1 2 := by
  rw [bump.tsupport_eq]
  ext t
  simp only [Metric.mem_closedBall, Real.dist_eq, mem_Icc, abs_le]
  change -(1 / 2 : ℝ) ≤ t - 3 / 2 ∧ t - 3 / 2 ≤ 1 / 2 ↔ _
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

private theorem bump_endpoints : bump 1 = 0 ∧ bump 2 = 0 := by
  constructor <;> apply bump.zero_of_le_dist <;> norm_num [bump, Real.dist_eq]

private theorem integral_bump_deriv : (∫ t : ℝ, deriv bump t) = 0 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc 1 2)
    (fun t ht ↦ notMem_support.mp (fun h ↦ ht (bump_support ▸ support_deriv_subset h))),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2),
    intervalIntegral.integral_deriv_eq_sub]
  · rw [bump_endpoints.1, bump_endpoints.2, sub_zero]
  · exact fun t _ ↦ bump_smooth.differentiable (by simp) t
  · exact (bump_smooth.continuous_deriv (by simp)).intervalIntegrable _ _

private theorem cusp_bump_deriv_neg : (∫ t : ℝ, |t| ^ (1 / 4 : ℝ) * deriv bump t) < 0 := by
  let q : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * t ^ ((1 / 4 : ℝ) - 1)
  have hu (t : ℝ) (ht : t ∈ uIcc (1 : ℝ) 2) :
      HasDerivAt (fun u : ℝ ↦ u ^ (1 / 4 : ℝ)) (q t) t := by
    have ht' : t ∈ Icc (1 : ℝ) 2 := by simpa [uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] using ht
    exact Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht'.1]))
  have hq : ContinuousOn q (Icc (1 : ℝ) 2) :=
    continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht ↦
      Or.inl (show t ≠ 0 by linarith [ht.1])))
  have hb : Continuous (deriv bump) := bump_smooth.continuous_deriv (by simp)
  have hp : 0 < ∫ t in (1:ℝ)..2, q t * bump t := by
    apply intervalIntegral.integral_pos (by norm_num) (hq.mul bump_smooth.continuous.continuousOn)
    · intro t ht
      have h : 0 < t := by linarith [ht.1]
      exact mul_nonneg (by dsimp [q]; positivity) bump.nonneg
    · refine ⟨3 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      change 0 < q (3 / 2) * bump (3 / 2)
      rw [bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le), mul_one]
      dsimp [q]
      positivity
  have he : (∫ t : ℝ, |t| ^ (1 / 4 : ℝ) * deriv bump t) =
      ∫ t in (1:ℝ)..2, t ^ (1 / 4 : ℝ) * deriv bump t := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (1:ℝ) 2)
      (fun t ht ↦ mul_eq_zero_of_right _ (notMem_support.mp
        (fun h ↦ ht (bump_support ▸ support_deriv_subset h)))),
      intervalIntegral.integral_of_le (by norm_num : (1:ℝ) ≤ 2), ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    dsimp only
    rw [abs_of_nonneg (by linarith [ht.1])]
  rw [he, intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
    (fun t _ ↦ (bump_smooth.differentiable (by simp) t).hasDerivAt)
    (hq.intervalIntegrable_of_Icc (by norm_num)) (hb.intervalIntegrable _ _),
    bump_endpoints.1, bump_endpoints.2]
  linarith

private noncomputable def scaledTest (s t : ℝ) : ℝ := bump (t / s ^ 4)

private theorem scaledTest_smooth (s : ℝ) : ContDiff ℝ ∞ (scaledTest s) :=
  bump.contDiff.comp (contDiff_id.div_const _)

private theorem scaledTest_support (s : ℝ) (hs : 0 < s) :
    tsupport (scaledTest s) ⊆ Icc (s ^ 4) (2 * s ^ 4) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  have h : t / s ^ 4 ∈ Icc (1:ℝ) 2 := by
    rw [← bump_support]
    exact subset_closure ht
  exact ⟨by simpa using (le_div_iff₀ (pow_pos hs 4)).1 h.1, (div_le_iff₀ (pow_pos hs 4)).1 h.2⟩

private theorem deriv_scaledTest (s t : ℝ) :
    deriv (scaledTest s) t = (deriv bump (t / s ^ 4)) / s ^ 4 := by
  exact (((bump_smooth.differentiable (by simp) _).hasDerivAt).comp t
    ((hasDerivAt_id t).div_const (s ^ 4))).deriv.trans (by simp [div_eq_mul_inv])

private theorem scaledTest_sq_integral (s : ℝ) (hs : 0 < s) :
    (∫ t : ℝ, scaledTest s t ^ 2) = s ^ 4 * ∫ t : ℝ, bump t ^ 2 := by
  unfold scaledTest
  rw [show (∫ t : ℝ, bump (t / s ^ 4) ^ 2) = |s ^ 4| * ∫ t : ℝ, bump t ^ 2 from
    Measure.integral_comp_div (fun t : ℝ ↦ bump t ^ 2) (s ^ 4), abs_of_pos (pow_pos hs 4)]

private theorem weight_scale (s : ℝ) (hs : 0 < s) (t : ℝ) :
    |t| ^ (1 / 4 : ℝ) = s * |t / s ^ 4| ^ (1 / 4 : ℝ) := by
  calc
    |t| ^ (1 / 4 : ℝ) = |s ^ 4 * (t / s ^ 4)| ^ (1 / 4 : ℝ) := by
      congr 2
      field_simp
    _ = s * |t / s ^ 4| ^ (1 / 4 : ℝ) := by
      rw [abs_mul, abs_of_pos (pow_pos hs 4), Real.mul_rpow (by positivity) (abs_nonneg _)]
      congr 1
      simpa using Real.pow_rpow_inv_natCast hs.le (by norm_num : (4:ℕ) ≠ 0)

private theorem scaledTest_deriv_integral (s : ℝ) (hs : 0 < s) :
    (∫ t : ℝ, weight t * deriv (scaledTest s) t) =
      s * ∫ t : ℝ, |t| ^ (1 / 4 : ℝ) * deriv bump t := by
  have hd := pow_pos hs 4
  let g : ℝ → ℝ := fun x ↦ (1 + s * |x| ^ (1 / 4 : ℝ)) * deriv bump x
  have h (t : ℝ) : weight t * deriv (scaledTest s) t = (s ^ 4)⁻¹ * g (t / s ^ 4) := by
    rw [deriv_scaledTest, weight, weight_scale s hs]
    simp only [g, div_eq_mul_inv]
    ring
  simp_rw [h, integral_const_mul, Measure.integral_comp_div, abs_of_pos hd, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
  have hb : Continuous (deriv bump) := bump_smooth.continuous_deriv (by simp)
  have hsupp : HasCompactSupport (deriv bump) := bump.hasCompactSupport.deriv
  have hc : Continuous fun t : ℝ ↦ s * |t| ^ (1 / 4 : ℝ) :=
    continuous_const.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num)))
  have hi : Integrable (fun t : ℝ ↦ s * |t| ^ (1 / 4 : ℝ) * deriv bump t) :=
    (hc.mul hb).integrable_of_hasCompactSupport hsupp.mul_left
  simp only [g, add_mul, one_mul]
  rw [integral_add (hb.integrable_of_hasCompactSupport hsupp) hi, integral_bump_deriv, zero_add]
  simp only [mul_assoc, integral_const_mul]

private theorem local_unbounded (r D : ℝ) (hr : 0 < r) (hD : 0 ≤ D) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioo 0 r ∧
      D * Real.sqrt (∫ t : ℝ, f t ^ 2) < |∫ t : ℝ, weight t * deriv f t| := by
  let A := -(∫ t : ℝ, |t| ^ (1 / 4 : ℝ) * deriv bump t)
  let B := Real.sqrt (∫ t : ℝ, bump t ^ 2)
  have hA : 0 < A := neg_pos.mpr cusp_bump_deriv_neg
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hDB : 0 < D * B + 1 := by positivity
  obtain ⟨s, hs, hs'⟩ := exists_between (show 0 < min 1 (min (r / 2) (A / (D * B + 1))) by positivity)
  simp only [lt_min_iff] at hs'
  refine ⟨scaledTest s, scaledTest_smooth s, ?_, ?_⟩
  · intro t ht
    have hx := scaledTest_support s hs ht
    have hs4 : s ^ 4 ≤ s := by
      simpa using (pow_le_pow_of_le_one hs.le hs'.1.le (show 1 ≤ (4:ℕ) by decide))
    exact ⟨(pow_pos hs 4).trans_le hx.1, by linarith [hx.2, hs'.2.1]⟩
  · rw [scaledTest_sq_integral s hs, scaledTest_deriv_integral s hs,
      Real.sqrt_mul (by positivity : 0 ≤ s ^ 4), show s ^ 4 = (s ^ 2)^2 by ring,
      Real.sqrt_sq (by positivity), abs_mul, abs_of_pos hs, abs_of_neg cusp_bump_deriv_neg]
    change D * (s ^ 2 * B) < s * A
    have h := (lt_div_iff₀ hDB).1 hs'.2.2
    have h' : s * (D * B) < A := by linarith
    nlinarith [mul_lt_mul_of_pos_left h' hs]

open OMA.S_mo_259537 Bundle Manifold

private abbrev E := Model 1
private noncomputable abbrev I := 𝓘(ℝ, E)
private abbrev T := TangentSpace I (M := Circle)

private noncomputable def coord : E ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x (0 : Fin 1)‖ = ‖x‖
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]

private noncomputable def basisVector : E := EuclideanSpace.basisFun (Fin 1) ℝ 0

private theorem coord_basisVector : coord basisVector = 1 := by
  change (EuclideanSpace.basisFun (Fin 1) ℝ 0) (0 : Fin 1) = 1
  simp [EuclideanSpace.basisFun_apply]

private noncomputable abbrev circChart (p : Circle) := chartAt E p

private theorem circChart_target (p : Circle) : (circChart p).target = univ := by
  let := finrank_real_complex_fact'
  exact stereographic'_target (n := 1) (-p)

private theorem circChart_smooth (p : Circle) {x : Circle} (hx : x ∈ (circChart p).source) :
    ContMDiffAt I I ∞ (circChart p) x :=
  (contMDiffOn_chart (I := I) (n := ∞) (x := p)).contMDiffAt
    ((circChart p).open_source.mem_nhds hx)

private theorem circChart_symm_smooth (p : Circle) (y : E) :
    ContMDiffAt I I ∞ (circChart p).symm y :=
  (contMDiffOn_chart_symm (I := I) (n := ∞) (x := p)).contMDiffAt
    ((circChart p).open_target.mem_nhds (by simp [circChart_target]))

private theorem chartFrame_eq (p : Circle) (y : E) :
    chartFrame p y = (trivializationAt E T p).symmL ℝ ((circChart p).symm y) := by
  have hy : y ∈ (circChart p).target := by simp [circChart_target]
  have hx := (circChart p).map_target hy
  rw [TangentBundle.symmL_trivializationAt hx, show Set.range I = univ from by simp,
    mfderivWithin_univ]
  have h : extChartAt I p ((circChart p).symm y) = y := (circChart p).right_inv hy
  rw [h]
  rfl

private noncomputable def rotationCoordinate (x y : Circle) : E := circChart 1 (x⁻¹ * y)

private theorem rotationCoordinate_smooth (x : Circle) :
    ContMDiffAt (I.prod I) I ∞ (Function.uncurry rotationCoordinate) (x, x) := by
  have h : ContMDiffAt (I.prod I) I ∞ (fun z : Circle × Circle ↦ z.1⁻¹ * z.2) (x, x) :=
    contMDiffAt_fst.inv.mul contMDiffAt_snd
  exact (circChart_smooth 1 (x := x⁻¹ * x) (by simp)).comp (x, x) h

private noncomputable def circleCovector (x : Circle) : T x →L[ℝ] ℝ :=
  coord.toContinuousLinearEquiv.toContinuousLinearMap.comp (mfderiv I I (rotationCoordinate x) x)

private theorem rotation_derivative_invertible (x : Circle) :
    (mfderiv I I (fun y : Circle ↦ x⁻¹ * y) x).IsInvertible := by
  have hf : MDifferentiable I I (fun y : Circle ↦ x⁻¹ * y) :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiable (by simp)
  have hg : MDifferentiable I I (fun y : Circle ↦ x * y) :=
    (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiable (by simp)
  apply ContinuousLinearMap.IsInvertible.of_inverse
    (g := mfderiv I I (fun y : Circle ↦ x * y) (x⁻¹ * x))
  · have h := mfderiv_comp (I := I) (I' := I) (I'' := I) (x⁻¹ * x)
      (hf (x * (x⁻¹ * x))) (hg (x⁻¹ * x))
    have he : (fun y : Circle ↦ x⁻¹ * y) ∘ (fun y : Circle ↦ x * y) = id := by
      funext y
      exact inv_mul_cancel_left x y
    rw [he, mfderiv_id, mul_inv_cancel_left] at h
    exact h.symm
  · have h := mfderiv_comp (I := I) (I' := I) (I'' := I) x (hg (x⁻¹ * x)) (hf x)
    have he : (fun y : Circle ↦ x * y) ∘ (fun y : Circle ↦ x⁻¹ * y) = id := by
      funext y
      exact mul_inv_cancel_left x y
    rw [he, mfderiv_id] at h
    exact h.symm

private theorem circleCovector_invertible (x : Circle) : (circleCovector x).IsInvertible := by
  have hx : x⁻¹ * x ∈ (circChart 1).source := by
    simpa only [inv_mul_cancel] using (mem_chart_source (H := E) (1 : Circle))
  have h₁ : (mfderiv I I (circChart 1) (x⁻¹ * x)).IsInvertible :=
    isInvertible_mfderiv_extChartAt (I := I) (by simpa only [extChartAt_source] using hx)
  have h₂ : MDifferentiableAt I I (fun y : Circle ↦ x⁻¹ * y) x :=
    (contMDiff_mul_left (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  unfold circleCovector rotationCoordinate
  rw [show (fun y : Circle ↦ circChart 1 (x⁻¹ * y)) =
    (circChart 1) ∘ (fun y : Circle ↦ x⁻¹ * y) from rfl, mfderiv_comp x
      ((circChart_smooth 1 hx).mdifferentiableAt (by simp)) h₂]
  exact ContinuousLinearMap.isInvertible_equiv.comp (h₁.comp (rotation_derivative_invertible x))

private theorem inChartCovector_smooth (p : Circle) :
    ContDiff ℝ ∞ (fun y : E ↦
      (circleCovector ((circChart p).symm y)).comp (chartFrame p y)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let f : E → E → E := fun z w ↦ rotationCoordinate ((circChart p).symm z) ((circChart p).symm w)
  have h : ContMDiffAt (I.prod I) I ∞ (Function.uncurry f) (y, y) := by
    have h₁ := circChart_symm_smooth p y
    have h₂ : ContMDiffAt (I.prod I) (I.prod I) ∞
        (fun z : E × E ↦ ((circChart p).symm z.1, (circChart p).symm z.2)) (y, y) :=
      (h₁.comp (y, y) contMDiffAt_fst).prodMk (h₁.comp (y, y) contMDiffAt_snd)
    have h₃ := (rotationCoordinate_smooth ((circChart p).symm y)).comp (y, y) h₂
    exact h₃
  rw [show I.prod I = 𝓘(ℝ, E × E) from modelWithCornersSelf_prod.symm,
    chartedSpaceSelf_prod] at h
  have h' : ContDiffAt ℝ ∞ (Function.uncurry f) (y, y) := h.contDiffAt
  have hs := h'.fderiv (g := id) contDiffAt_id (by simp : ∞ + 1 ≤ ∞)
  have he (z : E) : mfderiv I I (f z) z =
      (mfderiv I I (rotationCoordinate ((circChart p).symm z)) ((circChart p).symm z)).comp
        (chartFrame p z) := by
    have hz := circChart_symm_smooth p z
    have hw : ContMDiffAt I I ∞ (rotationCoordinate ((circChart p).symm z)) ((circChart p).symm z) := by
      have ha : ContMDiffAt I (I.prod I) ∞ (fun x : Circle ↦ ((circChart p).symm z, x))
          ((circChart p).symm z) := contMDiffAt_const.prodMk contMDiffAt_id
      have hb := (rotationCoordinate_smooth ((circChart p).symm z)).comp ((circChart p).symm z) ha
      exact hb
    exact mfderiv_comp z (hw.mdifferentiableAt (by simp)) (hz.mdifferentiableAt (by simp))
  simp only [mfderiv_eq_fderiv] at he
  have hfinal : ContDiffAt ℝ ∞ (fun z ↦ coord.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ (f z) z)) y := contDiffAt_const.clm_comp hs
  have hEq : (fun z ↦ coord.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ (f z) z)) = (fun z ↦
      (circleCovector ((circChart p).symm z)).comp (chartFrame p z)) := by
    funext z
    rw [he]
    rfl
  rwa [← hEq]


universe u

private abbrev LiftCircle := ULift.{u} Circle

private noncomputable def liftChart (p : LiftCircle.{u}) : OpenPartialHomeomorph LiftCircle.{u} E :=
  Homeomorph.ulift.transOpenPartialHomeomorph (circChart p.down)

private noncomputable instance liftedCircleChartedSpace : ChartedSpace E LiftCircle.{u} where
  atlas := Set.range liftChart
  chartAt := liftChart
  mem_chart_source p := by
    change p.down ∈ (circChart p.down).source
    exact mem_chart_source E p.down
  chart_mem_atlas p := mem_range_self p

private theorem liftChart_transition (p q : LiftCircle.{u}) :
    (liftChart p).symm.trans (liftChart q) = (circChart p.down).symm.trans (circChart q.down) := by
  let e : LiftCircle.{u} ≃ₜ Circle := Homeomorph.ulift
  have hh : e.symm.toOpenPartialHomeomorph.trans e.toOpenPartialHomeomorph =
      OpenPartialHomeomorph.refl Circle := by
    rw [← Homeomorph.trans_toOpenPartialHomeomorph]
    simp
  simp only [liftChart, Homeomorph.transOpenPartialHomeomorph_eq_trans,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
    ← Homeomorph.symm_toOpenPartialHomeomorph]
  change (circChart p.down).symm.trans (e.symm.toOpenPartialHomeomorph.trans
    (e.toOpenPartialHomeomorph.trans (circChart q.down))) = _
  rw [← OpenPartialHomeomorph.trans_assoc e.symm.toOpenPartialHomeomorph
    e.toOpenPartialHomeomorph (circChart q.down), hh, OpenPartialHomeomorph.refl_trans]

private instance liftedCircleManifold : IsManifold I ∞ LiftCircle.{u} where
  compatible {e e'} he he' := by
    rcases he with ⟨p, rfl⟩
    rcases he' with ⟨q, rfl⟩
    rw [liftChart_transition]
    exact (contDiffGroupoid ∞ I).compatible (chart_mem_atlas E p.down) (chart_mem_atlas E q.down)

private noncomputable abbrev liftedChart (p : LiftCircle.{u}) := chartAt E p

private theorem liftedChart_target (p : LiftCircle.{u}) : (liftedChart p).target = univ :=
  circChart_target p.down

private theorem liftedChart_smooth (p : LiftCircle.{u}) {x : LiftCircle.{u}}
    (hx : x ∈ (liftedChart p).source) : ContMDiffAt I I ∞ (liftedChart p) x :=
  (contMDiffOn_chart (I := I) (n := ∞) (x := p)).contMDiffAt
    ((liftedChart p).open_source.mem_nhds hx)

private theorem liftedChart_symm_smooth (p : LiftCircle.{u}) (y : E) :
    ContMDiffAt I I ∞ (liftedChart p).symm y :=
  (contMDiffOn_chart_symm (I := I) (n := ∞) (x := p)).contMDiffAt
    ((liftedChart p).open_target.mem_nhds (by simp [liftedChart_target]))

private abbrev LT := TangentSpace I (M := LiftCircle.{u})

private theorem liftedChartFrame_eq (p : LiftCircle.{u}) (y : E) :
    chartFrame p y = (trivializationAt E LT p).symmL ℝ ((liftedChart p).symm y) := by
  have hy : y ∈ (liftedChart p).target := by simp [liftedChart_target]
  have hx := (liftedChart p).map_target hy
  rw [TangentBundle.symmL_trivializationAt hx, show Set.range I = univ from by simp,
    mfderivWithin_univ]
  have h : extChartAt I p ((liftedChart p).symm y) = y := (liftedChart p).right_inv hy
  rw [h]
  rfl

private theorem liftedChartFrame_base (p : LiftCircle.{u}) (y : E) :
    (chartFrame p y : E →L[ℝ] E) = (chartFrame p.down y : E →L[ℝ] E) := by
  have ha := (liftedChart_symm_smooth p y).mdifferentiableAt (by simp)
  have hb := (circChart_symm_smooth p.down y).mdifferentiableAt (by simp)
  have hA : (mfderiv I I (liftedChart p).symm y : E →L[ℝ] E) =
      fderivWithin ℝ (writtenInExtChartAt I I y (liftedChart p).symm)
        (range I) (extChartAt I y y) := by
    unfold mfderiv
    exact if_pos ha
  have hB : (mfderiv I I (circChart p.down).symm y : E →L[ℝ] E) =
      fderivWithin ℝ (writtenInExtChartAt I I y (circChart p.down).symm)
        (range I) (extChartAt I y y) := by
    unfold mfderiv
    exact if_pos hb
  have hM : (mfderiv I I (liftedChart p).symm y : E →L[ℝ] E) =
      (mfderiv I I (circChart p.down).symm y : E →L[ℝ] E) := hA.trans hB.symm
  exact congrArg
    (fun g : E →L[ℝ] E ↦ g.comp (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap) hM

private noncomputable def liftedCovector (x : LiftCircle.{u}) : LT x →L[ℝ] ℝ :=
  circleCovector x.down

private theorem liftedCovector_invertible (x : LiftCircle.{u}) : (liftedCovector x).IsInvertible :=
  circleCovector_invertible x.down

private theorem inLiftedChartCovector_smooth (p : LiftCircle.{u}) :
    ContDiff ℝ ∞ (fun y : E ↦
      (liftedCovector ((liftedChart p).symm y)).comp (chartFrame p y)) := by
  have he : (fun y : E ↦ (liftedCovector ((liftedChart p).symm y)).comp (chartFrame p y)) =
      (fun y : E ↦ (circleCovector ((circChart p.down).symm y)).comp (chartFrame p.down y)) := by
    funext y
    change (circleCovector ((circChart p.down).symm y)).comp (chartFrame p y) = _
    rw [liftedChartFrame_base]
  rw [he]
  exact inChartCovector_smooth p.down

private noncomputable def circleForm : Form (n := 1) LiftCircle.{u} 1 :=
  fun x ↦ ContinuousAlternatingMap.ofSubsingleton ℝ (LT.{u} x) ℝ 0 (liftedCovector x)

private theorem circleForm_smooth : IsSmoothForm circleForm := by
  intro p
  have h := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).toContinuousLinearMap.contDiff.comp
    (inLiftedChartCovector_smooth p)
  apply h.contDiffOn.congr
  intro y _
  ext v
  rfl

private theorem circleForm_nonzero (x : LiftCircle.{u}) : circleForm x ≠ 0 := by
  obtain ⟨u, hu⟩ := liftedCovector_invertible x
  intro h
  have hv := congrArg (fun a : LT.{u} x [⋀^Fin 1]→L[ℝ] ℝ ↦ a (fun _ ↦ u.symm 1)) h
  change liftedCovector x (u.symm 1) = 0 at hv
  rw [← hu] at hv
  simp at hv

private noncomputable def chartParam (p : LiftCircle.{u}) (t : ℝ) : LiftCircle.{u} := (liftedChart p).symm (coord.symm t)

private theorem chartParam_mem (p : LiftCircle.{u}) (t : ℝ) : chartParam p t ∈ (liftedChart p).source :=
  (liftedChart p).map_target (by simp [liftedChart_target])

private theorem chartParam_smooth (p : LiftCircle.{u}) (t : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (chartParam p) t :=
  (liftedChart_symm_smooth p (coord.symm t)).comp t
    coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt

private theorem chartParam_continuous (p : LiftCircle.{u}) : Continuous (chartParam p) :=
  continuous_iff_continuousAt.mpr fun t ↦ (chartParam_smooth p t).continuousAt

private noncomputable def extendOnChart (p : LiftCircle.{u}) (f : ℝ → ℝ) (x : LiftCircle.{u}) : ℝ := by
  classical
  exact if x ∈ (liftedChart p).source then f (coord (liftedChart p x)) else 0

private theorem extendOnChart_apply (p : LiftCircle.{u}) (f : ℝ → ℝ) (y : E) :
    extendOnChart p f ((liftedChart p).symm y) = f (coord y) := by
  have hy : y ∈ (liftedChart p).target := by simp [liftedChart_target]
  simp only [extendOnChart, if_pos ((liftedChart p).map_target hy), (liftedChart p).right_inv hy]

private theorem extendOnChart_eventually_inside (p : LiftCircle.{u}) (f : ℝ → ℝ) {x : LiftCircle.{u}}
    (hx : x ∈ (liftedChart p).source) :
    extendOnChart p f =ᶠ[𝓝 x] (fun z ↦ f (coord (liftedChart p z))) := by
  filter_upwards [(liftedChart p).open_source.mem_nhds hx] with z hz
  simp [extendOnChart, hz]

private theorem extendOnChart_eventually_outside (p : LiftCircle.{u}) {f : ℝ → ℝ}
    (hf : HasCompactSupport f) {x : LiftCircle.{u}} (hx : x ∉ (liftedChart p).source) :
    extendOnChart p f =ᶠ[𝓝 x] (fun _ ↦ 0) := by
  have hclosed : IsClosed (chartParam p '' tsupport f) :=
    (hf.image (chartParam_continuous p)).isClosed
  have hx' : x ∉ chartParam p '' tsupport f := by
    rintro ⟨t, _, rfl⟩
    exact hx (chartParam_mem p t)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hx'] with z hz
  by_cases h : z ∈ (liftedChart p).source
  · rw [extendOnChart, if_pos h]
    apply image_eq_zero_of_notMem_tsupport
    intro ht
    exact hz ⟨_, ht, by simp [chartParam, (liftedChart p).left_inv h]⟩
  · simp [extendOnChart, h]

private theorem extendOnChart_continuous (p : LiftCircle.{u}) {f : ℝ → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) : Continuous (extendOnChart p f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ (liftedChart p).source
  · exact (hf.continuousAt.comp (coord.continuous.continuousAt.comp
      ((liftedChart p).continuousAt hx))).congr_of_eventuallyEq
      (extendOnChart_eventually_inside p f hx)
  · exact continuousAt_const.congr_of_eventuallyEq (extendOnChart_eventually_outside p hc hx)

private theorem extendOnChart_smooth (p : LiftCircle.{u}) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (extendOnChart p f) := by
  intro x
  by_cases hx : x ∈ (liftedChart p).source
  · have h := hf.contDiffAt.comp (liftedChart p x)
      coord.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt
    exact (h.contMDiffAt.comp x (liftedChart_smooth p hx)).congr_of_eventuallyEq
      (extendOnChart_eventually_inside p f hx)
  · exact contMDiffAt_const.congr_of_eventuallyEq (extendOnChart_eventually_outside p hc hx)

private noncomputable def functionForm (f : LiftCircle.{u} → ℝ) : Form (n := 1) LiftCircle.{u} 0 :=
  fun x ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ (LT.{u} x) (Fin 0) (f x)

private theorem inChart_functionForm (f : LiftCircle.{u} → ℝ) (q : LiftCircle.{u}) (y : E) :
    inChart (functionForm f) q y =
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f ((liftedChart q).symm y)) := by
  ext v
  rfl

private theorem functionForm_smooth {f : LiftCircle.{u} → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    IsSmoothForm (functionForm f) := by
  intro q
  rw [show inChart (functionForm f) q = (fun y ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f ((liftedChart q).symm y))) from
    funext (inChart_functionForm f q)]
  apply ContDiff.contDiffOn
  rw [contDiff_iff_contDiffAt]
  intro y
  have h := (hf ((liftedChart q).symm y)).comp y (liftedChart_symm_smooth q y)
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℝ (Fin 0)).toContinuousLinearMap.contDiff.contDiffAt.comp
    y h.contDiffAt

private noncomputable def cuspCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private noncomputable def cuspFactor (p : LiftCircle.{u}) (x : LiftCircle.{u}) : ℝ :=
  1 + extendOnChart p (fun t ↦ cuspCutoff t * |t| ^ (1 / 4 : ℝ)) x

private theorem cuspFactor_continuous (p : LiftCircle.{u}) : Continuous (cuspFactor p) :=
  continuous_const.add (extendOnChart_continuous p
    (cuspCutoff.continuous.mul (continuous_abs.rpow_const (fun _ ↦ Or.inr (by norm_num))))
    cuspCutoff.hasCompactSupport.mul_right)

private theorem one_le_cuspFactor (p x : LiftCircle.{u}) : 1 ≤ cuspFactor p x := by
  unfold cuspFactor extendOnChart
  split
  · exact le_add_of_nonneg_right (mul_nonneg cuspCutoff.nonneg (by positivity))
  · simp

private theorem cuspFactor_pos (p x : LiftCircle.{u}) : 0 < cuspFactor p x :=
  zero_lt_one.trans_le (one_le_cuspFactor p x)

private theorem cuspFactor_local (p : LiftCircle.{u}) (y : E) (hy : |coord y| ≤ 1) :
    cuspFactor p ((liftedChart p).symm y) = weight (coord y) := by
  have hy' : coord y ∈ Metric.closedBall (0 : ℝ) cuspCutoff.rIn := by
    change dist (coord y) 0 ≤ 1
    rwa [Real.dist_eq, sub_zero]
  rw [cuspFactor, extendOnChart_apply, weight, cuspCutoff.one_of_mem_closedBall
    hy', one_mul]

private noncomputable def rescaledCovector (p x : LiftCircle.{u}) : LT.{u} x →L[ℝ] ℝ :=
  (cuspFactor p x)⁻¹ • liftedCovector x

private noncomputable def cuspInner (p x : LiftCircle.{u}) : LT.{u} x →L[ℝ] LT.{u} x →L[ℝ] ℝ :=
  (rescaledCovector p x).smulRight (rescaledCovector p x)

private theorem cuspInner_apply (p x : LiftCircle.{u}) (v w : LT.{u} x) :
    cuspInner p x v w = (liftedCovector x v / cuspFactor p x) *
      (liftedCovector x w / cuspFactor p x) := by
  simp [cuspInner, rescaledCovector, smul_eq_mul, div_eq_inv_mul]

private theorem cuspInner_continuous (p : LiftCircle.{u}) : Continuous
    (fun x : LiftCircle.{u} ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (cuspInner p x)) := by
  rw [continuous_iff_continuousAt]
  intro q
  let d : LiftCircle.{u} → E →L[ℝ] ℝ := fun x ↦ (cuspFactor p x)⁻¹ •
    ((liftedCovector ((liftedChart q).symm (liftedChart q x))).comp (chartFrame q (liftedChart q x)))
  have hq : q ∈ (liftedChart q).source := mem_chart_source E q
  have hd : ContinuousAt d q :=
    ((cuspFactor_continuous p).continuousAt.inv₀ (cuspFactor_pos p q).ne').smul
      ((inLiftedChartCovector_smooth q).continuous.continuousAt.comp ((liftedChart q).continuousAt hq))
  have hbilin : ContinuousAt (fun x ↦ (d x).smulRight (d x)) q :=
    ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).continuous.continuousAt.comp hd).clm_apply hd
  rw [continuousAt_hom_bundle]
  refine ⟨continuousAt_id, hbilin.congr_of_eventuallyEq ?_⟩
  filter_upwards [(liftedChart q).open_source.mem_nhds hq] with x hx
  have hx' : x ∈ (trivializationAt E LT.{u} q).baseSet := hx
  ext v w
  rw [inCoordinates_apply_eq₂ (E₃ := Bundle.Trivial LiftCircle.{u} ℝ) hx' hx' (mem_univ x)]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    LinearMap.id_coe, id_eq, d, cuspInner, rescaledCovector, liftedChartFrame_eq,
    ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.comp_apply]
  generalize hz : (liftedChart q).symm (liftedChart q x) = z
  rw [(liftedChart q).left_inv hx] at hz
  subst z
  rw [Trivialization.symmL_apply _ hx', Trivialization.symmL_apply _ hx']

private noncomputable def cuspMetric (p : LiftCircle.{u}) : Metric (n := 1) LiftCircle.{u} where
  inner := cuspInner p
  symm x v w := by rw [cuspInner_apply, cuspInner_apply, mul_comm]
  pos x v hv := by
    obtain ⟨u, hu⟩ := liftedCovector_invertible x
    have huv : u v ≠ 0 := fun e ↦ hv (u.injective (e.trans (map_zero u).symm))
    have hd : liftedCovector x v / cuspFactor p x ≠ 0 := by
      rw [← hu]
      exact div_ne_zero huv (cuspFactor_pos p x).ne'
    rw [cuspInner_apply, ← pow_two]
    exact sq_pos_of_ne_zero hd
  isVonNBounded x := by
    obtain ⟨u, hu⟩ := liftedCovector_invertible x
    refine ((NormedSpace.isVonNBounded_ball ℝ ℝ (cuspFactor p x)).image
      u.symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨u v, ?_, u.symm_apply_apply v⟩
    change cuspInner p x v v < 1 at hv
    rw [cuspInner_apply, ← pow_two, ← hu] at hv
    change (u v / cuspFactor p x) ^ 2 < 1 at hv
    have habs := abs_lt_of_sq_lt_sq (by simpa only [one_pow] using hv :
      (u v / cuspFactor p x) ^ 2 < 1 ^ 2) (by norm_num : (0 : ℝ) ≤ 1)
    rw [abs_div, abs_of_pos (cuspFactor_pos p x)] at habs
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, one_mul] using
      (div_lt_iff₀ (cuspFactor_pos p x)).mp habs
  continuous := cuspInner_continuous p

private abbrev CoverIndex := Fin (chartCover (n := 1) (M := LiftCircle.{u})).card

private theorem cover_nonempty : 0 < (chartCover (n := 1) (M := LiftCircle.{u})).card := by
  have h : ∃ t : Finset LiftCircle.{u}, (univ : Set LiftCircle.{u}) ⊆ ⋃ i ∈ t, (liftedChart i).source :=
    isCompact_univ.elim_finite_subcover (fun p : LiftCircle.{u} ↦ (liftedChart p).source)
      (fun p ↦ (liftedChart p).open_source)
      (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_chart_source E x⟩)
  have hc := Classical.choose_spec h (mem_univ (ULift.up (1 : Circle) : LiftCircle.{u}))
  obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp hc
  exact Finset.card_pos.mpr ⟨x, hx⟩

private noncomputable def firstIndex : CoverIndex.{u} := ⟨0, cover_nonempty⟩

private noncomputable def firstChart : LiftCircle.{u} := chartCenter firstIndex.{u}

private theorem firstPiece_univ : chartPiece firstIndex.{u} = (univ : Set E) := by
  ext y
  change y ∈ (liftedChart firstChart.{u}).target ∩ (liftedChart firstChart.{u}).symm ⁻¹'
    (⋂ j < firstIndex.{u}, (liftedChart (chartCenter j)).sourceᶜ) ↔ y ∈ (univ : Set E)
  simp [liftedChart_target, firstIndex, Fin.lt_def]

private theorem otherPiece_outside {i : CoverIndex.{u}} (hi : i ≠ firstIndex.{u}) {y : E}
    (hy : y ∈ chartPiece i) :
    (liftedChart (chartCenter i)).symm y ∉ (liftedChart firstChart.{u}).source := by
  have hlt : firstIndex.{u} < i := by
    change 0 < i.val
    by_contra! he
    exact hi (Fin.ext (Nat.eq_zero_of_le_zero he))
  have hy' : (liftedChart (chartCenter i)).symm y ∈ ⋂ j < i, (liftedChart (chartCenter j)).sourceᶜ :=
    hy.2
  exact mem_iInter.mp (mem_iInter.mp hy' firstIndex.{u}) hlt

private theorem pairing_first {k : ℕ} (g : Metric (n := 1) LiftCircle.{u})
    (α β : LiftCircle.{u} → E → E [⋀^Fin k]→L[ℝ] ℝ)
    (hβ : ∀ i : CoverIndex.{u}, i ≠ firstIndex.{u} → ∀ y ∈ chartPiece i, β (chartCenter i) y = 0) :
    pairing g α β = ∫ y : E,
      coordinatePair (chartGram g firstChart.{u} y) (α firstChart.{u} y) (β firstChart.{u} y) *
        Real.sqrt (chartGram g firstChart.{u} y).det := by
  classical
  unfold pairing
  rw [Finset.sum_eq_single firstIndex.{u}]
  · rw [firstPiece_univ, Measure.restrict_univ]
    rfl
  · intro i _ hi
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro y hy
    change coordinatePair (chartGram g (chartCenter i) y) (α (chartCenter i) y)
      (β (chartCenter i) y) * Real.sqrt (chartGram g (chartCenter i) y).det = 0
    rw [hβ i hi y hy]
    simp [coordinatePair]
  · simp

private theorem test_off_first {f : ℝ → ℝ} (hf : HasCompactSupport f) {i : CoverIndex.{u}}
    (hi : i ≠ firstIndex.{u}) {y : E} (hy : y ∈ chartPiece i) :
    inChart (functionForm (extendOnChart firstChart.{u} f)) (chartCenter i) =ᶠ[𝓝 y]
      (fun _ ↦ 0) := by
  have h := extendOnChart_eventually_outside firstChart.{u} hf (otherPiece_outside hi hy)
  have hy' : y ∈ (liftedChart (chartCenter i)).target := hy.1
  have he := h.comp_tendsto ((liftedChart (chartCenter i)).continuousAt_symm hy')
  filter_upwards [he] with z hz
  rw [inChart_functionForm]
  change extendOnChart firstChart.{u} f ((liftedChart (chartCenter i)).symm z) = 0 at hz
  rw [hz]
  ext v
  rfl

private theorem test_first (f : ℝ → ℝ) :
    inChart (functionForm (extendOnChart firstChart.{u} f)) firstChart.{u} = fun y ↦
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f (coord y)) := by
  funext y
  rw [inChart_functionForm, extendOnChart_apply]

private theorem test_derivative_first {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (y : E) :
    extDerivWithin (inChart (functionForm (extendOnChart firstChart.{u} f)) firstChart.{u})
      (liftedChart firstChart.{u}).target y (fun _ ↦ basisVector) = deriv f (coord y) := by
  rw [test_first, liftedChart_target, extDerivWithin_univ, extDeriv_constOfIsEmpty]
  let c : E →L[ℝ] ℝ := coord.toContinuousLinearEquiv.toContinuousLinearMap
  change (fderiv ℝ (f ∘ (c : E → ℝ)) y) basisVector = _
  rw [fderiv_comp y (hf.differentiable (by simp) (c y)) c.differentiableAt, c.fderiv]
  change (fderiv ℝ f (coord y)) (coord basisVector) = _
  rw [coord_basisVector, fderiv_apply_one_eq_deriv]

private theorem coordinatePair_zero (G : Matrix (Fin 1) (Fin 1) ℝ) (a b : ℝ) :
    coordinatePair G (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) a)
      (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) b) = a * b := by
  classical
  simp [coordinatePair, Matrix.det_fin_zero]

private theorem coordinatePair_one (G : Matrix (Fin 1) (Fin 1) ℝ)
    (α β : E [⋀^Fin 1]→L[ℝ] ℝ) :
    coordinatePair G α β =
      α (fun _ ↦ basisVector) * β (fun _ ↦ basisVector) * (G 0 0)⁻¹ := by
  classical
  simp only [coordinatePair, Fintype.sum_unique, Matrix.det_fin_one,
    Matrix.submatrix_apply, Nat.factorial_one, Nat.cast_one, one_pow, div_one]
  change α (fun _ ↦ basisVector) * β (fun _ ↦ basisVector) * G⁻¹ 0 0 = _
  rw [Matrix.inv_def, Matrix.adjugate_fin_one, Matrix.det_fin_one]
  simp [Matrix.smul_apply, Ring.inverse_eq_inv]

private noncomputable def firstComponent (y : E) : ℝ :=
  (liftedCovector ((liftedChart firstChart.{u}).symm y)) (chartFrame firstChart.{u} y basisVector)

private theorem firstComponent_continuous : Continuous firstComponent.{u} := by
  change Continuous (fun y : E ↦
    ((liftedCovector ((liftedChart firstChart.{u}).symm y)).comp (chartFrame firstChart.{u} y)) basisVector)
  exact (inLiftedChartCovector_smooth firstChart.{u}).continuous.clm_apply continuous_const

private theorem firstComponent_ne (y : E) : firstComponent.{u} y ≠ 0 := by
  let p := firstChart.{u}
  let x := (liftedChart p).symm y
  have hx : x ∈ (trivializationAt E LT.{u} p).baseSet :=
    (liftedChart p).map_target (by simp [liftedChart_target])
  let u := (trivializationAt E LT.{u} p).continuousLinearEquivAt ℝ x hx
  obtain ⟨v, hv⟩ := liftedCovector_invertible x
  have hb : basisVector ≠ 0 := by
    intro h
    have h' := congrArg (fun z : E ↦ coord z) h
    simp [coord_basisVector] at h'
  change liftedCovector x (chartFrame p y basisVector) ≠ 0
  rw [liftedChartFrame_eq, ← Trivialization.symm_continuousLinearEquivAt_eq' _ hx, ← hv]
  exact fun h ↦ hb ((u.symm.trans v).injective (h.trans (map_zero (u.symm.trans v)).symm))

private noncomputable def firstDensity (y : E) : ℝ :=
  |firstComponent.{u} y| / cuspFactor firstChart.{u} ((liftedChart firstChart.{u}).symm y)

private theorem firstDensity_pos (y : E) : 0 < firstDensity.{u} y :=
  div_pos (abs_pos.mpr (firstComponent_ne.{u} y)) (cuspFactor_pos _ _)

private theorem firstDensity_continuous : Continuous firstDensity.{u} := by
  have hc : Continuous (liftedChart firstChart.{u}).symm :=
    continuous_iff_continuousAt.mpr fun y ↦
      (liftedChart firstChart.{u}).continuousAt_symm (by simp [liftedChart_target])
  exact firstComponent_continuous.abs.div
    ((cuspFactor_continuous firstChart.{u}).comp hc) (fun y ↦ (cuspFactor_pos _ _).ne')

private theorem firstGram (y : E) :
    chartGram (cuspMetric firstChart.{u}) firstChart.{u} y 0 0 = (firstDensity.{u} y) ^ 2 := by
  change cuspInner firstChart.{u} ((liftedChart firstChart.{u}).symm y)
    (chartFrame firstChart.{u} y basisVector) (chartFrame firstChart.{u} y basisVector) = _
  rw [cuspInner_apply, ← pow_two]
  change (firstComponent.{u} y / cuspFactor firstChart.{u} ((liftedChart firstChart.{u}).symm y)) ^ 2 = _
  rw [← sq_abs (firstComponent.{u} y / _), abs_div, abs_of_pos (cuspFactor_pos _ _), firstDensity]

private theorem firstGram_sqrt (y : E) :
    Real.sqrt (chartGram (cuspMetric firstChart.{u}) firstChart.{u} y).det = firstDensity.{u} y := by
  rw [Matrix.det_fin_one, firstGram.{u}, Real.sqrt_sq (firstDensity_pos.{u} y).le]

private theorem integral_coord (F : E → ℝ) :
    (∫ y : E, F y) = ∫ t : ℝ, F (coord.symm t) :=
  (coord.symm.measurePreserving.integral_comp
    coord.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding F).symm

private theorem test_square_integral {f : ℝ → ℝ} (hf : HasCompactSupport f) :
    pairing (cuspMetric firstChart.{u}) (inChart (functionForm (extendOnChart firstChart.{u} f)))
        (inChart (functionForm (extendOnChart firstChart.{u} f))) =
      ∫ t : ℝ, f t ^ 2 * firstDensity.{u} (coord.symm t) := by
  rw [pairing_first _ _ _ (fun i hi y hy ↦ (test_off_first hf hi hy).self_of_nhds),
    integral_coord]
  apply integral_congr_ae
  exact Eventually.of_forall fun t ↦ by
    dsimp only
    rw [test_first]
    dsimp only
    rw [coordinatePair_zero, firstGram_sqrt.{u}, coord.apply_symm_apply, pow_two]

private theorem test_linear_integral {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    pairing (cuspMetric firstChart.{u}) (inChart circleForm)
      (fun p ↦ extDerivWithin (inChart (functionForm (extendOnChart firstChart.{u} f)) p)
        (liftedChart p).target) =
      ∫ t : ℝ, (firstComponent.{u} (coord.symm t) / |firstComponent.{u} (coord.symm t)|) *
        (cuspFactor firstChart.{u} (chartParam firstChart.{u} t) * deriv f t) := by
  rw [pairing_first, integral_coord]
  · apply integral_congr_ae
    exact Eventually.of_forall fun t ↦ by
      dsimp only
      rw [coordinatePair_one, test_derivative_first hf, coord.apply_symm_apply, firstGram.{u},
        firstGram_sqrt.{u}]
      change firstComponent.{u} (coord.symm t) * deriv f t * ((firstDensity.{u} (coord.symm t)) ^ 2)⁻¹ *
        firstDensity.{u} (coord.symm t) = _
      have hd := (firstDensity_pos.{u} (coord.symm t)).ne'
      have ha := (cuspFactor_pos firstChart.{u} (chartParam firstChart.{u} t)).ne'
      have hb := (abs_pos.mpr (firstComponent_ne.{u} (coord.symm t))).ne'
      calc
        _ = firstComponent.{u} (coord.symm t) * deriv f t / firstDensity.{u} (coord.symm t) := by
          field_simp
        _ = _ := by
          change _ / (|firstComponent.{u} (coord.symm t)| /
            cuspFactor firstChart.{u} (chartParam firstChart.{u} t)) = _
          field_simp
  · intro i hi y hy
    change extDerivWithin (inChart (functionForm (extendOnChart firstChart.{u} f)) (chartCenter i))
      (liftedChart (chartCenter i)).target y = 0
    rw [(test_off_first hc hi hy).extDerivWithin_eq_nhds]
    simp [extDerivWithin, ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply]

private theorem cusp_not_in_domain : ¬ InCodifferentialDomain (cuspMetric firstChart.{u}) circleForm := by
  rintro ⟨C, hC, htest⟩
  let θ : ℝ → ℝ := fun t ↦ firstComponent.{u} (coord.symm t)
  have hθ : Continuous θ := firstComponent_continuous.comp coord.symm.continuous
  let B := |θ 0| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : ∀ᶠ t in 𝓝 0, |θ t| < B :=
    hθ.abs.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨s, hs, hsign⟩ : ∃ s : ℝ, |s| = 1 ∧ ∀ᶠ t in 𝓝 0, θ t / |θ t| = s := by
    rcases lt_or_gt_of_ne (firstComponent_ne.{u} (coord.symm (0 : ℝ))) with h | h
    · refine ⟨-1, by simp, ?_⟩
      have ht : ∀ᶠ t in 𝓝 0, θ t < 0 := hθ.continuousAt.eventually_lt continuousAt_const h
      exact ht.mono fun t ht' ↦ by rw [abs_of_neg ht', div_neg_self ht'.ne]
    · refine ⟨1, by simp, ?_⟩
      have ht : ∀ᶠ t in 𝓝 0, 0 < θ t := continuousAt_const.eventually_lt hθ.continuousAt h
      exact ht.mono fun t ht' ↦ by rw [abs_of_pos ht', div_self ht'.ne']
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.mp (hsign.and hb)
  obtain ⟨f, hf, hfs, hfineq⟩ :=
    local_unbounded (min r 1) (C * Real.sqrt B) (lt_min hr zero_lt_one) (by positivity)
  have hc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (hfs.trans Ioo_subset_Icc_self)
  have hf2 : HasCompactSupport (fun t ↦ f t ^ 2) := by
    simp only [pow_two]
    change HasCompactSupport (f * f)
    exact hc.mul_right
  have hlocal (t : ℝ) (ht : t ∈ tsupport f) :
      θ t / |θ t| = s ∧ |θ t| < B ∧ cuspFactor firstChart.{u} (chartParam firstChart.{u} t) = weight t := by
    have hx := hfs ht
    have habs : |t| ≤ 1 := by
      rw [abs_of_pos hx.1]
      exact hx.2.le.trans (min_le_right r 1)
    have ht' : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2.trans_le (min_le_left r 1)
    have hl := hr' t ht'
    have h1 := cuspFactor_local firstChart.{u} (coord.symm t)
    rw [coord.apply_symm_apply] at h1
    exact ⟨hl.1, hl.2, h1 habs⟩
  have hlin :
      (∫ t : ℝ, (θ t / |θ t|) * (cuspFactor firstChart.{u} (chartParam firstChart.{u} t) * deriv f t)) =
        s * ∫ t : ℝ, weight t * deriv f t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun t ↦ by
      dsimp only
      by_cases ht : t ∈ tsupport f
      · rw [(hlocal t ht).1, (hlocal t ht).2.2]
      · have hzero : deriv f t = 0 := notMem_support.mp (fun h ↦ ht (support_deriv_subset h))
        simp [hzero]
  have hsq : (∫ t : ℝ, f t ^ 2 * firstDensity.{u} (coord.symm t)) ≤ B * ∫ t : ℝ, f t ^ 2 := by
    rw [← integral_const_mul]
    have hcont : Continuous (fun t ↦ f t ^ 2) := hf.continuous.pow 2
    have hd := firstDensity_continuous.comp coord.symm.continuous
    apply integral_mono ((hcont.mul hd).integrable_of_hasCompactSupport hf2.mul_right)
      ((continuous_const.mul hcont).integrable_of_hasCompactSupport hf2.mul_left)
    intro t
    change f t ^ 2 * firstDensity.{u} (coord.symm t) ≤ B * f t ^ 2
    by_cases ht : t ∈ tsupport f
    · rw [mul_comm B]
      have hden : firstDensity.{u} (coord.symm t) ≤ B :=
        (div_le_self (abs_nonneg (θ t)) (one_le_cuspFactor firstChart.{u} (chartParam firstChart.{u} t))).trans
          (hlocal t ht).2.1.le
      exact mul_le_mul_of_nonneg_left hden (sq_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport ht]
  have H := htest (functionForm (extendOnChart firstChart.{u} f))
    (functionForm_smooth (extendOnChart_smooth firstChart.{u} hf hc))
  change |pairing (cuspMetric firstChart.{u}) (inChart circleForm)
      (fun p ↦ extDerivWithin (inChart (functionForm (extendOnChart firstChart.{u} f)) p)
        (liftedChart p).target)| ≤ C * Real.sqrt
      (pairing (cuspMetric firstChart.{u}) (inChart (functionForm (extendOnChart firstChart.{u} f)))
        (inChart (functionForm (extendOnChart firstChart.{u} f)))) at H
  rw [test_linear_integral hf hc, test_square_integral hc] at H
  change |∫ t : ℝ, (θ t / |θ t|) * (cuspFactor firstChart.{u} (chartParam firstChart.{u} t) * deriv f t)| ≤ _ at H
  rw [hlin, abs_mul, hs, one_mul] at H
  have hsqrt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) hC
  rw [Real.sqrt_mul hB.le, ← mul_assoc] at hsqrt
  exact (not_lt_of_ge (H.trans hsqrt)) hfineq

end OMA.Mo259537

open OMA.Mo259537 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_259537.main) := by
  intro h
  exact cusp_not_in_domain (h (n := 1) (M := LiftCircle)
    ⟨circleForm, circleForm_smooth, circleForm_nonzero⟩ (cuspMetric firstChart) 0 (by decide)
    circleForm circleForm_smooth)
