import OMAStatements.S_mo_284201

/-
Crux. For every pair of universe levels u and v, put E = ULift.{u} ℝ,
M = ULift.{v} (AddCircle (2 : ℝ)), and q(x) = ULift.up (x : AddCircle (2 : ℝ)).
With the usual quotient metric on M and lifted Euclidean norm on E, there
exist a charted space structure over E, a C∞ manifold structure, and a C∞
Riemannian tangent bundle on M such that the quotient metric is its
Riemannian distance and HasSectionalCurvatureAtMost (E := E) (M := M) 1 holds.
The intended charts are inverses of q on intervals (a,a+2), for all a : ℝ.
The tangent metric is Euclidean in those charts, and the connection is
ordinary differentiation of the components in those charts. The quotient
metric satisfies dist (q x) (q y) = |x-y| whenever |x-y| ≤ 1, for all x y : ℝ.
-/

open Bundle Manifold Set Filter Bornology MeasureTheory IsManifold
open scoped ContDiff Manifold Topology ENNReal

universe u v

namespace OMA.Mo284201

noncomputable section

private abbrev Model := ULift.{u} ℝ
private abbrev FlatCircle := ULift.{v} (AddCircle (2 : ℝ))

private instance periodPos : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

private def q (x : ℝ) : FlatCircle.{v} := ⟨(x : AddCircle (2 : ℝ))⟩

private theorem q_surj : Function.Surjective q.{v} := by
  rintro ⟨z⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact ⟨x, rfl⟩

private theorem q_zero : q.{v} 0 = 0 := rfl

private theorem q_dist {x y : ℝ} (h : |x - y| ≤ 1) :
    dist (q.{v} x) (q.{v} y) = |x - y| := by
  change dist (x : AddCircle (2 : ℝ)) (y : AddCircle (2 : ℝ)) = _
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff 2 (by norm_num)).2 (by simpa using h)

private theorem q_translate {x y z : ℝ} (h : q.{v} y = q.{v} x) :
    q.{v} (z + (y - x)) = q.{v} z := by
  have hh := congrArg ULift.down h
  change (y : AddCircle (2 : ℝ)) = (x : AddCircle (2 : ℝ)) at hh
  apply ULift.ext
  change (↑(z + (y - x)) : AddCircle (2 : ℝ)) = ↑z
  rw [AddCircle.coe_add, AddCircle.coe_sub, hh, sub_self, add_zero]

private def liftChart (a : ℝ) : OpenPartialHomeomorph Model.{u} FlatCircle.{v} :=
  Homeomorph.ulift.transOpenPartialHomeomorph
    ((AddCircle.openPartialHomeomorphCoe (2 : ℝ) a).transHomeomorph Homeomorph.ulift.symm)

private theorem liftChart_apply (a : ℝ) (x : Model.{u}) :
    liftChart.{u,v} a x = q x.down := rfl

private theorem liftChart_source (a : ℝ) (x : Model.{u}) :
    x ∈ (liftChart.{u,v} a).source ↔ x.down ∈ Ioo a (a + 2) := Iff.rfl

private def cut (x : FlatCircle.{v}) : ℝ := (q_surj x).choose - 1

private theorem cut_mem (x : FlatCircle.{v}) :
    x ∈ (liftChart.{u,v} (cut x)).target := by
  have hx := (q_surj x).choose_spec
  have hs : ULift.up (q_surj x).choose ∈ (liftChart.{u,v} (cut x)).source := by
    rw [liftChart_source]
    change (q_surj x).choose ∈ Ioo ((q_surj x).choose - 1) ((q_surj x).choose - 1 + 2)
    constructor <;> linarith
  have ht := (liftChart.{u,v} (cut x)).map_source hs
  rw [liftChart_apply] at ht
  rwa [hx] at ht

private instance : ChartedSpace Model.{u} FlatCircle.{v} where
  atlas := range fun a : ℝ ↦ (liftChart.{u,v} a).symm
  chartAt x := (liftChart.{u,v} (cut x)).symm
  mem_chart_source x := cut_mem.{u,v} x
  chart_mem_atlas x := ⟨cut x, rfl⟩

private theorem liftChart_eventually (b : ℝ) (x : Model.{u})
    (hx : q.{v} x.down ∈ (liftChart.{u,v} b).target) :
    ∀ᶠ y in 𝓝 x, (liftChart.{u,v} b).symm (q y.down) =
      y + ((liftChart.{u,v} b).symm (q x.down) - x) := by
  let z := (liftChart.{u,v} b).symm (q x.down)
  have hz : z ∈ (liftChart.{u,v} b).source := (liftChart b).map_target hx
  have he : q.{v} z.down = q x.down := (liftChart b).right_inv hx
  have hcont : Continuous fun y : Model.{u} ↦ y + (z - x) :=
    continuous_id.add continuous_const
  have hn : ∀ᶠ y in 𝓝 x, y + (z - x) ∈ (liftChart.{u,v} b).source :=
    hcont.continuousAt.preimage_mem_nhds
      ((liftChart b).open_source.mem_nhds (by simpa using hz))
  filter_upwards [hn] with y hy
  have hy' := (liftChart b).left_inv hy
  rw [liftChart_apply] at hy'
  change (liftChart.{u,v} b).symm (q (y.down + (z.down - x.down))) = y + (z - x) at hy'
  rwa [q_translate he] at hy'

private instance : IsManifold 𝓘(ℝ, Model.{u}) ∞ FlatCircle.{v} := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  change e ∈ range (fun a : ℝ ↦ (liftChart.{u,v} a).symm) at he
  change e' ∈ range (fun a : ℝ ↦ (liftChart.{u,v} a).symm) at he'
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  intro x hx
  have hx' : q.{v} x.down ∈ (liftChart.{u,v} b).target := hx.1.2
  change ContDiffWithinAt ℝ ∞ (fun y : Model.{u} ↦ (liftChart.{u,v} b).symm (q y.down)) _ x
  have h : ContDiff ℝ ∞ (fun y : Model.{u} ↦
      y + ((liftChart.{u,v} b).symm (q x.down) - x)) := contDiff_id.add contDiff_const
  exact (h.contDiffAt.congr_of_eventuallyEq (liftChart_eventually b x hx')).contDiffWithinAt

private abbrev modelI : ModelWithCorners ℝ Model.{u} Model.{u} := 𝓘(ℝ, Model.{u})

private abbrev Fiber (x : FlatCircle.{v}) := TangentSpace modelI.{u} x

private def proj (x : Model.{u}) : FlatCircle.{v} := q x.down

private theorem proj_cont : Continuous (proj.{u,v}) :=
  Homeomorph.ulift.symm.continuous.comp
    ((AddCircle.continuous_mk' (2 : ℝ)).comp Homeomorph.ulift.continuous)

private theorem proj_chart (x : Model.{u}) :
    ∀ᶠ y in 𝓝 x,
      extChartAt modelI.{u} (proj.{u,v} x) (proj.{u,v} y) =
        y + (extChartAt modelI.{u} (proj.{u,v} x) (proj.{u,v} x) - x) :=
  liftChart_eventually (cut (proj.{u,v} x)) x (cut_mem.{u,v} (proj x))

private theorem proj_smooth : ContMDiff modelI.{u} modelI.{u} ∞ proj.{u,v} := by
  intro x
  rw [contMDiffAt_iff, extChartAt_model_space_eq_id]
  refine ⟨proj_cont.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞
    (fun y ↦ extChartAt modelI.{u} (proj.{u,v} x) (proj.{u,v} y)) _ x
  have h : ContDiff ℝ ∞ (fun y : Model.{u} ↦
      y + (extChartAt modelI.{u} (proj.{u,v} x) (proj.{u,v} x) - x)) :=
    contDiff_id.add contDiff_const
  exact (h.contDiffAt.congr_of_eventuallyEq (proj_chart x)).contDiffWithinAt

private theorem proj_deriv (x : Model.{u}) :
    mfderiv modelI.{u} modelI.{u} proj.{u,v} x = ContinuousLinearMap.id ℝ Model.{u} := by
  have h := (proj_smooth.{u,v} x).mdifferentiableAt (by simp)
  rw [h.mfderiv, writtenInExtChartAt, extChartAt_model_space_eq_id]
  simp only [modelI, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  change fderiv ℝ (fun y ↦ extChartAt modelI.{u} (proj.{u,v} x) (proj.{u,v} y)) x = _
  exact (((hasFDerivAt_id x).add_const _).congr_of_eventuallyEq (proj_chart x)).fderiv

private theorem coord_change (a b x : FlatCircle.{v}) (ha : x ∈ (chartAt Model.{u} a).source)
    (hb : x ∈ (chartAt Model.{u} b).source) :
    tangentCoordChange modelI.{u} a b x = ContinuousLinearMap.id ℝ Model.{u} := by
  have hax : proj.{u,v} (extChartAt modelI.{u} a x) = x :=
    (chartAt Model.{u} a).left_inv ha
  rw [tangentCoordChange_def]
  simp only [modelI, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  change fderiv ℝ (fun y : Model.{u} ↦ (liftChart.{u,v} (cut b)).symm (q y.down))
    (extChartAt modelI.{u} a x) = _
  have he := liftChart_eventually (cut b) (extChartAt modelI.{u} a x)
    (by rw [← show proj.{u,v} (extChartAt modelI.{u} a x) = x from hax] at hb; exact hb)
  exact (((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq he).fderiv

private theorem tangentTriv (a x : FlatCircle.{v}) (h : x ∈ (chartAt Model.{u} a).source) :
    (trivializationAt Model.{u} (Fiber.{u,v}) a).continuousLinearMapAt ℝ x =
      ContinuousLinearMap.id ℝ Model.{u} := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core h]
  exact coord_change x a x (mem_chart_source _ _) h

private theorem tangentTriv_symm (a x : FlatCircle.{v}) (h : x ∈ (chartAt Model.{u} a).source) :
    (trivializationAt Model.{u} (Fiber.{u,v}) a).symmL ℝ x =
      ContinuousLinearMap.id ℝ Model.{u} := by
  rw [TangentBundle.symmL_trivializationAt_eq_core h]
  exact coord_change a x x h (mem_chart_source _ _)

private instance : InnerProductSpace ℝ Model.{u} where
  inner x y := inner ℝ x.down y.down
  norm_sq_eq_re_inner x := norm_sq_eq_re_inner x.down
  conj_inner_symm x y := inner_conj_symm x.down y.down
  add_left x y z := inner_add_left x.down y.down z.down
  smul_left x y r := inner_smul_left x.down y.down r

private instance : FiniteDimensional ℝ Model.{u} :=
  FiniteDimensional.of_injective
    (LinearIsometryEquiv.ulift ℝ ℝ : Model.{u} ≃ₗᵢ[ℝ] ℝ).toLinearEquiv.toLinearMap
    (LinearIsometryEquiv.ulift ℝ ℝ : Model.{u} ≃ₗᵢ[ℝ] ℝ).injective

private def flatInner : Model.{u} →L[ℝ] Model.{u} →L[ℝ] ℝ := innerSL ℝ

private def flatMetric : ContMDiffRiemannianMetric modelI.{u} ∞ Model.{u} (Fiber.{u,v}) where
  inner _ := flatInner
  symm _ v w := by
    change @inner ℝ Model.{u} _ v w = @inner ℝ Model.{u} _ w v
    exact real_inner_comm _ _
  pos _ v hv := by
    change 0 < @inner ℝ Model.{u} _ v v
    exact real_inner_self_pos.2 hv
  isVonNBounded x := by
    change IsVonNBounded ℝ {v : Model.{u} | inner ℝ v v < 1}
    have he : Metric.ball (0 : Model.{u}) 1 = {v : Model.{u} | inner ℝ v v < 1} := by
      ext v
      simp only [Metric.mem_ball, dist_zero_right, norm_eq_sqrt_real_inner, mem_ofPred_eq]
      simpa only [Real.sqrt_one] using (Real.sqrt_lt_sqrt_iff (real_inner_self_nonneg (x := v))
        (y := (1 : ℝ)))
    rw [← he]
    exact NormedSpace.isVonNBounded_ball ℝ Model.{u} 1
  contMDiff := by
    intro x
    apply (Bundle.contMDiffAt_section x).2
    refine (contMDiffAt_const (c := flatInner.{u})).congr_of_eventuallyEq ?_
    filter_upwards [(chartAt Model.{u} x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
    ext a b
    have hbase : y ∈ (trivializationAt (Model.{u} →L[ℝ] ℝ)
        (fun z : FlatCircle.{v} => Fiber.{u,v} z →L[ℝ] ℝ) x).baseSet := by
      simp [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet, hy,
        Trivial.fiberBundle_trivializationAt']
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      tangentTriv_symm x y hy, ContinuousLinearMap.comp_apply]
    let e : Trivialization (Model.{u} →L[ℝ] ℝ)
        (π (Model.{u} →L[ℝ] ℝ) (fun z : FlatCircle.{v} => Fiber.{u,v} z →L[ℝ] ℝ)) :=
      trivializationAt (Model.{u} →L[ℝ] ℝ) (fun z ↦ Fiber.{u,v} z →L[ℝ] ℝ) x
    have : e.IsLinear ℝ := inferInstanceAs ((trivializationAt (Model.{u} →L[ℝ] ℝ)
      (fun z ↦ Fiber.{u,v} z →L[ℝ] ℝ) x).IsLinear ℝ)
    let L : Fiber.{u,v} y →L[ℝ] ℝ := flatInner.{u} a
    change (e.continuousLinearMapAt ℝ y L : Model.{u} →L[ℝ] ℝ) b = (flatInner.{u} a) b
    have hmap := Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
      (R := ℝ) (B := FlatCircle.{v}) (F := Model.{u} →L[ℝ] ℝ)
      (E := fun z : FlatCircle.{v} ↦ Fiber.{u,v} z →L[ℝ] ℝ)
      e (show y ∈ e.baseSet from hbase) L
    calc
      _ = (e ⟨y, L⟩).2 b := congrArg (fun G : Model.{u} →L[ℝ] ℝ ↦ G b) hmap
      _ = _ := by
        simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
          tangentTriv_symm x y hy, Trivial.fiberBundle_trivializationAt', e, L] <;> rfl

private instance : RiemannianBundle (Fiber.{u,v}) := ⟨flatMetric.toRiemannianMetric⟩

private instance : IsContMDiffRiemannianBundle modelI.{u} ∞ Model.{u} (Fiber.{u,v}) :=
  inferInstanceAs (letI : RiemannianBundle (Fiber.{u,v}) := ⟨flatMetric.toRiemannianMetric⟩
    IsContMDiffRiemannianBundle modelI.{u} ∞ Model.{u} (Fiber.{u,v}))

private theorem section_coords (σ : (x : FlatCircle.{v}) → Fiber.{u,v} x) (x : FlatCircle.{v}) :
    (fun y ↦ (trivializationAt Model.{u} Fiber.{u,v} x ⟨y, σ y⟩).2)
      =ᶠ[𝓝 x] (fun y ↦ (σ y : Model.{u})) := by
  filter_upwards [(chartAt Model.{u} x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
  rw [← Bundle.Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _
    (show y ∈ (trivializationAt Model.{u} Fiber.{u,v} x).baseSet from hy),
    tangentTriv x y hy]
  rfl

private theorem section_diff {σ : (x : FlatCircle.{v}) → Fiber.{u,v} x} {x : FlatCircle.{v}}
    (hσ : MDifferentiableAt modelI.{u} (modelI.{u}.prod modelI.{u})
      (fun y ↦ (⟨y, σ y⟩ : TotalSpace Model.{u} Fiber.{u,v})) x) :
    MDifferentiableAt modelI.{u} modelI.{u} (fun y ↦ (σ y : Model.{u})) x :=
  (section_coords σ x).mdifferentiableAt_iff.mp
    ((mdifferentiableAt_section (F := Model.{u}) modelI.{u} σ).mp hσ)

private def flatCov : CovariantDerivative modelI.{u} Model.{u} Fiber.{u,v} where
  toFun σ x := mvfderiv modelI.{u} (fun y ↦ (σ y : Model.{u})) x
  isCovariantDerivativeOnUniv := by
    constructor
    · intro σ τ x hσ hτ _
      exact mvfderiv_add (section_diff hσ) (section_diff hτ)
    · intro σ g x hσ hg _
      exact mvfderiv_smul hg (section_diff hσ)

set_option maxHeartbeats 600000 in
private theorem flatCov_smooth :
    CovariantDerivative.ContMDiffCovariantDerivative flatCov.{u,v} ∞ := by
  constructor
  constructor
  intro σ hσ
  rw [contMDiffOn_univ] at hσ ⊢
  intro x
  have hs : ContMDiffAt modelI.{u} modelI.{u} ((∞ : ℕ∞ω) + 1)
      (fun y ↦ (σ y : Model.{u})) x :=
    ((Bundle.contMDiffAt_section x).mp (hσ x)).congr_of_eventuallyEq (section_coords σ x).symm
  apply (Bundle.contMDiffAt_section x).mpr
  refine (hs.mfderiv_const (m := ∞) le_rfl).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt Model.{u} x).open_source.mem_nhds (mem_chart_source _ _)] with y hy
  have hm := TangentBundle.continuousLinearMapAt_model_space (𝕜 := ℝ) (F := Model.{u})
    (σ x : Model.{u}) (σ y : Model.{u})
  simp only [inTangentCoordinates, hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    id_eq, tangentTriv x y hy, tangentTriv_symm x y hy,
    hm]
  ext w
  rfl

private theorem fiber_inner (x : FlatCircle.{v}) (a b : Fiber.{u,v} x) :
    inner ℝ a b = a.down * b.down := by
  change inner ℝ a.down b.down = _
  exact Real.inner_apply _ _

private theorem flatCov_torsion : flatCov.{u,v}.torsion = 0 := by
  ext x a b
  let e : Fiber.{u,v} x := ULift.up 1
  have line (w : Fiber.{u,v} x) : ∃ r : ℝ, r • e = w := by
    refine ⟨w.down, ?_⟩
    apply ULift.ext
    change w.down * 1 = w.down
    exact mul_one _
  obtain ⟨s, rfl⟩ := line a
  obtain ⟨t, rfl⟩ := line b
  simp

private def downL : Model.{u} →L[ℝ] ℝ :=
  (LinearIsometryEquiv.ulift ℝ ℝ : Model.{u} ≃ₗᵢ[ℝ] ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private theorem flatCov_compatible : flatCov.{u,v}.IsMetricCompatible := by
  rw [CovariantDerivative.isMetricCompatible_iff]
  intro x X σ τ _ hσ hτ
  let f : FlatCircle.{v} → Model.{u} := fun y ↦ σ y
  let g : FlatCircle.{v} → Model.{u} := fun y ↦ τ y
  have hf := section_diff hσ
  have hg := section_diff hτ
  have hL (a : Model.{u}) : HasMFDerivAt modelI.{u} 𝓘(ℝ, ℝ) downL.{u} a downL.{u} :=
    downL.hasFDerivAt.hasMFDerivAt
  have hf' := (hL (f x)).mdifferentiableAt.comp x hf
  have hg' := (hL (g x)).mdifferentiableAt.comp x hg
  simp only [fiber_inner]
  change mvfderiv modelI.{u} ((downL.{u} ∘ f) * (downL.{u} ∘ g)) x (X x) = _
  rw [mvfderiv_mul hf' hg']
  have hd (a : FlatCircle.{v} → Model.{u}) (ha : MDifferentiableAt modelI.{u} modelI.{u} a x) :
      mvfderiv modelI.{u} (downL.{u} ∘ a) x =
        downL.{u}.comp (mvfderiv modelI.{u} a x) := by
    rw [mvfderiv, mfderiv_comp x (hL (a x)).mdifferentiableAt ha, (hL (a x)).mfderiv]
    rfl
  rw [hd f hf, hd g hg]
  change (σ x).down * (flatCov τ x (X x)).down + (τ x).down * (flatCov σ x (X x)).down =
    (flatCov σ x (X x)).down * (τ x).down + (σ x).down * (flatCov τ x (X x)).down
  ring

private theorem flat_curvature : OMA.S_mo_284201.HasSectionalCurvatureAtMost
    (E := Model.{u}) (M := FlatCircle.{v}) 1 := by
  refine ⟨flatCov, flatCov_smooth, flatCov_compatible, flatCov_torsion, ?_⟩
  intro X Y _ _ x
  simp only [fiber_inner]
  have he : (X x).down * (X x).down * ((Y x).down * (Y x).down) -
      ((X x).down * (Y x).down) ^ 2 = 0 := by ring
  simp [he]

private def modelENorm (w : Model.{u}) : ℝ≥0∞ := ‖w‖ₑ

private theorem fiber_enorm {x : FlatCircle.{v}} (w : Fiber.{u,v} x) :
    ‖w‖ₑ = modelENorm (w : Model.{u}) := by
  change ‖w‖ₑ = ‖w.down‖ₑ
  have hn : ‖w‖ = ‖w.down‖ := by
    rw [norm_eq_sqrt_real_inner, fiber_inner, Real.norm_eq_abs, Real.sqrt_mul_self_eq_abs]
  simpa only [ofReal_norm] using congrArg (fun a : ℝ ↦ ENNReal.ofReal a) hn

private theorem proj_cover : IsCoveringMap proj.{u,v} :=
  ((AddCircle.isCoveringMap_coe (2 : ℝ)).comp_homeomorph Homeomorph.ulift).homeomorph_comp
    Homeomorph.ulift.symm

private theorem proj_edist_le (a b : Model.{u}) :
    edist (proj.{u,v} a) (proj b) ≤ edist a b := by
  rw [edist_dist, edist_dist]
  apply ENNReal.ofReal_le_ofReal
  change dist (a.down : AddCircle (2 : ℝ)) (b.down : AddCircle (2 : ℝ)) ≤ dist a.down b.down
  rw [dist_eq_norm, dist_eq_norm, ← AddCircle.coe_sub]
  exact QuotientAddGroup.norm_mk_le_norm

private theorem proj_lifts_edist (x y : FlatCircle.{v}) :
    ∃ a b : Model.{u}, proj a = x ∧ proj b = y ∧ edist a b = edist x y := by
  obtain ⟨s, rfl⟩ := q_surj x
  obtain ⟨t, rfl⟩ := q_surj y
  let n : ℤ := round ((2 : ℝ)⁻¹ * (t - s))
  let r : ℝ := t - (n : ℝ) * 2
  refine ⟨ULift.up s, ULift.up r, rfl, ?_, ?_⟩
  · apply ULift.ext
    change (↑r : AddCircle (2 : ℝ)) = ↑t
    dsimp only [r]
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, sub_zero]
  · rw [edist_dist, edist_dist]
    congr 1
    change dist s r = dist (s : AddCircle (2 : ℝ)) (t : AddCircle (2 : ℝ))
    rw [dist_comm s r, dist_comm (s : AddCircle (2 : ℝ)), dist_eq_norm, dist_eq_norm,
      ← AddCircle.coe_sub, AddCircle.norm_eq, Real.norm_eq_abs]
    change |r - s| = |t - s - (n : ℝ) * 2|
    congr 1
    dsimp [r]
    ring

private theorem proj_length (γ : ℝ → Model.{u})
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) modelI.{u} 1 γ (Icc 0 1)) :
    pathELength modelI.{u} (proj.{u,v} ∘ γ) 0 1 = pathELength modelI.{u} γ 0 1 := by
  simp only [pathELength_eq_lintegral_mfderivWithin_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [mfderiv_comp_mfderivWithin _ ((proj_smooth.{u,v} _).mdifferentiableAt (by simp))
    (hγ.mdifferentiableOn one_ne_zero _ ht)
    ((uniqueMDiffOn_iff_uniqueDiffOn).mpr (uniqueDiffOn_Icc zero_lt_one) _ ht), proj_deriv]
  let w : TangentSpace modelI.{u} (γ t) :=
    mfderivWithin 𝓘(ℝ, ℝ) modelI.{u} γ (Icc 0 1) t 1
  calc
    _ = modelENorm (w : Model.{u}) := fiber_enorm (x := proj.{u,v} (γ t)) w
    _ = _ := (enorm_tangentSpace_vectorSpace (x := γ t) (v := w)).symm

private theorem smooth_lift {γ : unitInterval → FlatCircle.{v}}
    (hγ : ContMDiff (𝓡∂ 1) modelI.{u} 1 γ) (Γ : C(unitInterval, Model.{u}))
    (hΓ : proj.{u,v} ∘ Γ = γ) :
    ContMDiff (𝓡∂ 1) modelI.{u} 1 Γ := by
  intro s
  let e := liftChart.{u,v} ((Γ s).down - 1)
  have hs : Γ s ∈ e.source := by
    rw [liftChart_source]
    constructor <;> linarith
  have hg : γ s = e (Γ s) := (congrFun hΓ s).symm
  have hchart : e.symm ∈ maximalAtlas modelI.{u} 1 FlatCircle.{v} :=
    subset_maximalAtlas (I := modelI.{u}) ⟨(Γ s).down - 1, rfl⟩
  have H := contMDiffAt_of_mem_maximalAtlas hchart (hg ▸ e.map_source hs)
  refine (H.comp s (hγ s)).congr_of_eventuallyEq ?_
  filter_upwards [Γ.continuous.continuousAt (e.open_source.mem_nhds hs)] with t ht
  have he : γ t = e (Γ t) := (congrFun hΓ t).symm
  exact (e.left_inv ht).symm.trans (congrArg e.symm he.symm)

private instance : IsRiemannianManifold modelI.{u} FlatCircle.{v} := by
  constructor
  intro x y
  apply le_antisymm
  · simp only [riemannianEDist, le_iInf_iff]
    intro γ hγ
    obtain ⟨s, hs⟩ := q_surj x
    let a : Model.{u} := ULift.up s
    have ha : γ 0 = proj.{u,v} a := γ.source.trans hs.symm
    let Γ := proj_cover.{u,v}.liftPath γ a ha
    have hl : proj.{u,v} ∘ Γ = γ := proj_cover.{u,v}.liftPath_lifts γ a ha
    let e : ℝ → Model.{u} := Γ ∘ projIcc 0 1 zero_le_one
    have hΓ := smooth_lift hγ Γ hl
    have he : ContMDiffOn 𝓘(ℝ, ℝ) modelI.{u} 1 e (Icc 0 1) :=
      contMDiffOn_comp_projIcc_iff.mpr hΓ
    rw [lintegral_norm_mfderiv_Icc_eq_pathELength_projIcc]
    have hcomp : proj.{u,v} ∘ e = γ ∘ projIcc 0 1 zero_le_one := by
      rw [← Function.comp_assoc, hl]
    rw [← hcomp, proj_length e he]
    have hx : proj.{u,v} (e 0) = x := by simpa [e] using (congrFun hl 0).trans γ.source
    have hy : proj.{u,v} (e 1) = y := by simpa [e] using (congrFun hl 1).trans γ.target
    rw [← hx, ← hy]
    refine (proj_edist_le (e 0) (e 1)).trans ?_
    rw [IsRiemannianManifold.out (I := modelI.{u})]
    exact riemannianEDist_le_pathELength he rfl rfl zero_le_one
  · obtain ⟨a, b, rfl, rfl, hab⟩ := proj_lifts_edist.{u,v} x y
    let γ := ContinuousAffineMap.lineMap (R := ℝ) a b
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) modelI.{u} 1 γ (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mpr γ.contDiff.contDiffOn
    refine (riemannianEDist_le_pathELength (proj_smooth.of_le (by simp) |>.comp_contMDiffOn hγ)
      (by simp [γ, ContinuousAffineMap.coe_lineMap_eq])
      (by simp [γ, ContinuousAffineMap.coe_lineMap_eq]) zero_le_one).trans_eq ?_
    rw [proj_length _ hγ, pathELength_eq_lintegral_mfderivWithin_Icc]
    simp only [mfderivWithin_eq_fderivWithin, enorm_tangentSpace_vectorSpace]
    exact lintegral_fderiv_lineMap_eq_edist.trans hab

private theorem interval_near (x : unitInterval) {U : Set unitInterval} (hU : U ∈ 𝓝 x) :
    ∃ y ∈ U, y ≠ x := by
  have : Nontrivial unitInterval := ⟨⟨0, 1, by norm_num⟩⟩
  obtain ⟨y, hy, hne⟩ := (preperfect_iff_nhds.mp PerfectSpace.univ_preperfect)
    x (mem_univ _) U hU
  exact ⟨y, hy.1, hne⟩

private theorem local_affine (f : unitInterval → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ a : unitInterval, ∃ U ∈ 𝓝 a, ∀ s ∈ U, ∀ t ∈ U,
      |f s - f t| = |(s : ℝ) - (t : ℝ)| * c) :
    ∃ d b : ℝ, ∀ t : unitInterval, f t = d * (t : ℝ) + b := by
  have localForm (a : unitInterval) :
      ∃ A : ℝ × ℝ, f =ᶠ[𝓝 a] fun t ↦ A.1 * (t : ℝ) + A.2 := by
    obtain ⟨U, hU, hdist⟩ := h a
    have ha := mem_of_mem_nhds hU
    rcases hc.eq_or_lt with hz | hp
    · refine ⟨(0, f a), Filter.mem_of_superset hU ?_⟩
      intro t ht
      exact sub_eq_zero.mp (by simpa [← hz] using hdist t ht a ha)
    · obtain ⟨p, hpU, hpa⟩ := interval_near a hU
      have hp' : (p : ℝ) - (a : ℝ) ≠ 0 := sub_ne_zero.mpr (fun e ↦ hpa (Subtype.ext e))
      have hf' : f p - f a ≠ 0 := by
        intro hz
        have H := hdist p hpU a ha
        rw [hz, abs_zero] at H
        exact (mul_pos (abs_pos.mpr hp') hp).ne' H.symm
      have hsq (s : unitInterval) (hs : s ∈ U) (t : unitInterval) (ht : t ∈ U) :
          (f s - f t)^2 = ((s : ℝ) - (t : ℝ))^2 * c^2 := by
        rw [← sq_abs (f s - f t), ← sq_abs ((s : ℝ) - (t : ℝ)), ← mul_pow, hdist s hs t ht]
      let d := (f p - f a) / ((p : ℝ) - (a : ℝ))
      have hd : d * (f p - f a) = c^2 * ((p : ℝ) - (a : ℝ)) := by
        dsimp only [d]
        field_simp
        linear_combination hsq p hpU a ha
      refine ⟨(d, f a - d * (a : ℝ)), Filter.mem_of_superset hU ?_⟩
      intro t ht
      have hcross : (f p - f a) * (f t - f a) =
          c^2 * ((p : ℝ) - (a : ℝ)) * ((t : ℝ) - (a : ℝ)) := by
        linear_combination (hsq p hpU a ha + hsq t ht a ha - hsq p hpU t ht) / 2
      have hft : f t - f a = d * ((t : ℝ) - (a : ℝ)) := by
        apply mul_left_cancel₀ hf'
        rw [hcross, ← hd]
        ring
      dsimp
      linarith only [hft]
  choose A hA using localForm
  have hunique (x : unitInterval) (a b : ℝ × ℝ)
      (he : (fun t : unitInterval ↦ a.1 * (t : ℝ) + a.2)
        =ᶠ[𝓝 x] (fun t ↦ b.1 * (t : ℝ) + b.2)) : a = b := by
    obtain ⟨y, hy, hyx⟩ := interval_near x he
    have hy' : (y : ℝ) - (x : ℝ) ≠ 0 := sub_ne_zero.mpr (fun e ↦ hyx (Subtype.ext e))
    have hx := he.eq_of_nhds
    have hmul : (a.1 - b.1) * ((y : ℝ) - (x : ℝ)) = 0 := by
      change a.1 * (y : ℝ) + a.2 = b.1 * (y : ℝ) + b.2 at hy
      linear_combination hy - hx
    have he1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hy')
    exact Prod.ext he1 (by rw [he1] at hx; exact add_left_cancel hx)
  have hconst : IsLocallyConstant A := by
    apply (IsLocallyConstant.iff_eventually_eq A).mpr
    intro x
    filter_upwards [(hA x).eventuallyEq_nhds] with y hy
    exact hunique y (A y) (A x) ((hA y).symm.trans hy)
  refine ⟨(A 0).1, (A 0).2, fun t ↦ ?_⟩
  have ht := (hA t).eq_of_nhds
  rw [hconst.apply_eq_of_preconnectedSpace t 0] at ht
  exact ht

open OMA.S_mo_284201

private theorem ball_in_chart (x : FlatCircle.{v}) (hx : x ∈ Metric.ball (q 0) 1) :
    x ∈ (liftChart.{0,v} (-1)).target := by
  change x.down ≠ ((-1 : ℝ) : AddCircle (2 : ℝ))
  intro he
  have he' : x = q.{v} (-1) := ULift.ext _ _ he
  rw [he', Metric.mem_ball, q_dist (by norm_num)] at hx
  norm_num at hx

private theorem q_in_ball {a : ℝ} (ha : |a| < 1) : q.{v} a ∈ Metric.ball (q 0) 1 := by
  rw [Metric.mem_ball, q_dist (by simpa using ha.le), sub_zero]
  exact ha

private theorem segment_unique (b : ℝ) (hb : |b| < 1) :
    IsUniqueGeodesicSegmentIn (Metric.ball (q.{v} 0) 1) (q 0) (q b)
      (fun t ↦ q (b * (t : ℝ))) := by
  have hdist : dist (q.{v} 0) (q b) = |b| := by
    rw [dist_comm, q_dist (by simpa using hb.le), sub_zero]
  constructor
  · refine ⟨by simp, by simp, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      apply q_in_ball
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) t.2.2).trans_lt hb
    · intro s t
      have hst : |(s : ℝ) - (t : ℝ)| ≤ 1 := by
        exact abs_le.mpr ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
      have he : b * (s : ℝ) - b * (t : ℝ) = b * ((s : ℝ) - (t : ℝ)) := by ring
      rw [q_dist (by rw [he, abs_mul]; exact
        (mul_le_of_le_one_right (abs_nonneg _) hst).trans hb.le), he, abs_mul, hdist, mul_comm]
  · intro η hη
    obtain ⟨h0, h1, hB, c, hc, hlocal⟩ := hη
    have hcη : Continuous η := by
      apply continuous_iff_continuousAt.mpr
      intro a
      apply Metric.continuousAt_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := hlocal a
      refine ⟨min δ (ε / (c + 1)), lt_min hδ (by positivity), fun t ht ↦ ?_⟩
      change |(t : ℝ) - (a : ℝ)| < _ at ht
      rw [hd t a ((lt_min_iff.mp ht).1) (by simpa using hδ)]
      have h := (lt_div_iff₀ (by positivity : 0 < c + 1)).mp ((lt_min_iff.mp ht).2)
      nlinarith only [h, abs_nonneg ((t : ℝ) - (a : ℝ))]
    let e := liftChart.{0,v} (-1)
    let f : unitInterval → ℝ := fun t ↦ (e.symm (η t)).down
    have hmem (t : unitInterval) : η t ∈ e.target := ball_in_chart _ (hB ⟨t, rfl⟩)
    have hf : Continuous f := Homeomorph.ulift.continuous.comp
      (e.symm.continuousOn.comp_continuous hcη hmem)
    have hq (t : unitInterval) : q.{v} (f t) = η t := e.right_inv (hmem t)
    have hleft (a : ℝ) (ha : |a| < 1) : (e.symm (q.{v} a)).down = a := by
      have hm : ULift.up a ∈ e.source := by
        rw [liftChart_source]
        obtain ⟨hl, hr⟩ := abs_lt.mp ha
        exact ⟨hl, by linarith⟩
      exact congrArg ULift.down (e.left_inv hm)
    have hf0 : f 0 = 0 := by
      show (e.symm (η 0)).down = 0
      rw [h0]
      exact hleft 0 (by norm_num)
    have hf1 : f 1 = b := by
      show (e.symm (η 1)).down = b
      rw [h1]
      exact hleft b hb
    obtain ⟨d, a, ha⟩ := local_affine f c hc (by
      intro t
      obtain ⟨δ, hδ, hd⟩ := hlocal t
      let U := Metric.ball t δ ∩ f ⁻¹' Metric.ball (f t) (1/2)
      have hU : U ∈ 𝓝 t := inter_mem (Metric.ball_mem_nhds _ hδ)
        (hf.continuousAt (Metric.ball_mem_nhds _ (by norm_num)))
      refine ⟨U, hU, fun s hs w hw ↦ ?_⟩
      have H : |f s - f w| ≤ 1 := by
        have hs' : |f s - f t| < 1/2 := hs.2
        have hw' : |f w - f t| < 1/2 := hw.2
        have ht := abs_sub_le (f s) (f t) (f w)
        rw [abs_sub_comm (f t) (f w)] at ht
        linarith only [hs', hw', ht]
      rw [← q_dist H, hq s, hq w]
      exact hd s w hs.1 hw.1)
    have ha0 : a = 0 := by simpa [hf0] using (ha 0).symm
    have hdb : d = b := by simpa [hf1, ha0] using (ha 1).symm
    funext t
    rw [← hq t, ha t, ha0, hdb, add_zero]

end
end OMA.Mo284201

open OMA.Mo284201

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284201.main) := by
  intro h
  let t : unitInterval := ⟨1/2, by norm_num⟩
  obtain ⟨c, hc, hbound⟩ := h 1 zero_lt_one t
  let ε : ℝ := 1 / (4 * (c + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : 4 * (c + 1) * ε = 1 := by dsimp [ε]; field_simp
  have hε₁ : ε < 1/4 := by nlinarith only [he, mul_pos hc hε]
  let a := 1 - ε
  have ha : 0 < a := by dsimp [a]; linarith
  have ha₁ : a < 1 := by dsimp [a]; linarith
  have hapos : |a| < 1 := by rwa [abs_of_pos ha]
  have haneg : |-a| < 1 := by rwa [abs_neg]
  have hrad : (1 : ℝ) < Real.pi / (2 * Real.sqrt 1) := by
    rw [Real.sqrt_one, mul_one, lt_div_iff₀ (by norm_num)]
    linarith [Real.pi_gt_three]
  let M := FlatCircle
  have hle := hbound Model M flat_curvature (q 0) 1 zero_lt_one hrad
    (q 0) (q a) (q (-a)) (q_in_ball (a := 0) (by norm_num)) (q_in_ball hapos) (q_in_ball haneg)
    _ _ (segment_unique a hapos) (segment_unique (-a) haneg)
  have hm : dist (q (a * (t : ℝ)) : M) (q ((-a) * (t : ℝ))) = a := by
    have hx : a * (t : ℝ) - (-a) * (t : ℝ) = a := by change a*(1/2)-(-a)*(1/2) = _; ring
    rw [q_dist (by rw [hx, abs_of_pos ha]; exact ha₁.le), hx, abs_of_pos ha]
  have hperiod : (q (-a) : M) = q (2 - a) := by
    apply ULift.ext
    change ((-a : ℝ) : AddCircle (2 : ℝ)) = ((2-a : ℝ) : AddCircle (2 : ℝ))
    rw [show 2 - a = -a + 2 by ring, AddCircle.coe_add_period]
  have hends : dist (q (-a) : M) (q a) = 2 * ε := by
    have hx : (2-a) - a = 2 * ε := by dsimp [a]; ring
    rw [hperiod, q_dist (by rw [hx, abs_of_nonneg (by positivity)]; linarith), hx,
      abs_of_nonneg (by positivity)]
  rw [hm, hends] at hle
  dsimp [a] at hle
  nlinarith only [hle, he, hε]
