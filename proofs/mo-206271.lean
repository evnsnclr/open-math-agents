import OMAStatements.S_mo_206271

/-
Crux. Let V = Fin 2 → ℝ and let
G(x) = (cos(x 0) * sin(x 1), sin(x 0) * cos(x 1)) for every x ∈ V.
For every open set U ⊆ V with 0 ∈ U and every map w : V → V continuous at 0,
if w(x) ≠ 0 for every x ∈ U and the lines of w(x) and G(x) coincide for
every x ∈ U with G(x) ≠ 0, then w(0) = 0. For each i ∈ Fin 2, the ith
coordinate of w vanishes on sufficiently small positive multiples of the
ith coordinate vector and hence at 0.
-/

open Bundle Filter Set
open scoped Manifold ContDiff Topology BigOperators
open OMA.S_mo_206271

namespace OMA.Mo206271Counterexample

universe u

private abbrev V := Coordinates 2
private abbrev Plane := ULift.{u} V

private def chart : OpenPartialHomeomorph Plane.{u} V :=
  Homeomorph.ulift.toOpenPartialHomeomorph

private instance : ChartedSpace V Plane.{u} :=
  chart.singletonChartedSpace rfl

private instance : IsManifold (model 2) ∞ Plane.{u} :=
  chart.isManifold_singleton rfl

private instance : SecondCountableTopology Plane.{u} :=
  Homeomorph.ulift.secondCountableTopology

private lemma chart_at (p : Plane.{u}) : chartAt V p = chart := rfl

private lemma ext_chart_apply (p x : Plane.{u}) : extChartAt (model 2) p x = x.down := rfl

private lemma trivialization_snd (p : Plane.{u}) (z : TangentBundle (model 2) Plane.{u}) :
    (trivializationAt V (TangentSpace (model 2)) p z).2 = z.2 := by
  rw [TangentBundle.trivializationAt_apply]
  change fderivWithin ℝ ((extChartAt (model 2) p) ∘
    (extChartAt (model 2) z.1).symm) (Set.range (model 2))
    (extChartAt (model 2) z.1 z.1) z.2 = z.2
  have heq : (extChartAt (model 2) p) ∘ (extChartAt (model 2) z.1).symm = id := by
    funext y
    rfl
  rw [heq]
  simp [fderivWithin_univ]
  rfl

private lemma mem_trivialization_base (p x : Plane.{u}) :
    x ∈ (trivializationAt V (TangentSpace (model 2)) p).baseSet := by
  rw [TangentBundle.trivializationAt_baseSet, chart_at]
  trivial

private lemma trivialization_map (p x : Plane.{u}) (v : TangentSpace (model 2) x) :
    (trivializationAt V (TangentSpace (model 2)) p).continuousLinearMapAt ℝ x v = v :=
  (Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (mem_trivialization_base p x) v).trans
    (trivialization_snd p ⟨x, v⟩)

private lemma trivialization_inverse (p x : Plane.{u}) (v : V) :
    (trivializationAt V (TangentSpace (model 2)) p).symmL ℝ x v = v := by
  change @Eq V ((trivializationAt V (TangentSpace (model 2)) p).symmL ℝ x v) v
  simpa only [trivialization_map] using
    (trivializationAt V (TangentSpace (model 2)) p).continuousLinearMapAt_symmL (R := ℝ)
      (mem_trivialization_base p x) v

private lemma trivial_real_apply (p x : Plane.{u}) (r : ℝ) :
    (trivializationAt ℝ (Bundle.Trivial Plane.{u} ℝ) p).continuousLinearMapAt ℝ x r = r := by
  rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ (show x ∈ Set.univ from trivial)]
  rfl

private noncomputable def f (x : V) : ℝ :=
  Real.sin (x 0) * Real.sin (x 1)

private noncomputable def grad (x : V) : V :=
  fun i => if i = 0 then Real.cos (x 0) * Real.sin (x 1)
    else Real.sin (x 0) * Real.cos (x 1)

private noncomputable def coordinate (i : Fin 2) : V →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private noncomputable def dot : V →L[ℝ] V →L[ℝ] ℝ :=
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (coordinate 0) (coordinate 0) +
  (ContinuousLinearMap.mul ℝ ℝ).bilinearComp (coordinate 1) (coordinate 1)

private lemma dot_apply (v w : V) : dot v w = v 0 * w 0 + v 1 * w 1 := rfl

private noncomputable def dotAt (x : Plane.{u}) :
    TangentSpace (model 2) x →L[ℝ] TangentSpace (model 2) x →L[ℝ] ℝ :=
  dot

private noncomputable def flatMetric : OMA.S_mo_206271.Metric (n := 2) (M := Plane.{u}) where
  inner := dotAt
  symm _ := by
    change ∀ v w : V, dot v w = dot w v
    intro v w
    simp only [dot_apply, mul_comm]
  pos _ := by
    change ∀ v : V, v ≠ 0 → 0 < dot v v
    intro v hv
    rw [dot_apply]
    by_contra! h
    apply hv
    have h0 : v 0 = 0 := mul_self_eq_zero.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    have h1 : v 1 = 0 := mul_self_eq_zero.mp (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
    funext i
    change v i = 0
    fin_cases i
    · exact h0
    · exact h1
  isVonNBounded _ := by
    change Bornology.IsVonNBounded ℝ {v : V | dot v v < 1}
    refine Bornology.IsVonNBounded.subset ?_ (NormedSpace.isVonNBounded_ball ℝ V 1)
    intro v hv
    change dot v v < 1 at hv
    rw [dot_apply] at hv
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff zero_lt_one]
    intro i
    rw [Real.norm_eq_abs]
    apply abs_lt_of_sq_lt_sq _ zero_le_one
    fin_cases i
    · change v 0 ^ 2 < 1 ^ 2
      nlinarith [sq_nonneg (v 1)]
    · change v 1 ^ 2 < 1 ^ 2
      nlinarith [sq_nonneg (v 0)]
  contMDiff := by
    intro p
    refine (Bundle.contMDiffAt_section (s := dotAt) p).2 ?_
    have hc : ContMDiffAt (model 2) 𝓘(ℝ, V →L[ℝ] V →L[ℝ] ℝ) ∞
        (fun _ : Plane.{u} => dot) p := contMDiffAt_const
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, trivialization_inverse]
    have hx : x ∈ (trivializationAt (V →L[ℝ] ℝ)
        (fun y => TangentSpace (model 2) y →L[ℝ] ℝ) p).baseSet := by
      rw [hom_trivializationAt_baseSet]
      exact ⟨mem_trivialization_base p x, Set.mem_univ x⟩
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hx]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, trivialization_inverse, trivial_real_apply]
    rfl

private lemma f_smooth :
    ContMDiff (model 2) 𝓘(ℝ) ∞ (fun x : Plane.{u} => f x.down) := by
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    fun_prop
  intro p
  rw [contMDiffAt_iff]
  refine ⟨hf.continuous.continuousAt.comp continuous_uliftDown.continuousAt, ?_⟩
  change ContDiffWithinAt ℝ ∞ f (Set.range (model 2)) p.down
  exact hf.contDiffAt.contDiffWithinAt

private lemma f_nonzero : (fun x : Plane.{u} => f x.down) ≠ 0 := by
  intro h
  have heq : f (fun _ => Real.pi / 2) = 0 := congrFun h (ULift.up (fun _ => Real.pi / 2))
  simp [f, Real.sin_pi_div_two] at heq

private noncomputable def liftedGrad (x : Plane.{u}) : TangentSpace (model 2) x :=
  grad x.down

private lemma is_gradient :
    IsGradient flatMetric (fun x : Plane.{u} => f x.down) liftedGrad := by
  intro p v
  have hp := (f_smooth p).mdifferentiableAt (by simp)
  rw [hp.mfderiv]
  change V at v
  change dot (grad p.down) v = fderivWithin ℝ f (Set.range (model 2)) p.down v
  rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have h0 := (hasFDerivAt_apply (0 : Fin 2) p.down).sin
  have h1 := (hasFDerivAt_apply (1 : Fin 2) p.down).sin
  have h := (h0.mul h1).fderiv
  change fderiv ℝ f p.down = _ at h
  rw [h]
  simp [dot_apply, grad]
  ring

private lemma density_one (p : Plane.{u}) (y : V) : volumeDensity flatMetric p y = 1 := by
  let x := (extChartAt (model 2) p).symm y
  let frame (i : Fin 2) : TangentSpace (model 2) x :=
    (trivializationAt V (TangentSpace (model 2)) p).symmL ℝ x (Pi.single i 1)
  let mat : Matrix (Fin 2) (Fin 2) ℝ := fun i j => flatMetric.inner x (frame i) (frame j)
  change Real.sqrt mat.det = 1
  have hmat : mat = 1 := by
    ext i j
    change flatMetric.inner x (frame i) (frame j) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    simp only [frame, trivialization_inverse]
    change dot (Pi.single i 1) (Pi.single j 1) = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
    fin_cases i <;> fin_cases j <;> simp [dot_apply]
  rw [hmat, Matrix.det_one, Real.sqrt_one]

private lemma derivative_diagonal (x : V) (i : Fin 2) :
    fderiv ℝ grad x (Pi.single i 1) i = -f x := by
  have h0 := ((hasFDerivAt_apply (0 : Fin 2) x).cos).mul
    ((hasFDerivAt_apply (1 : Fin 2) x).sin)
  have h1 := ((hasFDerivAt_apply (0 : Fin 2) x).sin).mul
    ((hasFDerivAt_apply (1 : Fin 2) x).cos)
  change HasFDerivAt (fun y : V => Real.cos (y 0) * Real.sin (y 1)) _ x at h0
  change HasFDerivAt (fun y : V => Real.sin (y 0) * Real.cos (y 1)) _ x at h1
  have hd : ∀ j : Fin 2, DifferentiableAt ℝ (fun y : V => grad y j) x := by
    intro j
    fin_cases j
    · exact h0.differentiableAt
    · exact h1.differentiableAt
  change fderiv ℝ (fun y j => grad y j) x (Pi.single i 1) i = -f x
  rw [fderiv_pi hd, ContinuousLinearMap.pi_apply]
  fin_cases i
  · change fderiv ℝ (fun y : V => Real.cos (y 0) * Real.sin (y 1)) x (Pi.single 0 1) = _
    rw [h0.fderiv]
    simp [f, mul_comm]
  · change fderiv ℝ (fun y : V => Real.sin (y 0) * Real.cos (y 1)) x (Pi.single 1 1) = _
    rw [h1.fderiv]
    simp [f]

private lemma divergence_eq (p : Plane.{u}) :
    metricDivergence flatMetric liftedGrad p = (-2) * f p.down := by
  let weighted (y : V) : V :=
    let x := (extChartAt (model 2) p).symm y
    volumeDensity flatMetric p y •
      (trivializationAt V (TangentSpace (model 2)) p).continuousLinearMapAt ℝ x (liftedGrad x)
  have hweighted : weighted = grad := by
    funext y
    simp only [weighted, density_one, one_smul]
    exact trivialization_map p _ _
  change (∑ i : Fin 2, fderiv ℝ weighted (extChartAt (model 2) p p) (Pi.single i 1) i) /
    volumeDensity flatMetric p (extChartAt (model 2) p p) = _
  rw [hweighted, density_one, div_one, ext_chart_apply, Fin.sum_univ_two,
    derivative_diagonal, derivative_diagonal]
  ring

private lemma grad_axis_same (i : Fin 2) (t : ℝ) : grad (Pi.single i t) i = 0 := by
  fin_cases i <;> simp [grad]

private lemma grad_axis_ne_zero (i : Fin 2) {t : ℝ} (ht : 0 < t)
    (htπ : t < Real.pi) : grad (Pi.single i t) ≠ 0 := by
  intro h
  have hs := (Real.sin_pos_of_pos_of_lt_pi ht htπ).ne'
  fin_cases i
  · apply hs
    have heq : grad (Pi.single (0 : Fin 2) t) 1 = 0 := congrFun h 1
    simpa [grad, Pi.single_apply] using heq
  · apply hs
    have heq : grad (Pi.single (1 : Fin 2) t) 0 = 0 := congrFun h 0
    simpa [grad, Pi.single_apply] using heq

private lemma no_extension
    (line : ∀ x : Plane.{u}, Projectivization ℝ (TangentSpace (model 2) x))
    (hline : SmoothProjectiveSection line)
    (hagree : ∀ (x : Plane.{u}) (hx : grad x.down ≠ 0),
      line x = Projectivization.mk ℝ (grad x.down) hx) : False := by
  let origin : Plane.{u} := ULift.up 0
  obtain ⟨U, lift, hU, h0, hlift, hrep⟩ := hline origin
  have hcont : ContinuousAt (fun x : Plane.{u} => (lift x : V)) origin := by
    have hsmooth := (Bundle.contMDiffWithinAt_section.mp (hlift origin h0)).continuousWithinAt
    simpa only [trivialization_snd] using hsmooth.continuousAt (hU.mem_nhds h0)
  obtain ⟨hne, _⟩ := hrep origin h0
  apply hne
  funext i
  change lift origin i = 0
  let axis : ℝ → Plane.{u} := fun t => ULift.up (Pi.single i t)
  have haxis : ContinuousAt axis 0 :=
    (continuous_uliftUp.comp (continuous_single i)).continuousAt
  have hlim : Tendsto axis (𝓝[>] (0 : ℝ)) (𝓝 origin) := by
    simpa [axis, origin] using haxis.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  have hlimLift : Tendsto (fun t : ℝ => lift (axis t) i)
      (𝓝[>] (0 : ℝ)) (𝓝 (lift origin i)) :=
    (continuous_apply i).continuousAt.tendsto.comp (hcont.tendsto.comp hlim)
  have heq : (fun t : ℝ => lift (axis t) i) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 := by
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < Real.pi :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds Real.pi_pos)
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hlim.eventually (hU.mem_nhds h0), hpos, hsmall] with t htU ht htπ
    have hg : grad (axis t).down ≠ 0 := grad_axis_ne_zero i ht htπ
    obtain ⟨hw, hrep'⟩ := hrep (axis t) htU
    have hmk := hrep'.symm.trans (hagree (axis t) hg)
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ hw hg).mp hmk
    change a • grad (Pi.single i t) = (lift (axis t) : V) at ha
    calc
      lift (axis t) i = a * grad (Pi.single i t) i := (congrFun ha i).symm
      _ = 0 := by rw [grad_axis_same, mul_zero]
  exact tendsto_nhds_unique hlimLift
    (tendsto_const_nhds.congr' heq.symm)

end OMA.Mo206271Counterexample

open OMA.Mo206271Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206271.main) := by
  intro universal
  have h := @universal 2 Plane inferInstance inferInstance inferInstance
    inferInstance inferInstance
  obtain ⟨line, hsmooth, hagree⟩ :=
    h flatMetric (fun x => f x.down) f_smooth f_nonzero (-2) liftedGrad
      is_gradient divergence_eq
  exact no_extension line hsmooth hagree
