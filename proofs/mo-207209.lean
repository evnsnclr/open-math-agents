import OMAStatements.S_mo_207209

/-
Crux. For every pair of finite-dimensional real normed spaces E and P, every
continuous linear equivalence E ≃L[ℝ] (E →L[ℝ] ℝ), every additive Haar measure μ
on the Borel sets of P, every open s ⊆ E, every subset t ⊆ s, and every pair of
maps D : E → (E →L[ℝ] ℝ) and A : E → (P →L[ℝ] (E →L[ℝ] ℝ)) of class C¹ on s,
suppose A(x) is surjective for every x ∈ t.
Then for μ-almost every p ∈ P, for every x ∈ t, if D(x) + A(x)(p) = 0,
the derivative at x of y ↦ D(y) + A(y)(p) is injective.
-/

open OMA.S_mo_207209
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff Topology

private theorem local_parameter_null
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] (E →L[ℝ] ℝ))
    {s : Set E} (hs : IsOpen s) {x₀ : E} (hx₀ : x₀ ∈ s)
    {D : E → E →L[ℝ] ℝ} {A : E → P →L[ℝ] (E →L[ℝ] ℝ)}
    (hD : ContDiffOn ℝ 1 D s) (hA : ContDiffOn ℝ 1 A s)
    (hSurj : Function.Surjective (A x₀)) :
    ∃ u : Set E, IsOpen u ∧ x₀ ∈ u ∧ u ⊆ s ∧
      μ {p | ∃ x ∈ u, D x + A x p = 0 ∧
        ¬Function.Injective (fderiv ℝ (fun y => D y + A y p) x)} = 0 := by
  obtain ⟨R, hR⟩ := (A x₀).exists_rightInverse_of_surjective
    ((A x₀).range_eq_top_of_surjective hSurj)
  have hR' (v : E →L[ℝ] ℝ) : A x₀ (R v) = v :=
    congrArg (fun L : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) => L v) hR
  -- X and K extract the two coordinates of P using the right inverse R.
  let X : P →L[ℝ] E := e.symm.toContinuousLinearMap.comp (A x₀)
  let K : P →L[ℝ] P := ContinuousLinearMap.id ℝ P - R.comp (A x₀)
  let U (x : E) : P →L[ℝ] P := ContinuousLinearMap.id ℝ P + R.comp (A x - A x₀)
  have hU : ContDiffOn ℝ 1 U s := by
    dsimp [U]
    exact contDiffOn_const.add (contDiffOn_const.clm_comp (hA.sub contDiffOn_const))
  let u := s ∩ U ⁻¹' range ((↑) : (P ≃L[ℝ] P) → P →L[ℝ] P)
  have hu : IsOpen u :=
    hU.continuousOn.isOpen_inter_preimage hs ContinuousLinearEquiv.isOpen
  have hx₀u : x₀ ∈ u := ⟨hx₀, ⟨ContinuousLinearEquiv.refl ℝ P, by simp [U]⟩⟩
  refine ⟨u, hu, hx₀u, inter_subset_left, ?_⟩
  -- H solves the critical point equation at X q with fixed kernel coordinate K q.
  let H (q : P) : P := (U (X q)).inverse (K q - R (D (X q)))
  let t : Set P := {q | X q ∈ u ∧ ¬Function.Injective (fderiv ℝ H q)}
  have hH (q : P) (hq : X q ∈ u) : DifferentiableAt ℝ H q := by
    have hInv : (U (X q)).IsInvertible := hq.2
    have hUq := (hU _ hq.1).contDiffAt (hs.mem_nhds hq.1)
    have hDq := (hD _ hq.1).contDiffAt (hs.mem_nhds hq.1)
    have h1 : ContDiffAt ℝ 1 (fun z : P => (U (X z)).inverse) q := by
      have hinvDiff : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (U (X q)) :=
        hInv.contDiffAt_map_inverse
      exact hinvDiff.comp q (hUq.comp q X.contDiff.contDiffAt)
    have h2 : ContDiffAt ℝ 1 (fun z : P => K z - R (D (X z))) q :=
      K.contDiff.contDiffAt.sub (R.contDiff.contDiffAt.comp q
        (hDq.comp q X.contDiff.contDiffAt))
    exact (h1.clm_apply h2).differentiableAt (by norm_num)
  have ht : μ (H '' t) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ
      (f' := fun q => fderiv ℝ H q)
    · exact fun q hq => (hH q hq.1).hasFDerivAt.hasFDerivWithinAt
    · intro q hq
      exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr
        (fun hk => hq.2 (LinearMap.ker_eq_bot.mp hk))
  refine measure_mono_null ?_ ht
  rintro p ⟨x, hx, hcrit, hbad⟩
  let q := p + R (e x - A x₀ p)
  have hXq : X q = x := by simp [X, q, hR']
  have hKq : K q = K p := by simp [K, q, hR']; abel
  have hqu : X q ∈ u := by simpa only [hXq] using hx
  have hInv : (U (X q)).IsInvertible := hqu.2
  have hUp (y : E) : U y p = K p + R (A y p) := by simp [U, K]; abel
  have hp : H q = p := hInv.inverse_apply_eq.mpr (by
    rw [hXq, hKq, hUp]
    have hc : A x p = -D x := eq_neg_of_add_eq_zero_right hcrit
    rw [hc, map_neg, sub_eq_add_neg])
  refine ⟨q, ⟨hqu, ?_⟩, hp⟩
  obtain ⟨v₁, v₂, hv, hv0⟩ := Function.not_injective_iff.mp hbad
  let w := R (e (v₁ - v₂))
  have hw : X w = v₁ - v₂ := by simp [X, w, hR']
  have hwK : K w = 0 := by simp [K, w, hR']
  have hw0 : w ≠ 0 := by
    intro hz
    apply hv0
    exact sub_eq_zero.mp (hw.symm.trans (by simp [hz]))
  intro hInj
  apply hw0
  apply hInj
  rw [map_zero]
  apply hInv.injective
  rw [map_zero]
  let G (y : E) := D y + A y p
  have hg : DifferentiableAt ℝ G x := by
    have hd := (hD x hx.1).contDiffAt (hs.mem_nhds hx.1)
    have ha := (hA x hx.1).contDiffAt (hs.mem_nhds hx.1)
    exact (hd.add (ha.clm_apply contDiffAt_const)).differentiableAt (by norm_num)
  have hgq : HasFDerivAt (fun z : P => G (X z))
      ((fderiv ℝ G x).comp X) q :=
    (show HasFDerivAt G (fderiv ℝ G x) (X q) from hXq.symm ▸ hg.hasFDerivAt)
      |>.comp q X.hasFDerivAt
  have huq : DifferentiableAt ℝ (fun z : P => U (X z)) q :=
    ((hU _ hqu.1).contDiffAt (hs.mem_nhds hqu.1)
      |>.comp q X.contDiff.contDiffAt).differentiableAt (by norm_num)
  have hdiff := huq.hasFDerivAt.clm_apply ((hH q hqu).hasFDerivAt.sub_const p)
  have hright := K.hasFDerivAt.sub (R.hasFDerivAt.comp q hgq)
  have heq : (fun z : P => K z - R (G (X z))) =ᶠ[𝓝 q]
      (fun z => (U (X z)) (H z - p) + K p) := by
    filter_upwards [(hu.preimage X.continuous).mem_nhds hqu] with z hz
    have hzInv : (U (X z)).IsInvertible := hz.2
    dsimp [H, G]
    rw [map_sub, hzInv.self_apply_inverse, hUp, map_add]
    abel
  have heq' := (hdiff.add_const (K p)).congr_of_eventuallyEq heq
  have he := congrArg (fun L : P →L[ℝ] P => L w) (heq'.unique hright)
  simpa [G, hp, hw, hwK, map_sub, hv] using he

private theorem parameter_null
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [MeasurableSpace P] [BorelSpace P] (μ : Measure P) [μ.IsAddHaarMeasure]
    (e : E ≃L[ℝ] (E →L[ℝ] ℝ))
    {s t : Set E} (hs : IsOpen s) (ht : t ⊆ s)
    {D : E → E →L[ℝ] ℝ} {A : E → P →L[ℝ] (E →L[ℝ] ℝ)}
    (hD : ContDiffOn ℝ 1 D s) (hA : ContDiffOn ℝ 1 A s)
    (hSurj : ∀ x ∈ t, Function.Surjective (A x)) :
    μ {p | ∃ x ∈ t, D x + A x p = 0 ∧
      ¬Function.Injective (fderiv ℝ (fun y => D y + A y p) x)} = 0 := by
  classical
  choose u hu hxu _ hμ using
    fun x : t => local_parameter_null μ e hs (ht x.2) hD hA (hSurj x x.2)
  have hcover : t ⊆ ⋃ x : t, u x :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxu ⟨x, hx⟩⟩
  obtain ⟨r, hr, hrc⟩ := (HereditarilyLindelofSpace.isLindelof t).elim_countable_subcover
    u hu hcover
  refine measure_mono_null ?_ ((measure_biUnion_null_iff hr).2 (fun x _ => hμ x))
  rintro p ⟨x, hx, hc, hb⟩
  obtain ⟨z, hz⟩ := mem_iUnion.mp (hrc hx)
  obtain ⟨hzr, hzx⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨z, mem_iUnion.mpr ⟨hzr, ⟨x, hzx, hc, hb⟩⟩⟩

private theorem euclidean_parameter_null
    {d : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [MeasurableSpace (B →L[ℝ] ℝ)] [BorelSpace (B →L[ℝ] ℝ)]
    (μ : Measure (B →L[ℝ] ℝ)) [μ.IsAddHaarMeasure]
    {s t : Set (Model d)} (hs : IsOpen s) (ht : t ⊆ s)
    {f : Model d → ℝ} {F : Model d → B}
    (hf : ContDiffOn ℝ ∞ f s) (hF : ContDiffOn ℝ ∞ F s)
    (hImm : ∀ x ∈ t, Function.Injective (fderiv ℝ F x)) :
    μ {p | ∃ x ∈ t, fderiv ℝ (fun y => f y + p (F y)) x = 0 ∧
      ¬Function.Injective (fderiv ℝ (fderiv ℝ (fun y => f y + p (F y))) x)} = 0 := by
  let D := fderiv ℝ f
  let J := (compL ℝ (Model d) B ℝ).flip
  let A (x : Model d) := J (fderiv ℝ F x)
  have h2 : (1 : ℕ∞ω) + 1 ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have hD : ContDiffOn ℝ 1 D s := hf.fderiv_of_isOpen hs h2
  have ha (x : Model d) (p : B →L[ℝ] ℝ) :
      A x p = p.comp (fderiv ℝ F x) := rfl
  have hA : ContDiffOn ℝ 1 A s := by
    apply contDiffOn_clm_apply.mpr
    intro p
    simp only [ha]
    exact contDiffOn_const.clm_comp (hF.fderiv_of_isOpen hs h2)
  have hSurj (x : Model d) (hx : x ∈ t) : Function.Surjective (A x) := by
    obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      (hImm x hx)
    intro p
    refine ⟨p.comp L, ?_⟩
    ext v
    change p (L (fderiv ℝ F x v)) = p v
    rw [hL v]
  let e : Model d ≃L[ℝ] (Model d →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (Model d)).toContinuousLinearEquiv
  refine measure_mono_null ?_ (parameter_null μ e hs ht hD hA hSurj)
  rintro p ⟨x, hx, hc, hb⟩
  have heq : fderiv ℝ (fun y => f y + p (F y)) =ᶠ[𝓝 x] (fun y => D y + A y p) := by
    filter_upwards [hs.mem_nhds (ht hx)] with y hy
    have hfy := ((hf y hy).contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
    have hFy := ((hF y hy).contDiffAt (hs.mem_nhds hy)).differentiableAt (by simp)
    exact (hfy.hasFDerivAt.add (p.hasFDerivAt.comp y hFy.hasFDerivAt)).fderiv
  refine ⟨x, hx, heq.eq_of_nhds.symm.trans hc, ?_⟩
  rw [← heq.fderiv_eq (𝕜 := ℝ)]
  exact hb

section Charts

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model d) M]
  [IsManifold 𝓘(ℝ, Model d) ∞ M]

private theorem in_chart_smooth
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : M → B} (hf : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, B) ∞ f) (a : M) :
    ContDiffOn ℝ ∞ (f ∘ (chartAt (Model d) a).symm) (chartAt (Model d) a).target :=
  contMDiffOn_iff_contDiffOn.mp
    (hf.contMDiffOn.comp contMDiffOn_chart_symm (chartAt (Model d) a).mapsTo_symm)

private theorem in_chart_deriv
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : M → B} (hf : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, B) ∞ f)
    (a : M) {y : Model d} (hy : y ∈ (chartAt (Model d) a).target) :
    fderiv ℝ (f ∘ (chartAt (Model d) a).symm) y =
      (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, B) f ((chartAt (Model d) a).symm y)).comp
        (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) (chartAt (Model d) a).symm y) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp y (hf.mdifferentiable (by simp) _)
    ((mdifferentiable_chart (I := 𝓘(ℝ, Model d)) a).mdifferentiableAt_symm hy)

private theorem hessian_comp_injective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {T : E → E} {y : E}
    (hF : ContDiffAt ℝ 2 F (T y)) (hT : ContDiffAt ℝ 2 T y)
    (hcrit : fderiv ℝ F (T y) = 0) (hbij : Function.Bijective (fderiv ℝ T y))
    (hinj : Function.Injective (fderiv ℝ (fderiv ℝ F) (T y))) :
    Function.Injective (fderiv ℝ (fderiv ℝ (F ∘ T)) y) := by
  have hTn : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ T z :=
    (hT.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num)
  have hFn : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ F (T z) :=
    hT.continuousAt ((hF.eventually (by simp)).mono fun _ h => h.differentiableAt (by norm_num))
  have heq : fderiv ℝ (F ∘ T) =ᶠ[𝓝 y]
      (fun z => (fderiv ℝ F (T z)).comp (fderiv ℝ T z)) :=
    (hTn.and hFn).mono (fun z hz => fderiv_comp z hz.2 hz.1)
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) (T y) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hT' : DifferentiableAt ℝ (fderiv ℝ T) y :=
    (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hder := (hF'.hasFDerivAt.comp y
    (hT.differentiableAt (by norm_num)).hasFDerivAt).clm_comp hT'.hasFDerivAt
  rw [heq.fderiv_eq]
  change Function.Injective (fderiv ℝ (fun z => ((fderiv ℝ F) ∘ T) z ∘SL
    fderiv ℝ T z) y)
  rw [hder.fderiv]
  intro v w h
  apply hbij.1
  apply hinj
  ext q
  obtain ⟨r, rfl⟩ := hbij.2 q
  have he := congrArg (fun L : E →L[ℝ] ℝ => L r) h
  simpa [hcrit, ContinuousLinearMap.compL, ContinuousLinearMap.flip] using he

private theorem hessian_change_chart
    {g : M → ℝ} (hg : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ) ∞ g)
    {a x : M} (hx : x ∈ (chartAt (Model d) a).source)
    (hc : fderiv ℝ (g ∘ (chartAt (Model d) a).symm) (chartAt (Model d) a x) = 0)
    (hh : Function.Injective (fderiv ℝ (fderiv ℝ (g ∘ (chartAt (Model d) a).symm))
      (chartAt (Model d) a x))) :
    Function.Injective (fderiv ℝ (fderiv ℝ (g ∘ (chartAt (Model d) x).symm))
      (chartAt (Model d) x x)) := by
  let aChart := chartAt (Model d) a
  let xChart := chartAt (Model d) x
  let y := xChart x
  let T := aChart ∘ xChart.symm
  let F := g ∘ aChart.symm
  have hxx : x ∈ xChart.source := mem_chart_source _ _
  have hy : y ∈ xChart.target := xChart.map_source hxx
  have hxy : xChart.symm y = x := xChart.left_inv hxx
  have hTy : T y = aChart x := congrArg aChart hxy
  have hF : ContDiffAt ℝ 2 F (T y) := by
    rw [hTy]
    exact ((in_chart_smooth hg a).contDiffAt
      (aChart.open_target.mem_nhds (aChart.map_source hx))).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hT : ContDiffAt ℝ 2 T y := by
    apply contMDiffAt_iff_contDiffAt.mp
    have ha := (contMDiffOn_chart (I := 𝓘(ℝ, Model d)) (n := ∞) (x := a)).contMDiffAt
      (aChart.open_source.mem_nhds hx)
    have hb := (contMDiffOn_chart_symm (I := 𝓘(ℝ, Model d)) (n := ∞) (x := x)).contMDiffAt
      (xChart.open_target.mem_nhds hy)
    exact (ha.comp_of_eq hb hxy).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  have hTb : Function.Bijective (fderiv ℝ T y) := by
    let La : Model d →L[ℝ] Model d := mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) aChart x
    let Lx : Model d →L[ℝ] Model d := mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) xChart.symm y
    have hTd : fderiv ℝ T y = La.comp Lx := by
      rw [← mfderiv_eq_fderiv]
      have he := mfderiv_comp_of_eq
        ((mdifferentiable_chart (I := 𝓘(ℝ, Model d)) a).mdifferentiableAt hx)
        ((mdifferentiable_chart (I := 𝓘(ℝ, Model d)) x).mdifferentiableAt_symm hy) hxy
      change mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) T y =
        (show Model d →L[ℝ] Model d from
          mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) aChart (xChart.symm y)).comp Lx at he
      rw [hxy] at he
      exact he
    rw [hTd]
    exact ((mdifferentiable_chart (I := 𝓘(ℝ, Model d)) a).mfderiv_bijective hx).comp
      ((mdifferentiable_chart (I := 𝓘(ℝ, Model d)) x).symm.mfderiv_bijective hy)
  have hEq : g ∘ xChart.symm =ᶠ[𝓝 y] F ∘ T := by
    have hN : ∀ᶠ z in 𝓝 y, xChart.symm z ∈ aChart.source := by
      apply (xChart.continuousOn_symm.continuousAt (xChart.open_target.mem_nhds hy))
      exact aChart.open_source.mem_nhds (hxy.symm ▸ hx)
    filter_upwards [hN] with z hz
    exact congrArg g (aChart.left_inv hz).symm
  change Function.Injective (fderiv ℝ (fderiv ℝ (g ∘ xChart.symm)) y)
  rw [hEq.fderiv.fderiv_eq]
  exact hessian_comp_injective hF hT (by simpa only [hTy] using hc)
    hTb (by simpa only [hTy] using hh)

private theorem manifold_good_parameter
    [SecondCountableTopology M]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    {f : M → ℝ} {F : M → B}
    (hf : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ) ∞ f)
    (hF : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, B) ∞ F)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : B →L[ℝ] ℝ, ‖p‖ < δ ∧
      ∀ x, Function.Injective (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, B) F x) →
        mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ) (fun z => f z + p (F z)) x = 0 →
        Function.Injective (fderiv ℝ
          (fderiv ℝ ((fun z => f z + p (F z)) ∘ (chartAt (Model d) x).symm))
          (chartAt (Model d) x x)) := by
  let P := B →L[ℝ] ℝ
  let : MeasurableSpace P := borel P
  let : BorelSpace P := ⟨rfl⟩
  let μ : Measure P := (Module.Basis.ofVectorSpace ℝ P).addHaar
  let e (a : M) := chartAt (Model d) a
  let t (a : M) := {y ∈ (e a).target |
    Function.Injective (fderiv ℝ (F ∘ (e a).symm) y)}
  let G (p : P) (x : M) := f x + p (F x)
  let bad (a : M) : Set P := {p | ∃ y ∈ t a,
    fderiv ℝ (G p ∘ (e a).symm) y = 0 ∧
    ¬Function.Injective (fderiv ℝ (fderiv ℝ (G p ∘ (e a).symm)) y)}
  have hbad (a : M) : μ (bad a) = 0 :=
    euclidean_parameter_null μ (e a).open_target inter_subset_left
      (in_chart_smooth hf a) (in_chart_smooth hF a) (fun _ hy => hy.2)
  obtain ⟨r, hr, hrc⟩ := (HereditarilyLindelofSpace.isLindelof (univ : Set M)).elim_countable_subcover
    (fun a => (e a).source) (fun a => (e a).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_chart_source _ _⟩)
  let S : Set P := ⋃ a ∈ r, bad a
  have hS : μ S = 0 := (measure_biUnion_null_iff hr).2 fun a _ => hbad a
  have hex : ∃ p : P, ‖p‖ < δ ∧ p ∉ S := by
    by_contra! hn
    have hsub : Metric.ball (0 : P) δ ⊆ S := by
      intro p hp
      exact hn p (by simpa [Metric.mem_ball, dist_zero_right] using hp)
    exact (Metric.isOpen_ball.measure_pos μ ⟨0, Metric.mem_ball_self hδ⟩).ne'
      (measure_mono_null hsub hS)
  obtain ⟨p, hpδ, hpS⟩ := hex
  refine ⟨p, hpδ, ?_⟩
  intro x hxImm hxCrit
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hrc (mem_univ x))
  obtain ⟨har, hxa⟩ := mem_iUnion.mp ha
  have hy : e a x ∈ (e a).target := (e a).map_source hxa
  have hyx : (e a).symm (e a x) = x := (e a).left_inv hxa
  have hyt : e a x ∈ t a := by
    refine ⟨hy, ?_⟩
    rw [in_chart_deriv hF a hy, hyx]
    exact hxImm.comp ((mdifferentiable_chart (I := 𝓘(ℝ, Model d)) a).symm.mfderiv_injective hy)
  have hg : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ) ∞ (G p) := hf.add (p.contMDiff.comp hF)
  have hyc : fderiv ℝ (G p ∘ (e a).symm) (e a x) = 0 := by
    rw [in_chart_deriv hg a hy, hyx, hxCrit]
    rfl
  have hyh : Function.Injective (fderiv ℝ (fderiv ℝ (G p ∘ (e a).symm)) (e a x)) := by
    by_contra hn
    exact hpS (mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨har, ⟨e a x, hyt, hyc, hn⟩⟩⟩)
  exact hessian_change_chart hg hxa hyc hyh

end Charts

private theorem finite_radius {α P : Type*} [Norm P] (s : Finset α) (good : α → P → Prop)
    (h : ∀ a ∈ s, ∃ ε : ℝ, 0 < ε ∧ ∀ p, ‖p‖ < ε → good a p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, ‖p‖ < ε → ∀ a ∈ s, good a p := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨r, hr, har⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨t, ht, hst⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    refine ⟨min r t, lt_min hr ht, ?_⟩
    intro p hp b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact har p (hp.trans_le (min_le_left _ _))
    · exact hst p (hp.trans_le (min_le_right _ _)) b hb

section Perturbation

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model d) M]
  [IsManifold 𝓘(ℝ, Model d) ∞ M]

private theorem test_radius
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : M → B} (hF : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, B) ∞ F)
    (f : M → ℝ) (test : ChartTest (d := d) M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p : B →L[ℝ] ℝ, ‖p‖ < ε →
      test.passes f (fun x => f x + p (F x)) := by
  let e := chartAt (Model d) test.center
  let H := F ∘ e.symm
  have hH : ContDiffOn ℝ ∞ H e.target := in_chart_smooth hF test.center
  have hu := e.open_target.uniqueDiffOn (𝕜 := ℝ)
  let good (k : ℕ) (p : B →L[ℝ] ℝ) :=
    ∀ y ∈ test.compact, ‖iteratedFDeriv ℝ k (p ∘ H) y‖ < test.tolerance
  obtain ⟨ε, hε, he⟩ := finite_radius (Finset.range (test.order + 1)) good (by
    intro k _
    have hk : (k : ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
    have hc := (hH.continuousOn_iteratedFDerivWithin hk hu).norm.mono test.subset_target
    obtain ⟨R, hR⟩ := test.isCompact.bddAbove_image hc
    let R' := max 1 R
    have hR' : 0 < R' := zero_lt_one.trans_le (le_max_left _ _)
    refine ⟨test.tolerance / R', div_pos test.tolerance_pos hR', ?_⟩
    intro p hp y hy
    have hyt := test.subset_target hy
    have hHy := hH.contDiffAt (e.open_target.mem_nhds hyt)
    have hyR : ‖iteratedFDeriv ℝ k H y‖ ≤ R' := by
      rw [← iteratedFDerivWithin_eq_iteratedFDeriv hu (hHy.of_le hk) hyt]
      exact (hR (mem_image_of_mem _ hy)).trans (le_max_right _ _)
    exact ((p.norm_iteratedFDeriv_comp_left hHy hk).trans
      (mul_le_mul_of_nonneg_left hyR (norm_nonneg _))).trans_lt
        ((lt_div_iff₀ hR').mp hp))
  refine ⟨ε, hε, ?_⟩
  intro p hp k hk y hy
  have hh := he p hp k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) y hy
  simpa [H, e, Function.comp_def] using hh

omit [IsManifold 𝓘(ℝ, Model d) ∞ M] in
private theorem embedding_mfderiv_injective {n : ℕ}
    {ι : M → Model n}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ ι) (x : M) :
    Function.Injective (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ι x) := by
  let h := hι.isImmersion.isImmersionAt x
  let a := h.domChart
  let b := h.codChart
  let L : Model d →L[ℝ] Model n := h.equiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Model d) h.complement)
  have heq : (b ∘ ι) =ᶠ[𝓝 x] L ∘ a := by
    filter_upwards [a.open_source.mem_nhds h.mem_domChart_source] with z hz
    let ae := a.extend 𝓘(ℝ, Model d)
    have hzs : z ∈ ae.source := by simpa [ae, OpenPartialHomeomorph.extend_source] using hz
    have hh := h.writtenInCharts (ae.map_source hzs)
    change b (ι (ae.symm (ae z))) = h.equiv (ae z, 0) at hh
    rw [ae.left_inv hzs] at hh
    exact hh
  have ha : a.MDifferentiable 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mdifferentiableOn (by simp)⟩
  have hb := (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
    h.mem_codChart_source).mdifferentiableAt (by simp)
  have hright : Function.Injective (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) (L ∘ a) x) := by
    rw [mfderiv_comp x ((L.contMDiff (n := ∞)).mdifferentiable (by simp) _) (ha.mdifferentiableAt
      h.mem_domChart_source), mfderiv_eq_fderiv, L.fderiv]
    have hL : Function.Injective L := fun _ _ hv => congrArg Prod.fst (h.equiv.injective hv)
    exact hL.comp (ha.mfderiv_injective h.mem_domChart_source)
  have hleft : Function.Injective (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) (b ∘ ι) x) := by
    rwa [Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, Model d)) (I' := 𝓘(ℝ, Model n)) heq]
  rw [mfderiv_comp x hb (hι.contMDiff.mdifferentiable (by simp) _)] at hleft
  exact fun _ _ hv => hleft
    (congrArg (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) b (ι x)) hv)

private noncomputable def cutoffFactor (t : ℝ) : ℝ := t ^ 2 / (1 + t ^ 2)

private theorem cutoffFactor_smooth : ContDiff ℝ ∞ cutoffFactor := by
  unfold cutoffFactor
  have hs : ContDiff ℝ ∞ (fun t : ℝ => t ^ 2) := contDiff_id.pow 2
  exact hs.div (contDiff_const.add hs) (fun t => by positivity)

private theorem cutoffFactor_nonneg (t : ℝ) : 0 ≤ cutoffFactor t := by
  unfold cutoffFactor
  positivity

private theorem cutoffFactor_le_one (t : ℝ) : cutoffFactor t ≤ 1 := by
  unfold cutoffFactor
  exact (div_le_iff₀ (by positivity)).mpr (by linarith)

private theorem cutoffFactor_le_abs (t : ℝ) : cutoffFactor t ≤ |t| := by
  have ht : |t| ≤ 1 + t ^ 2 := by
    nlinarith [sq_nonneg (|t| - 1), sq_abs t, abs_nonneg t]
  unfold cutoffFactor
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    t ^ 2 = |t| * |t| := by rw [← sq_abs t, pow_two]
    _ ≤ |t| * (1 + t ^ 2) := mul_le_mul_of_nonneg_left ht (abs_nonneg t)

private noncomputable def levelWeight (C : Finset ℝ) (t : ℝ) : ℝ :=
  ∏ c ∈ C, cutoffFactor (t - c)

private theorem levelWeight_smooth (C : Finset ℝ) : ContDiff ℝ ∞ (levelWeight C) := by
  classical
  induction C using Finset.induction_on with
  | empty =>
    change ContDiff ℝ ∞ (fun t : ℝ => ∏ c ∈ (∅ : Finset ℝ), cutoffFactor (t - c))
    simp only [Finset.prod_empty]
    exact contDiff_const
  | @insert c C hc ih =>
    have h : ContDiff ℝ ∞ (fun t : ℝ => cutoffFactor (t - c)) :=
      cutoffFactor_smooth.comp (contDiff_id.sub contDiff_const)
    change ContDiff ℝ ∞ (fun t : ℝ => ∏ a ∈ insert c C, cutoffFactor (t - a))
    simp only [Finset.prod_insert hc]
    exact h.mul ih

private theorem levelWeight_nonneg (C : Finset ℝ) (t : ℝ) : 0 ≤ levelWeight C t :=
  Finset.prod_nonneg fun _ _ => cutoffFactor_nonneg _

private theorem levelWeight_eq_zero {C : Finset ℝ} {t : ℝ} :
    levelWeight C t = 0 ↔ t ∈ C := by
  classical
  simp [levelWeight, Finset.prod_eq_zero_iff, cutoffFactor, div_eq_zero_iff,
    show ∀ r : ℝ, 1 + r ^ 2 ≠ 0 from fun r => by positivity, pow_eq_zero_iff, sub_eq_zero]

private theorem levelWeight_le_abs {C : Finset ℝ} {c : ℝ} (hc : c ∈ C) (t : ℝ) :
    levelWeight C t ≤ |t - c| := by
  classical
  calc
    levelWeight C t ≤ ∏ a ∈ {c}, cutoffFactor (t - a) :=
      Finset.prod_le_prod_of_subset_of_le_one (Finset.singleton_subset_iff.mpr hc)
        (fun _ _ => cutoffFactor_nonneg _) (fun _ _ _ => cutoffFactor_le_one _)
    _ ≤ |t - c| := by simpa using cutoffFactor_le_abs (t - c)

private theorem weighted_norm_le
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {w : ℝ} (hw : 0 ≤ w) (z : B) :
    ‖(w / (1 + ‖z‖ ^ 2), (w / (1 + ‖z‖ ^ 2)) • z)‖ ≤ w := by
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hn : 0 ≤ w / (1 + ‖z‖ ^ 2) := div_nonneg hw hpos.le
  rw [norm_prod_le_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  constructor
  · exact (div_le_iff₀ hpos).mpr (le_mul_of_one_le_right hw (le_add_of_nonneg_right (sq_nonneg _)))
  · rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hpos).mpr
      (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg z]) hw)

private theorem weighted_deriv
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {h : M → ℝ} {ι : M → B}
    (hh : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ) ∞ h)
    (hι : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, B) ∞ ι)
    (hn : ∀ x, 0 ≤ h x) (x : M) :
    let F : M → ℝ × B := fun z => (h z, h z • ι z)
    (h x = 0 → mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ × B) F x = 0) ∧
    (h x ≠ 0 → Function.Injective (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, B) ι x) →
      Function.Injective (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ × B) F x)) := by
  let F : M → ℝ × B := fun z => (h z, h z • ι z)
  let a := chartAt (Model d) x
  let y := a x
  let H := h ∘ a.symm
  let I := ι ∘ a.symm
  have hx : x ∈ a.source := mem_chart_source _ _
  have hy : y ∈ a.target := a.map_source hx
  have hyx : a.symm y = x := a.left_inv hx
  have hHy := ((in_chart_smooth hh x).contDiffAt
    (a.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hIy := ((in_chart_smooth hι x).contDiffAt
    (a.open_target.mem_nhds hy)).differentiableAt (by simp)
  have hF : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ × B) ∞ F :=
    hh.prodMk_space (hh.smul hι)
  have hD : fderiv ℝ (F ∘ a.symm) y =
      (fderiv ℝ H y).prod (H y • fderiv ℝ I y + (fderiv ℝ H y).smulRight (I y)) :=
    (hHy.hasFDerivAt.prodMk (hHy.hasFDerivAt.smul hIy.hasFDerivAt)).fderiv
  let L : Model d →L[ℝ] Model d := mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, Model d) a.symm y
  have hL := (mdifferentiable_chart (I := 𝓘(ℝ, Model d)) x).symm.mfderiv_bijective hy
  have hFL : fderiv ℝ (F ∘ a.symm) y =
      (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, ℝ × B) F x).comp L := by
    rw [in_chart_deriv hF x hy, hyx]
    rfl
  constructor
  · intro hz
    have hHz : H y = 0 := (congrArg h hyx).trans hz
    have hmin : IsLocalMin H y := Filter.Eventually.of_forall fun z =>
      hHz.symm ▸ hn (a.symm z)
    have hzero : fderiv ℝ (F ∘ a.symm) y = 0 := by
      rw [hD, hHz, hmin.fderiv_eq_zero]
      simp
      rfl
    ext v
    obtain ⟨u, rfl⟩ := hL.2 v
    exact congrArg (fun A : Model d →L[ℝ] ℝ × B => A u) (hFL.symm.trans hzero)
  · intro hz hιinj
    have hHz : H y ≠ 0 := by simpa [H, Function.comp_def, hyx] using hz
    have hIinj : Function.Injective (fderiv ℝ I y) := by
      rw [in_chart_deriv hι x hy, hyx]
      exact hιinj.comp hL.1
    have hFinj : Function.Injective (fderiv ℝ (F ∘ a.symm) y) := by
      rw [hD]
      intro u v huv
      have h₁ : fderiv ℝ H y u = fderiv ℝ H y v := congrArg Prod.fst huv
      have h₂ : H y • fderiv ℝ I y u + fderiv ℝ H y u • I y =
          H y • fderiv ℝ I y v + fderiv ℝ H y v • I y := congrArg Prod.snd huv
      rw [h₁] at h₂
      exact hIinj (smul_right_injective B hHz (add_right_cancel h₂))
    rw [hFL] at hFinj
    intro u v huv
    obtain ⟨u', rfl⟩ := hL.2 u
    obtain ⟨v', rfl⟩ := hL.2 v
    exact congrArg L (hFinj huv)

end Perturbation

theorem OMA.solution : type_of% @OMA.S_mo_207209.main := by
  classical
  intro d n M _ _ _ _ _ ι hι f hf C hC tests
  let B := ℝ × Model n
  let h (x : M) : ℝ := levelWeight C (f x) / (1 + ‖ι x‖ ^ 2)
  let F (x : M) : B := (h x, h x • ι x)
  have hden (x : M) : 1 + ‖ι x‖ ^ 2 ≠ 0 := by positivity
  have hh : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ) ∞ h := by
    have hnorm : ContDiff ℝ ∞ (fun z : Model n => 1 + ‖z‖ ^ 2) :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    exact ((levelWeight_smooth C).contMDiff.comp hf).div₀
      (hnorm.contMDiff.comp hι.contMDiff) hden
  have hn (x : M) : 0 ≤ h x :=
    div_nonneg (levelWeight_nonneg C (f x)) (by positivity)
  have hF : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ, B) ∞ F :=
    hh.prodMk_space (hh.smul hι.contMDiff)
  obtain ⟨ε, hε, htests⟩ := finite_radius tests
    (fun test (p : B →L[ℝ] ℝ) => test.passes f (fun x => f x + p (F x)))
    (fun test _ => test_radius hF f test)
  obtain ⟨p, hp, hgood⟩ := manifold_good_parameter hf hF (lt_min zero_lt_one hε)
  let g (x : M) := f x + p (F x)
  have hpF : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ) ∞ (p ∘ F) := p.contMDiff.comp hF
  have hg : ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ) ∞ g := hf.add hpF
  refine ⟨g, ⟨hg, ?_⟩, htests p (hp.trans_le (min_le_right _ _)), ?_⟩
  · intro x hx
    have hd := weighted_deriv hh hι.contMDiff hn x
    apply hgood x ?_ hx
    apply hd.2 _ (embedding_mfderiv_injective hι x)
    intro hz
    have hmem : f x ∈ C := levelWeight_eq_zero.mp
      ((div_eq_zero_iff.mp hz).resolve_right (hden x))
    have hzF : mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ, B) F x = 0 := hd.1 hz
    have hzP : mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ) (p ∘ F) x = 0 := by
      rw [mfderiv_comp x ((p.contMDiff (n := ∞)).mdifferentiable (by simp) _)
        (hF.mdifferentiable (by simp) _), hzF]
      ext v
      change (mfderiv 𝓘(ℝ, B) 𝓘(ℝ) p (F x) : B →L[ℝ] ℝ) 0 = 0
      exact map_zero _
    have hgf : (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ) g x : Model d →L[ℝ] ℝ) =
        mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ) f x := by
      let df : Model d →L[ℝ] ℝ := mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ) f x
      let dp : Model d →L[ℝ] ℝ := mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ) (p ∘ F) x
      have hsum := mfderiv_add (hf.mdifferentiable (by simp) x)
        (hpF.mdifferentiable (by simp) x)
      change (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ) g x : Model d →L[ℝ] ℝ) = df + dp at hsum
      have hzero : dp = 0 := hzP
      exact hsum.trans (by rw [hzero, add_zero])
    obtain ⟨v, hv⟩ := hC (f x) hmem x rfl (1 : ℝ)
    rw [← hgf, hx] at hv
    exact (zero_ne_one : (0 : ℝ) ≠ 1) hv
  · intro c hc
    ext x
    change f x = c ↔ f x + p (F x) = c
    have hbound : ‖F x‖ ≤ |f x - c| :=
      (weighted_norm_le (levelWeight_nonneg C (f x)) (ι x)).trans (levelWeight_le_abs hc (f x))
    constructor
    · intro he
      have hb : ‖F x‖ ≤ 0 := by rwa [he, sub_self, abs_zero] at hbound
      have hzero : F x = 0 := norm_le_zero_iff.mp hb
      simp [he, hzero]
    · intro he
      by_contra hne
      have hpos : 0 < |f x - c| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hlt := ((p.le_opNorm (F x)).trans
        (mul_le_mul_of_nonneg_left hbound (norm_nonneg p))).trans_lt
          (mul_lt_of_lt_one_left hpos (hp.trans_le (min_le_left _ _)))
      rw [Real.norm_eq_abs, show p (F x) = -(f x - c) by linarith, abs_neg] at hlt
      exact (lt_irrefl _) hlt
