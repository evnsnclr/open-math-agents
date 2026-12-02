import OMAStatements.S_mo_419306

/-
Crux. For every pair of natural dimensions dG and dM, every smooth real Lie
group G modeled on Euclidean space of dimension dG, every smooth real manifold
M modeled on Euclidean space of dimension dM, every smooth free left action
of G on M, every x in M and every g in G, the manifold derivative of the
orbit map h ↦ h • x at g is injective. In particular, for every tangent vector
v at g, if this derivative takes v to zero then v is zero.
-/

open OMA.S_mo_419306
open Function Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace OMA

private theorem smooth_of_comp_injective_deriv
    {E F H K X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    [I.Boundaryless] [TopologicalSpace X] [ChartedSpace H X]
    [TopologicalSpace Y] [ChartedSpace K Y] [IsManifold J ∞ Y]
    {f : X → Y} {q : ℝ → X} {s : Set ℝ} {t : ℝ} (ht : t ∈ s)
    (hq : ContinuousWithinAt q s t) (hf : ContMDiffAt I J ∞ f (q t))
    (hi : Injective (mfderiv I J f (q t)))
    (hcomp : ContMDiffWithinAt 𝓘(ℝ, ℝ) J ∞ (f ∘ q) s t) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) I ∞ q s t := by
  let e := extChartAt I (q t)
  let e' := extChartAt J (f (q t))
  let z := e (q t)
  let F' : E → F := writtenInExtChartAt I J (q t) f
  have hF : ContDiffAt ℝ ∞ F' z :=
    ((contMDiffAt_iff.mp hf).2).contDiffAt (I.range_eq_univ ▸ univ_mem)
  let D : E →L[ℝ] F := fderiv ℝ F' z
  have hD : HasFDerivAt F' D z := (hF.differentiableAt (by simp)).hasFDerivAt
  have hDi : Injective D := by
    have hDm : HasMFDerivAt I J f (q t) D := by
      refine ⟨hf.continuousAt, ?_⟩
      exact hD.hasFDerivWithinAt
    have hEq : (mfderiv I J f (q t) : E →L[ℝ] F) = D := by
      exact hDm.mfderiv
    exact hEq ▸ hi
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hDi
  have hP : ContDiffAt ℝ ∞ (L ∘ F') z := L.contDiff.contDiffAt.comp z hF
  have hDP : HasFDerivAt (L ∘ F') (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) z := by
    convert L.hasFDerivAt.comp z hD using 1
    ext v
    exact (hL v).symm
  let p := hP.toOpenPartialHomeomorph _ hDP (by simp)
  have hpz : z ∈ p.source := hP.mem_toOpenPartialHomeomorph_source hDP (by simp)
  have hpinv : ContDiffAt ℝ ∞ p.symm ((L ∘ F') z) :=
    hP.to_localInverse hDP (by simp)
  have heq : F' z = e' (f (q t)) := by
    change e' (f (e.symm (e (q t)))) = _
    rw [e.left_inv (mem_extChartAt_source (q t))]
  rw [contMDiffWithinAt_iff_target]
  refine ⟨hq, ?_⟩
  have hchart : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (e' ∘ (f ∘ q)) s t :=
    (contMDiffWithinAt_iff_target.mp hcomp).2
  have hchart' : ContDiffWithinAt ℝ ∞ (e' ∘ (f ∘ q)) s t :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp hchart
  have hPq : ContDiffWithinAt ℝ ∞ (L ∘ e' ∘ (f ∘ q)) s t :=
    L.contDiff.contDiffAt.comp_contDiffWithinAt t hchart'
  have hpinv' : ContDiffAt ℝ ∞ p.symm ((L ∘ e' ∘ (f ∘ q)) t) := by
    simpa only [Function.comp_apply, heq] using hpinv
  apply contMDiffWithinAt_iff_contDiffWithinAt.mpr
  apply (hpinv'.comp_contDiffWithinAt t hPq).congr_of_eventuallyEq_of_mem _ ht
  have hsrc : ∀ᶠ u in 𝓝[s] t, q u ∈ e.source :=
    hq (extChartAt_source_mem_nhds (q t))
  have hpsrc : ∀ᶠ u in 𝓝[s] t, e (q u) ∈ p.source :=
    ((continuousAt_extChartAt (q t)).comp_continuousWithinAt hq)
      (p.open_source.mem_nhds hpz)
  filter_upwards [hsrc, hpsrc] with u hu hu'
  have hp := p.left_inv hu'
  have hpcoe : (p : E → E) = L ∘ F' := hP.toOpenPartialHomeomorph_coe hDP (by simp)
  rw [hpcoe] at hp
  change p.symm (L (e' (f (e.symm (e (q u)))))) = e (q u) at hp
  rw [e.left_inv hu] at hp
  exact hp.symm

section Action

variable {dG dM : ℕ} {G M : Type*} [Group G]
  [TopologicalSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin dG)) G]
  [LieGroup (EuclideanModel dG) ∞ G]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M]
  [IsManifold (EuclideanModel dM) ∞ M]
  [MulAction G M] [IsCancelSMul G M]
  [hAct : ContMDiffSMul (EuclideanModel dG) (EuclideanModel dM) ∞ G M]

private abbrev orbitMap (x : M) : G → M := fun g ↦ g • x

private theorem smooth_orbit (x : M) :
    ContMDiff (EuclideanModel dG) (EuclideanModel dM) ∞ (orbitMap (G := G) x) :=
  contMDiff_id.smul contMDiff_const

private theorem orbit_deriv_injective_one (x : M) :
    Injective (mfderiv (EuclideanModel dG) (EuclideanModel dM)
      (orbitMap (G := G) x) (1 : G)) := by
  let IG := EuclideanModel dG
  let IM := EuclideanModel dM
  let f : G → M := orbitMap x
  have hf : ContMDiff IG IM ∞ f := smooth_orbit x
  have : LieGroup IG (minSmoothness ℝ 3) G :=
    LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; decide)
  change Injective (mfderiv IG IM f 1)
  apply (LinearMap.ker_eq_bot (f := (mfderiv IG IM f 1).toLinearMap)).mp
  rw [LinearMap.ker_eq_bot']
  intro v hv
  change mfderiv IG IM f 1 v = 0 at hv
  -- The left invariant field generated by v projects to the zero field along the orbit.
  let V : (g : G) → TangentSpace IG g := mulInvariantVectorField v
  have hV : ContMDiffAt IG (IG.prod IG) 1
      (fun g ↦ (⟨g, V g⟩ : TangentBundle IG G)) (1 : G) := by
    exact (contMDiffAt_mulInvariantVectorField v).of_le (by simp)
  have hkill (g : G) : mfderiv IG IM f g (V g) = 0 := by
    let L : G → G := fun h ↦ g * h
    let A : M → M := fun y ↦ g • y
    have hL : ContMDiff IG IG ∞ L := contMDiff_mul_left
    have hconst : ContMDiff IM IG ∞ (fun _ : M ↦ g) := contMDiff_const
    have hA : ContMDiff IM IM ∞ A := hconst.smul contMDiff_id
    have heq : f ∘ L = A ∘ f := funext fun h ↦ mul_smul g h x
    have h₁ := mfderiv_comp_apply_of_eq (x := (1 : G))
      (hf.mdifferentiableAt (by simp) (x := g))
      (hL.mdifferentiableAt (by simp)) (show L 1 = g by simp [L]) v
    have h₂ := mfderiv_comp_apply (1 : G)
      (hA.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp)) v
    rw [heq, h₂, hv, map_zero] at h₁
    exact h₁.symm
  obtain ⟨c, hc, hc'⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless (I := IG) (v := V) 0 hV
  have hz : IsMIntegralCurveAt (I := IM) (f ∘ c) (fun _ ↦ 0) 0 := by
    filter_upwards [hc'] with t ht
    apply ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp t ht).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro s
    let r : ℝ := s
    change mfderiv IG IM f (c t) (r • V (c t)) =
      r • (0 : TangentSpace IM (f (c t)))
    rw [map_smul, hkill]
  have hz' : IsMIntegralCurveAt (I := IM) (fun _ ↦ f (c 0)) (fun _ ↦ 0) 0 := by
    filter_upwards [] with t
    have hz₀ : (1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace IM (f (c 0))) = 0 :=
      ContinuousLinearMap.smulRight_zero _
    change HasMFDerivAt 𝓘(ℝ, ℝ) IM (fun _ : ℝ ↦ f (c 0)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (0 : TangentSpace IM (f (c 0))))
    rw [hz₀]
    exact hasMFDerivAt_const _ _
  have hzero : ContMDiffAt IM (IM.prod IM) 1
      (fun y : M ↦ (⟨y, 0⟩ : TangentBundle IM M)) (f (c 0)) :=
    (Bundle.contMDiff_zeroSection ℝ (TangentSpace IM)).contMDiffAt
  have he := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless hzero hz hz' rfl
  have hfinj : Injective f := fun g h ↦ IsCancelSMul.right_cancel g h x
  have hc0 : c =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ c 0 := he.mono fun t ht ↦ hfinj ht
  have hd := hc0.mfderiv_eq (I := 𝓘(ℝ, ℝ)) (I' := IG)
  rw [hc'.hasMFDerivAt.mfderiv, mfderiv_const] at hd
  have hd₁ := DFunLike.congr_fun hd (1 : ℝ)
  change (1 : ℝ) • V (c 0) = 0 at hd₁
  rw [one_smul] at hd₁
  change mfderiv IG IG (fun h : G ↦ c 0 * h) 1 v = (0 : EuclideanSpace ℝ (Fin dG)) at hd₁
  rw [hc, show (fun h : G ↦ (1 : G) * h) = id from funext one_mul, mfderiv_id] at hd₁
  exact hd₁

private theorem orbit_deriv_injective (x : M) (g : G) :
    Injective (mfderiv (EuclideanModel dG) (EuclideanModel dM)
      (orbitMap (G := G) x) g) := by
  let IG := EuclideanModel dG
  let IM := EuclideanModel dM
  let f : G → M := orbitMap x
  let L : G → G := fun h ↦ h * g
  let L' : G → G := fun h ↦ h * g⁻¹
  have hf : ContMDiff IG IM ∞ f := smooth_orbit x
  have hL : ContMDiff IG IG ∞ L := contMDiff_mul_right
  have hL' : ContMDiff IG IG ∞ L' := contMDiff_mul_right
  have hg : L 1 = g := by simp [L]
  have hg' : L' g = 1 := by simp [L']
  have hcomp : L ∘ L' = id := funext fun y ↦ by simp [L, L']
  have hs : Surjective (mfderiv IG IG L 1) := by
    intro w
    refine ⟨mfderiv IG IG L' g w, ?_⟩
    have h := mfderiv_comp_apply_of_eq (x := g) (y := (1 : G))
      (hL.mdifferentiableAt (by simp) (x := 1))
      (hL'.mdifferentiableAt (by simp)) hg' w
    rw [hcomp, mfderiv_id] at h
    exact h.symm
  have heq : f ∘ L = orbitMap (g • x) := funext fun h ↦ mul_smul h g x
  have hd (w : TangentSpace IG (1 : G)) :
      mfderiv IG IM (orbitMap (G := G) (g • x)) 1 w =
        mfderiv IG IM f g (mfderiv IG IG L 1 w) := by
    rw [← heq]
    exact mfderiv_comp_apply_of_eq (x := (1 : G)) (y := g) (hf.mdifferentiableAt (by simp) (x := g))
      (hL.mdifferentiableAt (by simp)) hg w
  intro v w hvw
  obtain ⟨v', rfl⟩ := hs v
  obtain ⟨w', rfl⟩ := hs w
  apply congrArg (fun z ↦ mfderiv IG IG L 1 z)
  apply orbit_deriv_injective_one (dG := dG) (dM := dM) (G := G) (g • x)
  change mfderiv IG IM (orbitMap (G := G) (g • x)) 1 v' =
    mfderiv IG IM (orbitMap (G := G) (g • x)) 1 w'
  rw [hd v', hd w']
  exact hvw

private abbrev actionPair : G × M → M × M := fun p ↦ (p.1 • p.2, p.2)

private theorem smooth_actionPair :
    ContMDiff ((EuclideanModel dG).prod (EuclideanModel dM))
      ((EuclideanModel dM).prod (EuclideanModel dM)) ∞ (actionPair (G := G) (M := M)) :=
  contMDiff_smul.prodMk contMDiff_snd

private theorem actionPair_deriv_injective (p : G × M) :
    Injective (mfderiv ((EuclideanModel dG).prod (EuclideanModel dM))
      ((EuclideanModel dM).prod (EuclideanModel dM)) actionPair p) := by
  let IG := EuclideanModel dG
  let IM := EuclideanModel dM
  let f : G × M → M := fun q ↦ q.1 • q.2
  have hf : MDifferentiableAt (IG.prod IM) IM f p :=
    (contMDiff_smul (n := ∞)).mdifferentiableAt (by simp)
  have hs : MDifferentiableAt (IG.prod IM) IM (@Prod.snd G M) p := mdifferentiableAt_snd
  have hp := mfderiv_prodMk hf hs
  rw [mfderiv_snd] at hp
  intro v w hvw
  let v' : EuclideanSpace ℝ (Fin dG) × EuclideanSpace ℝ (Fin dM) := v
  let w' : EuclideanSpace ℝ (Fin dG) × EuclideanSpace ℝ (Fin dM) := w
  change mfderiv (IG.prod IM) (IM.prod IM) (fun q ↦ (f q, q.2)) p v =
    mfderiv (IG.prod IM) (IM.prod IM) (fun q ↦ (f q, q.2)) p w at hvw
  rw [hp] at hvw
  change (mfderiv (IG.prod IM) IM f p v, v'.2) =
    (mfderiv (IG.prod IM) IM f p w, w'.2) at hvw
  have hsnd := congrArg Prod.snd hvw
  have hfst := congrArg Prod.fst hvw
  change mfderiv (IG.prod IM) IM f p v = mfderiv (IG.prod IM) IM f p w at hfst
  rw [mfderiv_prod_eq_add_apply hf (v := v), mfderiv_prod_eq_add_apply hf (v := w)] at hfst
  change mfderiv IG IM (orbitMap p.2) p.1 v'.1 +
    mfderiv IM IM (fun y ↦ p.1 • y) p.2 v'.2 =
    mfderiv IG IM (orbitMap p.2) p.1 w'.1 +
    mfderiv IM IM (fun y ↦ p.1 • y) p.2 w'.2 at hfst
  change v'.2 = w'.2 at hsnd
  rw [hsnd, add_right_cancel_iff] at hfst
  exact Prod.ext (orbit_deriv_injective p.2 p.1 hfst) hsnd

private theorem smooth_division [CompactSpace G] [T2Space M]
    {p q : ℝ → M} {s : Set ℝ}
    (hp : ContMDiffOn 𝓘(ℝ, ℝ) (EuclideanModel dM) ∞ p s)
    (hq : ContMDiffOn 𝓘(ℝ, ℝ) (EuclideanModel dM) ∞ q s)
    (heq : ∀ t ∈ s, Quotient.mk (MulAction.orbitRel G M) (p t) =
      Quotient.mk (MulAction.orbitRel G M) (q t)) :
    ∃ k : ℝ → G, ContMDiffOn 𝓘(ℝ, ℝ) (EuclideanModel dG) ∞ k s ∧
      ∀ t ∈ s, k t • q t = p t := by
  let Φ : G × M → M × M := actionPair
  have hΦ : ContMDiff ((EuclideanModel dG).prod (EuclideanModel dM))
      ((EuclideanModel dM).prod (EuclideanModel dM)) ∞ Φ := smooth_actionPair
  have hi : Injective Φ := by
    rintro ⟨g, x⟩ ⟨h, y⟩ he
    change (g • x, x) = (h • y, y) at he
    obtain rfl : x = y := congrArg Prod.snd he
    exact Prod.ext (IsCancelSMul.right_cancel g h x (congrArg Prod.fst he)) rfl
  letI : ProperSMul G M := properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mpr
    ⟨⟨(contMDiff_smul (I := EuclideanModel dG) (I' := EuclideanModel dM)
      (n := ∞)).continuous⟩, fun 𝒰 _ _ _ ↦ ⟨_, (𝒰.map Prod.fst).le_nhds_lim⟩⟩
  have hemb : IsClosedEmbedding Φ := IsClosedEmbedding.of_continuous_injective_isClosedMap
    hΦ.continuous hi ProperSMul.isProperMap_smul_pair.isClosedMap
  classical
  have hk₀ (t : ℝ) (ht : t ∈ s) : ∃ g : G, g • q t = p t :=
    MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact (heq t ht)))
  let k : ℝ → G := fun t ↦ if ht : t ∈ s then (hk₀ t ht).choose else 1
  have hk (t : ℝ) (ht : t ∈ s) : k t • q t = p t := by
    simpa only [k, dif_pos ht] using (hk₀ t ht).choose_spec
  let F : ℝ → G × M := fun t ↦ (k t, q t)
  have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) ((EuclideanModel dM).prod (EuclideanModel dM))
      ∞ (Φ ∘ F) s := (hp.prodMk hq).congr fun t ht ↦ Prod.ext (hk t ht) rfl
  have hc : ContinuousOn F s := hemb.isEmbedding.isInducing.continuousOn_iff.mpr hcomp.continuousOn
  have hF : ContMDiffOn 𝓘(ℝ, ℝ) ((EuclideanModel dG).prod (EuclideanModel dM)) ∞ F s :=
    fun t ht ↦ smooth_of_comp_injective_deriv ht (hc t ht) hΦ.contMDiffAt
      (actionPair_deriv_injective (F t)) (hcomp t ht)
  exact ⟨k, contMDiff_fst.comp_contMDiffOn hF, hk⟩

private abbrev orbitProjection : M → MulAction.orbitRel.Quotient G M :=
  Quotient.mk (MulAction.orbitRel G M)

private theorem orbitProjection_smul (g : G) (x : M) :
    orbitProjection (G := G) (g • x) = orbitProjection x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩))

private def HasSmoothLiftOn (d : ℕ)
    (γ : ℝ → MulAction.orbitRel.Quotient G M) (s : Set ℝ)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] : Prop :=
  ∃ p : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) (EuclideanModel d) ∞ p s ∧
    EqOn (orbitProjection ∘ p) γ s

include hAct in
private theorem glue_lift_prefix [CompactSpace G] [T2Space M]
    {a b c δ : ℝ} (hδ : 0 < δ) (hac : a + δ ≤ c) (hcb : c ≤ b)
    {γ : ℝ → MulAction.orbitRel.Quotient G M}
    (hp : HasSmoothLiftOn dM γ (Icc a b ∩ Iio c))
    (hq : HasSmoothLiftOn dM γ (Icc a b ∩ Metric.ball c (2 * δ))) :
    HasSmoothLiftOn dM γ (Icc a b ∩ Iio (c + δ)) := by
  obtain ⟨p, hp, hπp⟩ := hp
  obtain ⟨q, hq, hπq⟩ := hq
  let S := Icc a b ∩ Iio c
  let V := Icc a b ∩ Metric.ball c (2 * δ)
  let T := Icc a b ∩ Iio (c + δ)
  let R := T ∩ Ioi (c - δ)
  let seam := c - δ / 2
  have hseam_left : c - δ < seam := by dsimp [seam]; linarith
  have hseam_right : seam < c := by dsimp [seam]; linarith
  obtain ⟨k, hk, hkp⟩ := smooth_division (dG := dG)
    (hp.mono (t := S ∩ V) inter_subset_left) (hq.mono inter_subset_right)
    (fun t ht ↦ (hπp ht.1).trans (hπq ht.2).symm)
  -- Reparametrize the transition on the right so it only uses values in the overlap.
  let θ := fun t : ℝ ↦ Real.smoothTransition ((t - seam - δ / 8) / (δ / 8))
  let r := fun t : ℝ ↦ (1 - θ t) * t + θ t * seam
  have hθ : ContDiff ℝ ∞ θ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hr : ContDiff ℝ ∞ r := by
    dsimp only [r]
    fun_prop
  have hr₁ (t : ℝ) (ht : t ≤ seam) : r t = t := by
    have h : θ t = 0 := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    simp [r, h]
  have hr₂ (t : ℝ) (ht : seam + δ / 4 ≤ t) : r t = seam := by
    have h : θ t = 1 := Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (by positivity : 0 < δ / 8)).mpr (by linarith))
    simp [r, h]
  have hseam : seam ∈ Icc a b ∩ Ioo (c - δ) c :=
    ⟨⟨by dsimp [seam]; linarith, by dsimp [seam]; linarith⟩,
      ⟨hseam_left, hseam_right⟩⟩
  have hR : R ⊆ V := by
    intro t ht
    refine ⟨ht.1.1, ?_⟩
    have ht₁ : t < c + δ := ht.1.2
    have ht₂ : c - δ < t := ht.2
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hrmap : MapsTo r R (S ∩ V) := by
    intro t ht
    have hrt : r t ∈ Icc a b ∩ Ioo (c - δ) c := by
      by_cases ht' : seam + δ / 4 ≤ t
      · exact hr₂ t ht' ▸ hseam
      have htt : t ∈ Icc a b ∩ Ioo (c - δ) c :=
        ⟨ht.1.1, ht.2, by dsimp [seam] at ht'; linarith⟩
      have hconv : Convex ℝ (Icc a b ∩ Ioo (c - δ) c) :=
        (convex_Icc a b).inter (convex_Ioo _ _)
      have hθ₀ : 0 ≤ θ t := Real.smoothTransition.nonneg _
      have hθ₁ : θ t ≤ 1 := Real.smoothTransition.le_one _
      exact hconv htt hseam (sub_nonneg.mpr hθ₁) hθ₀ (sub_add_cancel 1 (θ t))
    have hlt : r t < c + δ := lt_trans hrt.2.2 (by linarith)
    exact ⟨⟨hrt.1, hrt.2.2⟩, hR ⟨⟨hrt.1, hlt⟩, hrt.2.1⟩⟩
  let q' := fun t ↦ k (r t) • q t
  have hq' : ContMDiffOn 𝓘(ℝ, ℝ) (EuclideanModel dM) ∞ q' R :=
    (hk.comp hr.contMDiff.contMDiffOn hrmap).smul (hq.mono hR)
  have hmatch (t : ℝ) (ht : t ∈ R) (ht' : t < seam) : q' t = p t := by
    have hm := hrmap ht
    rw [hr₁ t ht'.le] at hm
    exact show k (r t) • q t = p t by rw [hr₁ t ht'.le, hkp t hm]
  let u := fun t ↦ if t < seam then p t else q' t
  refine ⟨u, ?_, ?_⟩
  · intro t ht
    by_cases hts : t < seam
    · have htc : t < c := hts.trans hseam_right
      have hm : Iio seam ∈ 𝓝[T] t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hts)
      have hn : S ∈ 𝓝[T] t := by
        filter_upwards [self_mem_nhdsWithin, hm] with z hz hzs
        exact ⟨hz.1, lt_trans hzs hseam_right⟩
      apply ((hp t ⟨ht.1, htc⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq_of_mem _ ht
      filter_upwards [hm] with z hz
      exact if_pos hz
    · have htc : c - δ < t := hseam_left.trans_le (le_of_not_gt hts)
      have hn : R ∈ 𝓝[T] t := inter_mem_nhdsWithin T (Ioi_mem_nhds htc)
      apply ((hq' t ⟨ht, htc⟩).mono_of_mem_nhdsWithin hn).congr_of_eventuallyEq_of_mem _ ht
      filter_upwards [hn] with z hz
      by_cases hzs : z < seam
      · exact (if_pos hzs).trans (hmatch z hz hzs).symm
      · exact if_neg hzs
  · intro t ht
    change orbitProjection (u t) = γ t
    by_cases hts : t < seam
    · rw [show u t = p t from if_pos hts]
      exact hπp ⟨ht.1, hts.trans hseam_right⟩
    · rw [show u t = q' t from if_neg hts]
      change orbitProjection (k (r t) • q t) = γ t
      rw [orbitProjection_smul]
      exact hπq (hR ⟨ht, hseam_left.trans_le (le_of_not_gt hts)⟩)

end Action

private theorem submersion_local_section
    {E F X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    {f : X → Y} {x : X} (h : Manifold.IsSubmersionAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x) :
    ∃ U : Set Y, IsOpen U ∧ f x ∈ U ∧ ∃ σ : Y → X,
      ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ σ U ∧ EqOn (f ∘ σ) id U := by
  let e := h.domChart
  let e' := h.codChart
  let L := h.equiv
  have hform : EqOn (e' ∘ f ∘ e.symm) (Prod.fst ∘ L) e.target := by
    simpa only [e, e', L, OpenPartialHomeomorph.extend_coe,
      OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.extend_target,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_comp, comp_id, range_id,
      preimage_id, inter_univ] using h.writtenInCharts
  let j : Y → E := fun y ↦ L.symm (e' y, (L (e x)).2)
  let U := e'.source ∩ j ⁻¹' e.target
  have hj : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ j e'.source := by
    have hL : ContMDiff (𝓘(ℝ, F).prod 𝓘(ℝ, h.complement)) 𝓘(ℝ, E) ∞ L.symm := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact L.symm.contDiff.contMDiff
    apply hL.comp_contMDiffOn
    have he' := contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas
    have hc : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, h.complement) ∞
        (fun _ : Y ↦ (L (e x)).2) e'.source := contMDiffOn_const
    exact he'.prodMk hc
  refine ⟨U, hj.continuousOn.isOpen_inter_preimage e'.open_source e.open_target, ?_,
    e.symm ∘ j, ?_, ?_⟩
  · refine ⟨h.mem_codChart_source, ?_⟩
    have hx := e.map_source h.mem_domChart_source
    have heq := hform hx
    change e' (f (e.symm (e x))) = (L (e x)).1 at heq
    rw [e.left_inv h.mem_domChart_source] at heq
    change L.symm (e' (f x), (L (e x)).2) ∈ e.target
    rwa [heq, Prod.eta, L.symm_apply_apply]
  · exact (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
      (hj.mono inter_subset_left) inter_subset_right
  · intro y hy
    apply e'.injOn (h.source_subset_preimage_source (e.map_target hy.2)) hy.1
    have heq := hform hy.2
    change e' (f (e.symm (j y))) = (L (j y)).1 at heq
    change e' (f (e.symm (j y))) = e' y
    rw [heq]
    simp [j]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_419306.main := by
  intro dG dM dQ G M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro hπ a b hab γ hγ
  let γ' := γ ∘ Set.projIcc a b hab
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) (EuclideanModel dQ) ∞ γ' (Icc a b) := hγ
  have hcont : Continuous γ' := by
    have hr := continuousOn_iff_continuous_domRestrict.mp hs.continuousOn
    have he : (Icc a b).domRestrict γ' = γ := by
      funext t
      change γ (Set.projIcc a b hab t) = γ t
      rw [Set.projIcc_val]
    rw [he] at hr
    exact hr.comp continuous_projIcc
  have hloc (t : Icc a b) : ∃ U : Set ℝ, IsOpen U ∧ (t : ℝ) ∈ U ∧
      OMA.HasSmoothLiftOn dM γ' (Icc a b ∩ U) := by
    obtain ⟨x, hx⟩ := Quotient.exists_rep (γ' t)
    obtain ⟨W, hW, hxW, σ, hσ, hσπ⟩ := OMA.submersion_local_section (hπ x)
    refine ⟨γ' ⁻¹' W, hW.preimage hcont, ?_, σ ∘ γ', ?_, ?_⟩
    · change γ' t ∈ W
      rwa [← hx]
    · exact hσ.comp (hs.mono inter_subset_left) inter_subset_right
    · intro z hz
      exact hσπ hz.2
  choose U hU hmem hlift using hloc
  obtain ⟨ε, hε, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hU
    (fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, hmem ⟨t, ht⟩⟩)
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hmono {s t : Set ℝ} (h : s ⊆ t) (ht : OMA.HasSmoothLiftOn dM γ' t) :
      OMA.HasSmoothLiftOn dM γ' s := by
    obtain ⟨f, hf, hπf⟩ := ht
    exact ⟨f, hf.mono h, hπf.mono h⟩
  have hb (t : ℝ) (ht : t ∈ Icc a b) :
      OMA.HasSmoothLiftOn dM γ' (Icc a b ∩ Metric.ball t (2 * δ)) := by
    obtain ⟨i, hi⟩ := hball t ht
    have he : 2 * δ = ε := by dsimp [δ]; ring
    rw [he]
    exact hmono (inter_subset_inter_right _ hi) (hlift i)
  let c : ℕ → ℝ := fun n ↦ a + (n + 1 : ℕ) * δ
  have hc₀ : c 0 = a + δ := by simp [c]
  have hc₁ (n : ℕ) : c (n + 1) = c n + δ := by push_cast [c]; ring
  have hc₂ (n : ℕ) : a + δ ≤ c n := by
    dsimp [c]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hδ.le]
  have hprefix (n : ℕ) : OMA.HasSmoothLiftOn dM γ' (Icc a b ∩ Iio (c n)) := by
    induction n with
    | zero =>
        apply hmono _ (hb a ⟨le_rfl, hab⟩)
        intro t ht
        refine ⟨ht.1, ?_⟩
        have ht₁ : a ≤ t := ht.1.1
        have ht₂ : t < c 0 := ht.2
        rw [hc₀] at ht₂
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₁)]
        linarith
    | succ n ih =>
        by_cases hn : c n ≤ b
        · rw [show c (n + 1) = c n + δ from hc₁ n]
          exact OMA.glue_lift_prefix (dG := dG) hδ (hc₂ n) hn ih
            (hb (c n) ⟨by linarith [hc₂ n], hn⟩)
        · apply hmono _ ih
          intro t ht
          exact ⟨ht.1, lt_of_le_of_lt ht.1.2 (lt_of_not_ge hn)⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
  have hbn : b < c n := by
    have hh := (div_lt_iff₀ hδ).mp hn
    dsimp [c]
    push_cast
    linarith
  obtain ⟨f, hf, hπf⟩ := hmono (s := Icc a b) (t := Icc a b ∩ Iio (c n))
    (fun t ht ↦ ⟨ht, lt_of_le_of_lt ht.2 hbn⟩) (hprefix n)
  refine ⟨fun t ↦ f t, ?_, ?_⟩
  · exact hf.congr (fun t ht ↦ by simp [Set.projIcc_of_mem hab ht])
  · funext t
    simpa only [γ', Function.comp_apply, Set.projIcc_val] using hπf t.2
