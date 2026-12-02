import OMAStatements.S_mo_57165

/-
Crux: For every real model with corners I on a normed space, every charted
space P with that model, every p : P, every pair V W of real normed spaces
with V complete and W finite-dimensional, and all A : P → (V →L[ℝ] W),
u : P → V, w : P → W, if A is smooth at p, A p is injective, w is smooth
at p, and A q (u q) = w q for all q in some neighborhood of p, then u is
smooth at p.
-/

open Bundle Function Topology Set Filter
open scoped Bundle Manifold ContDiff

namespace OMA.S_mo_57165

private abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

private theorem recoverCoordinates
    {E H P V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace P] [ChartedSpace H P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {p : P} {A : P → V →L[ℝ] W} {u : P → V} {w : P → W}
    (hA : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] W) ∞ A p)
    (hinj : Injective (A p))
    (hw : ContMDiffAt I 𝓘(ℝ, W) ∞ w p)
    (heq : ∀ᶠ q in 𝓝 p, A q (u q) = w q) :
    ContMDiffAt I 𝓘(ℝ, V) ∞ u p := by
  obtain ⟨L, hL⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hinj
  let B : P → V →L[ℝ] V := fun q ↦ L.comp (A q)
  have hB : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ B p :=
    contMDiffAt_const.clm_comp hA
  have hBp : B p = 1 := by
    ext v
    exact hL v
  have hInv : ContDiffAt ℝ ∞ (Ring.inverse : (V →L[ℝ] V) → V →L[ℝ] V) (B p) := by
    rw [hBp]
    exact contDiffAt_ringInverse ℝ (1 : (V →L[ℝ] V)ˣ)
  have hNearby : ∀ᶠ q in 𝓝 p, IsUnit (B q) :=
    hB.continuousAt (Units.isOpen.mem_nhds (show IsUnit (B p) by rw [hBp]; exact isUnit_one))
  have h := (hInv.contMDiffAt.comp p hB).clm_apply (L.contDiff.contMDiff.contMDiffAt.comp p hw)
  apply h.congr_of_eventuallyEq
  filter_upwards [heq, hNearby] with q hq hunit
  symm
  change (Ring.inverse (B q)) (L (w q)) = u q
  rw [← hq]
  have hcancel := Ring.inverse_mul_cancel (B q) hunit
  exact congrArg (fun f : V →L[ℝ] V ↦ f (u q)) hcancel

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

private theorem identifyFibers
    (i : M → Ambient n) (hi : ∀ x, Injective (mvfderiv (𝓡 n) i x))
    (g : GaussMap n M)
    (hg : ∀ x (v : TangentSpace (𝓡 n) x),
      inner ℝ (mvfderiv (𝓡 n) i x v) (g x : Ambient n) = 0) :
    ∃ e : ∀ x, TangentSpace (𝓡 n) x ≃ₗ[ℝ] GaussPullback g x,
      ∀ x v, mvfderiv (𝓡 n) (Subtype.val : UnitSphere n → Ambient n) (g x) (e x v) =
        mvfderiv (𝓡 n) i x v := by
  let : Fact (Module.finrank ℝ (Ambient n) = n + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let A (x : M) := (mvfderiv (𝓡 n) i x).toLinearMap
  let B (x : M) := (mvfderiv (𝓡 n) (Subtype.val : UnitSphere n → Ambient n) (g x)).toLinearMap
  have hB (x : M) : Injective (B x) := injective_mvfderiv_subtypeVal_sphere (g x)
  have hr (x : M) : LinearMap.range (A x) = LinearMap.range (B x) := by
    apply Submodule.eq_of_le_of_finrank_le
    · change LinearMap.range (A x) ≤
        (mvfderiv (𝓡 n) (Subtype.val : UnitSphere n → Ambient n) (g x)).range
      rw [range_mvfderiv_subtypeVal]
      rintro _ ⟨v, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hg x v)
    · rw [LinearMap.finrank_range_of_inj (hB x),
        LinearMap.finrank_range_of_inj (show Injective (A x) from hi x)]
      exact le_rfl
  let e (x : M) := (LinearEquiv.ofInjective (A x) (hi x)).trans
    ((LinearEquiv.ofEq _ _ (hr x)).trans (LinearEquiv.ofInjective (B x) (hB x)).symm)
  refine ⟨e, fun x v ↦ ?_⟩
  change B x (e x v) = A x v
  simp [e]

private theorem smoothAmbientEvaluation [IsManifold (𝓡 n) ∞ M]
    {f : M → Ambient n} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, Ambient n) ∞ f) :
    ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, Ambient n) ∞
      (fun p : TangentBundle (𝓡 n) M ↦ mvfderiv (𝓡 n) f p.proj p.snd) := by
  exact (contMDiff_snd_tangentBundle_modelSpace (Ambient n) 𝓘(ℝ, Ambient n)).comp
    (hf.contMDiff_tangentMap (m := ∞) (by simp))

private theorem smoothOfAmbientEvaluation [IsManifold (𝓡 n) ∞ M]
    {P : Type*} [TopologicalSpace P] [ChartedSpace (ModelProd (Model n) (Model n)) P]
    {f : M → Ambient n} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, Ambient n) ∞ f)
    (hinj : ∀ x, Injective (mvfderiv (𝓡 n) f x))
    {k : P → TangentBundle (𝓡 n) M}
    (hb : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ (fun p ↦ (k p).proj))
    (hw : ContMDiff ((𝓡 n).prod (𝓡 n)) 𝓘(ℝ, Ambient n) ∞
      (fun p ↦ mvfderiv (𝓡 n) f (k p).proj (k p).snd)) :
    ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞ k := by
  intro p
  let x := (k p).proj
  let t := trivializationAt (Model n) (TangentSpace (𝓡 n)) x
  let A : M → Model n →L[ℝ] Ambient n :=
    fun y ↦ (mvfderiv (𝓡 n) f y).comp (t.symmL ℝ y)
  have hA : ContMDiffAt (𝓡 n) 𝓘(ℝ, Model n →L[ℝ] Ambient n) ∞ A x := by
    have hEq : inTangentCoordinates (𝓡 n) 𝓘(ℝ, Ambient n) id f
        (mfderiv (𝓡 n) 𝓘(ℝ, Ambient n) f) x = A := by
      funext y
      simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates, id_eq,
        TangentBundle.continuousLinearMapAt_model_space]
      rfl
    rw [← hEq]
    exact (hf x).mfderiv_const (m := ∞) (by simp)
  have hx : x ∈ t.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
  have hAx : Injective (A x) := by
    rw [show A x = (mvfderiv (𝓡 n) f x).comp (t.symmL ℝ x) from rfl,
      ← t.symm_continuousLinearEquivAt_eq' hx]
    exact (hinj x).comp (t.continuousLinearEquivAt ℝ x hx).symm.injective
  apply Bundle.contMDiffAt_totalSpace.mpr
  refine ⟨hb p, recoverCoordinates (A := fun q ↦ A (k q).proj)
    (hA.comp p (hb p)) hAx (hw p) ?_⟩
  have hmem : ∀ᶠ q in 𝓝 p, (k q).proj ∈ t.baseSet :=
    (hb p).continuousAt (t.open_baseSet.mem_nhds hx)
  filter_upwards [hmem] with q hq
  change mvfderiv (𝓡 n) f (k q).proj (t.symmL ℝ (k q).proj (t (k q)).2) =
    mvfderiv (𝓡 n) f (k q).proj (k q).snd
  rw [t.symmL_apply hq]
  congr 1
  exact t.symm_apply_apply_mk hq (k q).snd

private theorem smoothPullback_iff
    {P : Type*} [TopologicalSpace P] [ChartedSpace (ModelProd (Model n) (Model n)) P]
    (g : GaussMap n M) {k : P → TotalSpace (Model n) (GaussPullback g)} :
    ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞ k ↔
      ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ (fun p ↦ (k p).proj) ∧
      ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun p ↦ Pullback.lift (g : M → UnitSphere n) (k p)) := by
  constructor
  · intro hk
    have hb : ContMDiff ((𝓡 n).prod (𝓡 n)) (𝓡 n) ∞ (fun p ↦ (k p).proj) :=
      fun p ↦ (Bundle.contMDiffAt_totalSpace.mp (hk p)).1
    refine ⟨hb, fun p ↦ Bundle.contMDiffAt_totalSpace.mpr ⟨g.contMDiff.contMDiffAt.comp p
      (hb p), ?_⟩⟩
    exact (Bundle.contMDiffAt_totalSpace.mp (hk p)).2
  · rintro ⟨hb, hl⟩ p
    exact Bundle.contMDiffAt_totalSpace.mpr ⟨hb p, (Bundle.contMDiffAt_totalSpace.mp (hl p)).2⟩

end OMA.S_mo_57165

open OMA.S_mo_57165

theorem OMA.solution : type_of% @OMA.S_mo_57165.main := by
  intro n M _ _ _ i hi _ hinj g hg
  let : Fact (Module.finrank ℝ (Ambient n) = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hs : ContMDiff (𝓡 n) 𝓘(ℝ, Ambient n) ∞ (Subtype.val : UnitSphere n → Ambient n) :=
    contMDiff_coe_sphere
  have hsinj : ∀ x : UnitSphere n, Injective (mvfderiv (𝓡 n)
      (Subtype.val : UnitSphere n → Ambient n) x) := injective_mvfderiv_subtypeVal_sphere
  obtain ⟨e, he⟩ := identifyFibers i hinj g hg
  refine ⟨e, he, ?_, ?_⟩
  · apply (smoothPullback_iff g).mpr
    refine ⟨Bundle.contMDiff_proj _, smoothOfAmbientEvaluation hs hsinj ?_ ?_⟩
    · exact g.contMDiff.comp (Bundle.contMDiff_proj _)
    · exact (smoothAmbientEvaluation hi).congr (fun p ↦ he p.proj p.snd)
  · refine smoothOfAmbientEvaluation hi hinj ?_ ?_
    · exact Bundle.contMDiff_proj _
    have hl : ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
        (Pullback.lift (g : M → UnitSphere n) :
          TotalSpace (Model n) (GaussPullback g) → TangentBundle (𝓡 n) (UnitSphere n)) :=
      ((smoothPullback_iff g).mp contMDiff_id).2
    exact ((smoothAmbientEvaluation hs).comp hl).congr (fun p ↦ by
      change mvfderiv (𝓡 n) i p.proj ((e p.proj).symm p.snd) =
        mvfderiv (𝓡 n) (Subtype.val : UnitSphere n → Ambient n) (g p.proj) p.snd
      simpa only [LinearEquiv.apply_symm_apply] using (he p.proj ((e p.proj).symm p.snd)).symm)
