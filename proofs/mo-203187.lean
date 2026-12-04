import OMAStatements.S_mo_203187

/- The crux is generic smoothness over an arbitrary field:
For every K : Type u with a Field K instance, every X : Scheme.{u} with
IsAffine X and IsIntegral X, and every f : X ⟶ Spec (CommRingCat.of K)
with LocallyOfFinitePresentation f and GeometricallyIntegral f,
the generic point of X belongs to f.smoothLocus.
-/

open AlgebraicGeometry CategoryTheory Limits MorphismProperty TopologicalSpace

universe u

private lemma smooth_of_image_subset_smoothLocus {U X S : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFinitePresentation f] (i : U ⟶ X) [IsOpenImmersion i]
    (hi : ∀ x, i x ∈ f.smoothLocus) : Smooth (i ≫ f) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ ↦ hi x

private lemma generic_mem_smoothLocus {K : Type u} [Field K] {X : Scheme.{u}}
    [IsAffine X] [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of K))
    [LocallyOfFinitePresentation f] [GeometricallyIntegral f] :
    genericPoint X ∈ f.smoothLocus := by
  let L := AlgebraicClosure K
  let g : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K L))
  let X' := pullback f g
  let p : X' ⟶ X := pullback.fst f g
  let q : X' ⟶ Spec (CommRingCat.of L) := pullback.snd f g
  have : IsIntegralHom g := IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance)
  have : IsIntegralHom p := inferInstanceAs (IsIntegralHom (pullback.fst f g))
  have : IsIntegral X' := GeometricallyIntegral.geometrically_isIntegral g _ _
    (IsPullback.of_hasPullback f g)
  have : IsAffine X' := isAffine_of_isAffineHom p
  have : LocallyOfFinitePresentation q :=
    inferInstanceAs (LocallyOfFinitePresentation (pullback.snd f g))
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hr, hrle⟩ :=
    (isBasis_basicOpen X').exists_subset_of_mem_open
      q.genericPoint_mem_smoothLocus_of_perfectField q.smoothLocus.isOpen
  have hr0 : r ≠ 0 := by
    intro e
    simp [e] at hr
  -- A nonzero section downstairs pulls back to a multiple of r.
  have hp : p.appTop.hom.IsIntegral := p.isIntegral_app ⊤ (isAffineOpen_top X)
  letI := p.appTop.hom.toAlgebra
  have hpr : _root_.IsIntegral Γ(X, ⊤) r :=
    (algebraMap_isIntegral_iff.mp hp).isIntegral r
  obtain ⟨a, ha, b, hb⟩ := hpr.isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero hr0)
  let U := X.basicOpen a
  have hU : genericPoint X ∈ U := by
    apply ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
    simpa only [Set.univ_inter] using
      (Opens.ne_bot_iff_nonempty U).mp (mt (basicOpen_eq_bot_iff a).mp ha)
  let h : pullback (U.ι ≫ f) g ⟶ X' :=
    pullback.map (U.ι ≫ f) g f g U.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : IsOpenImmersion h := by dsimp [h]; infer_instance
  have hh : ∀ z, h z ∈ q.smoothLocus := by
    intro z
    apply hrle
    have hz : p (h z) ∈ U := by
      have hpcomp : h ≫ p = pullback.fst (U.ι ≫ f) g ≫ U.ι := by
        simp [h, p, pullback.map, pullback.lift_fst]
      rw [← Scheme.Hom.comp_apply, hpcomp, Scheme.Hom.comp_apply]
      exact ((pullback.fst (U.ι ≫ f) g) z).2
    change h z ∈ p ⁻¹ᵁ U at hz
    rw [Scheme.preimage_basicOpen_top] at hz
    change h z ∈ X'.basicOpen (algebraMap Γ(X, ⊤) Γ(X', ⊤) a) at hz
    rw [hb, Scheme.basicOpen_mul] at hz
    exact hz.1
  have hq := smooth_of_image_subset_smoothLocus q h hh
  -- The pullback of U is smooth over L, so fpqc descent gives smoothness over K.
  have hS : Smooth (U.ι ≫ f) := by
    apply MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @Smooth) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := g)
    · exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
    · simpa [h, q, pullback.map, pullback.lift_snd] using hq
  have hu : (⟨genericPoint X, hU⟩ : U) ∈ (U.ι ≫ f).smoothLocus := by
    letI := hS
    rw [Scheme.Hom.smoothLocus_eq_top]
    trivial
  rw [← Scheme.Hom.preimage_smoothLocus_eq] at hu
  exact hu

private lemma geometricallyIntegral_open {K : Type u} [Field K] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) [GeometricallyIntegral f]
    (U : X.Opens) [Nonempty U] : GeometricallyIntegral (U.ι ≫ f) := by
  rw [GeometricallyIntegral.eq_geometrically]
  intro L _ g Z fst snd H
  let h := pullback.map (U.ι ≫ f) g f g U.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
  have : IsOpenImmersion h := by dsimp [h]; infer_instance
  have : IsIntegral (pullback f g) := GeometricallyIntegral.geometrically_isIntegral g _ _
    (IsPullback.of_hasPullback f g)
  have : Nonempty ↥(pullback (U.ι ≫ f) g) :=
    (pullback.fst (U.ι ≫ f) g).surjective.nonempty
  have : IsIntegral (pullback (U.ι ≫ f) g) := isIntegral_of_isOpenImmersion h
  exact IsIntegral.of_isIso H.isoPullback.inv

theorem OMA.solution : type_of% @OMA.S_mo_203187.main := by
  intro K _ X f hX hft hgi
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton f
  have : LocallyOfFinitePresentation f := inferInstance
  have hη := generic_mem_smoothLocus f
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, ha, hale⟩ :=
    (isBasis_basicOpen X).exists_subset_of_mem_open hη f.smoothLocus.isOpen
  let U := X.basicOpen a
  have : Nonempty U := ⟨⟨genericPoint X, ha⟩⟩
  have : IsDominant U.ι := AlgebraicGeometry.Opens.isDominant_ι (U.isOpen.dense ⟨_, ha⟩)
  refine ⟨U, U.ι ≫ f, (isAffineOpen_top X).basicOpen a, inferInstance,
    geometricallyIntegral_open f U, smooth_of_image_subset_smoothLocus f U.ι (fun x ↦ hale x.2),
    U.ι.toRationalMap, inferInstance, ?_⟩
  rw [← Scheme.RationalMap.compHom_toRationalMap, Scheme.Hom.toPartialMap_compHom]
