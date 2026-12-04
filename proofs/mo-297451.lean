import OMAStatements.S_mo_297451

/-
Crux. For every universe u, let C : Type u be the one-object category whose endomorphisms
form the multiplicative monoid of Fin 2 lifted to Type u. Then
  ∃ E : Ind C, ∀ X : Ind C, (∃! f : E ⟶ X, True) ∧ (∃! g : X ⟶ E, True).
-/

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_297451

universe u

namespace OMA.Mo297451

private def WalkingIdempotent : Type u := PUnit.{u + 1}

private def star : WalkingIdempotent.{u} := PUnit.unit

private instance : SmallCategory WalkingIdempotent.{u} where
  Hom _ _ := ULift.{u} (Fin 2)
  id _ := 1
  comp f g := f * g
  id_comp := one_mul
  comp_id := mul_one
  assoc := mul_assoc

private def absorbing (a b : WalkingIdempotent.{u}) : a ⟶ b :=
  (0 : ULift.{u} (Fin 2))

private theorem absorbing_comp {a b c : WalkingIdempotent.{u}} (f : b ⟶ c) :
    absorbing a b ≫ f = absorbing a c :=
  zero_mul (M₀ := ULift.{u} (Fin 2)) f

private theorem comp_absorbing {a b c : WalkingIdempotent.{u}} (f : a ⟶ b) :
    f ≫ absorbing b c = absorbing a c :=
  mul_zero (M₀ := ULift.{u} (Fin 2)) f

private theorem absorbing_ne_id (a : WalkingIdempotent.{u}) :
    absorbing a a ≠ 𝟙 a := by
  intro h
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg ULift.down h)

private instance : IsFiltered WalkingIdempotent.{u} where
  nonempty := ⟨star⟩
  cocone_objs a b := ⟨star, absorbing a star, absorbing b star, trivial⟩
  cocone_maps := fun {_ b} f g =>
    ⟨star, absorbing b star, (comp_absorbing f).trans (comp_absorbing g).symm⟩

private theorem ind_has_zero : ∃ E : Ind WalkingIdempotent.{u}, IsZero E := by
  let y : WalkingIdempotent.{u} ⥤ Ind WalkingIdempotent.{u} := Ind.yoneda
  refine ⟨colimit y, ?_⟩
  -- Precomposing with the absorbing maps produces a cocone from any arrow out of a representable.
  let c : ∀ X : Ind WalkingIdempotent.{u}, CostructuredArrow y X → Cocone y :=
    fun X A =>
      { pt := X
        ι :=
          { app := fun a => y.map (absorbing a A.left) ≫ A.hom
            naturality := by
              intro a b f
              change y.map f ≫ y.map (absorbing b A.left) ≫ A.hom =
                (y.map (absorbing a A.left) ≫ A.hom) ≫ 𝟙 X
              rw [Category.comp_id, ← Category.assoc, ← y.map_comp, comp_absorbing] } }
  -- A common successor in the filtered comma category identifies these cocones.
  have hlegs (X : Ind WalkingIdempotent.{u}) (A B : CostructuredArrow y X)
      (a : WalkingIdempotent.{u}) :
      (c X A).ι.app a = (c X B).ι.app a := by
    obtain ⟨D, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs A B
    change y.map (absorbing a A.left) ≫ A.hom = y.map (absorbing a B.left) ≫ B.hom
    rw [← CostructuredArrow.w f, ← CostructuredArrow.w g, ← Category.assoc, ← Category.assoc, ← y.map_comp, ← y.map_comp,
      absorbing_comp, absorbing_comp]
  have hsource (X : Ind WalkingIdempotent.{u}) : Nonempty (Unique (colimit y ⟶ X)) := by
    let A : CostructuredArrow y X := (IsFiltered.nonempty
      (C := CostructuredArrow y X)).some
    refine ⟨⟨⟨colimit.desc y (c X A)⟩, fun f => ?_⟩⟩
    apply colimit.hom_ext
    intro a
    change colimit.ι y a ≫ f = colimit.ι y a ≫ colimit.desc y (c X A)
    rw [colimit.ι_desc]
    calc
      colimit.ι y a ≫ f = (c X (CostructuredArrow.mk (colimit.ι y a ≫ f))).ι.app a := by
        change colimit.ι y a ≫ f = y.map (absorbing a a) ≫ colimit.ι y a ≫ f
        rw [← Category.assoc, colimit.w]
      _ = (c X A).ι.app a := hlegs X _ _ a
  -- Every map from a representable into the colimit is its colimit leg.
  have hrep (a : WalkingIdempotent.{u}) (f : y.obj a ⟶ colimit y) :
      f = colimit.ι y a := by
    let i : colimit y ⟶ y.obj a := colimit.desc y (c (y.obj a) (CostructuredArrow.mk (𝟙 _)))
    have hi (b : WalkingIdempotent.{u}) : colimit.ι y b ≫ i = y.map (absorbing b a) := by
      simp [i, c]
    have hp : i ≫ colimit.ι y a = 𝟙 (colimit y) := by
      apply colimit.hom_ext
      intro b
      rw [← Category.assoc, hi b, colimit.w, Category.comp_id]
    obtain ⟨f', hf'⟩ := (Ind.yoneda (C := WalkingIdempotent.{u})).map_surjective (f ≫ i)
    calc
      f = (f ≫ i) ≫ colimit.ι y a := by rw [Category.assoc, hp, Category.comp_id]
      _ = colimit.ι y a := by rw [← hf', colimit.w]
  -- Every Ind-object is a colimit of representables, so the uniqueness extends to all sources.
  have htarget (X : Ind WalkingIdempotent.{u}) : Nonempty (Unique (X ⟶ colimit y)) := by
    let P := X.presentation
    let e := X.colimitPresentationCompYoneda
    let legs : Cocone (P.F ⋙ y) :=
      { pt := colimit y
        ι :=
          { app := fun j => colimit.ι y (P.F.obj j)
            naturality := by
              intro j k f
              simpa [Functor.comp_map] using colimit.w y (P.F.map f) } }
    refine ⟨⟨⟨e.inv ≫ colimit.desc (P.F ⋙ y) legs⟩, fun f => ?_⟩⟩
    have h : e.hom ≫ f = colimit.desc (P.F ⋙ y) legs := by
      apply colimit.hom_ext
      intro j
      rw [colimit.ι_desc]
      exact hrep (P.F.obj j) _
    change f = e.inv ≫ _
    rw [← h, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  exact ⟨hsource, htarget⟩

private noncomputable def constantAdjunction {D : Type*} [Category* D] {E : D}
    (hE : IsZero E) : (Functor.const D).obj E ⊣ (Functor.const D).obj E :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y =>
        { toFun := fun _ => hE.from_ X
          invFun := fun _ => hE.to_ Y
          left_inv := fun _ => hE.eq_of_src _ _
          right_inv := fun _ => hE.eq_of_tgt _ _ }
      homEquiv_naturality_left_symm := by intros; exact hE.eq_of_src _ _
      homEquiv_naturality_right := by intros; exact hE.eq_of_tgt _ _ }

private theorem constant_ind_cell {E : Ind WalkingIdempotent.{u}} (hE : IsZero E) :
    IsIndCell ((Functor.const (Ind WalkingIdempotent.{u})).obj E) := by
  intro K _ KtoA
  let F := (Functor.const (Ind WalkingIdempotent.{u})).obj E
  refine ⟨⟨fun H α _ => ?_⟩⟩
  let W : Functor.LeftExtension Ind.yoneda (KtoA ⋙ F) :=
    Functor.LeftExtension.mk (H ⋙ F)
      (Functor.whiskerRight α F ≫ (Functor.associator _ _ _).hom)
  -- After postcomposition, all components of the source of a factorization are initial.
  have hW : IsInitial W := by
    refine IsInitial.ofUniqueHom (fun S => ?_) ?_
    · let δ : W.right ⟶ S.right :=
        { app := fun a => hE.to_ (S.right.obj a)
          naturality := fun _ _ _ => hE.eq_of_src _ _ }
      refine StructuredArrow.homMk δ ?_
      ext1
      funext a
      exact hE.eq_of_src _ _
    · intro S m
      apply StructuredArrow.hom_ext
      ext1
      funext a
      exact hE.eq_of_src _ _
  exact ⟨⟨hW⟩⟩

private theorem no_lifting {E : Ind WalkingIdempotent.{u}} (hE : IsZero E) :
    ¬ HasLeftKanLifting (Ind.yoneda (C := WalkingIdempotent.{u}))
      (Ind.yoneda ⋙ (Functor.const (Ind WalkingIdempotent.{u})).obj E) := by
  rintro ⟨T, η, hT⟩
  let θ : T ⟶ T :=
    { app := fun a => absorbing (T.obj a) (T.obj a)
      naturality := fun _ _ f => (comp_absorbing (T.map f)).trans (absorbing_comp (T.map f)).symm }
  -- Both the absorbing endomorphism and the identity factor the same cell.
  obtain ⟨ψ, _, hu⟩ := hT T η
  have hfac (δ : T ⟶ T) : η ≫ Functor.whiskerRight δ Ind.yoneda = η := by
    ext1
    funext a
    exact hE.eq_of_src _ _
  have heq : θ = 𝟙 T := (hu θ (hfac θ)).trans (hu (𝟙 T) (hfac (𝟙 T))).symm
  exact absorbing_ne_id (T.obj star) (NatTrans.congr_app heq star)

end OMA.Mo297451

open OMA.Mo297451 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297451.main) := by
  intro h
  exact ind_has_zero.elim fun E hE =>
    let F := (Functor.const _).obj E
    no_lifting hE (h F F (constantAdjunction hE) (constant_ind_cell hE))
