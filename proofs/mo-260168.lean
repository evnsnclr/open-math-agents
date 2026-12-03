import OMAStatements.S_mo_260168

/- The crux is that for every pair of universes v and u, every category D with
objects in Type u and morphisms in Type v, and every family of functors G_n
from the finite chain [0,n] into D, if for all natural numbers m ≤ n the
restriction of G_n to [0,m] equals G_m, there is exactly one functor from
the chain of natural numbers to D whose restriction to [0,n] is G_n for
every natural number n. All chains are lifted to those same universes. -/

open CategoryTheory CategoryTheory.Limits

universe v u

namespace OMA.Mo260168

noncomputable section

local instance liftedCategory {C : Type} [SmallCategory C] :
    Category.{0} (ULift.{u} C) := CategoryTheory.uliftCategory C

private abbrev Index := AsSmall.{v} ℕ

private abbrev indexVal (n : Index.{v}) : ℕ := (AsSmall.down : Index.{v} ⥤ ℕ).obj n
private abbrev Chain := ULiftHom.{v} (ULift.{u} ℕ)
private abbrev Stage (n : ℕ) := ULiftHom.{v} (ULift.{u} (Set.Icc (0 : ℕ) n))

private abbrev num (x : Chain.{v, u}) : ℕ := x.objDown.down

private abbrev arrowLe {x y : Chain.{v, u}} (f : x ⟶ y) : num x ≤ num y :=
  f.down.down.down

private abbrev bounded (x : Chain.{v, u}) {n : ℕ} (h : num x ≤ n) : Stage.{v, u} n :=
  ULiftHom.objUp ⟨⟨num x, Nat.zero_le _, h⟩⟩

private abbrev topObj (n : ℕ) : Stage.{v, u} n :=
  ULiftHom.objUp ⟨⟨n, Nat.zero_le n, Nat.le_refl n⟩⟩

private abbrev transition {m n : ℕ} (h : m ≤ n) : Stage.{v, u} m ⥤ Stage.{v, u} n where
  obj x :=
    ULiftHom.objUp ⟨⟨x.objDown.down.val, x.objDown.down.property.1,
      x.objDown.down.property.2.trans h⟩⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private abbrev incl (n : ℕ) : Stage.{v, u} n ⥤ Chain.{v, u} where
  obj x := ULiftHom.objUp ⟨x.objDown.down.val⟩
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

private def diagram : Index.{v} ⥤ Cat.{v, u} where
  obj n := Cat.of (Stage.{v, u} (indexVal n))
  map f := (transition (leOfHom f.down)).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

private def unionCocone : Cocone (diagram.{v, u}) where
  pt := Cat.of (Chain.{v, u})
  ι :=
    { app := fun n => (incl (indexVal n)).toCatHom
      naturality := by intros; rfl }

section Desc

variable (s : Cocone (diagram.{v, u}))

private abbrev leg (n : ℕ) : Stage.{v, u} n ⥤ s.pt :=
  (s.ι.app ⟨n⟩).toFunctor

private theorem leg_restrict {m n : ℕ} (h : m ≤ n) :
    transition h ⋙ leg s n = leg s m := by
  exact congrArg Cat.Hom.toFunctor (s.w (AsSmall.up.map (homOfLE h)))

private abbrev descObj (x : Chain.{v, u}) : s.pt :=
  (leg s (num x)).obj (topObj (num x))

private theorem descObj_at (x : Chain.{v, u}) {n : ℕ} (h : num x ≤ n) :
    descObj s x = (leg s n).obj (bounded x h) :=
  (Functor.congr_obj (leg_restrict s h) (topObj (num x))).symm

-- Compute each arrow in the stage indexed by its target.
private def descMap {x y : Chain.{v, u}} (f : x ⟶ y) : descObj s x ⟶ descObj s y :=
  eqToHom (descObj_at s x (arrowLe f)) ≫
    (leg s (num y)).map (X := bounded x (arrowLe f)) (Y := topObj (num y)) f

-- A later stage gives the same arrow after transporting the two endpoints.
private theorem descMap_at {x y : Chain.{v, u}} (f : x ⟶ y) {n : ℕ} (h : num y ≤ n) :
    descMap s f =
      eqToHom (descObj_at s x ((arrowLe f).trans h)) ≫
        (leg s n).map (X := bounded x ((arrowLe f).trans h)) (Y := bounded y h) f ≫
        eqToHom (descObj_at s y h).symm := by
  let hxy := arrowLe f
  let f' : bounded x hxy ⟶ topObj (num y) := f
  have e :
      (leg s (num y)).map f' =
        eqToHom ((descObj_at s x hxy).symm.trans (descObj_at s x (hxy.trans h))) ≫
          (leg s n).map (X := bounded x (hxy.trans h)) (Y := bounded y h) f ≫
          eqToHom (descObj_at s y h).symm :=
    Functor.congr_hom (leg_restrict s h).symm f'
  unfold descMap
  rw [e, eqToHom_trans_assoc]

private def desc : Chain.{v, u} ⥤ s.pt where
  obj := descObj s
  map := descMap s
  map_id x := by
    change eqToHom (descObj_at s x (Nat.le_refl _)) ≫
      (leg s (num x)).map (𝟙 (topObj (num x))) = 𝟙 (descObj s x)
    simp
  map_comp {x y z} f g := by
    change descMap s (f ≫ g) = descMap s f ≫ descMap s g
    rw [descMap_at s (f ≫ g) (Nat.le_refl (num z)),
      descMap_at s f (arrowLe g), descMap_at s g (Nat.le_refl (num z))]
    let x' : Stage.{v, u} (num z) := bounded x ((arrowLe f).trans (arrowLe g))
    let y' : Stage.{v, u} (num z) := bounded y (arrowLe g)
    let z' : Stage.{v, u} (num z) := topObj (num z)
    let f' : x' ⟶ y' := f
    let g' : y' ⟶ z' := g
    change _ ≫ (leg s (num z)).map (f' ≫ g') ≫ _ =
      (_ ≫ (leg s (num z)).map f' ≫ _) ≫ _ ≫ (leg s (num z)).map g' ≫ _
    simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]

private theorem desc_restrict (n : ℕ) : incl n ⋙ desc s = leg s n := by
  refine CategoryTheory.Functor.ext (F := incl n ⋙ desc s) (G := leg s n) (fun x => ?_) ?_
  · exact descObj_at s ((incl n).obj x) x.objDown.down.property.2
  · intro x y f
    exact descMap_at s ((incl n).map f) y.objDown.down.property.2

private theorem desc_unique (g : Chain.{v, u} ⥤ s.pt)
    (hg : ∀ n : ℕ, incl n ⋙ g = leg s n) : g = desc s := by
  apply Functor.hext
  · intro x
    exact Functor.congr_obj (hg (num x)) (topObj (num x))
  · intro x y f
    let x' : Stage.{v, u} (num y) := bounded x (arrowLe f)
    let y' : Stage.{v, u} (num y) := topObj (num y)
    let f' : x' ⟶ y' := f
    exact (Functor.hcongr_hom (hg (num y)) f').trans
      (Functor.hcongr_hom (desc_restrict s (num y)).symm f')

end Desc

private def unionIsColimit : IsColimit (unionCocone.{v, u}) where
  desc s := (desc s).toCatHom
  fac s n := Cat.ext (desc_restrict s (indexVal n))
  uniq s g hg := Cat.ext (desc_unique s g.toFunctor
    (fun n => congrArg Cat.Hom.toFunctor (hg ⟨n⟩)))

private theorem stageHasColimits (n : Index.{v}) :
    HasColimits ((diagram.{v, u}).obj n) := by
  letI : Fact (0 ≤ indexVal n) := ⟨Nat.zero_le _⟩
  change HasColimits (Stage.{v, u} (indexVal n))
  exact Adjunction.has_colimits_of_equivalence
    (ULiftHomULiftCategory.equiv.{v, u} (Set.Icc (0 : ℕ) (indexVal n))).inverse

private theorem chainNotCocomplete : ¬ HasColimits (Chain.{v, u}) := by
  intro h
  letI := h
  let K : Index.{v} ⥤ Chain.{v, u} :=
    { obj := fun n => ULiftHom.objUp ⟨indexVal n⟩
      map := fun f => ⟨⟨⟨leOfHom f.down⟩⟩⟩
      map_id := by intros; rfl
      map_comp := by intros; rfl }
  let x := colimit K
  let f := colimit.ι K (⟨num x + 1⟩ : Index.{v})
  exact Nat.not_succ_le_self (num x) (show num x + 1 ≤ num x from arrowLe f)

end

end OMA.Mo260168

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260168.main) := by
  intro h
  exact OMA.Mo260168.chainNotCocomplete
    (h _ _ _ OMA.Mo260168.unionIsColimit OMA.Mo260168.stageHasColimits)
