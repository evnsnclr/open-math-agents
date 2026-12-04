import OMAStatements.S_mo_438215
import Mathlib.CategoryTheory.Monoidal.DayConvolution.DayFunctor
import Mathlib.CategoryTheory.Monoidal.DayConvolution.Braided
import Mathlib.CategoryTheory.Monoidal.DayConvolution.Closed

/-
Crux. Let Base be the category of small types and functions, with tensor given by
the sum of the two types and their product, and unit the empty type. Equip the
covariant functors F : Base ⥤ Type 1 with Day convolution. For every such F,
every x : Base and every a : F.obj x, the copying map sends a to the Day
generator for (a, a) mapped along the first-present-entry fold x ⊗ x ⟶ x.
The counit sends every a to the unit generator mapped along the unique map
from the empty type to x. These formulas give morphisms copy F and drain F,
and for every F they satisfy
  copy F ≫ drain F ▷ F ≫ (λ_ F).hom = 𝟙 F
  copy F ≫ F ◁ drain F ≫ (ρ_ F).hom = 𝟙 F
  copy F ≫ copy F ▷ F ≫ (α_ F F F).hom = copy F ≫ F ◁ copy F.
For all F and G and all f : F ⟶ G they satisfy
  f ≫ drain G = drain F
  f ≫ copy G = copy F ≫ (f ⊗ₘ f).
-/

open CategoryTheory MonoidalCategory Opposite Limits
open scoped MonoidalCategory DayFunctor

namespace OMA.Mo438215

inductive Joined (A B : Type)
  | left : A → Joined A B
  | both : A → B → Joined A B
  | right : B → Joined A B

namespace Joined

def map {A A' B B' : Type} (f : A → A') (g : B → B') : Joined A B → Joined A' B'
  | .left a => .left (f a)
  | .both a b => .both (f a) (g b)
  | .right b => .right (g b)

def associate {A B C : Type} : Joined (Joined A B) C ≃ Joined A (Joined B C) where
  toFun
    | .left (.left a) => .left a
    | .left (.both a b) => .both a (.left b)
    | .left (.right b) => .right (.left b)
    | .both (.left a) c => .both a (.right c)
    | .both (.both a b) c => .both a (.both b c)
    | .both (.right b) c => .right (.both b c)
    | .right c => .right (.right c)
  invFun
    | .left a => .left (.left a)
    | .both a (.left b) => .left (.both a b)
    | .both a (.both b c) => .both (.both a b) c
    | .both a (.right c) => .both (.left a) c
    | .right (.left b) => .left (.right b)
    | .right (.both b c) => .both (.right b) c
    | .right (.right c) => .right c
  left_inv := by rintro (⟨_ | _ | _⟩ | ⟨_ | _ | _⟩ | _) <;> rfl
  right_inv := by rintro (_ | ⟨_, _ | _ | _⟩ | ⟨_ | _ | _⟩) <;> rfl

def unitLeft (A : Type) : Joined PEmpty A ≃ A where
  toFun
    | .left x | .both x _ => PEmpty.elim x
    | .right a => a
  invFun := .right
  left_inv := by rintro (x | x | _) <;> first | cases x | rfl
  right_inv _ := rfl

def unitRight (A : Type) : Joined A PEmpty ≃ A where
  toFun
    | .left a => a
    | .both _ x | .right x => PEmpty.elim x
  invFun := .left
  left_inv := by
    intro t
    cases t with
    | left a => rfl
    | both a x => cases x
    | right x => cases x
  right_inv _ := rfl

def swap (A B : Type) : Joined A B ≃ Joined B A where
  toFun
    | .left a => .right a
    | .both a b => .both b a
    | .right b => .left b
  invFun
    | .left b => .right b
    | .both b a => .both a b
    | .right a => .left a
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

def fold (A : Type) : Joined A A → A
  | .left a | .both a _ | .right a => a

end Joined

structure Base where
  carrier : Type

namespace Base

instance : Category Base where
  Hom A B := A.carrier → B.carrier
  id _ := id
  comp f g := g ∘ f

def ofEquiv {A B : Base} (e : A.carrier ≃ B.carrier) : A ≅ B where
  hom := e
  inv := e.symm
  hom_inv_id := funext e.left_inv
  inv_hom_id := funext e.right_inv

instance : MonoidalCategory Base where
  tensorObj A B := ⟨Joined A.carrier B.carrier⟩
  tensorHom := Joined.map
  whiskerLeft _ _ _ g := Joined.map id g
  whiskerRight f _ := Joined.map f id
  tensorUnit := ⟨PEmpty⟩
  associator _ _ _ := ofEquiv Joined.associate
  leftUnitor A := ofEquiv (Joined.unitLeft A.carrier)
  rightUnitor A := ofEquiv (Joined.unitRight A.carrier)
  tensorHom_def _ _ := by funext t; cases t <;> rfl
  id_tensorHom_id _ _ := by funext t; cases t <;> rfl
  tensorHom_comp_tensorHom _ _ _ _ := by funext t; cases t <;> rfl
  whiskerLeft_id _ _ := by funext t; cases t <;> rfl
  id_whiskerRight _ _ := by funext t; cases t <;> rfl
  associator_naturality := by
    intro A B C D E F f g h
    funext t
    change Joined (Joined A.carrier B.carrier) C.carrier at t
    cases_type* Joined <;> rfl
  leftUnitor_naturality := by
    intro A B f
    funext t
    change Joined PEmpty A.carrier at t
    cases_type* Joined PEmpty <;> rfl
  rightUnitor_naturality := by
    intro A B f
    funext t
    change Joined A.carrier PEmpty at t
    cases_type* Joined PEmpty <;> rfl
  pentagon W X Y Z := by
    funext t
    change Joined (Joined (Joined W.carrier X.carrier) Y.carrier) Z.carrier at t
    cases_type* Joined <;> rfl
  triangle X Y := by
    funext t
    change Joined (Joined X.carrier PEmpty) Y.carrier at t
    cases_type* Joined PEmpty <;> rfl

instance : SymmetricCategory Base where
  braiding A B := ofEquiv (Joined.swap A.carrier B.carrier)
  braiding_naturality_right := by intro X Y Z f; funext t; cases t <;> rfl
  braiding_naturality_left _ _ := by funext t; cases t <;> rfl
  hexagon_forward X Y Z := by
    funext t
    change Joined (Joined X.carrier Y.carrier) Z.carrier at t
    cases_type* Joined <;> rfl
  hexagon_reverse X Y Z := by
    funext t
    change Joined X.carrier (Joined Y.carrier Z.carrier) at t
    cases_type* Joined <;> rfl
  symmetry _ _ := by funext t; cases t <;> rfl

end Base

abbrev D := Base
abbrev Psh := D ⊛⥤ Type 1

noncomputable section
abbrev V := Type 1

open LawfulDayConvolutionMonoidalCategoryStruct DayFunctor

instance dayConv (F G : D ⥤ V) : DayConvolution F G :=
  convolution D V Psh (DayFunctor.mk F) (DayFunctor.mk G)

instance : DayConvolutionUnit (𝟙_ Psh : Psh).functor :=
  convolutionUnit D V Psh

abbrev underlying : Psh ⥤ D ⥤ V := (DayFunctor.equiv D V).functor

abbrev fromFunctor : (D ⥤ V) ⥤ Psh := (DayFunctor.equiv D V).inverse

private theorem toTensor {F G H K : Psh} (f : F ⟶ G) (g : H ⟶ K) :
    (f ⊗ₘ g).natTrans = DayConvolution.map f.natTrans g.natTrans :=
  ι_map_tensorHom_hom_eq_tensorHom D V Psh f g

private theorem toAssoc (F G H : Psh) :
    (α_ F G H).hom.natTrans =
      (DayConvolution.associator F.functor G.functor H.functor).hom :=
  ι_map_associator_hom_eq_associator_hom D V Psh F G H

private theorem toAssocInv (F G H : Psh) :
    (α_ F G H).inv.natTrans =
      (DayConvolution.associator F.functor G.functor H.functor).inv := by
  change (underlying.mapIso (α_ F G H)).inv = _
  apply Iso.inv_ext
  change (α_ F G H).hom.natTrans ≫ _ = _
  rw [toAssoc]
  exact (DayConvolution.associator F.functor G.functor H.functor).hom_inv_id

instance : SymmetricCategory Psh where
  braiding F G := fromFunctor.mapIso (DayConvolution.braiding F.functor G.functor)
  braiding_naturality_right := by
    intro F G H f
    apply DayFunctor.hom_ext
    rw [← id_tensorHom, ← tensorHom_id]
    change (𝟙 F ⊗ₘ f).natTrans ≫ (DayConvolution.braiding _ _).hom =
      (DayConvolution.braiding _ _).hom ≫ (f ⊗ₘ 𝟙 F).natTrans
    rw [toTensor, toTensor]
    exact DayConvolution.braiding_naturality_right F.functor f.natTrans
  braiding_naturality_left := by
    intro F G f H
    apply DayFunctor.hom_ext
    rw [← id_tensorHom, ← tensorHom_id]
    change (f ⊗ₘ 𝟙 H).natTrans ≫ (DayConvolution.braiding _ _).hom =
      (DayConvolution.braiding _ _).hom ≫ (𝟙 H ⊗ₘ f).natTrans
    rw [toTensor, toTensor]
    exact DayConvolution.braiding_naturality_left f.natTrans H.functor
  hexagon_forward F G H := by
    apply DayFunctor.hom_ext
    rw [← tensorHom_id, ← id_tensorHom]
    change (α_ F G H).hom.natTrans ≫ (DayConvolution.braiding F.functor (G ⊗ H).functor).hom ≫
        (α_ G H F).hom.natTrans =
      (_ ⊗ₘ 𝟙 H).natTrans ≫ (α_ G F H).hom.natTrans ≫ (𝟙 G ⊗ₘ _).natTrans
    rw [toTensor, toTensor, toAssoc, toAssoc, toAssoc]
    exact DayConvolution.hexagon_forward F.functor G.functor H.functor
  hexagon_reverse F G H := by
    apply DayFunctor.hom_ext
    rw [← tensorHom_id, ← id_tensorHom]
    change (α_ F G H).inv.natTrans ≫ (DayConvolution.braiding (F ⊗ G).functor H.functor).hom ≫
        (α_ H F G).inv.natTrans =
      (𝟙 F ⊗ₘ _).natTrans ≫ (α_ F H G).inv.natTrans ≫ (_ ⊗ₘ 𝟙 G).natTrans
    rw [toTensor, toTensor, toAssocInv, toAssocInv, toAssocInv]
    exact DayConvolution.hexagon_reverse F.functor G.functor H.functor
  symmetry F G := DayFunctor.hom_ext (DayConvolution.symmetry F.functor G.functor)

private abbrev homDiagram (F G : Psh) :=
  (dayConvolutionInternalHomDiagramFunctor F.functor).obj G.functor

private def internalObj (F G : Psh) : Psh :=
  .mk (homDiagram F G ⋙ endFunctor D V)

private def internalData (F G : Psh) :
    DayConvolutionInternalHom F.functor G.functor (internalObj F G).functor where
  π c j := end_.π ((homDiagram F G).obj c) j
  hπ c _ _ f := end_.condition ((homDiagram F G).obj c) f
  isLimitWedge c := IsLimit.ofIsoLimit (limit.isLimit _)
    (Wedge.ext (Iso.refl _) (by intro j; simp; rfl))
  map_comp_π f j := end_.map_π ((homDiagram F G).map f) j

private def internalFunctor (F : Psh) : Psh ⥤ Psh where
  obj := internalObj F
  map f := .mk ((internalData F _).map f.natTrans (internalData F _))
  map_id G := by
    apply DayFunctor.hom_ext
    apply NatTrans.ext
    funext c
    apply Wedge.IsLimit.hom_ext ((internalData F G).isLimitWedge c)
    intro j
    change D at j
    change ((internalData F G).map (𝟙 G.functor) (internalData F G)).app c ≫
      (internalData F G).π c j = 𝟙 _ ≫ (internalData F G).π c j
    rw [DayConvolutionInternalHom.map_app_comp_π, NatTrans.id_app, (ihom (F.functor.obj j)).map_id,
      Category.comp_id, Category.id_comp]
  map_comp {G H K} f g := by
    apply DayFunctor.hom_ext
    apply NatTrans.ext
    funext c
    apply Wedge.IsLimit.hom_ext ((internalData F K).isLimitWedge c)
    intro j
    change D at j
    change ((internalData F G).map (f.natTrans ≫ g.natTrans) (internalData F K)).app c ≫
        (internalData F K).π c j =
      (((internalData F G).map f.natTrans (internalData F H)).app c ≫
        ((internalData F H).map g.natTrans (internalData F K)).app c) ≫ (internalData F K).π c j
    rw [DayConvolutionInternalHom.map_app_comp_π, NatTrans.comp_app, Functor.map_comp,
      Category.assoc, DayConvolutionInternalHom.map_app_comp_π,
      DayConvolutionInternalHom.map_app_comp_π_assoc]

instance : MonoidalClosed Psh where
  closed F :=
    { rightAdj := internalFunctor F
      adj :=
        { unit :=
            { app G := .mk (internalData F (F ⊗ G)).coev_app
              naturality G H f := by
                apply DayFunctor.hom_ext
                have h : (F ◁ f).natTrans = DayConvolution.map (𝟙 F.functor) f.natTrans := by
                  rw [← id_tensorHom, toTensor]
                  rfl
                change f.natTrans ≫ _ = (internalData F (F ⊗ G)).coev_app ≫
                  (internalData F (F ⊗ G)).map (F ◁ f).natTrans (internalData F (F ⊗ H))
                rw [h]
                exact (internalData F (F ⊗ G)).coev_naturality_app f.natTrans
                  (internalData F (F ⊗ H)) }
          counit :=
            { app G := .mk (internalData F G).ev_app
              naturality G H f := by
                apply DayFunctor.hom_ext
                change (F ◁ (internalFunctor F).map f).natTrans ≫ _ = _
                rw [← id_tensorHom, toTensor]
                exact (internalData F G).ev_naturality_app (internalData F H) f.natTrans }
          left_triangle_components G := by
            apply DayFunctor.hom_ext
            change (F ◁ DayFunctor.Hom.mk (internalData F (F ⊗ G)).coev_app).natTrans ≫
              (internalData F (F ⊗ G)).ev_app = _
            rw [← id_tensorHom, toTensor]
            exact (internalData F (F ⊗ G)).left_triangle_components G.functor
          right_triangle_components G := by
            apply DayFunctor.hom_ext
            exact (internalData F G).right_triangle_components G.functor
              (internalData F (F ⊗ internalObj F G)) } }


private def emptyTo (x : Base) : 𝟙_ Base ⟶ x := PEmpty.elim

private theorem emptyTo_unique (x : Base) (f : 𝟙_ Base ⟶ x) : f = emptyTo x := by
  funext a
  cases a

private def fold (x : Base) : x ⊗ x ⟶ x := Joined.fold x.carrier

private theorem fold_natural {x y : Base} (f : x ⟶ y) :
    (f ⊗ₘ f) ≫ fold y = fold x ≫ f := by
  funext t
  cases t <;> rfl

private theorem fold_left (x : Base) :
    (λ_ x).inv ≫ emptyTo x ▷ x ≫ fold x = 𝟙 x := rfl

private theorem fold_right (x : Base) :
    (ρ_ x).inv ≫ x ◁ emptyTo x ≫ fold x = 𝟙 x := rfl

private theorem fold_assoc (x : Base) :
    (α_ x x x).inv ≫ fold x ▷ x ≫ fold x = x ◁ fold x ≫ fold x := by
  funext t
  change Joined x.carrier (Joined x.carrier x.carrier) at t
  cases_type* Joined <;> rfl

private def gen (F G : Psh) {x y : Base} (a : F.functor.obj x) (b : G.functor.obj y) :
    (F ⊗ G).functor.obj (x ⊗ y) :=
  (DayFunctor.η F G).app (x, y) (a, b)

private theorem evalEq {X Y : Type 1} {f g : X ⟶ Y} (h : f = g) (a : X) :
    f a = g a := ConcreteCategory.congr_hom h a

private theorem gen_natural (F G : Psh) {x y x' y' : Base} (f : x ⟶ x') (g : y ⟶ y')
    (a : F.functor.obj x) (b : G.functor.obj y) :
    (F ⊗ G).functor.map (f ⊗ₘ g) (gen F G a b) =
      gen F G (F.functor.map f a) (G.functor.map g b) := by
  exact (evalEq (X := F.functor.obj x × G.functor.obj y)
    (DayConvolution.unit_naturality F.functor G.functor f g) (a, b)).symm

private theorem gen_tensor {F G H K : Psh} (f : F ⟶ H) (g : G ⟶ K) {x y : Base}
    (a : F.functor.obj x) (b : G.functor.obj y) :
    (f ⊗ₘ g).natTrans.app (x ⊗ y) (gen F G a b) =
      gen H K (f.natTrans.app x a) (g.natTrans.app y b) := by
  exact evalEq (X := F.functor.obj x × G.functor.obj y)
    (convolutionExtensionUnit_comp_ι_map_tensorHom_app D V f g x y) (a, b)

private theorem gen_assoc (F G H : Psh) {x y z : Base}
    (a : F.functor.obj x) (b : G.functor.obj y) (c : H.functor.obj z) :
    (α_ F G H).hom.natTrans.app ((x ⊗ y) ⊗ z) (gen (F ⊗ G) H (gen F G a b) c) =
      (F ⊗ G ⊗ H).functor.map (α_ x y z).inv (gen F (G ⊗ H) a (gen G H b c)) := by
  exact evalEq (X := (F.functor.obj x × G.functor.obj y) × H.functor.obj z)
    (associator_hom_unit_unit V F G H x y z) ((a, b), c)

private theorem gen_braid (F G : Psh) {x y : Base}
    (a : F.functor.obj x) (b : G.functor.obj y) :
    (β_ F G).hom.natTrans.app (x ⊗ y) (gen F G a b) =
      (G ⊗ F).functor.map (β_ y x).hom (gen G F b a) := by
  exact evalEq (X := F.functor.obj x × G.functor.obj y)
    (DayConvolution.unit_app_braiding_hom_app F.functor G.functor x y) (a, b)

private abbrev U : Psh := 𝟙_ Psh

private def unitGen : U.functor.obj (𝟙_ Base) := DayFunctor.ν Base V PUnit.unit

private theorem gen_left (F : Psh) {x : Base} (a : F.functor.obj x) :
    (λ_ F).hom.natTrans.app ((𝟙_ Base) ⊗ x) (gen U F unitGen a) =
      F.functor.map (λ_ x).inv a := by
  exact evalEq (X := PUnit × F.functor.obj x) (leftUnitor_hom_unit_app V F x) (PUnit.unit, a)

private theorem gen_right (F : Psh) {x : Base} (a : F.functor.obj x) :
    (ρ_ F).hom.natTrans.app (x ⊗ (𝟙_ Base)) (gen F U a unitGen) =
      F.functor.map (ρ_ x).inv a := by
  exact evalEq (X := F.functor.obj x × PUnit) (rightUnitor_hom_unit_app V F x) (a, PUnit.unit)

private theorem app_map {F G : Psh} (t : F ⟶ G) {x y : Base} (f : x ⟶ y)
    (a : F.functor.obj x) :
    t.natTrans.app y (F.functor.map f a) = G.functor.map f (t.natTrans.app x a) :=
  evalEq (t.natTrans.naturality f) a

private theorem map_pair (F : Psh) {x y z : Base} (f : x ⟶ y) (g : y ⟶ z)
    (a : F.functor.obj x) :
    F.functor.map g (F.functor.map f a) = F.functor.map (f ≫ g) a :=
  (evalEq (F.functor.map_comp f g) a).symm

private theorem psh_map_id (F : Psh) (x : Base) (a : F.functor.obj x) :
    F.functor.map (𝟙 x) a = a :=
  evalEq (F.functor.map_id x) a

private theorem psh_ext {F G : Psh} {f g : F ⟶ G}
    (h : ∀ (x : Base) (a : F.functor.obj x), f.natTrans.app x a = g.natTrans.app x a) :
    f = g := by
  apply DayFunctor.hom_ext
  ext x a
  exact h x a

private def drain (F : Psh) : F ⟶ U := .mk
  { app x := TypeCat.ofHom fun _ => U.functor.map (emptyTo x) unitGen
    naturality x y f := by
      ext a
      change U.functor.map (emptyTo y) unitGen =
        U.functor.map f (U.functor.map (emptyTo x) unitGen)
      rw [map_pair, emptyTo_unique y (emptyTo x ≫ f)] }

private theorem drain_natural {F G : Psh} (f : F ⟶ G) :
    f ≫ drain G = drain F := by
  apply psh_ext
  intro x a
  rfl

private def copy (F : Psh) : F ⟶ F ⊗ F := .mk
  { app x := TypeCat.ofHom fun a => (F ⊗ F).functor.map (fold x) (gen F F a a)
    naturality x y f := by
      ext a
      change (F ⊗ F).functor.map (fold y) (gen F F (F.functor.map f a) (F.functor.map f a)) =
        (F ⊗ F).functor.map f ((F ⊗ F).functor.map (fold x) (gen F F a a))
      rw [← gen_natural F F f f, map_pair, map_pair, fold_natural] }

private theorem copy_natural {F G : Psh} (f : F ⟶ G) :
    f ≫ copy G = copy F ≫ (f ⊗ₘ f) := by
  apply psh_ext
  intro x a
  change (G ⊗ G).functor.map (fold x)
      (gen G G (f.natTrans.app x a) (f.natTrans.app x a)) =
    (f ⊗ₘ f).natTrans.app x ((F ⊗ F).functor.map (fold x) (gen F F a a))
  rw [app_map, gen_tensor]

private theorem copy_left (F : Psh) :
    copy F ≫ drain F ▷ F ≫ (λ_ F).hom = 𝟙 F := by
  apply psh_ext
  intro x a
  change (λ_ F).hom.natTrans.app x
      ((drain F ▷ F).natTrans.app x ((F ⊗ F).functor.map (fold x) (gen F F a a))) = a
  rw [← tensorHom_id, app_map, gen_tensor]
  change (λ_ F).hom.natTrans.app x ((U ⊗ F).functor.map (fold x)
    (gen U F (U.functor.map (emptyTo x) unitGen) a)) = a
  have h := gen_natural U F (emptyTo x) (𝟙 x) unitGen a
  simp only [psh_map_id, tensorHom_id] at h
  rw [← h, map_pair, app_map, gen_left, map_pair, fold_left, psh_map_id]

private theorem copy_right (F : Psh) :
    copy F ≫ F ◁ drain F ≫ (ρ_ F).hom = 𝟙 F := by
  apply psh_ext
  intro x a
  change (ρ_ F).hom.natTrans.app x
      ((F ◁ drain F).natTrans.app x ((F ⊗ F).functor.map (fold x) (gen F F a a))) = a
  rw [← id_tensorHom, app_map, gen_tensor]
  change (ρ_ F).hom.natTrans.app x ((F ⊗ U).functor.map (fold x)
    (gen F U a (U.functor.map (emptyTo x) unitGen))) = a
  have h := gen_natural F U (𝟙 x) (emptyTo x) a unitGen
  simp only [psh_map_id, id_tensorHom] at h
  rw [← h, map_pair, app_map, gen_right, map_pair, fold_right, psh_map_id]

private theorem copy_assoc (F : Psh) :
    copy F ≫ copy F ▷ F ≫ (α_ F F F).hom = copy F ≫ F ◁ copy F := by
  apply psh_ext
  intro x a
  change (α_ F F F).hom.natTrans.app x
      ((copy F ▷ F).natTrans.app x ((F ⊗ F).functor.map (fold x) (gen F F a a))) =
      (F ◁ copy F).natTrans.app x ((F ⊗ F).functor.map (fold x) (gen F F a a))
  rw [← tensorHom_id, ← id_tensorHom, app_map (copy F ⊗ₘ 𝟙 F), gen_tensor,
    app_map (𝟙 F ⊗ₘ copy F), gen_tensor]
  change (α_ F F F).hom.natTrans.app x (((F ⊗ F) ⊗ F).functor.map (fold x)
        (gen (F ⊗ F) F ((F ⊗ F).functor.map (fold x) (gen F F a a)) a)) =
      (F ⊗ F ⊗ F).functor.map (fold x)
        (gen F (F ⊗ F) a ((F ⊗ F).functor.map (fold x) (gen F F a a)))
  have hl := gen_natural (F ⊗ F) F (fold x) (𝟙 x) (gen F F a a) a
  have hr := gen_natural F (F ⊗ F) (𝟙 x) (fold x) a (gen F F a a)
  simp only [psh_map_id, tensorHom_id, id_tensorHom] at hl hr
  rw [← hl, ← hr, map_pair, map_pair, app_map, gen_assoc, map_pair, fold_assoc]

section
open Opposite CategoryTheory.Functor

universe v u
variable {C : Type u} [Category.{v} C]

private theorem adjCompId {L R : C ⥤ C} (a : L ⊣ R) :
    a.comp Adjunction.id = a := by
  apply Adjunction.ext
  ext X
  simp [Adjunction.id]

private theorem idAdjComp {L R : C ⥤ C} (a : L ⊣ R) :
    Adjunction.id.comp a = a := by
  apply Adjunction.ext
  ext X
  simp [Adjunction.id]

private theorem adjCompAssoc {L R : C ⥤ C} (a : L ⊣ R) :
    (a.comp a).comp a = a.comp (a.comp a) := by
  apply Adjunction.ext
  ext X
  simp [Functor.map_comp]

private def mateMonad (G : Comonad C) {R : C ⥤ C} (a : (G : C ⥤ C) ⊣ R) :
    Monad C where
  toFunctor := R
  η := conjugateEquiv Adjunction.id a G.ε
  μ := conjugateEquiv (a.comp a) a G.δ
  assoc X := by
    have h : G.δ ≫ whiskerRight G.δ G.toFunctor =
        G.δ ≫ whiskerLeft G.toFunctor G.δ := by
      ext Y
      simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app] using G.coassoc Y
    have h₁ := conjugateEquiv_whiskerRight (a.comp a) a a G.δ
    rw [adjCompAssoc] at h₁
    have h₂ := conjugateEquiv_whiskerLeft (a.comp a) a a G.δ
    have eq : whiskerLeft R (conjugateEquiv (a.comp a) a G.δ) ≫
          conjugateEquiv (a.comp a) a G.δ =
        whiskerRight (conjugateEquiv (a.comp a) a G.δ) R ≫
          conjugateEquiv (a.comp a) a G.δ := by
      rw [← h₁, ← h₂, conjugateEquiv_comp, conjugateEquiv_comp, h]
    simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj]
      using congrArg (fun t => t.app X) eq.symm
  left_unit X := by
    have h : G.δ ≫ whiskerRight G.ε G.toFunctor = 𝟙 G.toFunctor := by
      ext Y
      simpa only [NatTrans.comp_app, whiskerRight_app, NatTrans.id_app] using G.right_counit Y
    have h₁ := conjugateEquiv_whiskerRight Adjunction.id a a G.ε
    rw [idAdjComp] at h₁
    have eq : whiskerLeft R (conjugateEquiv Adjunction.id a G.ε) ≫
        conjugateEquiv (a.comp a) a G.δ = 𝟙 R := by
      rw [← h₁, conjugateEquiv_comp, h]
      exact conjugateEquiv_id a
    simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj]
      using congrArg (fun t => t.app X) eq

  right_unit X := by
    have h : G.δ ≫ whiskerLeft G.toFunctor G.ε = 𝟙 G.toFunctor := by
      ext Y
      simpa only [NatTrans.comp_app, whiskerLeft_app, NatTrans.id_app] using G.left_counit Y
    have h₁ := conjugateEquiv_whiskerLeft Adjunction.id a a G.ε
    rw [adjCompId] at h₁
    have eq : whiskerRight (conjugateEquiv Adjunction.id a G.ε) R ≫
        conjugateEquiv (a.comp a) a G.δ = 𝟙 R := by
      rw [← h₁, conjugateEquiv_comp, h]
      exact conjugateEquiv_id a
    simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, NatTrans.id_app, Functor.comp_obj, Functor.id_obj]
      using congrArg (fun t => t.app X) eq
private def mateMonadMap {G H : Comonad C} (f : G ⟶ H)
    {R S : C ⥤ C} (a : (G : C ⥤ C) ⊣ R) (b : (H : C ⥤ C) ⊣ S) :
    mateMonad H b ⟶ mateMonad G a where
  toNatTrans := conjugateEquiv b a f.toNatTrans
  app_η X := by
    have eq : f.toNatTrans ≫ H.ε = G.ε := by
      ext Y
      exact f.app_ε Y
    have e : conjugateEquiv Adjunction.id b H.ε ≫ conjugateEquiv b a f.toNatTrans =
        conjugateEquiv Adjunction.id a G.ε := by
      rw [conjugateEquiv_comp, eq]
    exact congrArg (fun t => t.app X) e
  app_μ X := by
    let t := f.toNatTrans
    have eq : t ≫ H.δ =
        G.δ ≫ whiskerLeft G.toFunctor t ≫ whiskerRight t H.toFunctor := by
      ext Y
      simpa only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, Category.assoc, t]
        using f.app_δ Y
    have e :
        conjugateEquiv (b.comp b) b H.δ ≫ conjugateEquiv b a t =
        (whiskerLeft S (conjugateEquiv b a t) ≫
          whiskerRight (conjugateEquiv b a t) R) ≫ conjugateEquiv (a.comp a) a G.δ := by
      rw [conjugateEquiv_comp, ← conjugateEquiv_whiskerRight b a b,
        ← conjugateEquiv_whiskerLeft b a a, conjugateEquiv_comp, conjugateEquiv_comp, eq]
    have e' := congrArg (fun h => h.app X) e
    simp only [NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, mateMonad] at e' ⊢
    rw [← (conjugateEquiv b a t).naturality] at e'
    exact e' 

variable [MonoidalCategory C] [SymmetricCategory C] [MonoidalClosed C]
open OMA.S_mo_438215

private theorem liftedRefl (X : C) :
    liftedAdjunction (Iso.refl (tensorRight X)) (Iso.refl (ihom X)) =
      rightTensorAdjunction X := by
  apply Adjunction.ext
  ext Y
  simp [liftedAdjunction]

private theorem rightTensorMate {X Y : C} (f : X ⟶ Y) :
    conjugateEquiv (rightTensorAdjunction Y) (rightTensorAdjunction X)
      ((tensoringRight C).map f) = MonoidalClosed.pre f := by
  ext Z
  apply (rightTensorAdjunction X).homEquiv _ _ |>.symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, conjugateEquiv_counit]
  simp [rightTensorAdjunction, MonoidalClosed.id_tensor_pre_app_comp_ev]


end

section

universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open CategoryTheory.Functor OMA.S_mo_438215

structure CopySystem (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  comon (X : C) : ComonObj X
  natural {X Y : C} (f : X ⟶ Y) : @IsComonHom C _ _ X Y (comon X) (comon Y) f

private def comonSystem (S : CopySystem C) : C ⥤ Comon C where
  obj X := { X := X, comon := S.comon X }
  map f := { hom := f, isComonHom_hom := S.natural f }
  map_id _ := rfl
  map_comp _ _ := rfl

local instance : MonoidalCategory (C ⥤ C) := endofunctorMonoidalCategory C

private def comonToComonad : Comon (C ⥤ C) ⥤ Comonad C where
  obj A :=
    { toFunctor := A.X
      ε := ComonObj.counit
      δ := ComonObj.comul
      coassoc X := by
        have h := congrArg (fun t => t.app X) (ComonObj.comul_assoc A.X)
        simpa only [NatTrans.comp_app, endofunctorMonoidalCategory_whiskerLeft_app,
          endofunctorMonoidalCategory_whiskerRight_app,
          endofunctorMonoidalCategory_associator_hom_app, Category.comp_id] using h.symm
      left_counit X := by
        have h := congrArg (fun t => t.app X) (ComonObj.comul_counit A.X)
        simpa only [NatTrans.comp_app, endofunctorMonoidalCategory_whiskerLeft_app,
          endofunctorMonoidalCategory_rightUnitor_inv_app] using h
      right_counit X := by
        have h := congrArg (fun t => t.app X) (ComonObj.counit_comul A.X)
        simpa only [NatTrans.comp_app, endofunctorMonoidalCategory_whiskerRight_app,
          endofunctorMonoidalCategory_leftUnitor_inv_app] using h }
  map f :=
    { toNatTrans := f.hom
      app_ε X := by
        have h := congrArg (fun t => t.app X) (IsComonHom.hom_counit f.hom)
        exact h
      app_δ X := by
        have h := congrArg (fun t => t.app X) (IsComonHom.hom_comul f.hom)
        simpa only [NatTrans.comp_app, endofunctorMonoidalCategory_tensorMap_app] using h }
  map_id _ := rfl
  map_comp _ _ := rfl


private def coSystem (S : CopySystem C) : C ⥤ Comonad C :=
  comonSystem S ⋙ (tensoringRight C).mapComon ⋙ comonToComonad

variable [SymmetricCategory C] [MonoidalClosed C]

private def monSystem (S : CopySystem C) : Cᵒᵖ ⥤ Monad C where
  obj X := mateMonad ((coSystem S).obj X.unop) (rightTensorAdjunction X.unop)
  map f := mateMonadMap ((coSystem S).map f.unop) _ _
  map_id X := by
    apply MonadHom.ext
    change (conjugateEquiv (rightTensorAdjunction X.unop) (rightTensorAdjunction X.unop)
      ((tensoringRight C).map (𝟙 X.unop))).app = (show ihom X.unop ⟶ ihom X.unop from 𝟙 _).app
    exact (congrArg
      (fun f => (conjugateEquiv (rightTensorAdjunction X.unop) (rightTensorAdjunction X.unop) f).app)
      ((tensoringRight C).map_id X.unop)).trans
        (congrArg (fun f => f.app) (conjugateEquiv_id (rightTensorAdjunction X.unop)))
  map_comp {X Y Z} f g := by
    apply MonadHom.ext
    change (conjugateEquiv (rightTensorAdjunction X.unop) (rightTensorAdjunction Z.unop)
      ((tensoringRight C).map (g.unop ≫ f.unop))).app =
      (conjugateEquiv (rightTensorAdjunction X.unop) (rightTensorAdjunction Y.unop)
        ((tensoringRight C).map f.unop) ≫
       conjugateEquiv (rightTensorAdjunction Y.unop) (rightTensorAdjunction Z.unop)
        ((tensoringRight C).map g.unop)).app
    rw [Functor.map_comp, conjugateEquiv_comp]

private def mkAction (S : CopySystem C) : AdjointMonadAction C where
  comonads := coSystem S
  monads := monSystem S
  tensorIso := Iso.refl _
  homIso := NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro X Y f
    change conjugateEquiv (rightTensorAdjunction X.unop) (rightTensorAdjunction Y.unop)
        ((tensoringRight C).map f.unop) ≫ 𝟙 _ = 𝟙 _ ≫ MonoidalClosed.pre f.unop
    rw [Category.comp_id, Category.id_comp, rightTensorMate])
  unit_mate X := by
    change conjugateEquiv Adjunction.id (liftedAdjunction (X := X) (Iso.refl _) (Iso.refl _)) _ = _
    rw [liftedRefl X] <;> rfl
  mul_mate X := by
    let a := liftedAdjunction (X := X) (Iso.refl _) (Iso.refl _)
    change conjugateEquiv (a.comp a) a _ = _
    dsimp only [a]
    rw [liftedRefl X] <;> rfl

private theorem action_proj (S : CopySystem C) (F G : C) :
    letI := S.comon G
    (mkAction S).proj F G = F ◁ ComonObj.counit ≫ (ρ_ F).hom := by
  change 𝟙 _ ≫ F ◁ @ComonObj.counit _ _ _ G (S.comon G) ≫ (ρ_ F).hom = _
  rw [Category.id_comp]

end

private abbrev rep (A : Base) : Psh := .mk
  { obj x := ULift.{1} (A ⟶ x)
    map f := TypeCat.ofHom fun g => ⟨g.down ≫ f⟩
    map_id x := by ext g; exact Category.comp_id g.down
    map_comp f g := by ext h; exact (Category.assoc h.down f g).symm }

private def compare (A : Base) : rep A ⊗ rep A ⟶ rep (A ⊗ A) :=
  DayFunctor.tensorDesc (F := rep A) (G := rep A) (H := rep (A ⊗ A))
    { app x := TypeCat.ofHom fun (f, g) => ⟨f.down ⊗ₘ g.down⟩
      naturality x y k := by
        ext fg
        rcases fg with ⟨f, g⟩
        change ULift.up ((f.down ≫ k.1) ⊗ₘ (g.down ≫ k.2)) =
          ULift.up ((f.down ⊗ₘ g.down) ≫ (k.1 ⊗ₘ k.2))
        exact congrArg ULift.up (tensorHom_comp_tensorHom f.down g.down k.1 k.2).symm }

private theorem compare_gen (A : Base) {x y : Base} (f : A ⟶ x) (g : A ⟶ y) :
    (compare A).natTrans.app (x ⊗ y) (gen (rep A) (rep A) ⟨f⟩ ⟨g⟩) = ⟨f ⊗ₘ g⟩ := by
  exact evalEq (X := (rep A).functor.obj x × (rep A).functor.obj y)
    (DayFunctor.η_comp_tensorDesc_app _ x y) (ULift.up f, ULift.up g)

private def bits : Base := ⟨Bool⟩

private theorem copy_distinct :
    copy (rep bits) ≠ copy (rep bits) ≫ (β_ (rep bits) (rep bits)).hom := by
  intro eq
  have h := congrArg (fun f : rep bits ⟶ rep bits ⊗ rep bits =>
    (compare bits).natTrans.app bits (f.natTrans.app bits ⟨𝟙 bits⟩)) eq
  change (compare bits).natTrans.app bits
      ((rep bits ⊗ rep bits).functor.map (fold bits) (gen (rep bits) (rep bits) ⟨𝟙 bits⟩ ⟨𝟙 bits⟩)) =
    (compare bits).natTrans.app bits
      ((β_ (rep bits) (rep bits)).hom.natTrans.app bits
        ((rep bits ⊗ rep bits).functor.map (fold bits)
          (gen (rep bits) (rep bits) ⟨𝟙 bits⟩ ⟨𝟙 bits⟩))) at h
  rw [app_map ((β_ (rep bits) (rep bits)).hom), gen_braid, map_pair,
    app_map (compare bits), app_map (compare bits), compare_gen] at h
  have h' := congrArg (fun k : (rep (bits ⊗ bits)).functor.obj bits =>
    k.down (Joined.both true false)) h
  change true = false at h'
  cases h'

inductive Formula
  | atom | unit
  | tensor : Formula → Formula → Formula
  | hom : Formula → Formula → Formula

namespace Formula

private def denote : Formula → Psh
  | .atom => rep bits
  | .unit => 𝟙_ Psh
  | .tensor X Y => denote X ⊗ denote Y
  | .hom X Y => (ihom (denote X)).obj (denote Y)

inductive Arrow : Formula → Formula → Type
  | id (X) : Arrow X X
  | comp : Arrow X Y → Arrow Y Z → Arrow X Z
  | tensor : Arrow X X' → Arrow Y Y' → Arrow (.tensor X Y) (.tensor X' Y')
  | assoc (X Y Z) : Arrow (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
  | assocInv (X Y Z) : Arrow (.tensor X (.tensor Y Z)) (.tensor (.tensor X Y) Z)
  | left (X) : Arrow (.tensor .unit X) X
  | leftInv (X) : Arrow X (.tensor .unit X)
  | right (X) : Arrow (.tensor X .unit) X
  | rightInv (X) : Arrow X (.tensor X .unit)
  | braid (X Y) : Arrow (.tensor X Y) (.tensor Y X)
  | curry : Arrow (.tensor A X) Y → Arrow X (.hom A Y)
  | uncurry : Arrow X (.hom A Y) → Arrow (.tensor A X) Y
  | post (A) : Arrow X Y → Arrow (.hom A X) (.hom A Y)
  | drain (X) : Arrow X .unit
  | copy (X) : Arrow X (.tensor X X)

private def Arrow.eval : {X Y : Formula} → Arrow X Y → (denote X ⟶ denote Y)
  | _, _, .id _ => 𝟙 _
  | _, _, .comp f g => f.eval ≫ g.eval
  | _, _, .tensor f g => f.eval ⊗ₘ g.eval
  | _, _, .assoc X Y Z => (α_ (denote X) (denote Y) (denote Z)).hom
  | _, _, .assocInv X Y Z => (α_ (denote X) (denote Y) (denote Z)).inv
  | _, _, .left X => (λ_ (denote X)).hom
  | _, _, .leftInv X => (λ_ (denote X)).inv
  | _, _, .right X => (ρ_ (denote X)).hom
  | _, _, .rightInv X => (ρ_ (denote X)).inv
  | _, _, .braid X Y => (β_ (denote X) (denote Y)).hom
  | _, _, .curry f => MonoidalClosed.curry f.eval
  | _, _, .uncurry f => MonoidalClosed.uncurry f.eval
  | _, _, .post A f => (ihom (denote A)).map f.eval
  | _, _, .drain X => OMA.Mo438215.drain (denote X)
  | _, _, .copy X => OMA.Mo438215.copy (denote X)

private abbrev Hom (X Y : Formula) :=
  Quot (fun f g : Arrow X Y => f.eval = g.eval)

private def Hom.eval {X Y : Formula} (f : Hom X Y) : denote X ⟶ denote Y :=
  Quot.lift Arrow.eval (fun _ _ h => h) f

private theorem Hom.eval_injective {X Y : Formula} :
    Function.Injective (@Hom.eval X Y) := by
  intro f g
  induction f using Quot.inductionOn with
  | _ f =>
    induction g using Quot.inductionOn with
    | _ g =>
      intro h
      exact Quot.sound (r := fun f g : Arrow X Y => f.eval = g.eval) h

private def Hom.comp {X Y Z : Formula} (f : Hom X Y) (g : Hom Y Z) : Hom X Z :=
  Quot.map₂ Arrow.comp (fun f _ _ h => congrArg (f.eval ≫ ·) h)
    (fun _ _ g h => congrArg (· ≫ g.eval) h) f g

private def Hom.tensor {X Y X' Y' : Formula} (f : Hom X X') (g : Hom Y Y') :
    Hom (.tensor X Y) (.tensor X' Y') :=
  Quot.map₂ Arrow.tensor (fun f _ _ h => congrArg (f.eval ⊗ₘ ·) h)
    (fun _ _ g h => congrArg (· ⊗ₘ g.eval) h) f g

private theorem Hom.eval_comp {X Y Z : Formula} (f : Hom X Y) (g : Hom Y Z) :
    (f.comp g).eval = f.eval ≫ g.eval :=
  Quot.inductionOn f (fun _ => Quot.inductionOn g (fun _ => rfl))

private theorem Hom.eval_tensor {X Y X' Y' : Formula} (f : Hom X X') (g : Hom Y Y') :
    (f.tensor g).eval = f.eval ⊗ₘ g.eval :=
  Quot.inductionOn f (fun _ => Quot.inductionOn g (fun _ => rfl))

universe u v

structure Tiny : Type u where
  down : Formula
  levelWitness : Nonempty (PUnit.{v+1})

private def obj (X : Formula) : Tiny.{u,v} := ⟨X, ⟨PUnit.unit⟩⟩

instance : Category.{v} Tiny.{u,v} where
  Hom X Y := ULift.{v} (Hom X.down Y.down)
  id X := ⟨Quot.mk _ (Arrow.id X.down)⟩
  comp f g := ⟨f.down.comp g.down⟩
  id_comp f := by
    apply ULift.ext
    apply Hom.eval_injective
    rw [Hom.eval_comp]
    exact Category.id_comp _
  comp_id f := by
    apply ULift.ext
    apply Hom.eval_injective
    rw [Hom.eval_comp]
    exact Category.comp_id _
  assoc f g h := by
    apply ULift.ext
    apply Hom.eval_injective
    simp only [Hom.eval_comp, Category.assoc]

private def interpret : Tiny.{u,v} ⥤ Psh where
  obj X := denote X.down
  map f := Hom.eval f.down
  map_id _ := rfl
  map_comp f g := Hom.eval_comp f.down g.down

instance : Functor.Faithful (interpret.{u,v}) where
  map_injective h := ULift.ext _ _ (Hom.eval_injective h)

private def arrow {X Y : Tiny.{u,v}} (f : Arrow X.down Y.down) : X ⟶ Y :=
  ⟨Quot.mk _ f⟩

private def arrowIso (X Y : Tiny.{u,v}) (f : Arrow X.down Y.down) (g : Arrow Y.down X.down)
    (left : f.eval ≫ g.eval = 𝟙 _) (right : g.eval ≫ f.eval = 𝟙 _) : X ≅ Y where
  hom := arrow f
  inv := arrow g
  hom_inv_id := interpret.map_injective left
  inv_hom_id := interpret.map_injective right

instance : MonoidalCategoryStruct Tiny.{u,v} where
  tensorObj X Y := obj (.tensor X.down Y.down)
  tensorHom f g := ⟨f.down.tensor g.down⟩
  whiskerLeft X _ _ g := ⟨Hom.tensor (Quot.mk _ (Arrow.id X.down)) g.down⟩
  whiskerRight f Y := ⟨f.down.tensor (Quot.mk _ (Arrow.id Y.down))⟩
  tensorUnit := obj .unit
  associator X Y Z := arrowIso _ _ (.assoc X.down Y.down Z.down) (.assocInv X.down Y.down Z.down)
    (Iso.hom_inv_id _) (Iso.inv_hom_id _)
  leftUnitor X := arrowIso _ _ (.left X.down) (.leftInv X.down)
    (Iso.hom_inv_id _) (Iso.inv_hom_id _)
  rightUnitor X := arrowIso _ _ (.right X.down) (.rightInv X.down)
    (Iso.hom_inv_id _) (Iso.inv_hom_id _)

private theorem interpret_tensor {A B C D : Tiny.{u,v}} (f : A ⟶ B) (g : C ⟶ D) :
    interpret.map (f ⊗ₘ g) = interpret.map f ⊗ₘ interpret.map g := by
  exact Hom.eval_tensor f.down g.down

private theorem interpret_left (X : Tiny.{u,v}) {Y Z : Tiny.{u,v}} (f : Y ⟶ Z) :
    interpret.map (X ◁ f) = denote X.down ◁ interpret.map f := by
  exact (Hom.eval_tensor (Quot.mk _ (Arrow.id X.down)) f.down).trans (id_tensorHom _ _)

private theorem interpret_right {X Y : Tiny.{u,v}} (f : X ⟶ Y) (Z : Tiny.{u,v}) :
    interpret.map (f ▷ Z) = interpret.map f ▷ denote Z.down := by
  exact (Hom.eval_tensor f.down (Quot.mk _ (Arrow.id Z.down))).trans (tensorHom_id _ _)

private def interpretData : Monoidal.InducingFunctorData interpret.{u,v} where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  tensorHom_eq f g := by
    change _ = 𝟙 _ ≫ (interpret.map f ⊗ₘ interpret.map g) ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, interpret_tensor]
  whiskerLeft_eq X {_ _} f := by
    change _ = 𝟙 _ ≫ denote X.down ◁ interpret.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, interpret_left]
  whiskerRight_eq f Y := by
    change _ = 𝟙 _ ≫ interpret.map f ▷ denote Y.down ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, interpret_right]
  associator_eq X Y Z := by
    let A := denote X.down
    let B := denote Y.down
    let D := denote Z.down
    change (α_ A B D).hom =
      (𝟙 ((A ⊗ B) ⊗ D) ≫ (𝟙 (A ⊗ B) ⊗ₘ 𝟙 D)) ≫
        (α_ A B D).hom ≫ ((𝟙 A ⊗ₘ 𝟙 (B ⊗ D)) ≫ 𝟙 (A ⊗ (B ⊗ D)))
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  leftUnitor_eq X := by
    let A := denote X.down
    change (λ_ A).hom =
      (𝟙 ((𝟙_ Psh) ⊗ A) ≫ (𝟙 (𝟙_ Psh) ⊗ₘ 𝟙 A)) ≫ (λ_ A).hom
    simp only [id_tensorHom_id, Category.id_comp]
  rightUnitor_eq X := by
    let A := denote X.down
    change (ρ_ A).hom =
      (𝟙 (A ⊗ (𝟙_ Psh)) ≫ (𝟙 A ⊗ₘ 𝟙 (𝟙_ Psh))) ≫ (ρ_ A).hom
    simp only [id_tensorHom_id, Category.id_comp]

instance : MonoidalCategory Tiny.{u,v} := Monoidal.induced interpret interpretData

private def braidIso (X Y : Tiny.{u,v}) : X ⊗ Y ≅ Y ⊗ X :=
  arrowIso _ _ (.braid X.down Y.down) (.braid Y.down X.down)
    (SymmetricCategory.symmetry _ _) (SymmetricCategory.symmetry _ _)

instance : interpret.{u,v}.Monoidal :=
  Functor.CoreMonoidal.toMonoidal (Monoidal.fromInducedCoreMonoidal _ interpretData)

instance : BraidedCategory Tiny.{u,v} :=
  BraidedCategory.ofFaithful interpret braidIso (by
    intro X Y
    change 𝟙 _ ≫ (β_ (denote X.down) (denote Y.down)).hom =
      (β_ (denote X.down) (denote Y.down)).hom ≫ 𝟙 _
    simp)

instance : interpret.{u,v}.Braided where
  braided X Y := by
    change 𝟙 _ ≫ (β_ (denote X.down) (denote Y.down)).hom =
      (β_ (denote X.down) (denote Y.down)).hom ≫ 𝟙 _
    simp

instance : SymmetricCategory Tiny.{u,v} := SymmetricCategory.ofFaithful interpret


private def Hom.curry {A X Y : Formula} (f : Hom (.tensor A X) Y) : Hom X (.hom A Y) :=
  Quot.map Arrow.curry (fun _ _ h => congrArg MonoidalClosed.curry h) f

private def Hom.uncurry {A X Y : Formula} (f : Hom X (.hom A Y)) : Hom (.tensor A X) Y :=
  Quot.map Arrow.uncurry (fun _ _ h => congrArg MonoidalClosed.uncurry h) f

private def Hom.post (A : Formula) {X Y : Formula} (f : Hom X Y) : Hom (.hom A X) (.hom A Y) :=
  Quot.map (Arrow.post A) (fun _ _ h => congrArg (fun f => (ihom (denote A)).map f) h) f

private theorem Hom.eval_curry {A X Y : Formula} (f : Hom (.tensor A X) Y) :
    (f.curry).eval = MonoidalClosed.curry f.eval :=
  Quot.inductionOn f (fun _ => rfl)

private theorem Hom.eval_uncurry {A X Y : Formula} (f : Hom X (.hom A Y)) :
    (f.uncurry).eval = MonoidalClosed.uncurry f.eval :=
  Quot.inductionOn f (fun _ => rfl)

private theorem Hom.eval_post (A : Formula) {X Y : Formula} (f : Hom X Y) :
    (f.post A).eval = (ihom (denote A)).map f.eval :=
  Quot.inductionOn f (fun _ => rfl)

private def closedRight (A : Tiny.{u,v}) : Tiny.{u,v} ⥤ Tiny.{u,v} where
  obj B := obj (.hom A.down B.down)
  map f := ⟨f.down.post A.down⟩
  map_id X := by
    apply interpret.map_injective
    change (Hom.post A.down (Quot.mk _ (Arrow.id X.down))).eval = 𝟙 _
    rw [Hom.eval_post]
    exact (ihom (denote A.down)).map_id _
  map_comp f g := by
    apply interpret.map_injective
    change (Hom.post A.down (f.down.comp g.down)).eval =
      ((Hom.post A.down f.down).comp (Hom.post A.down g.down)).eval
    rw [Hom.eval_post, Hom.eval_comp, Hom.eval_comp, Hom.eval_post, Hom.eval_post,
      (ihom (denote A.down)).map_comp]
    rfl

private theorem interpret_post (A : Tiny.{u,v}) {X Y : Tiny.{u,v}} (f : X ⟶ Y) :
    interpret.map ((closedRight A).map f) = (ihom (denote A.down)).map (interpret.map f) :=
  Hom.eval_post A.down f.down

private def homEquiv (A X Y : Tiny.{u,v}) :
    (A ⊗ X ⟶ Y) ≃ (X ⟶ (closedRight A).obj Y) where
  toFun f := ⟨f.down.curry⟩
  invFun f := ⟨f.down.uncurry⟩
  left_inv f := by
    apply interpret.map_injective
    change f.down.curry.uncurry.eval = f.down.eval
    exact (Hom.eval_uncurry _).trans ((congrArg MonoidalClosed.uncurry (Hom.eval_curry f.down)).trans (MonoidalClosed.uncurry_curry _))
  right_inv f := by
    apply interpret.map_injective
    change f.down.uncurry.curry.eval = f.down.eval
    exact (Hom.eval_curry _).trans ((congrArg MonoidalClosed.curry (Hom.eval_uncurry f.down)).trans (MonoidalClosed.curry_uncurry _))

private theorem interpret_curry (A X Y : Tiny.{u,v}) (f : A ⊗ X ⟶ Y) :
    interpret.map (homEquiv A X Y f) = MonoidalClosed.curry (interpret.map f) :=
  Hom.eval_curry f.down

private theorem interpret_uncurry (A X Y : Tiny.{u,v}) (f : X ⟶ (closedRight A).obj Y) :
    interpret.map ((homEquiv A X Y).symm f) = MonoidalClosed.uncurry (interpret.map f) :=
  Hom.eval_uncurry f.down

instance : MonoidalClosed Tiny.{u,v} where
  closed A :=
    { rightAdj := closedRight A
      adj := Adjunction.mkOfHomEquiv
        { homEquiv := homEquiv A
          homEquiv_naturality_left_symm := by
            intro X' X Y f g
            apply interpret.map_injective
            change interpret.map ((homEquiv A X' Y).symm (f ≫ g)) =
              interpret.map ((A ◁ f) ≫ (homEquiv A X Y).symm g)
            rw [interpret_uncurry, Functor.map_comp, Functor.map_comp,
              interpret_left, interpret_uncurry]
            exact MonoidalClosed.uncurry_natural_left (interpret.map f) (interpret.map g)
          homEquiv_naturality_right := by
            intro X Y Y' f g
            apply interpret.map_injective
            change interpret.map (homEquiv A X Y' (f ≫ g)) =
              interpret.map (homEquiv A X Y f ≫ (closedRight A).map g)
            rw [interpret_curry, Functor.map_comp, Functor.map_comp,
              interpret_curry, interpret_post]
            exact MonoidalClosed.curry_natural_right (interpret.map f) (interpret.map g) } }

private def tinyDrain (X : Tiny.{u,v}) : X ⟶ 𝟙_ Tiny.{u,v} := arrow (.drain X.down)

private def tinyCopy (X : Tiny.{u,v}) : X ⟶ X ⊗ X := arrow (.copy X.down)

private theorem interpret_drain (X : Tiny.{u,v}) :
    interpret.map (tinyDrain X) = drain (denote X.down) := rfl

private theorem interpret_copy (X : Tiny.{u,v}) :
    interpret.map (tinyCopy X) = copy (denote X.down) := rfl

private theorem copyLeft (X : Tiny.{u,v}) :
    tinyCopy X ≫ tinyDrain X ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  apply interpret.map_injective
  rw [Functor.map_comp, Functor.map_comp, interpret_right, interpret_copy, interpret_drain]
  exact copy_left (denote X.down)

private theorem copyRight (X : Tiny.{u,v}) :
    tinyCopy X ≫ X ◁ tinyDrain X ≫ (ρ_ X).hom = 𝟙 X := by
  apply interpret.map_injective
  rw [Functor.map_comp, Functor.map_comp, interpret_left, interpret_copy, interpret_drain]
  exact copy_right (denote X.down)

private def tinyComon (X : Tiny.{u,v}) : ComonObj X where
  counit := tinyDrain X
  comul := tinyCopy X
  counit_comul := by
    apply (cancel_mono (λ_ X).hom).1
    rw [Category.assoc, copyLeft, Iso.inv_hom_id]
  comul_counit := by
    apply (cancel_mono (ρ_ X).hom).1
    rw [Category.assoc, copyRight, Iso.inv_hom_id]
  comul_assoc := by
    apply interpret.map_injective
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, interpret_left,
      interpret_right, interpret_copy]
    exact (copy_assoc (denote X.down)).symm

private def tinySystem : CopySystem Tiny.{u,v} where
  comon := tinyComon
  natural {X Y} f := by
    letI := tinyComon X
    letI := tinyComon Y
    constructor
    · change f ≫ tinyDrain Y = tinyDrain X
      apply interpret.map_injective
      rw [Functor.map_comp]
      exact drain_natural (interpret.map f)
    · change f ≫ tinyCopy Y = tinyCopy X ≫ (f ⊗ₘ f)
      apply interpret.map_injective
      rw [Functor.map_comp, Functor.map_comp, interpret_tensor]
      exact copy_natural (interpret.map f)

private theorem tiny_proj (A B : Tiny.{u,v}) :
    (mkAction tinySystem).proj A B = A ◁ tinyDrain B ≫ (ρ_ A).hom :=
  action_proj tinySystem A B

private theorem copyProjections (F : Tiny.{u,v}) :
    tinyCopy F ≫ (mkAction tinySystem).proj F F = 𝟙 F ∧
      tinyCopy F ≫ (β_ F F).hom ≫ (mkAction tinySystem).proj F F = 𝟙 F := by
  rw [tiny_proj]
  refine ⟨copyRight F, ?_⟩
  rw [← Category.assoc (β_ F F).hom, ← BraidedCategory.braiding_naturality_left,
    Category.assoc, braiding_rightUnitor, copyLeft]

private theorem twistedProjections (F : Tiny.{u,v}) :
    (tinyCopy F ≫ (β_ F F).hom) ≫ (mkAction tinySystem).proj F F = 𝟙 F ∧
      (tinyCopy F ≫ (β_ F F).hom) ≫ (β_ F F).hom ≫ (mkAction tinySystem).proj F F = 𝟙 F := by
  rcases copyProjections F with ⟨h₁, h₂⟩
  constructor
  · rw [Category.assoc, h₂]
  · simpa only [Category.assoc, SymmetricCategory.symmetry_assoc, Category.id_comp] using h₁

private theorem copyDistinct (F : Tiny.{u,v}) (hF : F.down = .atom) :
    tinyCopy F ≠ tinyCopy F ≫ (β_ F F).hom := by
  intro eq
  have h := congrArg (fun f => interpret.map f) eq
  rw [Functor.map_comp, interpret_copy] at h
  change copy (denote F.down) = copy (denote F.down) ≫ (β_ (denote F.down) (denote F.down)).hom at h
  rw [hF] at h
  exact copy_distinct h

end Formula

end
end OMA.Mo438215

open CategoryTheory MonoidalCategory OMA.Mo438215

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438215.main) := by
  intro h
  let F : Formula.Tiny := Formula.obj .atom
  obtain ⟨f, _, unique⟩ := h Formula.Tiny (mkAction Formula.tinySystem) (rightUnitorNatIso _)
    (MonoidalClosed.unitNatIso (C := Formula.Tiny)).symm F F F (𝟙 F) (𝟙 F)
  exact Formula.copyDistinct F rfl ((unique _ (Formula.copyProjections F)).trans
    (unique _ (Formula.twistedProjections F)).symm)
