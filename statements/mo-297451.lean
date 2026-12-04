import Mathlib

/-!
# A formal condition for a functor to preserve compact objects

Source: https://mathoverflow.net/questions/297451
Asker: fosco
Credit: @evnsnclr

If the right adjoint F from Ind(G) to Ind(G′) preserves every left Kan extension
along an Ind-Yoneda embedding, then the composite of y′ with the left adjoint
L admits a left Kan lifting through y.

The Ind notation in the two diagrams uses small base categories in a common
universe and their filtered-colimit completions, modeled by Mathlib's Ind.
The definition says that F preserves all Yoneda extensions. Accordingly the
source K of the test functor ranges over small categories in that universe,
and preservation is required for every ordinary left Kan extension that exists.
The asker's clarification in comment 740231 specifies the universal notion of
lifting. Thus a lifting T has a cell y′ ⋙ L ⟶ T ⋙ y through which every such
cell factors uniquely by a natural transformation out of T.

Not stated here: the opening fact about α-presentable objects is background
for the claim in item 2.

Control: take G to consist of the one-object category of the monoid {1,e}
with e absorbing, and an isolated object. Its Ind-category has a skeleton
with one additional object E, the splitting of e. In the monoid component,
each filtered colimit of representables is nonempty, has at most two
elements, and has exactly one e-fixed element. Both the original
representable and its singleton retract occur. Take G′ discrete on two
objects, and let F record the component while L selects E and the isolated
object. A finite enumeration compared both adjunction hom-set cardinalities
for all six object pairs. Both adjunctions hold, so F is also a left adjoint
and preserves left Kan extensions. The enumeration found one candidate cell
for the lifting and two endofactorizations of that cell, since both 1 and e
act identically after the inclusion of E.
-/

namespace OMA.S_mo_297451

open CategoryTheory

universe u v w

/-- Postcomposition carries each Ind-Yoneda left Kan extension to a left Kan extension. -/
def IsIndCell {A : Type v} {B : Type w} [Category.{u} A] [Category.{u} B]
    (F : A ⥤ B) : Prop :=
  ∀ (K : Type u) [SmallCategory K] (KtoA : K ⥤ A),
    Nonempty (F.PreservesLeftKanExtension KtoA Ind.yoneda)

/-- An ordinary left Kan lifting through a functor, expressed by its universal cell. -/
def HasLeftKanLifting {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    (y : Y ⥤ Z) (H : X ⥤ Z) : Prop :=
  ∃ (T : X ⥤ Y) (η : H ⟶ T ⋙ y),
    ∀ (S : X ⥤ Y) (β : H ⟶ S ⋙ y),
      ∃! θ : T ⟶ S, η ≫ Functor.whiskerRight θ y = β

theorem main :
    ∀ {G G' : Type u} [SmallCategory G] [SmallCategory G']
      (L : Ind G' ⥤ Ind G) (F : Ind G ⥤ Ind G'),
      (L ⊣ F) → IsIndCell F →
        HasLeftKanLifting (Ind.yoneda (C := G)) (Ind.yoneda ⋙ L) := by
  sorry

end OMA.S_mo_297451
