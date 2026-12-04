import Mathlib

/-!
# When a monoidal closed category is cartesian closed

MathOverflow question by user30211.
https://mathoverflow.net/questions/438215
-/

namespace OMA.S_mo_438215

open CategoryTheory MonoidalCategory
open scoped MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] [MonoidalClosed C]

/-- The closed adjunction in the right-tensor convention of the question. -/
def rightTensorAdjunction (X : C) : tensorRight X ⊣ ihom X :=
  (ihom.adjunction X).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight X)

/-- The closed adjunction transported to the endofunctors underlying the two lifts. -/
def liftedAdjunction {L R : C ⥤ C} {X : C}
    (leftIso : L ≅ tensorRight X) (rightIso : R ≅ ihom X) : L ⊣ R :=
  ((rightTensorAdjunction X).ofNatIsoLeft leftIso.symm).ofNatIsoRight rightIso.symm

/-- Comonads on right tensoring and their adjoint monads on internal hom. The two
functorial lifts express preservation by the transformations induced by maps in C. -/
structure AdjointMonadAction (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] where
  comonads : C ⥤ Comonad C
  monads : Cᵒᵖ ⥤ Monad C
  tensorIso : comonads ⋙ comonadToFunctor C ≅ tensoringRight C
  homIso : monads ⋙ monadToFunctor C ≅ MonoidalClosed.internalHom (C := C)
  unit_mate (X : C) :
    let adj := liftedAdjunction (tensorIso.app X) (homIso.app (Opposite.op X))
    conjugateEquiv Adjunction.id adj (comonads.obj X).ε =
      (monads.obj (Opposite.op X)).η
  mul_mate (X : C) :
    let adj := liftedAdjunction (tensorIso.app X) (homIso.app (Opposite.op X))
    conjugateEquiv (adj.comp adj) adj (comonads.obj X).δ =
      (monads.obj (Opposite.op X)).μ

/-- The comonad counit on right tensoring, evaluated at the left factor. -/
def AdjointMonadAction.proj (action : AdjointMonadAction C) (A B : C) : A ⊗ B ⟶ A :=
  ((action.tensorIso.app B).inv ≫ (action.comonads.obj B).ε).app A

/--
MathOverflow 438215, asked by user30211.
https://mathoverflow.net/questions/438215

The three hypotheses are asked to imply that each tensor is a binary product with
the counit and the counit after the twist as its projections.

The sentence beginning `C acts by adjoint monads` gives the two functorial lifts.
Their underlying functors are identified by natural isomorphisms, so the structures
transport to the specified tensor and internal hom. Adjoint means that the unit
and multiplication are the mates of the comonad counit and comultiplication under
the closed adjunction. The unit in the second bullet is the monoidal unit, and its
two displayed functor isomorphisms are explicit. Symmetry uses the standard
symmetric monoidal structure, as confirmed by the asker's comment about braided
symmetric monoidal categories.
https://mathoverflow.net/questions/438215#comment1130205_438215

In the paragraph beginning `Let α`, the factorization has source X, and its
projections are α and β in the order in that paragraph. This fixes the omitted
source of f and the swapped labels in the last line.

Not stated here: The request for additional sufficient hypotheses and the proposed
formula for the lift. The statement asks only whether the listed hypotheses already
give the product universal property. The comonad on tensoring by the unit has
invertible counit, and naturality in the right factor gives terminality of the unit.
The internal hom adjunction then supplies cartesian closedness.

Controls. For two-element sets with cartesian tensor, enumeration found one lift
for each of the 16 pairs of maps from a two-element set. For the opposite
finite-set base of a Day convolution counterexample, enumeration compared the
two bracketings on 26 triples, both unit compositions, and the naturality
squares for all four endomaps of a two-element set. The operation chooses the
first present entry. For two two-element factors, fixing both outer restrictions
of a map from `A + (A × B) + B` to a two-element set gave 16 extensions.
The dual of the construction in Proposition 8.2 and Proof 8.5(1) gives the base.
Day convolution retains the tensor on representables and extends the natural
comonoids to presheaves by copying a representative section along the base diagonal.
https://arxiv.org/html/2508.11615v2
-/
theorem main :
    ∀ (C : Type u) [Category.{v} C] [MonoidalCategory C]
      [SymmetricCategory C] [MonoidalClosed C]
      (action : AdjointMonadAction C),
      (tensorRight (𝟙_ C) ≅ 𝟭 C) → (ihom (𝟙_ C) ≅ 𝟭 C) →
      ∀ (A B X : C) (a : X ⟶ A) (b : X ⟶ B),
      ∃! f : X ⟶ A ⊗ B,
        f ≫ action.proj A B = a ∧ f ≫ (β_ A B).hom ≫ action.proj B A = b := by
  sorry

end OMA.S_mo_438215
