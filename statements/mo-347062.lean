import Mathlib

/-!
# When is the Jacobson radical reflexive?

Source: https://mathoverflow.net/questions/347062, asked by Mare.
Credit: @evnsnclr

For an Artin algebra whose Jacobson radical is reflexive, is the finitistic
dimension at most one? The statement records the implication for which the
question seeks a counterexample.

The opening sentence uses the standard definition of an Artin algebra, an
algebra finite as a module over a commutative Artinian ring. The radical is
the Jacobson radical of the regular left module. The universal statement
with right modules is equivalent by passing to opposite algebras. The
question's formula for reflexivity uses evaluation at each element, with
the first dual a right module under multiplication on values and the second
dual a left module. We express that this linear map is an isomorphism by
requiring bijectivity.

In the question's bound of one, finitistic dimension means the little
finitistic dimension on the same side. The bound asks that every finitely
generated left module of finite projective dimension have projective
dimension at most one. Such modules admit representatives in the universe
of the algebra by finite generation.

Not stated here: The converse, which the answer refutes, and the background
equivalences for projectivity and for Nakayama algebras. These are distinct
from the requested implication.

Controls over the field with two elements used linear equations for both
duals and compared the rank of evaluation with the dimensions of its source
and target. For dual numbers and the path algebra of a single arrow these
three numbers were all one. For the algebra in the answer they were
respectively 2, 2, and 8.

For a forward counterexample, use the quiver with arrows a from 0 to 1,
b from 1 to 2, c from 2 to 3, and d from 3 to 2, with relations abc and cdc
and multiplication in path order. The three numbers were all 10. For the
quotient of the left projective A e₃ by A bc, the path multiplication check
gave a resolution by A e₀, A e₁, and A e₃ of dimensions 1, 2, and 4.
The kernel of right multiplication by bc is the image of right
multiplication by a, and there are no paths from 1 to 0 to give a splitting.
-/

namespace OMA.S_mo_347062

open CategoryTheory

universe u v

/-- Evaluation into the double dual over a possibly noncommutative ring. -/
def evalDoubleDual (A : Type u) [Ring A] (M : Type v) [AddCommGroup M] [Module A M] :
    M →ₗ[A] ((M →ₗ[A] A) →ₗ[Aᵐᵒᵖ] A) where
  toFun m :=
    { toFun := fun f => f m
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' x y := by
    ext f
    exact f.map_add x y
  map_smul' a x := by
    ext f
    exact f.map_smul a x

theorem main :
    ∀ (R : Type v) (A : Type u) [CommRing R] [IsArtinianRing R]
      [Ring A] [Algebra R A] [Module.Finite R A],
    Function.Bijective (evalDoubleDual A (Ring.jacobson A)) →
    ∀ (M : ModuleCat.{u} A) [Module.Finite A M],
      projectiveDimension M < ⊤ → projectiveDimension M ≤ 1 := by
  sorry

end OMA.S_mo_347062

