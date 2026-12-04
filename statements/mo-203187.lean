import Mathlib

/-!
# Dominating affine varieties over a field with smooth affine varieties

Source: https://mathoverflow.net/questions/203187
Asked by Miles Coverdale.
Credit: @evnsnclr
-/

namespace OMA.S_mo_203187

open AlgebraicGeometry CategoryTheory

universe u

/--
For every field K and every geometrically integral affine K-variety X, there is a
geometrically integral smooth affine K-variety Y with a dominant rational K-map
from Y to X.

The first sentence allows a possibly imperfect field, so K is an arbitrary field.
Its finite polynomial presentation of X is expressed by affineness and local finite type
over the spectrum of K. On an affine source over this base these conditions give
a finite type K-algebra, which has a finite polynomial presentation. The same
affine finite type convention applies to the requested affine variety Y. The
geometric integrality and smoothness in that sentence are properties of the
structure morphisms over K. The rational map in that sentence is taken over K,
expressed by equality of the induced rational maps to the spectrum of K.

Not stated here: The follow-up about dense K-points or small dimension is conditional
on a negative answer to the central existence question.

Jason Starr resolves the existence question by taking a smooth principal open.
https://mathoverflow.net/questions/203187#comment503894_203187

As a numerical control, over the fields of orders 2, 3, and 5, enumerating the
points of the cusp y² = x³ with x ≠ 0 gave exactly the points where the gradient
is nonzero and exactly the points (t², t³) with t ≠ 0. The respective counts
were 1, 2, and 4.
-/
theorem main :
    ∀ (K : Type u) [Field K] (X : Scheme.{u})
      (sX : X ⟶ Spec (CommRingCat.of K)),
    IsAffine X → LocallyOfFiniteType sX → GeometricallyIntegral sX →
    ∃ (Y : Scheme.{u}) (sY : Y ⟶ Spec (CommRingCat.of K)),
      IsAffine Y ∧ LocallyOfFiniteType sY ∧ GeometricallyIntegral sY ∧ Smooth sY ∧
        ∃ f : Y ⤏ X, f.IsDominant ∧ f.compHom sX = sY.toRationalMap := by
  sorry

end OMA.S_mo_203187
