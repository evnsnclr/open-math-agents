import Mathlib

/-!
# Bisimplicial sets and homology

Source: https://mathoverflow.net/questions/301915
Asked by Ofra.
Credit: @evnsnclr

This states the surjectivity variant of Ofra's follow-up proposition. For a map
of bisimplicial sets, if the induced map on integral homology is surjective in
every degree for each slice with second index fixed, then the induced map on
integral homology of the diagonals is surjective in every degree.

The hypothesis in the follow-up proposition uses the slices \(X_{\bullet,n}\)
and \(Y_{\bullet,n}\) for every natural number \(n\). The outer functor indexes
the second simplicial direction, so its value at \([n]\) is that slice and the
component of the natural transformation there is the map of slices. The
question defines \(D\) as the diagonal simplicial set. Thus a diagonal simplex
in degree \(k\) has both indices equal to \(k\), and each simplicial operator
acts in both directions.

The follow-up uses \(H_\ast(-,\mathbb Z)\) on both sides. This is ordinary
unreduced simplicial homology with integral coefficients in every natural
degree, including zero. The coefficient object is the additive group of
integers, lifted to the universe of the simplices. Surjectivity refers to
the underlying function of the induced homomorphism in each degree.

Not stated here: the preceding isomorphism theorem and the injectivity
variant are separate claims. The final literature request has no single
mathematical claim.

Gregory Arone gives the interval-to-circle counterexample.
https://mathoverflow.net/posts/comments/752171

As a control, Python enumerated the simplices of the interval and its
endpoint quotient in second degrees zero through three. With the first
direction constant, the slice maps in degree-zero homology send respectively
2, 3, 4, and 5 vertex generators onto 1, 2, 3, and 4 generators.
The positive-degree normalized chains of the slices vanish. For the
diagonals, the normalized degree-one boundary columns are \((-1,1)\) for the
interval and \((0)\) for the quotient, and both degree-two bases are empty.
The induced diagonal map is an isomorphism in degree zero and sends the
zero group to \(\mathbb Z\) in degree one.
-/

namespace OMA.S_mo_301915

open CategoryTheory Opposite Simplicial

universe u

abbrev BisimplicialSet := SimplexCategoryᵒᵖ ⥤ SSet.{u}

def diagonal (X : BisimplicialSet.{u}) : SSet.{u} :=
  Functor.diag _ ⋙ Functor.uncurry.obj X

def diagonalMap {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :
    diagonal X ⟶ diagonal Y :=
  Functor.whiskerLeft (Functor.diag _) (Functor.uncurry.map f)

theorem main :
    ∀ (X Y : BisimplicialSet.{u}) (f : X ⟶ Y),
      (∀ n k : ℕ, Function.Surjective
        (SSet.homologyMap (f.app (op ⦋n⦌)) (AddCommGrpCat.of (ULift.{u} ℤ)) k)) →
      ∀ k : ℕ, Function.Surjective
        (SSet.homologyMap (diagonalMap f) (AddCommGrpCat.of (ULift.{u} ℤ)) k) := by
  sorry

end OMA.S_mo_301915

