import Mathlib

/-!
# Equivalent definitions of normality for complex algebraic varieties

Source: https://mathoverflow.net/questions/383039
Asked by Eduardo de Lorenzo.
Credit: @evnsnclr

At a point of a complex affine algebraic variety, every rational function bounded
near the point is regular there if and only if the algebraic local ring is
integrally closed.

In Definition 5.4, an algebraic variety in complex affine space is a common zero
set of polynomials, with its reduced coordinate ring. This includes reducible
zero sets, as in Kollár's Definitions 2.3 and 5.2.
The rational functions in Definition 5.4 are elements of the total ring of
fractions of the coordinate ring. A quotient representative has a
non-zero-divisor denominator and can be evaluated wherever that denominator is
nonzero. Bounded in some neighborhood means bounded in complex absolute value
on that part of a neighborhood in the usual subspace topology.
Regular at the point means admitting a quotient representative whose denominator
is nonzero there, as in Kollár's Definition 5.2.
The local ring in the question's comparison is the coordinate ring localized at
the kernel of evaluation at the point. Integral closedness is taken in its total
ring of fractions, which is a field when the local ring is a domain.

Numerical controls used exact rational samples at t = 1/2, 1/10, 1/100 and
1/1000. On the line at zero, 1/t grows while t²/t equals t. On the cusp
x² = y³, the samples (t³,t²) give x/y = t and (x/y)² = y. On the two axes
xy = 0, x/(x+y) gives 1 and 0 on the respective branches and satisfies
f² = f on both, exhibiting bounded values with different branch limits.

Not stated here: the suggested limit argument about monic relations is a proposed
proof approach. The theorem states the equivalence that the question asks for.
-/

namespace OMA.S_mo_383039

open Filter
open scoped Topology nonZeroDivisors

variable {n : ℕ}

abbrev CoordinateRing (V : Set (Fin n → ℂ)) :=
  MvPolynomial (Fin n) ℂ ⧸ MvPolynomial.vanishingIdeal ℂ V

noncomputable def evalAt {V : Set (Fin n → ℂ)} (v : V) : CoordinateRing V →+* ℂ :=
  Ideal.Quotient.lift (MvPolynomial.vanishingIdeal ℂ V)
    (MvPolynomial.eval v.val) (fun p hp => by
      simpa only [MvPolynomial.aeval_eq_eval] using hp v.val v.property)

noncomputable def pointIdeal {V : Set (Fin n → ℂ)} (v : V) : Ideal (CoordinateRing V) :=
  RingHom.ker (evalAt v)

instance {V : Set (Fin n → ℂ)} (v : V) : (pointIdeal v).IsPrime :=
  RingHom.ker_isPrime (evalAt v)

abbrev LocalRingAt {V : Set (Fin n → ℂ)} (v : V) :=
  Localization.AtPrime (pointIdeal v)

def BoundedNear {V : Set (Fin n → ℂ)} (v : V) (f : FractionRing (CoordinateRing V)) : Prop :=
  ∃ (g : CoordinateRing V) (h : nonZeroDivisors (CoordinateRing V)) (M : ℝ),
    IsLocalization.mk' (FractionRing (CoordinateRing V)) g h = f ∧
    ∀ᶠ w in 𝓝 v, evalAt w h.val ≠ 0 → ‖evalAt w g / evalAt w h.val‖ ≤ M

def RegularAt {V : Set (Fin n → ℂ)} (v : V) (f : FractionRing (CoordinateRing V)) : Prop :=
  ∃ (g : CoordinateRing V) (h : nonZeroDivisors (CoordinateRing V)),
    IsLocalization.mk' (FractionRing (CoordinateRing V)) g h = f ∧ evalAt v h.val ≠ 0

theorem main :
    ∀ (n : ℕ) (V : Set (Fin n → ℂ)),
      (∃ I : Ideal (MvPolynomial (Fin n) ℂ), V = MvPolynomial.zeroLocus ℂ I) →
      ∀ v : V,
        (∀ f : FractionRing (CoordinateRing V), BoundedNear v f → RegularAt v f) ↔
          IsIntegrallyClosed (LocalRingAt v) := by
  sorry

end OMA.S_mo_383039
