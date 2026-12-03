import Mathlib

/-!
# On discriminants of elliptic curves

Jackson Morrow asks what proportion of elliptic curves over ℚ have non-square
discriminant. The proportion tends to one as the height bound tends to infinity.
https://mathoverflow.net/questions/218745

Jeremy Rouse gives the value 100% in comment 539113, and Morrow confirms the
intended question in comment 539156.
https://mathoverflow.net/questions/218745#comment539113_218745

The opening sentence specifies elliptic curves over ℚ. Each ℚ-isomorphism
class is counted once, using its integral short Weierstrass equation
`y² = x³ + Ax + B` with nonzero discriminant and with no prime p such that
p⁴ divides A and p⁶ divides B. A rational change of Weierstrass coordinates
multiplies the discriminant by a twelfth power, so being a square in ℚ is
independent of the model. The field ℚ for the square test also follows from
the question's use of ℚ(√Δ).

The final sentence asks for a density and leaves the ordering unspecified.
We use the standard calibrated naive height max(4|A|³, 27|B|²), with integer
height cutoffs since the height is integral. The representatives and height
are as in Sections 2.1 and 2.3 of https://arxiv.org/html/2506.18874.

Not stated here: The discussion of coprime division-field entanglement is
motivation for the density question.

Numeric controls used exact integer enumeration. At height bounds 100, 10000,
and 1000000 the counts of nonsquare discriminants and all curves were
13/14, 1031/1048, and 47976/48070. For B ≠ 0 the square test was checked
against whether j − 1728 is a rational square. For B = 0, the pairs
(-1, 0) and (1, 0) both have j = 1728 and give discriminants 64 and -64,
respectively.

Credit @evnsnclr
-/

namespace OMA.S_mo_218745

open Filter
open scoped Topology

/-- The discriminant of the short Weierstrass equation with coefficients A and B. -/
def discriminant (coeffs : ℤ × ℤ) : ℤ :=
  (WeierstrassCurve.mk 0 0 0 coeffs.1 coeffs.2).Δ

/-- Integral short Weierstrass representatives of calibrated naive height at most H. -/
def curvesAtHeight (H : ℕ) : Set (ℤ × ℤ) :=
  {coeffs | discriminant coeffs ≠ 0 ∧
    (∀ p : ℕ, p.Prime → ¬ ((p : ℤ) ^ 4 ∣ coeffs.1 ∧ (p : ℤ) ^ 6 ∣ coeffs.2)) ∧
    max (4 * coeffs.1.natAbs ^ 3) (27 * coeffs.2.natAbs ^ 2) ≤ H}

theorem main :
    Tendsto
      (fun H : ℕ ↦
        ({coeffs ∈ curvesAtHeight H | ¬ IsSquare (discriminant coeffs : ℚ)}.ncard : ℝ) /
          ((curvesAtHeight H).ncard : ℝ))
      atTop (𝓝 1) := by
  sorry

end OMA.S_mo_218745

