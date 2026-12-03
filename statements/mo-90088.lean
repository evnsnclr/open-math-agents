import Mathlib

/-!
# Endomorphism rings of elliptic curves and congruences of j

MathOverflow question by Tommaso Centeleghe.
https://mathoverflow.net/questions/90088
-/

namespace OMA.S_mo_90088

/-- The two conditions on the reduction in the displayed special case. -/
def SpecialReduction {k : Type*} [Field k] (W : WeierstrassCurve k)
    [W.IsElliptic] : Prop :=
  Nat.card W.toAffine.Point = Nat.card k + 1 ∧ W.j = 1728

/-- The maximal-order case in the question, characterized by rational two-torsion. -/
def FullRationalTwoTorsion {k : Type*} [Field k] (W : WeierstrassCurve k) : Prop := by
  classical
  exact Nat.card {P : W.toAffine.Point // P + P = 0} = 4

/--
Tommaso Centeleghe, https://mathoverflow.net/questions/90088.

In the special case, does a sufficiently high congruence of the j-invariants
force the two reductions to have the same endomorphism ring over the residue
field? For a fixed finite extension of the p-adic field, determination by
congruences means there is an exponent at least two that works for every pair
of curves in the special case. This reads the question about what power would
be needed as allowing the exponent to depend on the local field.

The opening paragraph gives the conventions for the local data. The discrete
valuation ring R presents the integers of K as the integral closure of the
p-adic integers in K. Its maximal ideal is the valuation ideal and its
residue field is the quotient by that ideal. A Weierstrass model over R
with unit discriminant presents a curve with good reduction. Mapping its
coefficients to the residue field gives the special fiber. Its integral
j-invariant maps to the j-invariants on both fibers.

The displayed special case fixes p modulo 4, the odd residue degree, and
the trace zero condition. The trace convention is q + 1 minus the number
of rational points, including the point at infinity. Both special fibers
have j equal to 1728 in the residue field, which expresses the stated
congruence. The trace and residue cardinality fix the characteristic
polynomial in the question. The prime for the Tate module is fixed at 2.

The paragraph describing the two possible orders identifies the maximal
order by full rational two-torsion. In odd characteristic the full geometric
two-torsion has four points including the identity. Equality of the two
maximal-order predicates therefore expresses equality of the endomorphism
ring types over the residue field, with the other type being the nonmaximal
order.

Not stated here: The variant using powers of the rational prime gives the
same finite-precision question since its powers are cofinal with powers of
the maximal ideal. The Tate module formulation is a consequence in the
question, and the postscript cross-reference is a separate question.

Controls. For p = 3, 7, and 11 over the base p-adic field, enumerated the
affine solutions to y² = x³ − x and y² = x³ + x and included the point at
infinity. Both reductions had p + 1 points, and their rational two-torsion
had sizes four and two, respectively. Checked that both discriminants
are units at all three primes and that c₄³ = 1728 Δ holds over the integers
for both models, so their generic j-invariants agree exactly.
-/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (_ : p % 4 = 3)
      (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
      [Algebra ℤ_[p] K] [IsScalarTower ℤ_[p] ℚ_[p] K]
      (R : Type*) [CommRing R] [IsLocalRing R] [Algebra R K]
      [IsIntegralClosure R ℤ_[p] K]
      (m : ℕ) (_ : Nat.card (IsLocalRing.ResidueField R) = p ^ (2 * m + 1)),
      ∃ n : ℕ, 2 ≤ n ∧
        ∀ (E₁ E₂ : WeierstrassCurve R) [E₁.IsElliptic] [E₂.IsElliptic],
          SpecialReduction (E₁.map (IsLocalRing.residue R)) →
          SpecialReduction (E₂.map (IsLocalRing.residue R)) →
          E₁.j - E₂.j ∈ (IsLocalRing.maximalIdeal R) ^ n →
          (FullRationalTwoTorsion (E₁.map (IsLocalRing.residue R)) ↔
            FullRationalTwoTorsion (E₂.map (IsLocalRing.residue R))) := by
  sorry

end OMA.S_mo_90088
