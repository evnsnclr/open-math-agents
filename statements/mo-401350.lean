import Mathlib

namespace OMA.S_mo_401350

open scoped BigOperators

variable {k : Type*} [Field k] {n : ℕ}

noncomputable local instance standardGrading (σ R : Type*) [Field R] :
    GradedRing (MvPolynomial.homogeneousSubmodule σ R) :=
  MvPolynomial.gradedAlgebra

/-- The total weight of the monomial with exponent vector `j`. -/
def monomialWeight (weights : Fin (n + 1) → ℤ) (j : Fin (n + 1) →₀ ℕ) : ℤ :=
  ∑ i, (j i : ℤ) * weights i

/-- The finite set of exponent vectors of total degree `m`. -/
def degreeExponents (n m : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  Finset.univ.finsuppAntidiag m

/-- The subspace spanned by degree-`m` monomials of weight at most `w`. -/
noncomputable def G (k : Type*) [Field k] (weights : Fin (n + 1) → ℤ) (m : ℕ) (w : ℤ) :
    Submodule k (MvPolynomial (Fin (n + 1)) k) :=
  Submodule.span k
    {p | ∃ j ∈ degreeExponents n m, monomialWeight weights j ≤ w ∧
      p = MvPolynomial.monomial j 1}

/-- The image of `G` in the graded quotient, viewed as a subspace of the whole quotient. -/
noncomputable def F (I : Ideal (MvPolynomial (Fin (n + 1)) k))
    (weights : Fin (n + 1) → ℤ) (m : ℕ) (w : ℤ) :
    Submodule k (MvPolynomial (Fin (n + 1)) k ⧸ I) :=
  (G k weights m w).map (Ideal.Quotient.mkₐ k I).toLinearMap

/-- The sum of weights times dimensions of the corresponding successive quotients. -/
noncomputable def filtrationWeight (I : Ideal (MvPolynomial (Fin (n + 1)) k))
    (weights : Fin (n + 1) → ℤ) (m : ℕ) : ℤ :=
  ∑ w ∈ (degreeExponents n m).image (monomialWeight weights),
    w * ((Module.finrank k (F I weights m w) : ℤ) - (Module.finrank k (F I weights m (w - 1)) : ℤ))

/-- Krull dimension of the projective zero locus of the homogeneous ideal. -/
noncomputable def projectiveDimension (I : Ideal (MvPolynomial (Fin (n + 1)) k)) :
    WithBot ℕ∞ :=
  topologicalKrullDim (ProjectiveSpectrum.zeroLocus
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
    (I : Set (MvPolynomial (Fin (n + 1)) k)))

/--
MathOverflow question by Davide. https://mathoverflow.net/questions/401350
Credit: @evnsnclr

For a homogeneous ideal and integral variable weights, the total weight of the induced
filtration on the degree-`m` quotient agrees for all sufficiently large `m` with a
numerical polynomial of exact degree `dim X + 1`, where `X` is Proj of the quotient.
The question assigns integral weights to the variables, so each weight ranges over all integers.

The maximum in the definition of `W` makes the condition `W(P) ≤ w` equivalent to
requiring every supported monomial to have weight at most `w`. Thus the span in the
definition of `G_w` can be taken over monomials. The inequality makes the spaces
increasing in `w`, so the displayed descending chain runs through decreasing weights.
The sentence defining `F(m)_w` takes the image under the graded projection. Its dimension
can be computed in the whole quotient since the image lies in degree `m`.
The weighted jump sum in the definition of `W_G` uses the difference of dimensions
at `w` and `w - 1`. Summing over all degree-`m` monomial weights includes every
possible jump, with zero contributions from weights where the quotient has no jump.

The proposition names Proj of the quotient. Its underlying space is the projective zero
locus of the ideal in the standard total-degree grading. Mathlib assigns dimension
bottom to the empty space and degree bottom to the zero polynomial. The phrase
numerical polynomial is read as a rational polynomial taking integer values on integers.

For degrees 0 through 6, enumerated monomials and compared the dimension-jump sum
with the direct sum of weights of the surviving monomial basis. For the zero ideal in
two variables, the weights `(1, 1)` gave `m * (m + 1)`, and both `(1, -1)` and `(0, 0)` gave zero.
For `I = (x₀*x₂, x₁*x₂)` with weights `(1, -1, 2)`, the comparisons gave `2*m`.
In the `(1, -1)` case, the weights pair by swapping the two exponents in every degree,
so the sum is zero even though both variable weights are nonzero and X is the projective line.

Also checked the ideal `(x*y*(x-y))` over the rationals with variable weights `(2, -1)`.
For degrees 0 through 6, compared the ranks of monomial evaluations at the three
projective points with the jumps from the quotient basis. For `m ≥ 2`, the classes of
`y^m`, `x*y^(m-1)`, and `x^m` enter in that order. All interior monomials have the
same class since `x^2*y = x*y^2` in the quotient. The three jump weights are
`-m`, `3-m`, and `2*m`, so the total is the nonzero constant 3 although X has
dimension zero and the claimed degree is 1.

The answer cites Theorem 3.1 for polarized schemes with a multiplicative-group
action, which gives a degree bound. https://mathoverflow.net/a/448141

Not stated here: the request for a proof avoiding Chow varieties concerns the method of proof.
-/
theorem main :
    ∀ (k : Type*) [Field k] (n : ℕ)
      (I : Ideal (MvPolynomial (Fin (n + 1)) k)),
      I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) →
    ∀ (weights : Fin (n + 1) → ℤ),
    ∃ p : Polynomial ℚ,
      (∀ z : ℤ, ∃ a : ℤ, p.eval (z : ℚ) = (a : ℚ)) ∧
      p.degree.map (fun d : ℕ => (d : ℕ∞)) = projectiveDimension I + 1 ∧
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m → p.eval (m : ℚ) = (filtrationWeight I weights m : ℚ) := by
  sorry

end OMA.S_mo_401350

