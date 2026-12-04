import Mathlib

/-!
# Smooth dependence of eigenvalues of parametrized unitary matrices

Source: https://mathoverflow.net/questions/96308
Asker: Peng

Does every entrywise smooth family of complex unitary matrices indexed by the
real line admit a smooth labelling of its eigenvalues on an open interval
about each parameter value?

The first paragraph takes the parameter in ℝ and specifies smoothness of each
matrix entry. Smooth means C^∞, expressed by `ContDiff ℝ ⊤` for the entries.
The second paragraph lists n eigenvalues as complex exponentials of real
phases. We index the rows, columns and labels by `Fin n`, and use a
characteristic polynomial factorization to count algebraic multiplicities.
Smoothness applies to the displayed exponentials on the interval. Phase
functions are represented on ℝ, with their values used only on the interval.
The phrase *at least locally* means that every real parameter has an open
interval about it on which one labelling is smooth.

Not stated here: global labelling, since this states the local existence part,
and the request for a reference.

Numerical controls used a scalar unitary, a two-by-two family unitarily
conjugate to diagonal phases that cross, and a two-by-two scalar unitary with
a repeated eigenvalue. At five real parameters we compared the adjoint
product with the identity entrywise and the characteristic determinant with
the product of the labelled linear factors at four complex arguments.
The largest absolute discrepancies were 2.22e-16 and 8.88e-16, respectively.
-/

namespace OMA.S_mo_96308

open scoped BigOperators

theorem main :
    ∀ (n : ℕ) (A : ℝ → Matrix (Fin n) (Fin n) ℂ),
    (∀ t, A t ∈ Matrix.unitaryGroup (Fin n) ℂ) →
    (∀ i j, ContDiff ℝ ⊤ (fun t => A t i j)) →
    ∀ t₀ : ℝ, ∃ ε > 0, ∃ θ : Fin n → ℝ → ℝ,
      let interval := Set.Ioo (t₀ - ε) (t₀ + ε)
      let label := fun j t => Complex.exp (Complex.I * (θ j t : ℂ))
      (∀ j, ContDiffOn ℝ ⊤ (label j) interval) ∧
        ∀ t ∈ interval,
          (A t).charpoly = ∏ j, (Polynomial.X - Polynomial.C (label j t)) := by
  sorry

end OMA.S_mo_96308
