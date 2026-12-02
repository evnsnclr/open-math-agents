import Mathlib

namespace OMA.S_mo_346830

open UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm

/-- The weakly holomorphic forms of the given weight and level, viewed as functions. -/
def IsWeaklyHolomorphic (N : ℕ) (k : ℤ) (f : ℍ → ℂ) : Prop :=
  (∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 N → f ∣[k] γ = f) ∧
  MDiff f ∧
  ∀ γ : SL(2, ℤ), MeromorphicAt (cuspFunction (N : ℝ) (f ∣[k] γ)) 0

/--
MathOverflow question 346830 by user330928.
https://mathoverflow.net/questions/346830

For every positive level N and every integer weight k, a finite family of weakly
holomorphic forms of weight k for Γ₀(N) generates all such forms with coefficients
in the ring of weakly holomorphic forms of weight zero for Γ₀(N).

The opening sentence specifies Γ₀(N) and allows negative k. We use positive integer
levels and ordinary slash invariance with trivial character, as indicated by that
notation. Weakly holomorphic means holomorphic on the upper half-plane and
meromorphic at every cusp, as clarified by Jeremy Rouse in the answer comments.
We check the cusp condition at infinity after each integral determinant-one slash.
Each resulting function has period N because Γ(N) is normal and contains the Nth
power of the translation. The period-N q-parameter is a finite power cover of
the cusp-width parameter and detects the same meromorphicity condition.

The second sentence specifies multiplication as the action. The formula below
expresses generation by finite sums of pointwise products with weight-zero forms.
The coefficient ring is the full weight-zero space at the given level.

Numerical controls used 30 terms of the discriminant product and Eisenstein series.
At z = 0.17 + 1.23i, slash by S and T agreed with the original values for Δ⁻¹,
j, and jΔ⁻¹ at weights -12, 0, and -12 respectively within relative error 10⁻¹⁰.
For N = 1, 2, 3, the lower left entry of S Tᵐ S⁻¹ gave cusp width N at zero.
At z = 4i, q_N(z) raised to N times each of the S-slashes of j and Δ⁻¹ agreed
with the expected leading coefficient 1 within 10⁻⁷, using the S-invariance check
to evaluate the slashes.

Not stated here: the follow-up asking for generators, since this statement addresses
the finite-generation question in the title.
-/
theorem main : ∀ (N : ℕ), 0 < N → ∀ (k : ℤ),
    ∃ (r : ℕ) (g : Fin r → ℍ → ℂ),
      (∀ i, IsWeaklyHolomorphic N k (g i)) ∧
      ∀ f : ℍ → ℂ, IsWeaklyHolomorphic N k f →
        ∃ a : Fin r → ℍ → ℂ,
          (∀ i, IsWeaklyHolomorphic N 0 (a i)) ∧
          ∀ z : ℍ, f z = ∑ i, a i z * g i z := by
  sorry

end OMA.S_mo_346830

