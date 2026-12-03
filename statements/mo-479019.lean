import Mathlib

namespace OMA.S_mo_479019

/-- Legendre's complete elliptic integral of the first kind at modulus `k`. -/
noncomputable def K (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- The nome defined using the complete integral at the complementary modulus. -/
noncomputable def nome (k : ℝ) : ℝ :=
  Real.exp (-Real.pi * (K (Real.sqrt (1 - k ^ 2)) / K k))

/--
Dqrksun, Proving the Lambert series of θ⁸ and Eisenstein series E₄.
https://mathoverflow.net/questions/479019

The displayed theorem expresses the normalized weight-four Eisenstein series at
the square of the elliptic nome as the fourth power of 2K/π times 1 − k² + k⁴.

The sentence introducing q uses K for the complete elliptic integral of the
first kind. Here k is the real elliptic modulus with 0 < k < 1, K means K(k),
and K′ means K(√(1 − k²)), the complementary integral. This is the real nome
convention in the answer to the linked cross-post, whose equation (18) gives
the displayed theorem. https://math.stackexchange.com/a/4978000
The displayed sum starts at 1, represented here by the natural index n + 1.

Not stated here: The θ₄⁸ Lambert series in equation (3.2.25) and the
fourth-power theta identities appear as a proposed route to the displayed
theorem, which is the claim stated here.

Numerical checks at k = 0.1, 0.5, 1/√2, 0.9, and 0.99 compared the elliptic
expression using composite Simpson quadrature with 4096 panels for K and K′
against the Lambert expression summed from 1 through 100. The absolute
differences were below 3 × 10⁻¹⁴ in double precision.
-/
theorem main :
    ∀ k : ℝ, 0 < k → k < 1 →
      let q := nome k
      (2 * K k / Real.pi) ^ 4 * (1 - k ^ 2 + k ^ 4) =
        1 + 240 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ (2 * (n + 1)) /
          (1 - q ^ (2 * (n + 1))) := by
  sorry

end OMA.S_mo_479019
