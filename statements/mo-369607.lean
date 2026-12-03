import Mathlib

/-!
# The conformal map from interior of ellipse to interior of the unit disk (property check)

Source: https://mathoverflow.net/questions/369607
Asked by Fei Cao.

The Chebyshev series for `h` in the question has modulus strictly less than one
at every point of the ellipse's interior.

The opening sentence describes a map from the interior of the ellipse. We therefore
use the strict Cartesian inequality for the interior of the region `R` defined there,
and use complex coordinates in place of the equivalent polar coordinates.
The parallel post explicitly writes the domain of the strict bound as
`R \setminus ∂R`. See https://math.stackexchange.com/questions/3803393.
We use the first of the two equivalent defining equations for `ρ` in the opening
sentence. In the displayed formulas, `T` is Mathlib's first-kind Chebyshev polynomial
over `ℂ`, the sums start at zero, and the normalization labeled `h'(0)` is the
nonnegative real square root of the displayed real sum multiplied by four.

Not stated here: the image of the small boundary arc, which is the separate second
question.

Numerical controls used 80 and 160 terms for ρ = 1.25, 1.5, 2, and 3. At the
origin, two half-axis points, and four other interior points, the computed moduli
were below one. The Chebyshev recurrence and the formula
`T_n(z) = ((z + √(z² - 1))^n + (z - √(z² - 1))^n) / 2`
agreed on the series values to within 10⁻¹². At three boundary points per ellipse
the computed moduli agreed with one to within 10⁻¹².
-/

namespace OMA.S_mo_369607

def ellipseInterior (a b : ℝ) : Set ℂ :=
  {z | z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2 < 1}

noncomputable def chebyshevDenominator (ρ : ℝ) (m : ℕ) : ℝ :=
  ρ ^ (4 * m + 2) - (ρ ^ (4 * m + 2))⁻¹

noncomputable def normalization (ρ : ℝ) : ℝ :=
  Real.sqrt (4 * ∑' m : ℕ, (2 * (m : ℝ) + 1) / chebyshevDenominator ρ m)

noncomputable def ellipseMap (ρ : ℝ) (z : ℂ) : ℂ :=
  (4 / (normalization ρ : ℂ)) *
    ∑' m : ℕ, (-1 : ℂ) ^ m * (Polynomial.Chebyshev.T ℂ (2 * (m : ℤ) + 1)).eval z /
      (chebyshevDenominator ρ m : ℂ)

theorem main : ∀ a b ρ : ℝ,
    0 < a → 0 < b → a ^ 2 - b ^ 2 = 1 → 1 < ρ → ρ + ρ⁻¹ = 2 * a →
    ∀ z ∈ ellipseInterior a b, ‖ellipseMap ρ z‖ < 1 := by
  sorry

end OMA.S_mo_369607
