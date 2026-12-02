import Mathlib

/-!
# Integral operator with Bessel kernel

Asked by user12345678 at https://mathoverflow.net/questions/363550.
Does integration against the displayed Bessel kernel define a bounded linear
operator from L²(0, ∞) to itself?

The sentence defining J₁ gives the real power series used below, since the
kernel evaluates it at the nonnegative real argument 2√(xy). The kernel
formula for x, y ≥ 0 has removable singularities when xy = 0, where its
continuous extension has value 1 by the first term of that series. Those
endpoints are outside the open half-line used for the operator.

The question about L²(0, ∞) uses the usual complex L² space with Lebesgue
measure restricted to the open positive half-line, as indicated by dy in
the formula for Af. The real kernel acts by complex multiplication.
A bounded linear operator is represented by a continuous linear map on
this L² space. The displayed formula for Af is equality of representatives
almost everywhere in x. The integrability clause says that the integral
exists as a Lebesgue integral at those x.

Not stated here: The square-integral identity and the resulting failure
of square-integrability are background observations in the question.

Numerical controls compared 32 terms of the kernel series with quadrature of
the equivalent angular integral at xy = 0, 10⁻⁸, 1/4, 1, 4, and 8, with
absolute errors below 10⁻¹². For f(y) = exp(−y), quadrature of the kernel
integral at x = 1/4, 1, and 4 agreed with (1 − exp(−x)) / x within 10⁻⁸.
-/

namespace OMA.S_mo_363550

open MeasureTheory

noncomputable def besselJ1 (z : ℝ) : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n * (z / 2) ^ (2 * n + 1) /
    ((n.factorial : ℝ) * ((n + 1).factorial : ℝ))

noncomputable def kernel (x y : ℝ) : ℝ :=
  if x * y = 0 then 1 else besselJ1 (2 * Real.sqrt (x * y)) / Real.sqrt (x * y)

noncomputable def halfLineMeasure : Measure ℝ :=
  volume.restrict (Set.Ioi 0)

noncomputable abbrev HalfLineL2 := Lp ℂ 2 halfLineMeasure

noncomputable def integrand (f : HalfLineL2) (x y : ℝ) : ℂ :=
  (kernel x y : ℂ) * f y

theorem main :
    ∃ A : HalfLineL2 →L[ℂ] HalfLineL2, ∀ f : HalfLineL2,
      ∀ᵐ x ∂halfLineMeasure,
        Integrable (integrand f x) halfLineMeasure ∧
          (A f) x = ∫ y, integrand f x y ∂halfLineMeasure := by
  sorry

end OMA.S_mo_363550

