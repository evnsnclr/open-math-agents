import Mathlib

namespace OMA.S_mo_412913

open MeasureTheory

noncomputable def F (z : ℂ) : ℂ :=
  Complex.sin (Complex.Gamma z) ^ 2 * deriv Complex.Gamma z /
    Complex.exp (Complex.sin (Complex.Gamma z) ^ 2)

noncomputable def I (x : ℝ) : ℂ :=
  -Complex.I * (∫ y in Set.Ioi (0 : ℝ),
    (F ((x : ℂ) + Complex.I * (y : ℂ)) - F ((x : ℂ) - Complex.I * (y : ℂ))) /
      (Complex.exp (2 * (Real.pi : ℂ) * (y : ℂ)) - 1))

/--
# Nature of function as x tends to infinity

TPC asks whether I(x) tends to zero as real x tends to positive infinity.
Source: https://mathoverflow.net/questions/412913
Credit: @evnsnclr

The displayed formula for I evaluates F at x plus and minus iy, so the displayed
formula for F uses the complex gamma function and its complex derivative.
The dy integral from zero to infinity uses real Lebesgue measure on (0, ∞).
For positive x the apparent singularity at y = 0 is removable by holomorphy.
On either vertical ray, the Euler integral for gamma and its derivative gives
uniform bounds, so the exponential denominator makes the tail absolutely
integrable. The set integral thus agrees with the ordinary improper integral
for positive x. The real atTop filter in the convergence question eventually
lies entirely in this range.

Numerical control used 50-digit mpmath quadrature with upper cutoffs 8 and 16.
For x = 0.3, 0.5, 0.7, 0.9, 1, 1.5, 2, 3, the respective values were
approximately -0.45959707, 0.33469580, 0.14067827, 0.07058427, 0.05211550,
0.02101991, 0.02518333, 0.06752558. Each agrees with the corresponding
posted value to within 0.00005. Increasing the cutoff changed these
quadratures by less than 2 × 10⁻³².

Not stated here: The broader request to describe the asymptotic behavior and
the request for an analytic method are open-ended. This states the explicit
zero-limit question.
-/
theorem main : Filter.Tendsto I Filter.atTop (nhds (0 : ℂ)) := by
  sorry

end OMA.S_mo_412913

