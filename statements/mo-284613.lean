import Mathlib

/-!
# A Fourier transform in every finite L^q above one with an unbounded multiplier

Source: https://mathoverflow.net/questions/284613
Asked by PhoemueX. Formalization credit: @evnsnclr.

Does some Euclidean space contain a Lebesgue measurable set A of finite measure
whose indicator has Fourier transform in every finite L^q with q > 1, while
convolution with that transform fails to be bounded on some L^p with 1 < p < ∞?

The opening question quantifies over natural dimensions and sets of finite measure.
We use Euclidean space indexed by Fin n with Lebesgue volume and use
`NullMeasurableSet` for measurability in the Lebesgue completion.
The final paragraph specifies finite exponents 1 < q < ∞ and uses the
2π frequency convention. We use Mathlib's negative-sign Fourier transform, with
complex-valued functions as in the exponential frame in that paragraph.
The opening question defines the multiplier by convolution with the forward
transform of the indicator. Boundedness requires that every L^p input have an
L^p output and that one finite constant bound the output norm by the input norm.
Hölder's inequality gives absolute convergence of the convolution integral
for these inputs since the transform belongs to the conjugate L^q.

Controls: For A = [0, 2] in dimension one, midpoint quadrature with 20,000
samples agreed with the exact Fourier integral to within 2 × 10⁻⁸ at frequencies
0, 1/8, 1/4, 1/2, and 1, checking the sign and normalization. In dimension zero
the two possible indicators act by zero or identity under convolution, so
allowing zero among the natural dimensions adds no witness.

Not stated here: The continuous Parseval frame application is motivation for the
existence question. The discussion of smooth domains concerns candidate examples.
-/

namespace OMA.S_mo_284613

open MeasureTheory
open scoped FourierTransform Convolution ENNReal NNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def indicatorFourier {n : ℕ} (A : Set (Space n)) : Space n → ℂ :=
  𝓕 (A.indicator (fun _ => (1 : ℂ)))

def convolutionBoundedOnLp {n : ℕ} (K : Space n → ℂ) (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ g : Space n → ℂ, MemLp g p volume →
    let h := g ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] K
    MemLp h p volume ∧ eLpNorm h p volume ≤ (C : ℝ≥0∞) * eLpNorm g p volume

theorem main :
    ∃ (n : ℕ) (A : Set (Space n)),
      NullMeasurableSet A volume ∧ volume A < ∞ ∧
      (∀ q : ℝ≥0∞, 1 < q → q < ∞ → MemLp (indicatorFourier A) q volume) ∧
      ∃ p : ℝ≥0∞, 1 < p ∧ p < ∞ ∧ ¬ convolutionBoundedOnLp (indicatorFourier A) p := by
  sorry

end OMA.S_mo_284613

