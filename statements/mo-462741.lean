import Mathlib

namespace OMA.S_mo_462741

open MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev L1 (n : ℕ) := Lp ℂ 1 (volume : Measure (Euclidean n))

noncomputable abbrev Symbol (n : ℕ) := Lp ℂ ∞ (volume : Measure (Euclidean n))

/-- A bounded operator on complex L¹ with the multiplier identity in frequency space. -/
def IsL1Multiplier {n : ℕ} (m : Symbol n) : Prop :=
  ∃ T : L1 n →L[ℂ] L1 n, ∀ f : L1 n,
    ∀ᵐ ξ ∂(volume : Measure (Euclidean n)),
      𝓕 (T f : Euclidean n → ℂ) ξ = m ξ * 𝓕 (f : Euclidean n → ℂ) ξ

/-- The distributional Fourier transform of the symbol is given by a finite complex measure. -/
def FourierIsFiniteMeasure {n : ℕ} (m : Symbol n) : Prop :=
  ∃ μ : ComplexMeasure (Euclidean n), IsFiniteMeasure μ.variation ∧
    ∀ φ : 𝓢(Euclidean n, ℂ),
      𝓕 (Lp.toTemperedDistribution m) φ =
        μ.integral (⇑φ) (ContinuousLinearMap.mul ℝ ℂ)

/--
Source: https://mathoverflow.net/questions/462741
Asker: Bazin
Credit: @evnsnclr

The multiplier m(D) is bounded on L¹ if and only if the Fourier transform of m
is a Borel measure of finite total variation.

The question cites the Wikipedia L¹ criterion on Euclidean space. Its definition of
the multiplier uses a bounded measurable complex symbol, represented here in L∞
with Lebesgue measure. Its frequency-space formula for the operator gives the
almost-everywhere identity for the bounded extension to L¹. The Euclidean Fourier
convention in the linked article uses the negative sign and a factor of 2π in the
exponential, as does Mathlib. The question asks about the forward transform of m,
which is paired with Schwartz tests in the sense of tempered distributions.
The phrase Borel measure with finite total mass uses the complex-valued measure
and finite total variation convention in Grafakos, Classical Fourier Analysis,
Theorem 2.5.8, as cited in the thread.
https://mathoverflow.net/questions/462741/fourier-multiplier-on-l1#comment1201251_462741

Controls in dimension one used numerical quadrature for the identity symbol and
for (1 + 2i) times the character with shift 0.75. On Gaussian inputs the inverse
transform of m times the input transform agreed with the scaled translate.
Pairing the forward transform of m with shifted Gaussian tests agreed with the
scaled Dirac mass at the negative shift. The sampled errors were below 1e-12.
-/
theorem main : ∀ (n : ℕ) (m : Symbol n),
    IsL1Multiplier m ↔ FourierIsFiniteMeasure m := by
  sorry

end OMA.S_mo_462741
