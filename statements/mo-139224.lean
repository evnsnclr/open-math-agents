import Mathlib

/-!
# A.C. spectrum of the non additive perturbation BAB of a self-adjoint operator A where B is strictly positive

Asked by user1313 at https://mathoverflow.net/questions/139224.
Christian Remling gives a counterexample at https://mathoverflow.net/a/162023.

The displayed question asks whether zero belongs to the absolutely continuous
spectrum of A exactly when it belongs to that of BAB.

The sentence introducing A gives an arbitrary Hilbert space and a bounded
self-adjoint operator. The resolvents involving i in the following paragraph
indicate the complex convention, so the Hilbert space is complete over ℂ
and bounded linear operators are continuous linear maps. The sentence
introducing B gives B ≥ c > 0, expressed by positivity of B − c • 1 for
some real c > 0. The sentence saying that A and B do not commute supplies
AB ≠ BA. Operator multiplication denotes composition.

For σ_ac in the displayed question, use the spectrum of the restriction to
the absolutely continuous subspace. A real point belongs to this spectrum
if every open interval centered there has positive scalar spectral measure
for some vector in that subspace. Such a vector has scalar spectral measure
absolutely continuous with respect to Lebesgue measure. Its scalar spectral
measure is the finite Borel measure on ℝ characterized by integrating
compactly supported continuous real functions, with the integrals given by
the diagonal matrix elements of the continuous functional calculus.

Not stated here: the follow-up about relations between the two resolvent
limits asks for a relation without specifying a claim.

Controls run. For A = diag(1, 2) and B with diagonal entries 2 and off-diagonal
entries 1, checked that B has eigenvalues 1 and 3, AB ≠ BA, and BAB has rows
(6, 6) and (6, 9). Both finite-dimensional absolutely continuous spectra
are empty because the scalar spectral measures are atomic. For 160 sample
points x in dyadic intervals [d/2, d) in (0, 1), compared b(x)²x with the
right endpoint d for b(x) = √(d/x) and checked 1 ≤ b(x) ≤ √2.
-/

namespace OMA.S_mo_139224

open MeasureTheory
open scoped CompactlySupported

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def IsScalarSpectralMeasure (T : H →L[ℂ] H) (v : H) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧
    ∀ f : ℝ →C_c ℝ, (∫ t, f t ∂μ) = (cfc (fun t : ℝ ↦ f t) T).reApplyInnerSelf v

def InAbsolutelyContinuousSpectrum (T : H →L[ℂ] H) (x : ℝ) : Prop :=
  IsSelfAdjoint T ∧
    ∀ ε : ℝ, 0 < ε → ∃ (v : H) (μ : Measure ℝ),
      IsScalarSpectralMeasure T v μ ∧ μ.AbsolutelyContinuous volume ∧
        0 < μ (Set.Ioo (x - ε) (x + ε))

theorem main :
    ∀ A B : H →L[ℂ] H,
      IsSelfAdjoint A →
      (∃ c : ℝ, 0 < c ∧ (B - c • (1 : H →L[ℂ] H)).IsPositive) →
      A * B ≠ B * A →
      (InAbsolutelyContinuousSpectrum A 0 ↔ InAbsolutelyContinuousSpectrum (B * A * B) 0) := by
  sorry

end OMA.S_mo_139224

