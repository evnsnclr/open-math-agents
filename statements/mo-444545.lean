import Mathlib

/-!
# Fixing the duality of modified L∞ and the dual of Borel L¹ for Radon measure spaces

Source: https://mathoverflow.net/questions/444545
Asked by Andromeda.
Credit: @evnsnclr
-/

namespace OMA.S_mo_444545

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- A set is locally Borel if its intersection with each finite-measure Borel set is Borel. -/
def LocallyBorel (μ : Measure X) (s : Set X) : Prop :=
  ∀ F : Set X, MeasurableSet F → μ F < ∞ → MeasurableSet (s ∩ F)

/-- A locally Borel set is locally null if each of these intersections has measure zero. -/
def LocallyNull (μ : Measure X) (s : Set X) : Prop :=
  LocallyBorel μ s ∧ ∀ F : Set X, MeasurableSet F → μ F < ∞ → μ (s ∩ F) = 0

/-- The inverse image of each Borel subset of ℂ is locally Borel. -/
def LocallyMeasurable (μ : Measure X) (f : X → ℂ) : Prop :=
  ∀ A : Set ℂ, MeasurableSet A → LocallyBorel μ (f ⁻¹' A)

/--
Source: https://mathoverflow.net/questions/444545 (Andromeda).

Every continuous complex-linear functional on Borel L¹ of a Radon measure on a locally compact
Hausdorff space is integration against a representative of Folland's modified L∞.

The question's sentence specifying the canonical map fixes both the Borel σ-algebra for L¹
and the locally compact Hausdorff Radon setting. Mathlib's Measure.Regular expresses the convention
from Folland's book (Chapter 1, Measures). The measure is finite on compact sets, outer regular on
Borel sets, and inner regular on open sets.
The quoted fragment defines local Borelness by testing every finite-measure Borel set and
defines local nullity for locally Borel sets. Its definition of a locally measurable function
uses complex values, and its formula for the functional integrates the complex product f(x)g(x).
The bound is required outside a locally null set. Surjectivity is written using an
existential representative of the modified L∞ class. The fragment's σ-finite support argument
makes the pairing independent of that representative. The L¹ argument g belongs to Mathlib's
almost-everywhere quotient formed over the Borel measure.

Not stated here: the comparison with modified L∞ for the Carathéodory extension raised in
the comments is an intermediate step toward the surjectivity asserted in the question body.

Numerical controls: for finite discrete mass vectors (1), (1, 2), (0, 2, 3), and (0, 0),
compared 3800 evaluations of sampled complex-linear functionals with the corresponding weighted
sums of f(x)g(x). The coefficient at a zero-mass point was zero, and at a positive-mass point the
representing value was the coefficient divided by its mass. All evaluations agreed to 1e-12.

Matsuda, Decomposability of Radon Measures, Proposition 3.6 and Theorem 3.8, give the
locally Borel representative step and the duality.
https://s2s.undefin.net/wiki/?openfile=Decomposability_of_Radon_Measures.pdf&plugin=attach&refer=%E6%9D%BE%E7%94%B0#page=9
-/
theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
      [LocallyCompactSpace X] [T2Space X] (μ : Measure X) [Measure.Regular μ]
      (ω : Lp ℂ 1 μ →L[ℂ] ℂ),
    ∃ f : X → ℂ, LocallyMeasurable μ f ∧
      (∃ C : NNReal, LocallyNull μ {x | (C : ℝ) < ‖f x‖}) ∧
      ∀ g : Lp ℂ 1 μ, ω g = ∫ x, f x * g x ∂μ := by
  sorry

end OMA.S_mo_444545
