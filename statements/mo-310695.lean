import Mathlib

/-!
# Asymptotically invariant maps and strongly ergodic actions

Source: https://mathoverflow.net/questions/310695
Asked by ness1. Lean statement credit to @evnsnclr.

The closing question asks whether a sequence of measurable maps from a
probability space with a strongly ergodic group action into a complete
separable metric space must have
distance tending to zero between its values at almost every pair of points
when its values at almost every point and each of its translates have distance
tending to zero.

The first sentence uses the probability-measure-preserving convention for
strong ergodicity, as in the exchange below the question. The definition uses
the sequential criterion in the asker's comment at
https://mathoverflow.net/questions/310695#comment774489_310695. For each group
element the measure of the symmetric difference with the image of the set
must tend to zero. Set measures are read as real numbers since the measure is
a probability measure. Both limits in the criterion are as the natural index
tends to infinity.

The second sentence uses natural-number indices and the Borel sigma algebra
of the target metric. The next sentence places the universal quantifier over
the group inside the almost-everywhere quantifier, giving a common conull set.
The closing sentence uses the product measure on pairs.

Not stated here: The broad request for other conclusions about the maps has
no specified claim. The answers discuss a prior wording and convergence in
measure for special targets.

Controls. On the uniform two- and three-point cyclic actions, exhaustive
Python checks compared symmetric difference masses with indicator disagreement
probabilities for every subset and shift. They checked that invariance under
all shifts occurs exactly for sets of mass zero or one. For every binary-valued
map on these spaces they compared the maximum orbit distance with the maximum
pair distance and found equality.
-/

namespace OMA.S_mo_310695

open Filter MeasureTheory
open scoped Topology symmDiff

universe u v w

/-- A probability-measure-preserving action whose asymptotically invariant
sequences of measurable sets have vanishing mass times complementary mass. -/
def StronglyErgodic {Γ : Type u} {X : Type v} [Group Γ] [MeasurableSpace X]
    [MulAction Γ X] (μ : Measure X) : Prop :=
  (∀ γ : Γ, MeasurePreserving (fun x : X => γ • x) μ μ) ∧
    ∀ A : ℕ → Set X, (∀ k, MeasurableSet (A k)) →
      (∀ γ : Γ, Tendsto
        (fun k => μ.real (A k ∆ ((fun x : X => γ • x) '' A k))) atTop (𝓝 0)) →
      Tendsto (fun k => μ.real (A k) * (1 - μ.real (A k))) atTop (𝓝 0)

theorem main :
    ∀ (Γ : Type u) (X : Type v) (Y : Type w)
      [Group Γ] [Countable Γ] [MeasurableSpace X] [MulAction Γ X]
      (μ : Measure X) [IsProbabilityMeasure μ]
      [MetricSpace Y] [CompleteSpace Y] [TopologicalSpace.SeparableSpace Y]
      [MeasurableSpace Y] [BorelSpace Y],
      StronglyErgodic (Γ := Γ) μ →
      ∀ (σ : ℕ → X → Y), (∀ k, Measurable (σ k)) →
        (∀ᵐ x ∂μ, ∀ γ : Γ,
          Tendsto (fun k => dist (σ k x) (σ k (γ • x))) atTop (𝓝 0)) →
        ∀ᵐ p : X × X ∂(μ.prod μ),
          Tendsto (fun k => dist (σ k p.1) (σ k p.2)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_310695

