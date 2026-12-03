import Mathlib

/-!
# Existence of ergodic subgroup invariant to a product measure

Source: https://mathoverflow.net/questions/479581
Asker: Sanae Kochiya
Credit: @evnsnclr

Given an atomless Bernoulli product on binary sequences whose coordinate odds lie
in (0, 1] and have zero as a cluster point, does there exist an equivalent product
probability measure that an ergodic subgroup of the full group preserves?

* The opening paragraph gives the cylinder sigma-algebra and the two marginal
  masses. Here the bits are `false` and `true`, the masses of `true` are
  `λ n / (1 + λ n)`, and the product has the standard product measurable space.
  A candidate product has arbitrary Bernoulli probabilities, one per coordinate.
* The cluster-point and atomlessness sentence is represented by
  `MapClusterPt 0 atTop λ` and `NullSingletonClass μ`. On this countably generated
  space the coordinate cylinders separate points, so any positive-measure atom
  would give positive mass to a singleton.
* The displayed definition of the full group requires measurable bijections and
  pointwise orbit membership. The finite permutation witnessing orbit membership
  may depend on the sequence. The inverse in the coordinate action is the
  convention for the left action of coordinate permutations.
* The sentence beginning If the desired H exists specifies that σ is equivalent
  to μ, so the statement requires mutual absolute continuity. Ergodicity means
  that sets invariant almost everywhere under each element of H are null or
  conull. It is taken with respect to σ, which has the same null sets as μ.
  For the measurable subgroup action, `ErgodicSMul` includes exactly the
  invariance required in the question, namely equality of the pushforwards with σ.

Not stated here: The odometer generation question in the update is a separate
question from the existence claim.

Controls: Compared the eight three-coordinate cylinder masses at odds
1, 1/2, and 1/4 with the products of the displayed marginal masses. Checked
normalization and compared pushforward by a three-cycle with the product
having the corresponding permuted marginals.
For a candidate counterexample, block j has 2^(2^j) coordinates with odds
2^(-2^j). For k from 1 to 4, exact binomial convolution gave maximum residue
probabilities below (3/4)^k for the sum of the first k block counts weighted
by 2^j and reduced modulo 2^k.
-/

namespace OMA.S_mo_479581

open Filter MeasureTheory ProbabilityTheory

abbrev X := ℕ → Bool

noncomputable def bitProduct (p : ℕ → Set.Icc (0 : ℝ) 1) : Measure X :=
  Measure.infinitePi (fun n => bernoulliMeasure true false (p n))

noncomputable def referenceMeasure (odds : ℕ → ℝ) (h_odds : ∀ n, 0 < odds n ∧ odds n ≤ 1) :
    Measure X :=
  bitProduct fun n =>
    ⟨odds n / (1 + odds n), by
      have hpos := (h_odds n).1
      have hden : 0 < 1 + odds n := by positivity
      exact ⟨div_nonneg hpos.le hden.le, (div_le_one hden).2 (by linarith)⟩⟩

def InFullGroup (φ : Equiv.Perm X) : Prop :=
  Measurable φ ∧ ∀ x, ∃ g : Equiv.Perm ℕ, {n | g n ≠ n}.Finite ∧
    ∀ n, φ x n = x (g.symm n)

theorem main :
    ∀ (odds : ℕ → ℝ) (h_odds : ∀ n, 0 < odds n ∧ odds n ≤ 1),
    MapClusterPt 0 atTop odds →
    let μ := referenceMeasure odds h_odds
    NullSingletonClass μ →
      ∃ (p : ℕ → Set.Icc (0 : ℝ) 1) (H : Subgroup (Equiv.Perm X)),
        let σ := bitProduct p
        (∀ h : H, InFullGroup h.val) ∧
          σ.AbsolutelyContinuous μ ∧ μ.AbsolutelyContinuous σ ∧ ErgodicSMul H X σ := by
  sorry

end OMA.S_mo_479581
