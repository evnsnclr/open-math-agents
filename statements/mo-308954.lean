import Mathlib

/-!
# Basic sequence vs uniform boundedness of projections

Source: https://mathoverflow.net/questions/308954
Asked by GG1. Credit: @evnsnclr.

The first question, (*), asks whether a biorthogonal system has a basic
vector sequence exactly when its partial-sum projections on the ambient
space have uniformly bounded operator norm.

The opening sentence leaves the scalar field and completeness implicit.
We use the usual real or complex normed-space setting, expressed by
`RCLike`, and impose only the normed-space hypotheses. The dual in
that sentence consists of continuous linear functionals, and biorthogonality
means that evaluating the i-th functional on the j-th vector gives the
Kronecker delta. Lean index i represents source index i + 1.

The sentence defining a basic sequence uses the norm closure of the linear
span in X, with its inherited norm. We use Mathlib's sequential Schauder
basis on that subspace and require its vectors to agree with e in X.
The formula for S_N sums over `Finset.range N`, giving exactly the first
N vectors. In (*) the positive cutoffs N share one real upper bound for
the operator norms of the maps from X to X.

Not stated here: The follow-up seeking natural additional hypotheses, and
the answer's suggested variants for normalized systems in specific spaces,
are outside the first question (*).

Controls: For N = 1, 2, 4, 8, checked finite coordinate models by exact
matrix arithmetic. The canonical projections on eight coordinates with the
sup norm had norm 1 by maximum row sums. In the answer's one-dimensional
extension with the sum norm, the projections agreed with coordinate
truncation on the original coordinate slice and sent the extra unit vector
to the vector with first N entries 1 through N and remaining entries zero.
Their operator norms by maximum column sums were 1, 3, 10, 36, agreeing
with N(N + 1)/2.
-/

namespace OMA.S_mo_308954

open scoped BigOperators

universe u v

def IsBasicSequence {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) : Prop :=
  ∃ b : SchauderBasis 𝕜 (Submodule.span 𝕜 (Set.range e)).topologicalClosure,
    ∀ i : ℕ, (b.basis i : X) = e i

def partialProjection {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (e : ℕ → X) (eDual : ℕ → X →L[𝕜] 𝕜) (N : ℕ) : X →L[𝕜] X :=
  ∑ i ∈ Finset.range N, (eDual i).smulRight (e i)

theorem main :
    ∀ (𝕜 : Type u) (X : Type v) [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
      (e : ℕ → X) (eDual : ℕ → (X →L[𝕜] 𝕜)),
      (∀ i j : ℕ, eDual i (e j) = if i = j then 1 else 0) →
        (IsBasicSequence (𝕜 := 𝕜) e ↔
          ∃ C : ℝ, ∀ N : ℕ, 0 < N → ‖partialProjection e eDual N‖ ≤ C) := by
  sorry

end OMA.S_mo_308954

