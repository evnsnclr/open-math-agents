import Mathlib

namespace OMA.S_mo_33928

open scoped Filter

universe u

def ConnectedInnerLimitingProperty (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ S : Set M, S.Infinite → IsConnected S → IsGδ S →
    ∃ (H : Set M) (p : M),
      H ⊂ S ∧ H.Infinite ∧ IsConnected H ∧ p ∈ S ∧ ¬ AccPt p (𝓟 H)

/--
Question by Garabed Gulbenkian at https://mathoverflow.net/questions/33928.
Every infinite connected inner limiting subset S of an allowed ambient space
contains an infinite connected proper subset H and a point p that is not a
limit point of H.

The first sentence gives the two ambient cases. Euclidean space of dimension n
uses the Euclidean norm on real coordinates indexed by Fin n, including n = 0.
A separable Banach space uses a complete normed real vector space with a
countable dense subset and infinite dimension over the reals. A complex
Banach space has the same norm, topology, separability, and finite or infinite
dimension status when viewed as a real space.

The second sentence gives the ambient Gδ condition, represented by IsGδ.
In the final sentence, contain applies to both H and p, so H is a strict
subset of S and p belongs to S. Connectedness uses the topology inherited from
M. A limit point of H is a point whose every punctured neighborhood meets H,
represented by AccPt on the principal filter of H.

For a control in the real line, take S = [0, 2] and H = (0, 1).
On exact rational grids k/n in H for n = 4, 8, 16, the minimum distance
from p to a grid point distinct from p was 1/n for p = 0, 1/2, and 1,
1 + 1/n for p = 2, and 2 + 1/n for p = 3. These agree with the
punctured-neighborhood test on H, which gives accumulation for the first
three points and a positive gap for the last two. The test p ∈ S admits 2
as a witness and excludes 3. In dimension zero the ambient space has just
one point, so the hypothesis S.Infinite cannot hold.

David Lipham gives a counterexample in the discussion linked from the
question at https://mathoverflow.net/a/245612.
-/
theorem main :
    (∀ n : ℕ, ConnectedInnerLimitingProperty (EuclideanSpace ℝ (Fin n))) ∧
    (∀ (M : Type u) [NormedAddCommGroup M] [NormedSpace ℝ M]
      [CompleteSpace M] [TopologicalSpace.SeparableSpace M],
      ¬ FiniteDimensional ℝ M → ConnectedInnerLimitingProperty M) := by
  sorry

end OMA.S_mo_33928

