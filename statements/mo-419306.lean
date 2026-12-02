import Mathlib

namespace OMA.S_mo_419306

open scoped Manifold ContDiff

noncomputable abbrev EuclideanModel (d : ℕ) :=
  𝓘(ℝ, EuclideanSpace ℝ (Fin d))

/-- Smoothness up to both endpoints, tested within the closed interval. -/
def SmoothOnInterval (d : ℕ) {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    {a b : ℝ} (hab : a ≤ b) (f : Set.Icc a b → N) : Prop :=
  ContMDiffOn 𝓘(ℝ) (EuclideanModel d) ∞ (f ∘ Set.projIcc a b hab) (Set.Icc a b)

/--
Akerbeltz, https://mathoverflow.net/questions/419306

Every smooth path on a compact interval into the orbit manifold of a smooth free
action of a compact Lie group admits a smooth lift through the orbit projection.

The opening sentence uses smooth manifolds and a compact Lie group. The manifolds
here are finite-dimensional real Hausdorff second-countable manifolds without
boundary. `ContMDiffSMul` gives joint smoothness of the left action, and
`IsCancelSMul` gives freeness for a group action.

The next sentence equips the orbit quotient with its unique differentiable
structure. We use Mathlib's quotient topology and take a charted-space
presentation of that structure, characterized by the canonical projection being
a smooth submersion at every point.
The projection is surjective by construction of the orbit quotient.

The path-lifting sentence quantifies over compact intervals. We use all closed
real intervals with ordered endpoints, including singletons. Smoothness on a
nondegenerate interval agrees with its manifold-with-boundary smoothness by
`contMDiffOn_comp_projIcc_iff`. On a singleton every path is smooth. The lift
has the same domain and satisfies the projection equation on the whole interval,
with no prescribed initial lift.

Controls used the circle acting by multiplication on the second factor of
`ℝ × S¹`. For the base path `t² + t` and a lift with circle coordinate
`((1 - t²) / (1 + t²), 2t / (1 + t²))`, exact rational checks at both endpoints
and the midpoint of `[-2, 3]` and `[2, 2]` compared the projected lift with the
base value, checked circle membership, and verified that only the identity
among the four quarter-turn rotations fixed the tested points.
-/
theorem main :
    ∀ (dG dM dQ : ℕ) (G M : Type*) [Group G]
    [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin dG)) G]
    [LieGroup (EuclideanModel dG) ∞ G]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M] [IsManifold (EuclideanModel dM) ∞ M]
    [MulAction G M] [IsCancelSMul G M]
    [ContMDiffSMul (EuclideanModel dG) (EuclideanModel dM) ∞ G M]
    [T2Space (MulAction.orbitRel.Quotient G M)]
    [SecondCountableTopology (MulAction.orbitRel.Quotient G M)]
    [ChartedSpace (EuclideanSpace ℝ (Fin dQ)) (MulAction.orbitRel.Quotient G M)]
    [IsManifold (EuclideanModel dQ) ∞ (MulAction.orbitRel.Quotient G M)],
    let π : M → MulAction.orbitRel.Quotient G M := Quotient.mk (MulAction.orbitRel G M)
    (∀ x, Manifold.IsSubmersionAt (EuclideanModel dM) (EuclideanModel dQ) ∞ π x) →
    ∀ (a b : ℝ) (hab : a ≤ b) (γ : Set.Icc a b → MulAction.orbitRel.Quotient G M),
      SmoothOnInterval dQ hab γ →
      ∃ lift : Set.Icc a b → M, SmoothOnInterval dM hab lift ∧ π ∘ lift = γ := by
  sorry

end OMA.S_mo_419306
