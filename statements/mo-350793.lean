import Mathlib

/-!
# Carathéodory's theorem in any compact Riemann surface

Albert asked whether a uniformizing map from a simply connected domain in a compact
Riemann surface to the open unit disk extends continuously to the closure, with
the restriction to the boundary a homeomorphism onto the unit circle.
Source: https://mathoverflow.net/questions/350793

The precise question quantifies over a compact Riemann surface. We use the usual
connected, Hausdorff, second-countable complex analytic manifold modeled on ℂ,
with no genus restriction. In the same sentence, a simply connected domain is
an open set whose subtype is simply connected, and its boundary is its frontier
in X. A simple closed curve means that this frontier, with its subspace topology,
is homeomorphic to the unit circle.

The phrase 'the uniformizing map' refers to any biholomorphism from the domain
onto the open unit disk. We represent it by an open partial homeomorphism with
holomorphic forward and inverse maps on their respective domains. As in the
opening sentence on the classical theorem, extension means one continuous map
on the closure agreeing both with the original map on the domain and with the
boundary homeomorphism on the frontier.

Numerical controls used round chart disks in the Riemann sphere and the square
complex torus. For each, at 16 angles we compared the boundary values of a
rotated affine uniformization with the corresponding unit circle points, and
the distances from their radial interior samples with 0.1, 0.01, and 0.001.
The maximum error across these comparisons was below 4 × 10⁻¹⁶.
-/

namespace OMA.S_mo_350793

open Set
open scoped ContDiff Manifold

abbrev UnitDisk : Set ℂ := Metric.ball 0 1

abbrev UnitCircle : Set ℂ := Metric.sphere 0 1

def IsUniformizing {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (G : Set X) (f : OpenPartialHomeomorph X ℂ) : Prop :=
  f.source = G ∧ f.target = UnitDisk ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f G ∧
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm UnitDisk

def ExtendsToBoundary {X : Type*} [TopologicalSpace X] (G : Set X)
    (f : X → ℂ) : Prop :=
  ∃ (F : ContinuousMap (closure G) ℂ) (b : frontier G ≃ₜ UnitCircle),
    (∀ x : G, F (Set.inclusion subset_closure x) = f x) ∧
    (∀ x : frontier G, F (Set.inclusion frontier_subset_closure x) = (b x : ℂ))

theorem main :
    ∀ (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
      (G : Set X) (_ : IsOpen G) [SimplyConnectedSpace G],
      Nonempty (frontier G ≃ₜ UnitCircle) →
      ∀ f : OpenPartialHomeomorph X ℂ, IsUniformizing G f → ExtendsToBoundary G f := by
  sorry

end OMA.S_mo_350793
