import Mathlib

/-!
# A continuous path between two Sobolev functions

Source: https://mathoverflow.net/questions/225285
Asked by JumpJump.
Credit: @evnsnclr

Given two real H¹ functions on a bounded smooth open set with the same trace as
a fixed H¹ function, does an L²-continuous path of H¹ functions join them,
preserve that trace, and stay below or at the larger of their two F values?

The opening sentence uses Euclidean space and Lebesgue measure restricted to
the open set. Smooth boundary means that near each boundary point the set is
the strict negative side of a smooth local defining function whose derivative
at that point is nonzero. H¹ consists of L² classes admitting an L² weak
gradient, defined by integration by parts against smooth compactly supported
test functions. The weak gradient is unique as an L² class. Trace equality in
the opening sentence and condition 2 is expressed by the difference lying in
H¹₀, the kernel of the trace on a smooth domain. We implement the H¹ closure of
the test functions by closing their function and gradient pairs in the product
of the two L² spaces.

The definition of F uses real integrals and a real infimum. The bounds on the
auxiliary function hold almost everywhere, as appropriate for Sobolev classes.
The test v = 0 and nonnegativity make the infimum finite on a bounded set.
Condition 3 gives the path topology, namely continuity of the underlying L²
classes on the closed unit interval. Conditions 2 and 4 apply on its interior.

Not stated here: The optional lower bound on F along the path, which the
question explicitly says is unnecessary.

Controls: On (0, 1) with zero trace, take opposite tent functions with slopes
of magnitude 1. Along their affine interpolation, the squared slope is
constant almost everywhere for each fixed t. At t = 0, 1/4, 1/2, 3/4, 1,
checked the integral at the optimal constant v against the formula
(1 - 2t)² / (1 + (1 - 2t)²) and the endpoint upper bound 1/2. The values
were 1/2, 1/5, 0, 1/5, and 1/2, respectively.
-/

namespace OMA.S_mo_225285

open Set MeasureTheory
open scoped ContDiff

abbrev Ambient (N : ℕ) := EuclideanSpace ℝ (Fin N)

def SmoothBoundary {N : ℕ} (Ω : Set (Ambient N)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set (Ambient N)) (ρ : Ambient N → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧
      fderiv ℝ ρ x ≠ 0 ∧ Ω ∩ U = {y | ρ y < 0} ∩ U

noncomputable abbrev domainMeasure {N : ℕ} (Ω : Set (Ambient N)) : Measure (Ambient N) :=
  volume.restrict Ω

noncomputable abbrev ScalarL2 {N : ℕ} (Ω : Set (Ambient N)) := Lp ℝ 2 (domainMeasure Ω)

noncomputable abbrev VectorL2 {N : ℕ} (Ω : Set (Ambient N)) :=
  Lp (Ambient N) 2 (domainMeasure Ω)

def IsTestFunction {N : ℕ} (Ω : Set (Ambient N)) (φ : Ambient N → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def IsWeakGradient {N : ℕ} {Ω : Set (Ambient N)}
    (u : ScalarL2 Ω) (g : VectorL2 Ω) : Prop :=
  ∀ (φ : Ambient N → ℝ), IsTestFunction Ω φ → ∀ d : Ambient N,
    (∫ x in Ω, u x * fderiv ℝ φ x d) =
      -(∫ x in Ω, inner ℝ (g x) d * φ x)

def H1 {N : ℕ} (Ω : Set (Ambient N)) :=
  {u : ScalarL2 Ω // ∃ g : VectorL2 Ω, IsWeakGradient u g}

noncomputable def weakGradient {N : ℕ} {Ω : Set (Ambient N)} (u : H1 Ω) : VectorL2 Ω :=
  Classical.choose u.property

def SameTrace {N : ℕ} {Ω : Set (Ambient N)} (u w : H1 Ω) : Prop :=
  (u.val - w.val, weakGradient u - weakGradient w) ∈
    closure {p : ScalarL2 Ω × VectorL2 Ω | ∃ φ : Ambient N → ℝ,
      IsTestFunction Ω φ ∧
        (⇑p.1 =ᵐ[domainMeasure Ω] φ) ∧
        (⇑p.2 =ᵐ[domainMeasure Ω] gradient φ)}

def Admissible {N : ℕ} {Ω : Set (Ambient N)} (v : H1 Ω) : Prop :=
  ∀ᵐ x ∂domainMeasure Ω, 0 ≤ v.val x ∧ v.val x ≤ 1

noncomputable def F {N : ℕ} {Ω : Set (Ambient N)} (u : H1 Ω) : ℝ :=
  sInf {r : ℝ | ∃ v : H1 Ω, Admissible v ∧
    r = (∫ x in Ω, ‖weakGradient u x‖ ^ 2 * (v.val x) ^ 2) +
        (∫ x in Ω, ‖weakGradient v x‖ ^ 2 + (1 - v.val x) ^ 2)}

theorem main :
    ∀ (N : ℕ) (Ω : Set (Ambient N)),
    IsOpen Ω → Bornology.IsBounded Ω → SmoothBoundary Ω →
    ∀ (omega u₁ u₂ : H1 Ω), SameTrace u₁ omega → SameTrace u₂ omega →
    ∃ a : unitInterval → H1 Ω,
      a 0 = u₁ ∧ a 1 = u₂ ∧
      (∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 → SameTrace (a t) omega) ∧
      Continuous (fun t => (a t).val) ∧
      (∀ t : unitInterval, (t : ℝ) ∈ Ioo 0 1 → F (a t) ≤ max (F u₁) (F u₂)) := by
  sorry

end OMA.S_mo_225285
