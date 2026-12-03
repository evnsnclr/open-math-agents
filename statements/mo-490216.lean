import Mathlib

/-!
# Solving Dirichlet problem probabilistically, as a limit of discrete problems

Source: https://mathoverflow.net/questions/490216
Asked by Plemath.
Credit: @evnsnclr
Regularity reference: Stein and Shakarchi, Functional Analysis, p. 257.
https://bpb-us-w2.wpmucdn.com/u.osu.edu/dist/0/26656/files/2023/10/STEIN-Shakarchi-Stein-Functional-Analysis_-Introduction-to-Further-Topics-in-Analysis-Princeton-Lectures-in-Analysis-Princeton-University-Press-2011.pdf#page=276

For a bounded open set with regular boundary and continuous boundary data, does the expected
boundary value at the first exit of the interpolated lattice walk converge, at every interior
starting point, to the corresponding Brownian expectation as the mesh tends to zero from above?

The sentence introducing the simple random walk on a lattice of spacing ε containing x is
read in the standard cubic-lattice convention x + εℤᵈ. Each step independently chooses
one of the 2d signed coordinate directions uniformly, so d is positive. The next sentence
calls for linear interpolation. We put the walk vertices at integer times, since rescaling
time leaves the first exit location unchanged.

The description of (1) calls for Brownian motion started at x and for the first exit from R.
We obtain it by translating a standard Brownian motion, represented by independent standard
real Brownian coordinates. For both processes we evaluate the boundary data at the first
time outside R, including exits in the middle of a lattice edge. The payoff is totalized
by zero if there is no exit or the evaluation gives no boundary point. For continuous paths
starting inside a bounded open set, a finite first exit lies on the boundary, and both
processes exit almost surely. Following the regularity reference in [1] and its use in the
first paragraph, Brownian motion started at each boundary point must be outside R at
arbitrarily small strictly positive times almost surely.

Not stated here: the known harmonicity and boundary agreement of the Brownian solution,
the smooth-boundary fallback, and the request for references. The central question asks
for convergence under the general regularity hypothesis.

Numerical control: on (0,1) with x = 0.37 and f(0) = 0, f(1) = 1, the exact
gambler's-ruin recursion with interpolated exits gives 1/3, 2/5, 29/78 and 57/154
at meshes 0.2, 0.07, 0.013 and 0.0013, respectively. The absolute differences from
the Brownian payoff 0.37 decrease from about 0.037 to about 0.00013.
-/

namespace OMA.S_mo_490216

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def IsStandardBrownian {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → Space d) : Prop :=
  (∀ i : Fin d, IsBrownianReal (fun t ω ↦ B t ω i) P) ∧
    iIndepFun (fun (i : Fin d) ω (t : ℝ≥0) ↦ B t ω i) P

def RegularBoundary {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → Space d) (R : Set (Space d)) : Prop :=
  ∀ y ∈ frontier R, ∀ᵐ ω ∂P, ∀ δ : ℝ≥0, 0 < δ →
    ∃ t ∈ Set.Ioo 0 δ, y + B t ω ∉ R

abbrev Direction (d : ℕ) := Fin d × Bool

noncomputable def walkMeasure (d : ℕ) : Measure (ℕ → Direction d) :=
  Measure.infinitePi (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Direction d)))

noncomputable def walkStep {d : ℕ} (ε : ℝ) (a : Direction d) : Space d :=
  EuclideanSpace.single a.1 (if a.2 then ε else -ε)

noncomputable def walkPath {d : ℕ} (ε : ℝ) (x : Space d)
    (t : ℝ≥0) (a : ℕ → Direction d) : Space d :=
  let n := ⌊(t : ℝ)⌋₊
  x + (∑ k ∈ Finset.range n, walkStep ε (a k)) +
    ((t : ℝ) - (n : ℝ)) • walkStep ε (a n)

open scoped Classical in
noncomputable def exitPayoff {d : ℕ} {Ω : Type*}
    (R : Set (Space d)) (f : frontier R → ℝ) (X : ℝ≥0 → Ω → Space d)
    (ω : Ω) : ℝ :=
  match hittingAfter X Rᶜ 0 ω with
  | ⊤ => 0
  | (t : ℝ≥0) =>
    if h : X t ω ∈ frontier R then f ⟨X t ω, h⟩ else 0

theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (R : Set (Space d)), IsOpen R → Bornology.IsBounded R →
    ∀ (f : frontier R → ℝ), Continuous f →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → Space d), IsStandardBrownian P B → RegularBoundary P B R →
    ∀ x ∈ R,
    Filter.Tendsto
      (fun ε : ℝ ↦ ∫ a, exitPayoff R f (walkPath ε x) a ∂walkMeasure d)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ ω, exitPayoff R f (fun t ω' ↦ x + B t ω') ω ∂P)) := by
  sorry

end OMA.S_mo_490216
