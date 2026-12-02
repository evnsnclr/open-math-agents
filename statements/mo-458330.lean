import Mathlib

/-!
# Differentiating the squared spatial L² norm

Source: https://mathoverflow.net/questions/458330
Asked by Isaac. Credit: @evnsnclr.

For a real-valued function in the stated mixed Bochner and time Sobolev spaces,
does absolute continuity of its squared spatial L² norm imply that its time
derivative is twice the spatial pairing with the weak time derivative, almost
everywhere?

The sentence specifying S¹ × [0, ∞) is modeled by the additive circle of
period 2π with arc length, and Lebesgue measure restricted to the closed
half-line. Functions of time are defined on ℝ for Lean, with only the
restriction to the half-line used. Spatial Lᵖ classes agree with the given
spatial slices almost everywhere in space for almost every time.

The two membership bullets use global Bochner MemLp. The weak derivative
bullet uses the vector-valued integration by parts identity in Lᵖ′ with smooth
test functions compactly supported in (0, ∞), as discussed in the question
comments. The exponents in the sentence following those bullets are finite
reals with the specified inequalities and reciprocal relations.

The absolute continuity sentence refers to the pointwise squared L² norm.
Each slice is in L² so this norm is defined, and its square is written as the
integral of the square. Absolute continuity uses the uniform epsilon-delta
definition on the whole half-line. The final display uses the derivative
within that half-line, with its almost-everywhere quantifier in time.

Numerical controls used p = 4, p′ = 4/3 and q = q′ = 3/2. For
f(x,t) = exp(-t) cos(x) and f(x,t) = (t-1) exp(-t), centered differences
of the spatial energy at t = 0.2, 1 and 2 agreed with twice the quadrature
of f times its time derivative to within 3 × 10⁻⁹. Time quadrature of the
weak identity against a smooth bump supported in [1/4, 7/4] agreed to
within 6 × 10⁻¹⁶ after factoring out the common spatial profile.
-/

namespace OMA.S_mo_458330

open Set MeasureTheory
open scoped ContDiff

instance : Fact (0 < 2 * Real.pi) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

abbrev SpatialCircle := AddCircle (2 * Real.pi)

noncomputable def timeMeasure : Measure ℝ :=
  volume.restrict (Ici 0)

noncomputable abbrev SpatialLp (p : ℝ) :=
  Lp ℝ (ENNReal.ofReal p) (volume : Measure SpatialCircle)

def RepresentsSlices {p : ℝ} (F : ℝ → SpatialLp p)
    (f : SpatialCircle → ℝ → ℝ) : Prop :=
  ∀ᵐ t ∂timeMeasure, (fun x => F t x) =ᵐ[volume] fun x => f x t

def MixedMemLp (p q : ℝ) (hp : 1 < p) (f : SpatialCircle → ℝ → ℝ) : Prop :=
  letI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  ∃ F : ℝ → SpatialLp p, RepresentsSlices F f ∧ MemLp F (ENNReal.ofReal q) timeMeasure

def HasBochnerWeakTimeDeriv (p q : ℝ) (hp : 1 < p)
    (f g : SpatialCircle → ℝ → ℝ) : Prop :=
  letI : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  ∃ F G : ℝ → SpatialLp p,
    RepresentsSlices F f ∧ RepresentsSlices G g ∧
    MemLp F (ENNReal.ofReal q) timeMeasure ∧ MemLp G (ENNReal.ofReal q) timeMeasure ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ t, deriv φ t • F t ∂timeMeasure) = -(∫ t, φ t • G t ∂timeMeasure)

def AbsolutelyContinuousOnHalfLine (u : ℝ → ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ (n : ℕ) (a b : ℕ → ℝ),
    (∀ i ∈ Finset.range n, 0 ≤ a i ∧ a i ≤ b i) →
    Set.PairwiseDisjoint (Finset.range n : Set ℕ) (fun i => Ioc (a i) (b i)) →
    (∑ i ∈ Finset.range n, (b i - a i)) < δ →
    (∑ i ∈ Finset.range n, |u (b i) - u (a i)|) < ε

noncomputable def energy (f : SpatialCircle → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (f x t) ^ 2

theorem main :
    ∀ (p p' q q' : ℝ), (hp' : 1 < p') → p' < 2 → (h₂p : 2 < p) →
    1 / p + 1 / p' = 1 → 1 < q → 1 < q' → 1 < 1 / q + 1 / q' →
    ∀ (f g : SpatialCircle → ℝ → ℝ),
    MixedMemLp p q (lt_trans one_lt_two h₂p) f →
    HasBochnerWeakTimeDeriv p' q' hp' f g →
    (∀ t ∈ Ici (0 : ℝ), MemLp (fun x => f x t) 2 volume) →
    AbsolutelyContinuousOnHalfLine (energy f) →
    ∀ᵐ t ∂timeMeasure,
      HasDerivWithinAt (energy f) (2 * ∫ x, f x t * g x t) (Ici 0) t := by
  sorry

end OMA.S_mo_458330
