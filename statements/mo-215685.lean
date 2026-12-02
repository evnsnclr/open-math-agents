import Mathlib

namespace OMA.S_mo_215685

open Filter MeasureTheory
open scoped Distributions ENNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev Test (n : ℕ) := 𝓓((⊤ : TopologicalSpace.Opens (Space n)), ℝ)

abbrev Dist (n : ℕ) := 𝓓'((⊤ : TopologicalSpace.Opens (Space n)), ℝ)

abbrev Scale := {t : ℝ // 0 < t}

def smallScales : Filter Scale := Filter.comap Subtype.val (𝓝 (0 : ℝ))

noncomputable def dilate {n : ℕ} (φ : Test n) (t : Scale) : Test n :=
  ⟨fun x => (t.val ^ n)⁻¹ * φ (t.val⁻¹ • x),
    contDiff_const.mul (φ.contDiff.comp (contDiff_const_smul _)),
    (φ.hasCompactSupport.comp_smul (inv_ne_zero t.property.ne')).mul_left,
    Set.subset_univ _⟩

noncomputable def convolution {n : ℕ} (φ : Test n) (ρ : Dist n) (x : Space n) : ℝ :=
  ρ ⟨fun y => φ (x - y), φ.contDiff.comp (contDiff_const.sub contDiff_id),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x), Set.subset_univ _⟩

def normalized {n : ℕ} (φ : Test n) : Prop :=
  (∫ x, φ x ∂volume) = 1

noncomputable def radialMax {n : ℕ} (φ : Test n) (ρ : Dist n) (x : Space n) : ℝ≥0∞ :=
  ⨆ t : Scale, ENNReal.ofReal |convolution (dilate φ t) ρ x|

def inHardySpace {n : ℕ} (p : ℝ) (ρ : Dist n) : Prop :=
  (∃ T : SchwartzMap (Space n) ℝ →L[ℝ] ℝ,
    ∀ φ : Test n, T (φ.hasCompactSupport.toSchwartzMap φ.contDiff) = ρ φ) ∧
  ∃ φ : Test n, normalized φ ∧
    (∫⁻ x, radialMax φ ρ x ^ p ∂volume) < ⊤

/--
Thomas asks at https://mathoverflow.net/questions/215685 whether a distribution whose
test-function convolutions lie in Lᵖ, and whose convolutions with every normalized
dilated test converge in Lᵖ to a common limit, belongs to Hᵖ and has that limit
as its associated function.

The opening sentence is read in positive Euclidean dimension with real scalar test
functions and distributions. Volume is Lebesgue measure. The range p < 1 in the
Lᵖ assumption uses the usual positive exponents. The dilation sentence gives
the inverse of t to the nth power and the argument scaled by the inverse of t.
Convolution pairs the distribution with the test at x minus its variable.
The convergence hypothesis uses the Lᵖ quasi-norm of the difference and positive
real scales tending to zero. The question gives distributional convergence as a
consequence of dilation.

The Hᵖ conclusion uses the radial maximal description in
https://mathoverflow.net/a/215717. Temperedness means extension to a continuous
functional on real Schwartz functions. The supremum ranges over all positive scales
and is taken in the extended nonnegative reals. The finiteness criterion uses one
normalized compactly supported smooth kernel, which is a permissible Schwartz
kernel in the standard radial characterization. The associated-function sentence
uses normalized test functions, reading its 𝓓' as 𝓓 in view of the opening
definition and the earlier quantification over normalized tests. Its limit is
pointwise almost everywhere for each such test.

Numerical control in dimension one at p = 1/2 used a Dirac mass and the
unit-integral normalization of exp(-1 / ((x - 1) * (2 - x))) on (1, 2),
extended by zero. Midpoint quadrature of the pth power
of the Lᵖ quasi-norm at t = 1, 1/4, 1/16 gave 0.793651, 0.396825, 0.198413,
matching the value at t = 1 times the square root of t. Choosing t = x / 1.5
gives a radial maximal lower bound c / x for x > 0, with c = 1.5 times the
bump value at 1.5. Integrating its square root on [1, R] for R = 4, 16, 64
gave 3.953788, 11.861364, 27.676515, matching 2 times the square root of c
times the difference between the square root of R and 1.
-/
theorem main : ∀ (n : ℕ), 0 < n → ∀ (p : ℝ), 0 < p → p < 1 →
    ∀ (ρ : Dist n) (f : Space n → ℝ),
    (∀ φ : Test n, MemLp (convolution φ ρ) (ENNReal.ofReal p) volume) →
    MemLp f (ENNReal.ofReal p) volume →
    (∀ φ : Test n, normalized φ →
      Tendsto (fun t : Scale =>
        eLpNorm (fun x => convolution (dilate φ t) ρ x - f x) (ENNReal.ofReal p) volume)
        smallScales (𝓝 0)) →
    inHardySpace p ρ ∧
      ∀ φ : Test n, normalized φ →
        ∀ᵐ x ∂(volume : Measure (Space n)),
          Tendsto (fun t : Scale => convolution (dilate φ t) ρ x) smallScales (𝓝 (f x)) := by
  sorry

end OMA.S_mo_215685

