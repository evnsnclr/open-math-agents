import Mathlib

/-!
# Is there a complete Kähler metric on a bounded domain?

Source: https://mathoverflow.net/questions/449367
Asker: yuan

Does every bounded domain in a finite-dimensional complex coordinate space admit a
complete Kähler metric?

In the sentence “Let Ω ⊂ ℂⁿ be a bounded domain”, a domain means a nonempty,
connected open set. Boundedness refers to the usual topology and norm of ℂⁿ,
represented by the finite product of copies of ℂ. The dimension is arbitrary.
The zero-dimensional convention is harmless since the singleton admits the zero
form and the one-point complete metric.

In “Does every bounded domain admit a complete Kahler metric?”, the complex
structure is the one inherited from ℂⁿ. The metric is represented by its smooth
closed real two-form ω, invariant under multiplication by i in both arguments,
with ω(v, iv) positive for each nonzero v. Completeness is metric completeness
for the intrinsic distance obtained by taking the infimum of lengths of C¹
paths in Ω. Such paths give the usual Riemannian distance since piecewise C¹
paths can be reparameterized with zero velocity at their joins.

Controls: On the unit disk in dimension one, midpoint quadrature of the
Poincaré radial speed 2/(1 − r²) agreed with log((1 + r)/(1 − r)) at
r = 0.5, 0.9 and 0.99 to within 10⁻⁶. In dimension two, the log-radii
midpoint of (1/4, 3/4) and (3/4, 1/4) has both radii approximately 0.433013.
This is outside the bounded Reinhardt domain |z|, |w| < 1 with
max(|z|, |w|) > 1/2, although both endpoints are inside. Thus the necessary
logarithmic convexity in https://mathoverflow.net/a/449423 gives a
counterexample in dimension two.

Not stated here: the subsequent request for conditions ensuring existence,
which does not specify a condition to test. The Cheng–Yau and Mok–Yau
equivalence concerns Kähler–Einstein metrics and is background to the question.
-/

namespace OMA.S_mo_449367

open Set MeasureTheory
open scoped ENNReal Interval ContDiff

abbrev ComplexSpace (n : ℕ) := Fin n → ℂ

abbrev TwoForm (n : ℕ) := ComplexSpace n [⋀^Fin 2]→L[ℝ] ℝ

/-- The intrinsic distance defined by the form and the standard complex structure. -/
noncomputable def kahlerEDist {n : ℕ} {Ω : Set (ComplexSpace n)}
    (form : ComplexSpace n → TwoForm n) (x y : Ω) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → ComplexSpace n)
      (_ : ContDiffOn ℝ 1 γ (Icc 0 1))
      (_ : MapsTo γ (Icc 0 1) Ω)
      (_ : γ 0 = x.val)
      (_ : γ 1 = y.val),
    ENNReal.ofReal (∫ t in (0 : ℝ)..1,
      Real.sqrt (form (γ t) ![derivWithin γ (Icc 0 1) t,
        Complex.I • derivWithin γ (Icc 0 1) t]))

def AdmitsCompleteKahlerMetric {n : ℕ} (Ω : Set (ComplexSpace n)) : Prop :=
  ∃ form : ComplexSpace n → TwoForm n,
    ContDiffOn ℝ ∞ form Ω ∧
    (∀ x ∈ Ω, extDerivWithin form Ω x = 0) ∧
    (∀ x ∈ Ω, ∀ v w : ComplexSpace n,
      form x ![Complex.I • v, Complex.I • w] = form x ![v, w]) ∧
    (∀ x ∈ Ω, ∀ v : ComplexSpace n, v ≠ 0 → 0 < form x ![v, Complex.I • v]) ∧
    ∃ d : MetricSpace Ω, @CompleteSpace Ω d.toUniformSpace ∧
      ∀ x y : Ω, ENNReal.ofReal (@dist Ω d.toDist x y) = kahlerEDist form x y

theorem main : ∀ (n : ℕ) (Ω : Set (ComplexSpace n)),
    IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → AdmitsCompleteKahlerMetric Ω := by
  sorry

end OMA.S_mo_449367
