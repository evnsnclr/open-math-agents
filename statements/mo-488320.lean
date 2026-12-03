import Mathlib

/-!
# Tensor operator extension on BMO spaces

Source: https://mathoverflow.net/questions/488320
Asked by Liding Yao.
Credit: @evnsnclr

Does applying a bounded linear map from local Lᵖ on the line to C₀ on the line
in the second variable send every BMO function on the plane to a BMO function?

The opening sentence uses a suitable large finite p. We quantify over finite
real exponents p > 1, fixing p before choosing T. This gives the same
universal mapping question as quantifying over all sufficiently large finite
exponents. For q ≤ p, any operator at exponent q restricts continuously to
local Lᵖ, with the same tensor action on BMO by local integrability to every
finite power. The opening sentence also supplies the usual local Lᵖ topology and the
supremum norm on C₀. We use real scalars and Lebesgue measure on the stated
real Euclidean domains, and represent local Lᵖ by functions satisfying the
Lᵖ condition on each compact interval. A bound by a constant times one
compact-interval Lᵖ seminorm expresses continuity into the normed target
because the seminorms over nested compact intervals generate the topology.
This bound also forces T to respect almost-everywhere equality.

The question places the identity in the first factor, so T acts on the y
sections. The tensor formula takes value zero on exceptional x whose
sections are outside local Lᵖ. For BMO inputs these x form a null set by
local Lᵖ integrability of BMO functions and Fubini. The distinction from
strong BMO in the last paragraph gives the ordinary convention here. The
mean oscillation is bounded over positive-side-length axis-parallel squares.

Not stated here: the optional stronger hypotheses on T, the motivating
Hölder-space example, and the separate question about strong BMO. The
theorem takes the unqualified BMO mapping question in the second paragraph.

Control: for the rank-one test T u = (∫ over [0,1] of u) • g with
g(y) = (2y − 1) max(0, 1 − |2y − 1|), use f(x,y) = log(1 + |x|).
On [a,a+1] × [0,1] for a = 1, 10, 100, 1000, midpoint quadrature with
20000 subdivisions gave input mean oscillations of about 0.1008, 0.02175,
0.002463, 0.000250 and output oscillations of about 0.1516, 0.4070, 0.7700,
1.1515. The output values agreed to seven decimal places with one sixth
of the integral of log(1 + x) over [a,a+1].
-/

namespace OMA.S_mo_488320

open MeasureTheory Set
open scoped NNReal ZeroAtInfty

/-- Local Lᵖ representatives on the line. -/
def localLp (p : ℝ≥0) : Submodule ℝ (ℝ → ℝ) where
  carrier := {u | ∀ a b : ℝ, MemLp u p (volume.restrict (Icc a b))}
  zero_mem' := fun _ _ => MemLp.zero
  add_mem' := fun hu hv a b => (hu a b).add (hv a b)
  smul_mem' := fun c _ hu a b => (hu a b).const_smul c

/-- Boundedness from the usual local Lᵖ topology to the supremum norm. -/
def LocallyLpBounded {p : ℝ≥0} (T : localLp p →ₗ[ℝ] C₀(ℝ, ℝ)) : Prop :=
  ∃ a b C : ℝ, a < b ∧ 0 ≤ C ∧
    ∀ u : localLp p, ‖T u‖ ≤ C * lpNorm u.val p (volume.restrict (Icc a b))

/-- Apply T in the second variable wherever the section is in local Lᵖ. -/
noncomputable def tensorApply {p : ℝ≥0}
    (T : localLp p →ₗ[ℝ] C₀(ℝ, ℝ)) (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := by
  classical
  exact if h : (fun y => f (z.1, y)) ∈ localLp p then T ⟨_, h⟩ z.2 else 0

def square (x y r : ℝ) : Set (ℝ × ℝ) :=
  Icc x (x + r) ×ˢ Icc y (y + r)

noncomputable def squareMean (f : ℝ × ℝ → ℝ) (x y r : ℝ) : ℝ :=
  (∫ z in square x y r, f z) / r ^ 2

def IsBMO (f : ℝ × ℝ → ℝ) : Prop :=
  LocallyIntegrable f volume ∧
    ∃ C : ℝ, ∀ x y r : ℝ, 0 < r →
      (∫ z in square x y r, |f z - squareMean f x y r|) / r ^ 2 ≤ C

theorem main :
    ∀ (p : ℝ≥0), 1 < p →
    ∀ (T : localLp p →ₗ[ℝ] C₀(ℝ, ℝ)), LocallyLpBounded T →
    ∀ f : ℝ × ℝ → ℝ, IsBMO f → IsBMO (tensorApply T f) := by
  sorry

end OMA.S_mo_488320
