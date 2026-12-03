import Mathlib

/-!
# Interpolation of some Sobolev spaces

Saj_Eda asked whether interpolating L²(0,1) with H⁴(0,1) ∩ H²₀(0,1)
at parameters 1/2 and 2 gives H²₀(0,1).
Source: https://mathoverflow.net/questions/320667
Credit: @evnsnclr

The sentence defining X₀, X₁ and X₂ uses the open unit interval. We use
real-valued functions with Lebesgue measure restricted to that interval and
identify functions equal almost everywhere. In the same sentence, Hᵐ uses
weak derivatives through order m and the square-sum of their L² norms,
including order zero. H²₀ uses the closure of smooth compactly supported
functions in H². The finite product topology on the derivative graph gives
this norm topology. The intersection in X₂ carries the restricted H⁴ norm,
equivalent to the intersection norm.

The display asking for (X₀,X₂)_{1/2,2} uses the real K-method. At these
parameters, finiteness of the squared interpolation norm is finiteness of
the integral of K(t,u)²/t² with respect to dt over positive t. The final
question, Would it be H²₀(0,1)?, is stated as equality of the two subspaces
under their natural identification inside L².

Not stated here: The identity for (X₀,X₁)_{1/2,2} is given as background.
The request to identify (X₀,X₂)_{1/2,2} is represented by its proposed answer.

Numerical controls used the 2- and 5-dimensional spans of x²(1-x)²(2x-1)ʲ
with consecutive j starting at zero. For the first two basis polynomials,
quadrature for the squared K-functional with the quadratic cost agreed with
the integrated eigenvalue formula to relative error below 8e-8. The ratios
of those integrals to the squared H² graph norms ranged from 1.60 to 2.29.
The quadratic cost gives an equivalent K-method norm.
-/

namespace OMA.S_mo_320667

open MeasureTheory Set
open scoped BigOperators ENNReal

abbrev unitInterval : Set ℝ := Ioo 0 1

noncomputable def intervalVolume : Measure ℝ := volume.restrict unitInterval

noncomputable abbrev X₀ : Type := Lp ℝ 2 intervalVolume

def IsTestFunction (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ unitInterval

def IsWeakDerivative (u v : X₀) : Prop :=
  ∀ φ : ℝ → ℝ, IsTestFunction φ →
    (∫ x, u x * deriv φ x ∂intervalVolume) =
      -(∫ x, v x * φ x ∂intervalVolume)

def IsSobolevGraph {m : ℕ} (d : Fin (m + 1) → X₀) : Prop :=
  ∀ i : Fin m, IsWeakDerivative (d i.castSucc) (d i.succ)

def testGraphs : Set (Fin 3 → X₀) :=
  {d | ∃ φ : ℝ → ℝ, IsTestFunction φ ∧
    ∀ i : Fin 3, (d i : ℝ → ℝ) =ᵐ[intervalVolume] iteratedDeriv (i : ℕ) φ}

def H0Two : Set X₀ :=
  {u | ∃ d : Fin 3 → X₀, d 0 = u ∧ IsSobolevGraph d ∧ d ∈ closure testGraphs}

def IsX₂Graph (d : Fin 5 → X₀) : Prop :=
  IsSobolevGraph d ∧ d 0 ∈ H0Two

noncomputable def sobolevNorm {m : ℕ} (d : Fin (m + 1) → X₀) : ℝ :=
  Real.sqrt (∑ i, ‖d i‖ ^ 2)

/-- The K-functional of the nested pair (X₀, X₂). -/
noncomputable def kFunctional (t : ℝ) (u : X₀) : ℝ≥0∞ :=
  ⨅ d : {d : Fin 5 → X₀ // IsX₂Graph d},
    ENNReal.ofReal (‖u - d.val 0‖ + t * sobolevNorm d.val)

/-- The real interpolation space (X₀, X₂)_{1/2,2} inside X₀. -/
def interpolationSpace : Set X₀ :=
  {u | (∫⁻ t in Ioi (0 : ℝ), (kFunctional t u / ENNReal.ofReal t) ^ 2) < ⊤}

theorem main : interpolationSpace = H0Two := by
  sorry

end OMA.S_mo_320667
