import Mathlib

/-!
# Stochastic Integration via Skorohod Representation

Source: https://mathoverflow.net/questions/86789
Asker: Tom Alberts

For every coupling with the three properties in the addendum and every fixed
deterministic square-integrable real function on [0,1], ask whether its integrals
against the interpolated walks converge almost surely to its Itô integral.

The sentence specifying the sup norm on [0,1] gives the continuous path space.
The sentence defining S as a simple walk started at zero with linear interpolation
gives independent fair signs and affine pieces, scaled by the reciprocal square
root of the number of steps. The sequence starts at one step, since the displayed
scaling has a square root in the denominator. The left integral uses the slope
on each affine piece times the Lebesgue integral of the integrand on that piece.

The three numbered properties of the addendum give the marginal walk laws,
standard Brownian motion on [0,1], and almost sure convergence in the continuous
path space. Brownian motion starts at zero almost surely and has independent
centered Gaussian increments with variance equal to elapsed time. As the
addendum says, the laws specify marginals only. Path-valued random variables may
be taken in their continuous versions, since the claim is almost sure.

The sentence defining the Itô integral as a limit in L² of the probability
space is implemented using dyadic step approximations to f. Each step uses the
Lebesgue average of f on its cell. This defines the same L² limit as interval
step functions converging to f in L², by the Itô isometry. Functions on [0,1]
are represented by real functions with L² taken for restricted Lebesgue measure.
The exceptional event for integral convergence may depend on the fixed f.

Numerical controls used exact rational arithmetic in units of one over the
square root of the walk length. For every sign vector with one to four steps,
the mesh values agreed with partial sums. The mesh integral for the whole
interval and two subinterval indicators, including a non-grid-aligned one,
agreed with the difference of interpolated endpoint values. For f(t) = t,
the mesh sum agreed with the signed midpoint average formula. Its dyadic
step approximation had squared L² error 1 / (12 n²) for n = 1, 2, 4, 8 cells.

Not stated here: the separate simultaneous convergence and size-of-class
questions in the final paragraph and addendum, which ask about one event
working for an entire class of integrands.
-/

namespace OMA.S_mo_86789

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology

abbrev Time := Set.Icc (0 : ℝ) 1

abbrev Path := C(Time, ℝ)

instance : MeasurableSpace Path := borel Path

instance : BorelSpace Path := ⟨rfl⟩

/-- At time t, the kth step is completed to the extent clamp(n * t - k, 0, 1). -/
noncomputable def walkPath (n : ℕ) (signs : Fin n → Bool) : Path where
  toFun t := (∑ k : Fin n, (if signs k then (1 : ℝ) else -1) *
    max 0 (min 1 ((n : ℝ) * (t : ℝ) - (k : ℝ)))) / Real.sqrt (n : ℝ)
  continuous_toFun := by fun_prop

noncomputable def walkLaw (n : ℕ) : Measure Path :=
  Measure.map (walkPath n) (PMF.uniformOfFintype (Fin n → Bool)).toMeasure

def IsBrownianOnUnit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Ω → Path) : Prop :=
  AEMeasurable B P ∧
  (∀ᵐ ω ∂P, B ω ⟨0, le_rfl, zero_le_one⟩ = 0) ∧
  HasIndepIncrements (fun t ω ↦ B ω t) P ∧
  ∀ s t : Time, s ≤ t →
    HasLaw (fun ω ↦ B ω t - B ω s) (gaussianReal 0 (nndist (t : ℝ) (s : ℝ))) P

noncomputable def meshPoint (n : ℕ) (k : Fin (n + 1)) : Time :=
  ⟨(k : ℝ) / (n : ℝ), by positivity, by
    by_cases hn : n = 0
    · simp [hn]
    · have hkn : (k : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast Nat.le_of_lt_succ k.isLt
      exact div_le_one_of_le₀ hkn (by positivity)⟩

/-- With n cells, this pairs each cell average of f with the path increment.
For an affine path on the mesh this is the integral against the path. -/
noncomputable def meshIntegral (n : ℕ) (f : ℝ → ℝ) (x : Path) : ℝ :=
  ∑ k : Fin n,
    (↑n * (∫ t in (meshPoint n k.castSucc : ℝ)..(meshPoint n k.succ : ℝ), f t)) *
      (x (meshPoint n k.succ) - x (meshPoint n k.castSucc))

def IsItoIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : ℝ → ℝ) (B : Ω → Path) (I : Ω → ℝ) : Prop :=
  MemLp I 2 P ∧
    Tendsto (fun k : ℕ ↦ eLpNorm (fun ω ↦ meshIntegral (2 ^ k) f (B ω) - I ω) 2 P)
      atTop (𝓝 0)

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : ℕ → Ω → Path) (B : Ω → Path),
      (∀ n : ℕ, HasLaw (X n) (walkLaw (n + 1)) P) →
      IsBrownianOnUnit P B →
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (B ω))) →
      ∀ f : ℝ → ℝ, MemLp f 2 (volume.restrict (Set.Icc 0 1)) →
      ∃ I : Ω → ℝ, IsItoIntegral P f B I ∧
        ∀ᵐ ω ∂P, Tendsto (fun n ↦ meshIntegral (n + 1) f (X n ω)) atTop (𝓝 (I ω)) := by
  sorry

end OMA.S_mo_86789
