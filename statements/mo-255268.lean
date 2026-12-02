import Mathlib

/-!
# Riesz inequality

Problem by djole at https://mathoverflow.net/questions/255268
Sharp constant given by djole at https://mathoverflow.net/a/255695
Credit @evnsnclr

For each real p > 2, the least constant C such that the boundary Lᵖ norm of
every bounded holomorphic a on the unit disk with a(0) = 0 is at most C times
the boundary Lᵖ norm of its real part is 1 / cos(π / (2p′)), where p′ = p / (p - 1).

The opening sentence specifies p > 2 and the integral over the angle t from 0
to 2π with unnormalized Lebesgue measure dt. The norm is the 1/p power of that
integral. The boundary evaluation b(e^{it}) in that sentence is interpreted as
the limit of a(r exp(it)) as the real radius r tends to 1 from below, or its
real part for b = Re(a). The asker's comment clarifies that b denotes either
a or Re(a). The trace is set to zero where the radial limit fails to exist.
This exceptional set has measure zero for bounded holomorphic functions.

The second sentence gives holomorphicity and boundedness on the open unit
disk, expressed by complex differentiability and a uniform bound on the
modulus there. It also gives a(0) = 0. The final sentence asks for the best
constant, expressed by membership in the set of admissible real constants
and being less than or equal to each member of that set.

Numerical controls used 2^17 midpoint samples on [0, 2π]. For a(z) = z,
a(z) = z + z², and a(z) = i(((1 + rz)/(1 - rz))^(0.99/p) - 1) with
r = 0.9999 and the principal power, the respective norm ratios were
1.330670, 1.335741, and 1.779298 at p = 3, below C = 2. At p = 4 they
were 1.277886, 1.277886, and 2.124824, below C ≈ 2.613126.
-/

namespace OMA.S_mo_255268

open Filter Set MeasureTheory
open scoped Topology

def unitDisk : Set ℂ := Metric.ball 0 1

def admissible (a : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ a unitDisk ∧
    (∃ M : ℝ, ∀ z ∈ unitDisk, ‖a z‖ ≤ M) ∧ a 0 = 0

noncomputable def radialTrace (a : ℂ → ℂ) (t : ℝ) : ℂ := by
  classical
  exact if h : ∃ w : ℂ,
      Tendsto (fun r : ℝ => a ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
        (𝓝[<] (1 : ℝ)) (𝓝 w)
    then Classical.choose h else 0

noncomputable def boundaryLpNorm {E : Type*} [Norm E] (p : ℝ) (b : ℝ → E) : ℝ :=
  Real.rpow (∫ t in (0 : ℝ)..(2 * Real.pi), Real.rpow ‖b t‖ p) (1 / p)

theorem main :
    ∀ p : ℝ, 2 < p →
    IsLeast
      {C : ℝ | ∀ a : ℂ → ℂ, admissible a →
        boundaryLpNorm p (radialTrace a) ≤
          C * boundaryLpNorm p (fun t => (radialTrace a t).re)}
      (1 / Real.cos (Real.pi / (2 * (p / (p - 1))))) := by
  sorry

end OMA.S_mo_255268

