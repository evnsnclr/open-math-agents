import Mathlib

namespace OMA.S_mo_72590

def exteriorRationals : Set ℂ :=
  {z | 1 < ‖z‖ ∧ ∃ p q : ℚ, z.re = (p : ℝ) ∧ z.im = (q : ℝ)}

def openDisk : Set ℂ := Metric.ball 0 1

def closedDisk : Set ℂ := Metric.closedBall 0 1

noncomputable def term (a : ℕ → ℂ) (c : ℕ → ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  (c n : ℂ) / (z - a n)

noncomputable def partialSum (a : ℕ → ℂ) (c : ℕ → ℝ) (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, term a c n z

noncomputable def series (a : ℕ → ℂ) (c : ℕ → ℝ) (z : ℂ) : ℂ :=
  Filter.limUnder Filter.atTop (fun N => partialSum a c N z)

/--
Gro-Tsen, Maximal domain of holomorphy of a series
https://mathoverflow.net/questions/72590
Lean statement credit @evnsnclr.

Can an enumeration of the Gaussian rationals strictly outside the unit disk
and decreasing real coefficients tending to zero be chosen so that their
Cauchy series converges uniformly on the closed unit disk and its restriction
to the open unit disk extends holomorphically to a strictly larger connected
open set?

The first sentence calls for an enumeration of all the exterior Gaussian
rationals, interpreted as listing each exactly once. The sum starting at
zero supplies the natural-number indexing. The sentence introducing the
real coefficients says they are decreasing toward zero, read here as
strictly decreasing, which also excludes zero and eventually zero sequences.
The sentence specifying the minimum decay condition requires summability.
The first proposed meaning of rapid decay uses uniform convergence of
the series itself on the closed unit disk. The question asks for a larger
connected open set, so the inclusion of the open disk is strict.
The asker's comment on the quantifiers clarifies that both choices are
existential.
The definition of F at points where the series converges uses the limit
of partial sums in natural-number order. The series is used only on the
disks where convergence is required.

Not stated here: the relation between extension values and exterior series
values, which is a separate question, or the other suggested decay conditions
involving derivatives or little-o asymptotics.

Numerical control using exact fractions: for the first two poles 4 and -2
and coefficients 1 and 1/2, the two-term partial sum and the combined
rational expression 3z / (2(z - 4)(z + 2)) both give 0, -3/35 and -1/6
at z = 0, 1/2 and 1, respectively. The first two points are in the open
disk and the last point is only in the closed disk.
-/
theorem main :
    ∃ (a : ℕ → ℂ) (c : ℕ → ℝ),
      Function.Injective a ∧ Set.range a = exteriorRationals ∧
      StrictAnti c ∧ Filter.Tendsto c Filter.atTop (nhds 0) ∧ Summable c ∧
      TendstoUniformlyOn (partialSum a c) (series a c) Filter.atTop closedDisk ∧
      ∃ (V : Set ℂ) (g : ℂ → ℂ),
        IsOpen V ∧ IsConnected V ∧ openDisk ⊂ V ∧
        DifferentiableOn ℂ g V ∧ Set.EqOn g (series a c) openDisk := by
  sorry

end OMA.S_mo_72590
