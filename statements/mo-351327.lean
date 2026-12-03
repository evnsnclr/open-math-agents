import Mathlib

/-!
# On a specific Fourier series on solenoids

Source: https://mathoverflow.net/questions/351327
Asked by Pedro Kaufmann.
Credit: @evnsnclr

For a fixed a-adic solenoid and fixed Hewitt–Ritter complete blocks, does one positive
constant bound the Haar L¹ norms of the kernels Pₙ at every index?

The opening sentence refers to the a-adic solenoid and operators of Hewitt and Ritter,
Fourier Series on Certain Solenoids, Math. Ann. 257 (1981), 61–83.
https://www.fim.uni-passau.de/fileadmin/dokumente/fakultaeten/fim/lehrstuhl/ritter/publications/hewittritter81.pdf
Sections (1.2) and (2.1) allow an arbitrary fixed sequence of integer bases aₖ > 1,
with Aₙ the product of the first n bases, and an arbitrary fixed sequence of positive
integer cutoffs cₙ with cₙ/Aₙ strictly increasing to infinity. The constant may depend
on both sequences. The question defines Pₙ by a sum over Cⱼ. Here j = n, as in (2.2.3),
and (2.1.3) parametrizes Cₙ by k/Aₙ for integers −cₙ ≤ k ≤ cₙ, including both endpoints
and with n starting at zero. The character formula uses the positive exponential of
(1.4.2). The coordinates (t, x) use the fundamental representatives in (1.3),
with −1/2 ≤ t < 1/2 and x the entire digit sequence. The L¹ norm in the first
displayed question is the integral of the complex modulus against the normalized
Haar measure from (1.3), given in these coordinates by Lebesgue measure on the
half-open interval times the independent uniform digit measures.

Not stated here: the approximate identity question, the Lipschitz estimate that
motivates the question, and the follow-up comment about combining kernels. This
statement addresses the first displayed question about uniform L¹ boundedness.

Numerical controls: for the constant base 2 and the alternating bases 2, 3, checked
n = 0, 1, 2 with cₙ = (n + 1)Aₙ. The mixed-radix shifts enumerated 0 through Aₙ − 1
exactly once. Averaging the character-sum modulus over digit prefixes and 4096
interval midpoints per prefix agreed within 10⁻¹⁰ with circle quadrature of the
absolute Dirichlet sine quotient on an Aₙ × 4096 midpoint grid.
An auxiliary Lean check confirmed that the coordinate measure has total mass one
for every admissible base sequence.
-/

namespace OMA.S_mo_351327

open MeasureTheory
open scoped BigOperators

def baseProduct (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∏ j ∈ Finset.range n, a j

noncomputable def cutoffRatio (a c : ℕ → ℕ) (n : ℕ) : ℝ :=
  (c n : ℝ) / (baseProduct a n : ℝ)

abbrev AdicDigits (a : ℕ → ℕ) :=
  (j : ℕ) → Fin (a j)

abbrev SolenoidInterval :=
  Set.Ico (-(1 / 2 : ℝ)) (1 / 2)

abbrev SolenoidCoordinates (a : ℕ → ℕ) :=
  SolenoidInterval × AdicDigits a

noncomputable def digitMeasure (a : ℕ → ℕ) (ha : ∀ j, 1 < a j) (j : ℕ) :
    Measure (Fin (a j)) :=
  letI : Nonempty (Fin (a j)) := ⟨⟨0, Nat.zero_lt_of_lt (ha j)⟩⟩
  (PMF.uniformOfFintype (Fin (a j))).toMeasure

noncomputable def solenoidHaar (a : ℕ → ℕ) (ha : ∀ j, 1 < a j) :
    Measure (SolenoidCoordinates a) :=
  (Measure.comap (Subtype.val : SolenoidInterval → ℝ) volume).prod
    (Measure.infinitePi (digitMeasure a ha))

def digitPrefix (a : ℕ → ℕ) (n : ℕ) (x : AdicDigits a) : ℕ :=
  ∑ j ∈ Finset.range n, baseProduct a j * (x j).val

noncomputable def blockCharacter (a : ℕ → ℕ) (n : ℕ) (k : ℤ)
    (z : SolenoidCoordinates a) : ℂ :=
  let phase : ℝ :=
    (k : ℝ) / (baseProduct a n : ℝ) * ((z.1 : ℝ) + (digitPrefix a n z.2 : ℝ))
  Complex.exp ((2 * Real.pi * phase : ℝ) * Complex.I)

noncomputable def kernel (a c : ℕ → ℕ) (n : ℕ) (z : SolenoidCoordinates a) : ℂ :=
  ∑ k ∈ Finset.Icc (-(c n : ℤ)) (c n : ℤ), blockCharacter a n k z

theorem main :
    ∀ (a c : ℕ → ℕ) (ha : ∀ j, 1 < a j), (∀ j, 0 < c j) →
      StrictMono (cutoffRatio a c) →
      Filter.Tendsto (cutoffRatio a c) Filter.atTop Filter.atTop →
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        (∫ z, ‖kernel a c n z‖ ∂solenoidHaar a ha) ≤ C := by
  sorry

end OMA.S_mo_351327
