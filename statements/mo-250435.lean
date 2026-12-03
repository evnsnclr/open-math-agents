import Mathlib

/-!
# Order problem in nilpotent groups

Source: https://mathoverflow.net/questions/250435
Asked by thibo. Formalization credit: @evnsnclr.

Given an element of a finitely generated nilpotent group by a word, an
algorithm decides whether some positive power of the element is the identity.

The opening sentence assumes that the group is finitely generated and
nilpotent. We express finite generation by a family indexed by `Fin k`
whose range generates the group as a subgroup. In the question about deciding
whether a power is the identity, the exponent is positive, as usual for the
order problem. The phrase *given g ∈ G* is interpreted in the word-problem
setting of the next sentence. Inputs are lists of signed generator indices,
with `true` for a generator and `false` for its inverse, and multiplication
in list order. The algorithm may depend on the fixed group and generators,
as in the question about decidability in G. Mathlib's `ComputablePred`
expresses computability of the predicate on those words.

Not stated here: Word and conjugacy problem decidability are background
facts mentioned in the question.

Numerical control in Lean used all 341 signed words of length at most four
in the standard generators of ℤ × ℤ/6ℤ. For each word, the test for an
identity power among exponents 1 through 6 agreed with the test that the
signed sum of exponents of the ℤ generator was zero.

The MathOverflow thread has no answers or comments. Theorem 8 of Macdonald,
Miasnikov, and Ovchinnikov gives a torsion-subgroup algorithm that resolves
the order problem together with the word problem.
https://arxiv.org/pdf/1706.01092#page=19
-/

namespace OMA.S_mo_250435

/-- Evaluate a word in the given generators and their inverses. -/
def wordValue {G : Type*} [Group G] {k : ℕ} (s : Fin k → G)
    (w : List (Fin k × Bool)) : G :=
  (w.map fun (i, positive) => if positive then s i else (s i)⁻¹).prod

theorem main : ∀ (G : Type*) [Group G] [Group.IsNilpotent G]
    (k : ℕ) (s : Fin k → G),
    Subgroup.closure (Set.range s) = ⊤ →
    ComputablePred (fun w => IsOfFinOrder (wordValue s w)) := by
  sorry

end OMA.S_mo_250435
