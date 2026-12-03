import Mathlib

/-!
# Non-finitely based varieties and pseudovarieties

E W H Lee, https://mathoverflow.net/questions/179007

The first question asks whether the finite semigroups satisfying all of Isbell's
prime-indexed identities form a pseudovariety with no finite basis.

In the question's displayed definition of B, p ranges over all primes and the
two variables range independently over the semigroup. The language has just
semigroup multiplication. Positive powers are iterated products, with
`powSucc x n` denoting the power of exponent `n + 1`.
For the question's phrase *pseudovariety defined by B*, we take all nonempty
finite semigroup models of B. Each is represented up to isomorphism on
`Fin (sizePred + 1)`. For *non-finitely based* in the pseudovariety question,
we allow a finite basis of arbitrary profinite identities, as in the standard
terminology of Almeida and Shahzamanian (https://arxiv.org/abs/1611.08089).
A pseudoword in a positive finite number of variables is represented by its
evaluations in all finite semigroups. Each finite collection of evaluations must
agree with evaluations of a single nonempty word. This is the closure of the
ordinary words in the product of the discrete finite evaluation spaces, which
realizes the free profinite semigroup. Each identity may have its own arity.

Theorem 2 of Almeida and Shahzamanian applies because the prime-indexed
identities are balanced and the question records Isbell's non-finite-basis
result for the variety. The nilpotent pseudovariety has a finite basis, so
the non-finite basability of the intersection implies the claim asked here.

Not stated here: the general implication for arbitrary infinite bases.
The first question is a separate claim about the displayed family B and is
the one addressed by the balanced-identity result.

Controls. For each q in 2, 3, 5, 7, computed the semigroup of nonempty factors
of `(x^q y^q)^2` with a zero for concatenations outside that factor set.
Compared both sides for every pair of elements and p in 2, 3, 5, 7, 11.
In each semigroup only p = q failed. The assignment x, y gave the whole word
on the left and zero on the right.
-/

namespace OMA.S_mo_179007

def powSucc {S : Type*} [Semigroup S] (x : S) : ℕ → S
  | 0 => x
  | n + 1 => powSucc x n * x

def SatisfiesIsbell {S : Type*} [Semigroup S] : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∀ x y : S,
    let xp := powSucc x (p - 1)
    let yp := powSucc y (p - 1)
    (xp * yp) * (xp * yp) = (yp * xp) * (yp * xp)

structure FiniteSemigroup where
  sizePred : ℕ
  semigroup : Semigroup (Fin (sizePred + 1))

structure Evaluation (n : ℕ) where
  target : FiniteSemigroup
  assignment : Fin n → Fin (target.sizePred + 1)

def Evaluation.evalWord {n : ℕ} (test : Evaluation n) (word : FreeSemigroup (Fin n)) :
    Fin (test.target.sizePred + 1) :=
  letI := test.target.semigroup
  FreeSemigroup.lift test.assignment word

structure Pseudoword (n : ℕ) where
  eval : (test : Evaluation n) → Fin (test.target.sizePred + 1)
  approximable : ∀ tests : Finset (Evaluation n), ∃ word : FreeSemigroup (Fin n),
    ∀ test ∈ tests, eval test = test.evalWord word

structure Pseudoidentity where
  arityPred : ℕ
  lhs : Pseudoword (arityPred + 1)
  rhs : Pseudoword (arityPred + 1)

def Pseudoidentity.Holds (identity : Pseudoidentity) (S : FiniteSemigroup) : Prop :=
  ∀ assignment : Fin (identity.arityPred + 1) → Fin (S.sizePred + 1),
    identity.lhs.eval ⟨S, assignment⟩ = identity.rhs.eval ⟨S, assignment⟩

theorem main :
    ¬ ∃ basis : Finset Pseudoidentity, ∀ S : FiniteSemigroup,
      letI := S.semigroup
      SatisfiesIsbell (S := Fin (S.sizePred + 1)) ↔ ∀ identity ∈ basis, identity.Holds S := by
  sorry

end OMA.S_mo_179007
