import Mathlib

/-!
# Do Frobenius algebras have a lattice basis and what lattices do appear?

MathOverflow question by Mare, https://mathoverflow.net/questions/377654.
Credit @evnsnclr.
-/

namespace OMA.S_mo_377654

noncomputable def variableIdeal (K : Type*) [Field K] (n : ℕ) : Ideal (MvPolynomial (Fin n) K) :=
  Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) K))

def socle (A : Type*) [CommRing A] : Submodule A A :=
  sSup { S : Submodule A A | IsAtom S }

noncomputable def monomialClass {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (e : Fin n →₀ ℕ) :
    MvPolynomial (Fin n) K ⧸ I :=
  Ideal.Quotient.mk I (MvPolynomial.monomial e 1)

def reverseMonomialDivisibility {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (a b : MvPolynomial (Fin n) K ⧸ I) : Prop :=
  ∃ e : Fin n →₀ ℕ, a = b * monomialClass I e

def HasMonomialLatticeBasis {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) : Prop :=
  ∃ B : Set (MvPolynomial (Fin n) K ⧸ I),
    1 ∈ B ∧
    (∀ i : Fin n, Ideal.Quotient.mk I (MvPolynomial.X i) ∈ B) ∧
    (∀ b ∈ B, ∃ e : Fin n →₀ ℕ, b = monomialClass I e) ∧
    LinearIndependent K (fun b : B => b.val) ∧
    Submodule.span K B = ⊤ ∧
    ∃ L : Lattice B, ∀ a b : B, L.le a b ↔ reverseMonomialDivisibility I a.val b.val

/--
Question 1 asks whether every algebra in the stated family has a monomial basis containing
the unit and the variable classes that forms a lattice. The opening paragraph gives the fields
of cardinality two or three, the positive number of variables, the inclusion in the square
of the variable ideal, finite dimension, and socle dimension one. The socle is the sum of
the simple submodules of the regular module, with dimension taken over the ground field.

The bases displayed after Question 1 consist of coefficient-one monomials taken as quotient
classes. Its pentagon example identifies the classes of x₁³ and x₂² and puts the unit at the
top. Accordingly, a class is below another when it is a monomial multiple of it in the quotient.

Not stated here: The further uniqueness issue, which the post leaves conditional on additional
restrictions, the alternative coefficient restriction, and the classification and determination
questions in Question 2. The statement takes the existence part of Question 1 over both named
field sizes.

Finite checks over both fields used multiplication tables of the nonzero monomial classes.
They recovered the cover relations of the pentagon, the Boolean lattice on three generators,
and the product of chains for exponents two and three. Enumerating coordinates killed by
all variables gave a one-dimensional socle in each case. The same checks for the quotient
by (x₁² - x₂², x₁³) gave dimension six, socle dimension one, and two incomparable maximal
common lower bounds of the variables, the classes of x₁x₂ and x₁². The six nonzero monomial
classes in that example are linearly independent, so every monomial basis uses both bounds.
-/
theorem main :
    ∀ (K : Type*) [Field K] (_hK : Nat.card K = 2 ∨ Nat.card K = 3)
    (n : ℕ) (_hn : 1 ≤ n) (I : Ideal (MvPolynomial (Fin n) K))
    (_hI : I ≤ variableIdeal K n ^ 2)
    (_hfin : Module.Finite K (MvPolynomial (Fin n) K ⧸ I))
    (_hsocle : Module.finrank K ((socle (MvPolynomial (Fin n) K ⧸ I)).restrictScalars K) = 1),
    HasMonomialLatticeBasis I := by
  sorry

end OMA.S_mo_377654
