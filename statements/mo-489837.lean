import Mathlib

namespace OMA.S_mo_489837

universe u

def IsDerivedComplete {A : Type u} [CommRing A] (I : Ideal A)
    (M : ModuleCat.{u} A) : Prop :=
  ∀ f ∈ I, Function.Bijective (fun x : ℕ → M => fun n => x n - f • x (n + 1))

def IsDerivedCompletion {A : Type u} [CommRing A] (I : Ideal A)
    (M N : ModuleCat.{u} A) (η : M →ₗ[A] N) : Prop :=
  IsDerivedComplete I N ∧
    ∀ P : ModuleCat.{u} A, IsDerivedComplete I P →
      Function.Bijective (fun g : N →ₗ[A] P => g.comp η)

/--
The derived completion of a ring is a ring.

Source https://mathoverflow.net/questions/489837, asked by Elías Guisado Villalgordo.

For a commutative unital ring A and a finitely generated ideal I, does the
derived I-completion of A have a ring structure on its given additive group
such that the completion map is a unital ring homomorphism?

The opening two sentences give `CommRing A` and `I.FG`, with the unit and
zero ideals included. The paragraph immediately before (Q) defines the module
completion as degree-zero cohomology of the derived completion of the module
in degree zero. Proposition 2 in the question identifies that module and its
unit by the reflection property. The theorem ranges over representatives of
that pair, with source the regular A-module. Modules are taken in the same
universe as A. The sequence map in `IsDerivedComplete` uses the criterion
in Stacks Project tag 091P, cited in the proof of Proposition 2, applied in
degree zero for every element of I.

The phrase ring structure in (Q) asks for a unital ring structure with the
given addition. The tensor-product description following (Q) starts from
the original multiplication on A, so the product on the completion must
agree with it along η. The unit is η(1), as in Proposition 4 of the answer.

Numerical checks used the cyclic rings ℤ/5 with ideals (0) and (1), ℤ/8
with (2), and ℤ/12 with (2). The quotients by the stable powers of these
ideals were ℤ/5, ℤ/1, ℤ/8, and ℤ/4 respectively. For cyclic module targets,
bijectivity on periodic sequences of lengths one through three agreed with
nilpotence of the ideal action and with unique factorization of linear maps
through the corresponding quotient. The modular products on those quotients
passed the unit, associativity, commutativity, and distributivity checks.
The quotient maps preserved one and multiplication in all four cases. The
negated product on ℤ/4 failed compatibility with ℤ/12 → ℤ/4 at (1, 1).

Not stated here: The question about Kedlaya’s specific comparison map is
separate from (Q). The answer’s uniqueness and further assertions about
algebras and modules go beyond existence in (Q).
-/
theorem main : ∀ (A : Type u) [CommRing A] (I : Ideal A), I.FG →
    ∀ (B : ModuleCat.{u} A) (η : ModuleCat.of A A →ₗ[A] B),
      IsDerivedCompletion I (ModuleCat.of A A) B η →
      ∃ ring : Ring B, ring.toAddCommGroup = inferInstanceAs (AddCommGroup B) ∧
        (letI := ring
         η (1 : A) = (1 : B) ∧ ∀ a b : A, η (a * b) = η a * η b) := by
  sorry

end OMA.S_mo_489837
