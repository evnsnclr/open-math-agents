import Mathlib

/-!
# Separation in a minimal decomposition of a rational power series

Source https://mathoverflow.net/questions/237187, asked by Yuzhou Gu.
Credit: @evnsnclr

Given a rational series in Θ and a polynomial q clearing its denominator, take a
shortest decomposition into series in Θ with one finite set containing all
ratios of nonzero coefficients within each summand at index distance at most
deg q. For every finite subset S of G, infinitely many intervals of deg q + 1
consecutive indices have all ratios of nonzero coefficients from distinct
summands outside S.
-/

namespace OMA.S_mo_237187

open scoped BigOperators

instance groupRingDomain (G : Type*) [CommGroup G] [Module.Free ℤ (Additive G)] :
    IsDomain (MonoidAlgebra ℤ G) := by
  let e := (Module.Free.chooseBasis ℤ (Additive G)).repr.toAddEquiv.toMultiplicativeRight
  let _ : UniqueProds G := e.uniqueProds_iff.mpr inferInstance
  infer_instance

abbrev CoefficientField (G : Type*) [CommGroup G] :=
  FractionRing (MonoidAlgebra ℤ G)

noncomputable def groupElement {G : Type*} [CommGroup G] (g : G) : CoefficientField G :=
  algebraMap (MonoidAlgebra ℤ G) (CoefficientField G) (MonoidAlgebra.of ℤ G g)

def InTheta {G : Type*} [CommGroup G] (f : PowerSeries (CoefficientField G)) : Prop :=
  ∀ j : ℕ, f.coeff j = 0 ∨ f.coeff j ∈ Set.range (groupElement (G := G))

def IsDecomposition {G : Type*} [CommGroup G] [Module.Free ℤ (Additive G)]
    (m : ℕ) (f : PowerSeries (CoefficientField G)) {r : ℕ}
    (parts : Fin r → PowerSeries (CoefficientField G)) : Prop :=
  (∑ k, parts k) = f ∧
  (∀ k, InTheta (parts k)) ∧
  ∃ K : Finset G, ∀ (k : Fin r) (i j : ℕ), Nat.dist i j ≤ m →
    (parts k).coeff i ≠ 0 → (parts k).coeff j ≠ 0 →
    (parts k).coeff i / (parts k).coeff j ∈ groupElement '' (K : Set G)

/--
The opening sentence gives a free abelian group of arbitrary rank, represented by
freeness of its additive form over ℤ. The group ring is ℤ[G], as in the cited
preprint (https://arxiv.org/abs/math/0212158v1), and G is embedded in its
fraction field by the basis monomials. The description of Θ allows zero as well
as these monomials. Ratios are taken in the fraction field and compared with
the images of the specified finite subsets of G.

In the lemma's sentence defining m as the degree of q, q is a nonzero clearing
polynomial. The existence of the polynomial product q f with this same q also
expresses the assumption that f is rational. Condition (2) uses one finite K
for the family. Condition (3) compares against every finite family satisfying
(1) and (2) in Θ. Families are indexed by Fin r, with the empty sum equal to zero.

The concluding intervals of length m + 1 are the natural indices from a
through a + m, inclusive, as in the preprint. Their left endpoints uniquely
determine them.

Controls checked numerically in rank one with generator x. For the coefficients
at indices 3k, 3k + 1 and 3k + 2 given by x^k, x^(-k) and zero, respectively,
the first 70 coefficients of q f agreed with 1 + t - x^(-1) t^3 - x t^4 for
q = (1 - x t^3)(1 - x^(-1) t^3). Splitting by the two nonzero residue classes
reconstructed f and gave within-part exponent differences in [-2, 2] at
distance at most 6. A single part fails because the exponent difference
between indices 3k and 3k + 1 is 2k. For S = {x^e | -3 ≤ e ≤ 3}, starts 5
through 59 passed among the first 60 length-seven intervals. For f = q = 1
with one part, all first 60 singleton intervals passed.

Not stated here: Proposition 2.6 is quoted as context, and the proposed
fixed-pair argument is a proof attempt. The final question asks for the lemma.
-/
theorem main :
    ∀ (G : Type*) [CommGroup G] [Module.Free ℤ (Additive G)]
      (f : PowerSeries (CoefficientField G)) (q : Polynomial (CoefficientField G)),
    InTheta f →
    q ≠ 0 →
    (∃ p : Polynomial (CoefficientField G), q.toPowerSeries * f = p.toPowerSeries) →
    ∀ (r : ℕ) (parts : Fin r → PowerSeries (CoefficientField G)),
    IsDecomposition q.natDegree f parts →
    (∀ (s : ℕ) (other : Fin s → PowerSeries (CoefficientField G)),
      IsDecomposition q.natDegree f other → r ≤ s) →
    ∀ S : Finset G,
      Set.Infinite {a : ℕ | ∀ i ∈ Set.Icc a (a + q.natDegree),
        ∀ j ∈ Set.Icc a (a + q.natDegree), ∀ k l : Fin r, k ≠ l →
          (parts k).coeff i ≠ 0 → (parts l).coeff j ≠ 0 →
          (parts k).coeff i / (parts l).coeff j ∉ groupElement '' (S : Set G)} := by
  sorry

end OMA.S_mo_237187

