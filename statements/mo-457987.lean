import Mathlib

/-!
# Non-translation association schemes duality

Source MathOverflow question by Daniel, https://mathoverflow.net/questions/457987

Delsarte’s 1973 thesis, https://users.wpi.edu/~martin/RESEARCH/philips.pdf

Does every association scheme that has a dual by Delsarte’s construction admit
an abelian group structure on its points for which every relation is invariant
under translations?

The question refers to Delsarte’s thesis for the duality construction and its
regularity condition. We use the finite commutative scheme axioms of §2.1,
including at least two points and at least one non-diagonal class. A surjective
color map encodes the partition of ordered pairs, with color zero for the diagonal.
The point sets of the original and dual schemes have the same size in §2.6.2,
so both matrix index sets are represented by copies of `Fin n`.

Having this kind of dual means being regular for some basepoint and
diagonalizing matrix in §2.6.2, the data from which Theorem 2.8 constructs the
dual. The matrix is scaled as in (2.4). Its basepoint row and a distinguished
column consist of ones. The class of a point `x` about `e` is the color of
`(x, e)` as in (2.12). Its associated matrix in (2.40) is the normalized Gram
matrix of the rows in that class. Regularity says that the number of occurrences
of each profile of entries of those matrices is independent of the row in which
it is counted.

The question identifies the translation case as the one associated to abelian
groups in Theorem 2.9. The group structure is allowed to vary on the given point
set, and the invariance condition is (2.43).

Controls used exact integer arithmetic with Walsh character matrices on 2, 4,
and 8 points. The row profile multiplicities were respectively {1, 1},
{1, 1, 2}, and {1, 3, 4}. For a nontranslation control, start on the six-bit
vectors with adjacency given by the quadratic form
`x₀x₁ + x₂x₃ + x₄x₅` on the difference, using bit 0 as the least significant.
Conjugate the adjacency and left-multiply the Walsh matrix by the reflection
`J / 2 - I` on the indices 3, 7, 19, 23, extended by the identity elsewhere.
The checks compared intersection counts within each color, the scaled
orthogonality and eigenvector equations, and the full profile histograms for
every row before and after switching. The switched graph has different
numbers of 4-cliques through vertices 0 and 3 (336 and 272), so its relation
of adjacency cannot be invariant under a transitive group of translations.
-/

namespace OMA.S_mo_457987

open scoped BigOperators

structure AssociationScheme (n d : ℕ) where
  color : Fin n → Fin n → Fin (d + 1)
  nonemptyClass : ∀ i, ∃ x y, color x y = i
  diagonal : ∀ x y, color x y = 0 ↔ x = y
  transposeClass : ∀ i, ∃ j, ∀ x y, color x y = i ↔ color y x = j
  intersection : ∃ p : Fin (d + 1) → Fin (d + 1) → Fin (d + 1) → ℕ,
    (∀ i j k, p i j k = p j i k) ∧
    (∀ i j x y, (Finset.univ.filter (fun z => color x z = i ∧ color z y = j)).card =
      p i j (color x y))

def adjacency {n d : ℕ} (A : AssociationScheme n d) (i : Fin (d + 1)) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun x y => if A.color x y = i then 1 else 0

noncomputable def dualProfile {n d : ℕ} (A : AssociationScheme n d) (e : Fin n)
    (S : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) (i : Fin (d + 1)) : ℂ :=
  (n : ℂ)⁻¹ *
    ∑ x ∈ Finset.univ.filter (fun x => A.color x e = i), star (S x a) * S x b

def HasDelsarteDual {n d : ℕ} (A : AssociationScheme n d) : Prop := by
  classical
  exact ∃ (e e' : Fin n) (S : Matrix (Fin n) (Fin n) ℂ),
    S * S.conjTranspose = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) ∧
    (∀ a, S e a = 1) ∧
    (∀ x, S x e' = 1) ∧
    (∀ i, ∃ eigenvalues : Fin n → ℂ, adjacency A i * S = S * Matrix.diagonal eigenvalues) ∧
    (∀ (v : Fin (d + 1) → ℂ) (a b : Fin n),
      (Finset.univ.filter (fun c => dualProfile A e S a c = v)).card =
        (Finset.univ.filter (fun c => dualProfile A e S b c = v)).card)

def IsTranslation {n d : ℕ} (A : AssociationScheme n d) : Prop :=
  ∃ G : AddCommGroup (Fin n),
    letI := G
    ∀ x y z : Fin n, A.color (x + z) (y + z) = A.color x y

theorem main : ∀ (n d : ℕ), 2 ≤ n → 1 ≤ d → ∀ A : AssociationScheme n d,
    HasDelsarteDual A → IsTranslation A := by
  sorry

end OMA.S_mo_457987
