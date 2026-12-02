import Mathlib

/-!
# Is being a Frobenius algebra a rare condition for local algebras?

Source: https://mathoverflow.net/questions/304070
Asker: Mare
Credit: @evnsnclr

For each finite field and each fixed radical embedding dimension r at least two, the
proportion of Frobenius algebras among the indicated local algebras tends to zero
as the radical nilpotence bound tends to infinity.

The definition of U uses finite-dimensional associative unital algebras, allowing
noncommutative multiplication as indicated by the separate commutative question.
The cardinality sentences about U and W are read as counting algebra
isomorphism classes over the fixed base field. Each finite-dimensional algebra
over a finite field has a finite underlying set and can be transported to a Fin
type. The finite field in main plays the role of the field of size q. The counts
are natural numbers and the ratio is taken over the reals.

Locality is Mathlib's IsLocalRing. As in the definition of U, J is the Jacobson
radical, the unique maximal left ideal in a local ring. Its square and higher
powers are ideal products, and J/J² is measured over the base field. The
definition of U allows any residue field and requires J^l = 0, with l at least
two. The limit indexes these bounds by n + 2. In the definition of W, Frobenius
means that some base-field linear functional gives a nondegenerate product pairing.

Controls: For q = 2 and l = 2, I enumerated the split square-zero models for
r = 2 and r = 3 over residue fields of degrees 1 and r. I checked the nonunits
and their products in the multiplication tables and tested all linear functionals
for nondegeneracy. The counts (u, w) were (3, 2) and (4, 3), respectively, matching
the classification into one model over the base field and r Frobenius models
over the degree-r field, one for each right-action twist.

Not stated here: asymptotics for specific r and q and the commutative variant
are separate questions.
-/

namespace OMA.S_mo_304070

structure AlgebraModel (k : Type) [Field k] where
  size : ℕ
  ring : Ring (Fin size)
  algebra : letI := ring; Algebra k (Fin size)

def AlgebraModel.Carrier {k : Type} [Field k] (A : AlgebraModel k) : Type :=
  Fin A.size

instance {k : Type} [Field k] (A : AlgebraModel k) : Ring A.Carrier :=
  A.ring

instance {k : Type} [Field k] (A : AlgebraModel k) : Algebra k A.Carrier :=
  A.algebra

def HasRadicalBounds (k A : Type) [Field k] [Ring A] [Algebra k A]
    (r l : ℕ) : Prop :=
  let J := (⊥ : Ideal A).jacobson
  let Jk := J.restrictScalars k
  IsLocalRing A ∧ J ^ l = ⊥ ∧
    Module.finrank k (Jk ⧸ ((J ^ 2).restrictScalars k).comap Jk.subtype) = r

def IsFrobenius (k A : Type) [Field k] [Ring A] [Algebra k A] : Prop :=
  ∃ f : A →ₗ[k] k,
    (∀ x : A, (∀ y : A, f (x * y) = 0) → x = 0) ∧
    (∀ y : A, (∀ x : A, f (x * y) = 0) → y = 0)

def AlgebraClasses (k : Type) [Field k] (P : AlgebraModel k → Prop) : Type :=
  Quot (fun A B : {A : AlgebraModel k // P A} =>
    Nonempty (A.val.Carrier ≃ₐ[k] B.val.Carrier))

def U (k : Type) [Field k] (r l : ℕ) : Type :=
  AlgebraClasses k (fun A => HasRadicalBounds k A.Carrier r l)

def W (k : Type) [Field k] (r l : ℕ) : Type :=
  AlgebraClasses k (fun A => HasRadicalBounds k A.Carrier r l ∧ IsFrobenius k A.Carrier)

theorem main : ∀ (k : Type) [Field k] [Finite k] (r : ℕ), 2 ≤ r →
    Filter.Tendsto
      (fun n : ℕ => (Nat.card (W k r (n + 2)) : ℝ) / (Nat.card (U k r (n + 2)) : ℝ))
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_304070
