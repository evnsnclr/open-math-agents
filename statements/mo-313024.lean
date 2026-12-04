import Mathlib

/-!
# Fraction fields of strict henselizations of DVRs

MathOverflow question by Minseon Shin.
https://mathoverflow.net/questions/313024
Credit: @evnsnclr

If two discrete valuation rings have isomorphic fraction fields, are the fraction
fields of their strict henselizations isomorphic?

The first sentence uses discrete valuation rings in Mathlib's sense of local
principal ideal domains with nonzero maximal ideal. The first and last sentences
ask for field isomorphisms, encoded as ring equivalences of the respective
fraction fields.

The second sentence refers to strict henselization. We use its universal
property for local maps with a compatible map on residue fields. The residue
field of the strict henselization is a separable algebraic closure of the
original residue field. Each base ring, its strict henselization, and the test
rings in its universal property are taken in the same universe. Strict
henselizations of DVRs are domains, as implicit in the second sentence's
reference to their fraction fields.
See https://stacks.math.columbia.edu/tag/0BSK and
https://stacks.math.columbia.edu/tag/08HR.

Not stated here: the asker's follow-up comment asks for equicharacteristic
examples. The theorem states the original question.

Jason Starr's comment considers localizations at distinct primes.
https://mathoverflow.net/questions/313024#comment-780865
For primes 2 and 3, the arithmetic controls compare roots of X² + X + 1 over
the field of four elements and modulo 9. Enumeration gives two simple roots
in the first case and zero roots in the second. The two original fraction
fields in this example are both the rationals.
-/

namespace OMA.S_mo_313024

open IsLocalRing

universe u v

/-- A strict henselization with its residue field as the chosen separable closure. -/
def IsStrictHenselization {A S : Type u} [CommRing A] [IsLocalRing A]
    [CommRing S] [IsLocalRing S] (i : A →+* S) [IsLocalHom i] : Prop :=
  letI : Algebra (ResidueField A) (ResidueField S) := (ResidueField.map i).toAlgebra
  HenselianLocalRing S ∧ IsSepClosed (ResidueField S) ∧
    Algebra.IsSeparable (ResidueField A) (ResidueField S) ∧
    ∀ (T : Type u) [CommRing T] [HenselianLocalRing T]
      (f : A →+* T) [IsLocalHom f]
      (r : ResidueField S →+* ResidueField T),
      r.comp (ResidueField.map i) = ResidueField.map f →
        ∃! g : S →+* T, ∃ _ : IsLocalHom g,
          g.comp i = f ∧ ResidueField.map g = r

theorem main :
    ∀ (A₁ S₁ : Type u) [CommRing A₁] [IsDomain A₁] [IsDiscreteValuationRing A₁]
      [CommRing S₁] [IsDomain S₁] [IsLocalRing S₁]
      (A₂ S₂ : Type v) [CommRing A₂] [IsDomain A₂] [IsDiscreteValuationRing A₂]
      [CommRing S₂] [IsDomain S₂] [IsLocalRing S₂]
      (i₁ : A₁ →+* S₁) [IsLocalHom i₁] (i₂ : A₂ →+* S₂) [IsLocalHom i₂],
      IsStrictHenselization i₁ → IsStrictHenselization i₂ →
        Nonempty (FractionRing A₁ ≃+* FractionRing A₂) →
          Nonempty (FractionRing S₁ ≃+* FractionRing S₂) := by
  sorry

end OMA.S_mo_313024
