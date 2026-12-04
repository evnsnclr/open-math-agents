import Mathlib

/-!
# Second cohomology group

Credit: @evnsnclr
-/

namespace OMA.S_mo_39048

/--
Victor Mazurov, https://mathoverflow.net/questions/39048.

Every extension of the additive group of a skew field by a subgroup of its
multiplicative group splits if the induced action is multiplication in the skew field.

The phrase *associative division algebra (i.e. a skew field)* is represented by
`DivisionRing`. The *multiplicative group of A* is the group of units `Aˣ`.
The phrase *extension of the additive group A+ of A by G* gives the short exact
sequence with `Multiplicative A` as kernel and `G` as quotient. The type tag
`Multiplicative` lets the additive kernel appear in a sequence of groups
written multiplicatively.

In *G acts on A+ by multiplication in A*, the action is read as a left action
by left multiplication. Conjugation by each `e` in the extension therefore
acts on the kernel by left multiplication by the unit underlying its image
in `G`. *E always splits* means that the quotient map admits a group
homomorphism as a right inverse. This is the extension formulation of the
question's equivalent second-cohomology formulation.

For the full unit groups of the fields of orders 2, 3, and 4, I enumerated
normalized 2-cocycles and compared them with the coboundaries of normalized
1-cochains. The two sets coincided, with respective sizes 1, 1, and 4.
For each cocycle I also checked conjugation in its associated extension
against left multiplication by the image in the quotient.
-/
theorem main :
    ∀ (A : Type*) [DivisionRing A] (G : Subgroup Aˣ)
      (E : Type*) [Group E] (S : GroupExtension (Multiplicative A) E G),
      (∀ (e : E) (a : A),
        e * S.inl (Multiplicative.ofAdd a) * e⁻¹ =
          S.inl (Multiplicative.ofAdd (((S.rightHom e : G) : Aˣ).val * a))) →
      Nonempty S.Splitting := by
  sorry

end OMA.S_mo_39048
