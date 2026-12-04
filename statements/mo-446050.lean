import Mathlib

/-!
# Semi-direct products and associated graded Lie algebras

Qwert Otto asked whether, for residually nilpotent groups G and H, an action
of G that is trivial on the abelianization of H gives an isomorphism from
the associated graded of the group semidirect product to the semidirect
product of the associated gradeds, with the action induced by f.
The question and the comment resolving it are at
https://mathoverflow.net/questions/446050 and
https://mathoverflow.net/questions/446050#comment1154110_446050.

The question specifies the lower central series and the quotient H/[H,H].
We use the integral associated graded (successive quotients as abelian
groups) and test triviality on H/[H,H] using the abelianization map.
Mathlib writes the normal factor H first in its semidirect product.
We start the lower central series at index zero, so `Grade K n` represents
degree n+1 as the image of the nth term in the quotient by the next term.
Residual nilpotence means that the intersection of the terms is trivial.

The question asks for a graded isomorphism using the derivation action
induced by f. We express this by an additive equivalence in each degree
preserving the graphs of the homogeneous brackets. Such a family gives
the graded Lie isomorphism by taking direct sums, with the bracket extended
by bilinearity. The group commutator convention is xyx⁻¹y⁻¹. The action on
homogeneous classes of g and h is represented by f(g)(h)h⁻¹, the commutator
of the lifts of g and h in that order. The semidirect bracket on the H
coordinate adds this action and subtracts the action in reversed order.

Finite controls in Python compared addition and all homogeneous bracket
values under the degreewise projection to the factors. For the trivial
action of C₃ on C₂, the graded piece sizes were 6 and then 1. For C₃ acting
by inner automorphisms of the order-27 Heisenberg group over 𝔽₃, they
were 27, 3, and then 1, with a nonzero mixed bracket. For C₂ acting by
conjugation by I + E₁₂ on the upper unitriangular 4×4 group over 𝔽₂,
they were 16, 4, 2, and then 1, with a nonzero mixed bracket in degree 3.
The inversion action of C₂ on C₃ from the discussion fails the
abelianization hypothesis.
-/

namespace OMA.S_mo_446050

open scoped commutatorElement

abbrev lowerCentral (K : Type*) [Group K] (n : ℕ) : Subgroup K :=
  (⊤ : Subgroup K).lowerCentralSeries n

def ResiduallyNilpotent (K : Type*) [Group K] : Prop :=
  (⨅ n : ℕ, lowerCentral K n) = ⊥

abbrev Grade (K : Type*) [Group K] (n : ℕ) :=
  Additive ((lowerCentral K n).map (QuotientGroup.mk' (lowerCentral K (n + 1))))

def quotientClass {K : Type*} [Group K] {n : ℕ} (x : Grade K n) :
    K ⧸ lowerCentral K (n + 1) :=
  x.toMul.val

def gradedBracket {K : Type*} [Group K] {i j : ℕ}
    (x : Grade K i) (y : Grade K j) (z : Grade K (i + j + 1)) : Prop :=
  ∃ a : lowerCentral K i, ∃ b : lowerCentral K j,
    QuotientGroup.mk a.val = quotientClass x ∧
    QuotientGroup.mk b.val = quotientClass y ∧
    QuotientGroup.mk (⁅a.val, b.val⁆ : K) = quotientClass z

def actionCommutator {G H : Type*} [Group G] [Group H]
    (f : G →* MulAut H) (g : G) (h : H) : H :=
  f g h * h⁻¹

def semidirectBracket {G H : Type*} [Group G] [Group H] (f : G →* MulAut H) {i j : ℕ}
    (x : Grade H i × Grade G i) (y : Grade H j × Grade G j)
    (z : Grade H (i + j + 1) × Grade G (i + j + 1)) : Prop :=
  ∃ h : lowerCentral H i, ∃ g : lowerCentral G i,
  ∃ k : lowerCentral H j, ∃ l : lowerCentral G j,
    QuotientGroup.mk h.val = quotientClass x.1 ∧
    QuotientGroup.mk g.val = quotientClass x.2 ∧
    QuotientGroup.mk k.val = quotientClass y.1 ∧
    QuotientGroup.mk l.val = quotientClass y.2 ∧
    QuotientGroup.mk (⁅h.val, k.val⁆ * actionCommutator f g.val k.val *
      (actionCommutator f l.val h.val)⁻¹ : H) = quotientClass z.1 ∧
    QuotientGroup.mk (⁅g.val, l.val⁆ : G) = quotientClass z.2

theorem main :
    ∀ {G H : Type*} [Group G] [Group H] (f : G →* MulAut H),
      (∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h) →
      ResiduallyNilpotent G → ResiduallyNilpotent H →
      ∃ e : ∀ n : ℕ, Grade (H ⋊[f] G) n ≃+ (Grade H n × Grade G n),
        ∀ (i j : ℕ) (x : Grade (H ⋊[f] G) i) (y : Grade (H ⋊[f] G) j)
          (z : Grade (H ⋊[f] G) (i + j + 1)),
          gradedBracket x y z ↔ semidirectBracket f (e i x) (e j y) (e (i + j + 1) z) := by
  sorry

end OMA.S_mo_446050
