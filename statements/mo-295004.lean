import Mathlib

namespace OMA.S_mo_295004

open CategoryTheory CategoryTheory.Limits

universe u v

abbrev ZGroupModule (G : Type u) [Group G] :=
  ModuleCat.{max u v} (MonoidAlgebra ℤ G)

/-- The integers with group ring action through the augmentation. -/
noncomputable def trivialModule (G : Type u) [Group G] : ZGroupModule.{u, v} G :=
  let augmentation := (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom
  (ModuleCat.restrictScalars augmentation).obj (ModuleCat.of ℤ (ULift.{max u v} ℤ))

/-- Ordinary group cohomology as a functor of the coefficient module. -/
noncomputable abbrev cohomologyFunctor (G : Type u) [Group G] (i : ℕ) :=
  Abelian.extFunctorObj (trivialModule.{u, v} G) i

def HasPeriodicCohomology (G : Type u) [Group G] (q k : ℕ) : Prop :=
  ∀ i : ℕ, k < i →
    Nonempty (cohomologyFunctor.{u, v} G i ≅ cohomologyFunctor.{u, v} G (i + q))

def FiniteInjectiveDimensionOfProjectives (G : Type u) [Group G] : Prop :=
  ∃ n : ℕ, ∀ P : ZGroupModule.{u, v} G, Projective P → HasInjectiveDimensionLE P n

/-- An exact sequence with q middle terms, the first of finite projective
dimension and each of the remaining q - 1 terms projective. -/
def HasFiniteProjectiveDimensionExtension (G : Type u) [Group G] (q : ℕ) : Prop :=
  ∃ S : ComposableArrows (ZGroupModule.{u, v} G) (q + 3),
    S.Exact ∧ IsZero S.left ∧ IsZero S.right ∧
    Nonempty (S.obj' 1 ≅ trivialModule.{u, v} G) ∧
    Nonempty (S.obj' (q + 2) ≅ trivialModule.{u, v} G) ∧
    (∃ n : ℕ, HasProjectiveDimensionLE (S.obj' 2) n) ∧
    (∀ (i : ℕ) (hi : i < q - 1), Projective (S.obj' (i + 3) (by omega)))

/--
MathOverflow question 295004, asked by Nick Papadopoulos.
https://mathoverflow.net/questions/295004

The corrected question asks whether a group with period q after k steps and
finite spliG admits an exact q-extension of the trivial integral module by itself,
with X of finite projective dimension and all the displayed P_i projective.

The parenthesis in (i) defines spliG using injective lengths of projective
modules. Finiteness means a single finite bound for all those lengths.
The phrase periodic cohomology with period q after k steps means natural
isomorphisms of cohomology functors on left ℤG-modules in degrees i and i + q
for every i > k, the strict range displayed in (ii) and in Talelli's definition
of periodicity. Group cohomology here is Ext out of the trivial ℤG-module,
whose action is via augmentation. The lift of ℤ places it in the universe
of the coefficient modules.
The period is positive, as in the edit's request for a q-extension with X
as one of its middle terms. The list of P_i is empty when q = 1.
The sequence is indexed from its left zero term.

Talelli's Theorem 3.2 and Corollary 3.3 give this implication under the name
silp for the invariant defined in (i). https://doi.org/10.1112/S0024609305004273
The MathOverflow answer gives the passage from cup periodicity to the extension.
https://mathoverflow.net/a/295029

Not stated here: the converse and the reformulations in the original post.
The edit explicitly asks for the implication ending in the q-extension.

Controls: checked the sequence positions for q = 1, 2 and 3 against the
displayed sequence. For the trivial group the split sequence with
X = ℤ ⊕ ℤ works at q = 1, and the sequence with X = ℤ, P_0 = ℤ
and zero map X → P_0 works at q = 2.
For the cyclic group of order two and q = 2, tested the norm, generator
minus identity, and augmentation maps on coefficients from −3 to 3.
Compared the kernels with the preceding images using explicit preimages.
-/
theorem main :
    ∀ (G : Type u) [Group G] (q k : ℕ), 0 < q →
      HasPeriodicCohomology.{u, v} G q k →
      FiniteInjectiveDimensionOfProjectives.{u, v} G →
      HasFiniteProjectiveDimensionExtension.{u, v} G q := by
  sorry

end OMA.S_mo_295004
