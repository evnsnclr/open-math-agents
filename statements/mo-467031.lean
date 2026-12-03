import Mathlib

/-!
# On a lemma of projective dimension

Source: https://mathoverflow.net/questions/467031
Asker: Noto_Ootori
Credit: @evnsnclr

The question asks for Lemma 3.2. For a nonzero graded right module of finite
projective dimension over a locally finite nonnegatively graded algebra, if
graded Ext into the regular module vanishes outside cohomological degree n,
then the projective dimension is n.

The opening sentence identifies R with the degree-zero algebra of A.
Local finiteness includes this piece. The grading on A is indexed by the
integers with zero components in negative degrees. The base field and the
integer grading of objects of GrMod follow Section 1 of the cited paper.
Its convention for the shift is that degree j in A(s) is degree j + s in A.
See https://www.math.kyoto-u.ac.jp/preprint/2010/06Minamoto.pdf#page=2

The question specifies graded right modules and uses graded Ext to test
projective dimension. Right modules are left modules over the opposite ring,
and projective dimension is the least length of a projective resolution in
GrMod. Ext vanishes exactly when the Hom complex of a projective resolution
is exact in the given cohomological degree for every integer shift of A.
The lemma only asks for vanishing at i different from n.

Controls by hand. For the field in degree zero, a nonzero shifted copy of
the regular module has projective dimension zero and detects degree-zero
Ext at the corresponding shift. For k[x] with x in degree one, the
resolution of k by multiplication by x gives projective dimension one
and detects Ext in cohomological degree one. For k[x,x⁻¹], the telescope
on generators of degrees -j gives a length-one resolution whose Hom
differential into each A(s) is bijective. In shift s the entries lie in
A at degrees s - j and vanish for j > s, so the differential is an
identity minus a nilpotent shift. The localization is not projective:
any map into a shifted copy of A is zero, hence so is any map into a
graded free module. Adding A as a direct summand gives a module of
projective dimension one with nonzero graded Ext in degree zero only.

The vanishing test also allows a positive exceptional degree with nonzero
Ext there. Over k[x,y] with both variables in degree one, take the direct
sum of k[x,y,x⁻¹]/(y) and A/(y). The first summand has a length-two
resolution from the telescope and multiplication by y. Its graded Ext
into A vanishes since the telescope Hom differential is bijective in every
shift. Its projective dimension is two. A splitting of the top differential
would reduce modulo y to a splitting of the telescope inclusion over k[x],
which would make k[x,x⁻¹] projective. The second summand has graded Ext
concentrated and nonzero in cohomological degree one.

Numerical controls over F₂ for shifts -3 through 8 compared the ranks of the
telescope Hom matrices with full rank and the kernel and cokernel dimensions
of the multiplication-by-x Hom maps with 0 and the indicator of shift -1.
The field case also checked the shift sign for generator degrees -2, 0 and 3.
-/

namespace OMA.S_mo_467031

universe u v
open MulOpposite

/-- A right module with an internal direct sum grading. -/
structure GradedRightModule {A : Type u} [Ring A] (B : ℤ → Set A) where
  carrier : ModuleCat.{u} Aᵐᵒᵖ
  piece : ℤ → AddSubgroup carrier
  decomposition : DirectSum.Decomposition piece
  smul_mem {i j : ℤ} {a : A} {x : carrier} :
    a ∈ B i → x ∈ piece j → op a • x ∈ piece (j + i)

section

variable {A : Type u} [Ring A] {B : ℤ → Set A}

/-- Degree-preserving right module maps. -/
abbrev GradedHom (M N : GradedRightModule B) :=
  { f : M.carrier →ₗ[Aᵐᵒᵖ] N.carrier // ∀ j x, x ∈ M.piece j → f x ∈ N.piece j }

/-- Projectivity in the category of graded right modules. -/
def GradedProjective (P : GradedRightModule B) : Prop :=
  ∀ (X Y : GradedRightModule B) (p : GradedHom X Y) (f : GradedHom P Y),
    Function.Surjective p.val →
      ∃ g : GradedHom P X, p.val.comp g.val = f.val

/-- An exact augmented complex of graded projective right modules. -/
structure ProjectiveResolution (M : GradedRightModule B) where
  term : ℕ → GradedRightModule B
  projective (i : ℕ) : GradedProjective (term i)
  d (i : ℕ) : GradedHom (term (i + 1)) (term i)
  augmentation : GradedHom (term 0) M
  surjective : Function.Surjective augmentation.val
  exact₀ : Function.Exact (d 0).val augmentation.val
  exact (i : ℕ) : Function.Exact (d (i + 1)).val (d i).val

/-- Projective dimension at most n, by a resolution zero above n. -/
def HasResolutionOfLength (M : GradedRightModule B) (n : ℕ) : Prop :=
  ∃ P : ProjectiveResolution M, ∀ i > n, Subsingleton (P.term i).carrier

/-- Homogeneous maps to the right regular module, represented by the opposite ring. -/
abbrev ToRegular (M : GradedRightModule B) (s : ℤ) :=
  { f : M.carrier →ₗ[Aᵐᵒᵖ] Aᵐᵒᵖ //
    ∀ j x, x ∈ M.piece j → unop (f x) ∈ B (j + s) }

/-- Vanishing of graded Ext into A, computed on a projective resolution. -/
def GradedExtVanishes (M : GradedRightModule B) (i : ℕ) : Prop :=
  ∃ P : ProjectiveResolution M,
    match i with
    | 0 => ∀ (s : ℤ) (f : ToRegular (P.term 0) s), f.val.comp (P.d 0).val = 0 → f.val = 0
    | t + 1 =>
        ∀ (s : ℤ) (f : ToRegular (P.term (t + 1)) s),
          f.val.comp (P.d (t + 1)).val = 0 →
            ∃ g : ToRegular (P.term t) s, g.val.comp (P.d t).val = f.val

end

theorem main :
    ∀ {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
      (B : ℤ → Submodule k A) [GradedRing B],
      (∀ j < 0, B j = ⊥) →
      (∀ j : ℕ, Module.Finite k (B (j : ℤ))) →
      ∀ (M : GradedRightModule (fun j => (B j : Set A))),
        Nontrivial M.carrier →
        (∃ m : ℕ, HasResolutionOfLength M m) →
        ∀ n : ℕ, (∀ i : ℕ, i ≠ n → GradedExtVanishes M i) →
          HasResolutionOfLength M n ∧ ∀ m < n, ¬ HasResolutionOfLength M m := by
  sorry

end OMA.S_mo_467031
