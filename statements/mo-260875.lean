import Mathlib

/-!
# Finitistic dimension equal to cofinistic dimension for QF-3?

Source: https://mathoverflow.net/questions/260875, asked by Mare.
Credit: @evnsnclr
Counterexample reported at https://mathoverflow.net/a/459771.

Must a finite-dimensional QF-3 algebra and its opposite have the same
finitistic projective dimension?

The opening sentence gives finite-dimensional algebras and defines the QF-3
condition by an embedding of the regular module in a projective-injective
module. We use unital associative algebras over an arbitrary field and take
the left regular module, following the left module convention in Alex
Dugas's comment. Left modules over the opposite algebra are right modules
over the original algebra.

In the sentence defining `findim(A)`, modules are taken to be finitely
generated. This is the little finitistic dimension convention, as indicated
by the comment identifying the opposite-algebra dimension via duality and
by the answer using a finite-dimensional injective-dimension witness and
the delooping level. The supremum uses Mathlib's projective dimension, with
bottom for the zero module and top for an unbounded supremum of finite
dimensions.

As a numerical control over the field with three elements, we enumerated
all 106 representations other than the zero representation of the
single-arrow quiver with each vertex dimension at most two. We computed
projective dimensions from injectivity of the arrow, using matrix ranks,
and repeated the calculation for the reversed arrow on the transposed
matrices. The observed dimensions were zero and one for both orientations.
-/

namespace OMA.S_mo_260875

open CategoryTheory

universe u v

/-- The left regular module embeds into a projective-injective module. -/
def IsQF3 (A : Type u) [Ring A] : Prop :=
  ∃ (P : ModuleCat.{u} A) (f : ModuleCat.of A A ⟶ P),
    Projective P ∧ Injective P ∧ Mono f

/-- The supremum of the finite projective dimensions of finitely generated modules. -/
noncomputable def finitisticDimension (A : Type u) [Ring A] : WithBot ℕ∞ :=
  sSup {d | ∃ M : ModuleCat.{u} A,
    Module.Finite A M ∧ projectiveDimension M ≠ ⊤ ∧ projectiveDimension M = d}

theorem main :
    ∀ (K : Type v) (A : Type u) [Field K] [Ring A] [Algebra K A]
      [Module.Finite K A], IsQF3 A →
    finitisticDimension A = finitisticDimension Aᵐᵒᵖ := by
  sorry

end OMA.S_mo_260875
