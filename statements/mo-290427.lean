import Mathlib

/-!
# Is every category equivalent to the fundamental category of a directed space?

Jeremy (Jérémy Dubut) asked this question at https://mathoverflow.net/questions/290427.

For every small category, the fundamental category of its simplicial nerve is
isomorphic to the original category. This is the first step of the proposed
directed argument. Jeremy states the step explicitly and carries it over with
the sentence `This step is still relevant.`

The reference to Joyal and Tierney's notes fixes the conventions. In their
Section 1.3 the nerve takes values in simplicial sets and its left adjoint is
the fundamental category functor. Corollary 1.3.2 states the isomorphism for
small categories.
https://ncatlab.org/nlab/files/JoyalTierneyNotesOnSimplicialHomotopyTheory.pdf

Lean uses `Cat` in an arbitrary universe and Mathlib's
`SSet.hoFunctor` for that left adjoint. The conclusion is existence of an
isomorphism in `Cat`, as in Jeremy's first step.

Not stated here: The directed geometric realization comparison and the
resulting realization of categories are the subsequent step left unresolved
in the thread. The example of the directed simplex concerns that step. The
undirected geometric comparison and its reference requests are background.

Numerical checks enumerated composable words of up to four edges after an
initial identity in the ordinal categories [0], [1], and [2], a category with
two parallel arrows, and a one-object idempotent monoid of order two. Removing
identity edges and replacing adjacent edges by the third edge of their nerve
triangle preserved the composite. The resulting arrows matched the original
hom-sets, with respectively 1, 3, 6, 4, and 2 total arrows.
-/

namespace OMA.S_mo_290427

open CategoryTheory

universe u

theorem main :
    ∀ C : Cat.{u, u}, Nonempty (SSet.hoFunctor.obj (nerveFunctor.obj C) ≅ C) := by
  sorry

end OMA.S_mo_290427

