import Mathlib

namespace OMA.S_mo_260168

open CategoryTheory CategoryTheory.Limits

universe v u

/--
Yosemite Sam, Colimits in colimits of categories
https://mathoverflow.net/questions/260168

If every category in a small filtered diagram is cocomplete, is its
colimit in the ordinary category of categories also cocomplete?

The opening description of a directed/filtering system gives the indexing
condition `IsFiltered I`. The answer specifies a small indexing category,
so the index and its homs are in the small universe `v`.
The opening reference to a colimit in the category of categories gives
the ordinary cocone universal property `IsColimit` in `Cat`. The stage
and colimit categories have homs in `v` and objects in `u`.
The first displayed question asks for cocompleteness at the stages and
at the colimit, using `HasColimits` for all small colimit shapes in both.

Not stated here: sufficient assumptions and a recipe for computing
colimits, and the case of filtered colimits under the additional
Grothendieck abelian hypotheses. These are subsequent questions.

For the finite products proposed in the question, take the two-element
chain and append a bottom coordinate at each inclusion. For stages with
zero through four factors, a bit-mask enumeration compared the union of
each family of subsets with every upper bound in its own and the next
stage. Each union was least in both. In the full colimit the family of
all singleton subsets has no upper bound, since each object has finite
support.
-/
theorem main : ∀ (I : Type v) [Category.{v} I] [IsFiltered I]
    (F : I ⥤ Cat.{v, u}) (c : Cocone F),
    IsColimit c → (∀ i : I, HasColimits (F.obj i)) → HasColimits c.pt := by
  sorry

end OMA.S_mo_260168
