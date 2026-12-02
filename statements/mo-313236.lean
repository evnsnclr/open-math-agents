import Mathlib

/-!
# Is the category of inclusion prespectra bicomplete?

MathOverflow question by user09127.
https://mathoverflow.net/questions/313236
Credit: @evnsnclr

Does every small diagram of inclusion prespectra of compactly generated weak Hausdorff spaces
have both a limit and a colimit in that category?

The opening sentence specifies compactly generated weak Hausdorff spaces. Compact generation
uses compact Hausdorff probes, and weak Hausdorffness says that their continuous images are
closed. We use sequential prespectra indexed by the natural numbers starting at zero, following
the answer's example that changes only the zeroth space. Their levels are based and their
successive maps are given in adjoint form, from a level to the based loop space of the next.
We use the unit circle based at one and the compactly generated compact-open topology on the
space of based maps from it. This implements the question's sentence specifying that the
adjoint structure maps are closed inclusions. The morphisms are levelwise based continuous
maps commuting with those structure maps. Small diagram shapes are taken in the universe of
the underlying spaces, the usual relative meaning of bicompleteness.

Not stated here: existence of a left adjoint to either forgetful functor, suggested in the
question as a sufficient approach to cocompleteness.

Lean control checks verified that the constant one-point prespectrum satisfies the inclusion
condition and that a prespectrum with two discrete points at level zero, one point thereafter
and constant adjoints fails injectivity at level zero.
-/

namespace OMA.S_mo_313236

open CategoryTheory CategoryTheory.Limits Topology

universe u

structure BasedCGWH where
  toTop : TopCat.{u}
  basepoint : toTop
  isCompactlyGenerated : CompactlyGeneratedSpace toTop
  isWeakHausdorff : ∀ (K : CompHaus.{u}) (f : C(K, toTop)), IsClosed (Set.range f)

def LoopSpace (X : BasedCGWH.{u}) : Type u :=
  { f : C(Circle, X.toTop) // f 1 = X.basepoint }

noncomputable instance (X : BasedCGWH.{u}) : TopologicalSpace (LoopSpace X) :=
  TopologicalSpace.compactlyGenerated.{u} { f : C(Circle, X.toTop) // f 1 = X.basepoint }

noncomputable def LoopSpace.eval {X : BasedCGWH.{u}} (f : LoopSpace X) (z : Circle) : X.toTop :=
  (Subtype.val f) z

structure Prespectrum where
  level : ℕ → BasedCGWH.{u}
  adjointMap : ∀ n, C((level n).toTop, LoopSpace (level (n + 1)))
  adjointMap_basepoint : ∀ n z, (adjointMap n (level n).basepoint).eval z = (level (n + 1)).basepoint

structure Prespectrum.Hom (X Y : Prespectrum.{u}) where
  component : ∀ n, C((X.level n).toTop, (Y.level n).toTop)
  component_basepoint : ∀ n, component n (X.level n).basepoint = (Y.level n).basepoint
  commutes : ∀ n x z,
    component (n + 1) ((X.adjointMap n x).eval z) = (Y.adjointMap n (component n x)).eval z

instance : Category.{u} Prespectrum.{u} where
  Hom := Prespectrum.Hom
  id X := ⟨fun n => ContinuousMap.id (X.level n).toTop, fun _ => rfl, fun _ _ _ => rfl⟩
  comp f g :=
    { component := fun n => (g.component n).comp (f.component n)
      component_basepoint := fun n => by
        rw [ContinuousMap.comp_apply, f.component_basepoint, g.component_basepoint]
      commutes := fun n x z => by
        rw [ContinuousMap.comp_apply, f.commutes, g.commutes, ContinuousMap.comp_apply] }
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

def IsInclusionPrespectrum : ObjectProperty Prespectrum.{u} :=
  fun X => ∀ n, IsClosedEmbedding (X.adjointMap n)

abbrev InclusionPrespectrum := IsInclusionPrespectrum.{u}.FullSubcategory

theorem main : HasLimits InclusionPrespectrum.{u} ∧ HasColimits InclusionPrespectrum.{u} := by
  sorry

end OMA.S_mo_313236
