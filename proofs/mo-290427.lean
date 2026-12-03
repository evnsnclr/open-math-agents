import OMAStatements.S_mo_290427

-- Crux: For every universe u, every C and D in Cat.{u, u}, and every
-- simplicial map φ : nerveFunctor.obj C ⟶ nerveFunctor.obj D, there exists
-- a unique functor F : C ⥤ D such that nerveFunctor.map F.toCatHom = φ.
-- The fully faithful right adjoint makes the counit of nerveAdjunction invertible.

theorem OMA.solution : type_of% @OMA.S_mo_290427.main := by
  intro C
  exact ⟨CategoryTheory.nerveFunctorCompHoFunctorIso.app C⟩
