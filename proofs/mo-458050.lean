import OMAStatements.S_mo_458050

/-
Crux. For every complex normed space E, every complex Hilbert space V, and
every continuous complex-linear map T : E →L[ℂ] (V →L[ℂ] V), there exists a
continuous complex-linear map U : E** →L[ℂ] (V →L[ℂ] V) with ‖U‖ = ‖T‖,
such that for every z ∈ E** and every x, y ∈ V,
⟪y, U(z)x⟫ = z(e ↦ ⟪y, T(e)x⟫), and for every e ∈ E, U(J_E(e)) = T(e).
Here E** is the continuous complex bidual and J_E is the canonical embedding.
-/

open OMA.S_mo_458050

private theorem extendOperatorToBidual
    (E : ComplexNormedSpace) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (T : E.carrier →L[ℂ] V →L[ℂ] V) :
    ∃ U : (iteratedBidual E 1).carrier →L[ℂ] V →L[ℂ] V,
      ‖U‖ = ‖T‖ ∧
      (∀ (z : StrongDual ℂ (StrongDual ℂ E.carrier)) x y,
        inner ℂ y (U z x) = z ((innerSL ℂ y).comp (T.flip x))) ∧
      ∀ e, U (NormedSpace.inclusionInDoubleDual ℂ E.carrier e) = T e := by
  let flipPair := ContinuousLinearMap.flipₗᵢ' E.carrier V ℂ (starRingEnd ℂ) (RingHom.id ℂ)
  let pairWith : (E.carrier →L[ℂ] V) →L[ℂ] V →L⋆[ℂ] StrongDual ℂ E.carrier :=
    flipPair.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.compL ℂ E.carrier V (V →L⋆[ℂ] ℂ) (innerSLFlip ℂ))
  let coeff : V →L[ℂ] V →L⋆[ℂ] StrongDual ℂ E.carrier := pairWith.comp T.flip
  let form (z : StrongDual ℂ (StrongDual ℂ E.carrier)) : V →L⋆[ℂ] V →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ V (StrongDual ℂ E.carrier) ℂ z).comp coeff.flip
  let operator (z : StrongDual ℂ (StrongDual ℂ E.carrier)) : V →L[ℂ] V :=
    (InnerProductSpace.continuousLinearMapOfBilin (form z)).adjoint
  have hPair (z : (iteratedBidual E 1).carrier) (x y : V) :
      inner ℂ y (operator z x) =
        (show StrongDual ℂ (StrongDual ℂ E.carrier) from z)
          ((innerSL ℂ y).comp (T.flip x)) := by
    change inner ℂ y ((InnerProductSpace.continuousLinearMapOfBilin (form z)).adjoint x) = _
    rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.continuousLinearMapOfBilin_apply]
    rfl
  let L : (iteratedBidual E 1).carrier →ₗ[ℂ] (V →L[ℂ] V) :=
    { toFun := operator
      map_add' := by
        intro z w
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_left ℂ
        intro y
        simp only [ContinuousLinearMap.add_apply, inner_add_right, hPair]
        rfl
      map_smul' := by
        intro c z
        apply ContinuousLinearMap.ext
        intro x
        apply ext_inner_left ℂ
        intro y
        simp only [RingHom.id_apply, ContinuousLinearMap.smul_apply, inner_smul_right,
          hPair]
        rfl }
  have hCoeff (x y : V) :
      ‖(innerSL ℂ y).comp (T.flip x)‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
    calc
      _ ≤ ‖innerSL ℂ y‖ * ‖T.flip x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
        rw [innerSL_apply_norm, mul_comm ‖y‖, ← ContinuousLinearMap.opNorm_flip T]
        exact mul_le_mul_of_nonneg_right (T.flip.le_opNorm x) (norm_nonneg y)
  have hBound (z : (iteratedBidual E 1).carrier) : ‖L z‖ ≤ ‖T‖ * ‖z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    change ‖operator z x‖ ≤ ‖T‖ * ‖z‖ * ‖x‖
    refine NormedSpace.norm_le_dual_bound ℂ _ (by positivity) fun l => ?_
    obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℂ V).surjective l
    rw [InnerProductSpace.toDual_apply_apply, hPair, LinearIsometryEquiv.norm_map]
    calc
      ‖(show StrongDual ℂ (StrongDual ℂ E.carrier) from z)
          ((innerSL ℂ y).comp (T.flip x))‖ ≤
          ‖z‖ * ‖(innerSL ℂ y).comp (T.flip x)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖z‖ * (‖T‖ * ‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (hCoeff x y) (norm_nonneg z)
      _ = ‖T‖ * ‖z‖ * ‖x‖ * ‖y‖ := by ring
  let U := L.mkContinuous ‖T‖ hBound
  let J : E.carrier →L[ℂ] (iteratedBidual E 1).carrier :=
    NormedSpace.inclusionInDoubleDual ℂ E.carrier
  have hExtend (e : E.carrier) : U (NormedSpace.inclusionInDoubleDual ℂ E.carrier e) = T e := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_left ℂ
    intro y
    exact hPair (NormedSpace.inclusionInDoubleDual ℂ E.carrier e) x y
  have hComp : U.comp J = T := ContinuousLinearMap.ext hExtend
  refine ⟨U, le_antisymm (L.mkContinuous_norm_le (norm_nonneg _) hBound) ?_,
    hPair, hExtend⟩
  calc
    ‖T‖ = ‖U.comp J‖ := by rw [hComp]
    _ ≤ ‖U‖ * ‖J‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖U‖ * 1 := mul_le_mul_of_nonneg_left
      (NormedSpace.inclusionInDoubleDual_norm_le ℂ E.carrier) (norm_nonneg U)
    _ = ‖U‖ := mul_one _

theorem OMA.solution : type_of% @OMA.S_mo_458050.main := by
  intro V _ _ _ _ A hA n
  let cfc := (cfcHom (R := ℂ) hA).toAlgHom.toLinearMap
  have hcfc (f : C(spectrum ℂ A, ℂ)) : ‖cfc f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    change ‖cfcHom (R := ℂ) hA f‖ ≤ ‖f‖
    exact le_of_eq (norm_cfcHom A f hA)
  let T₀ := cfc.mkContinuous 1 hcfc
  have hNormId : ‖(1 : V →L[ℂ] V)‖ = 1 := ContinuousLinearMap.norm_id
  have hNormOne : ‖(1 : C(spectrum ℂ A, ℂ))‖ = 1 := by
    rw [← norm_cfcHom A _ hA, map_one, hNormId]
  have hT₀ : ‖T₀‖ = 1 := by
    have hApply : T₀ 1 = (1 : V →L[ℂ] V) := map_one (cfcHom hA)
    refine le_antisymm (cfc.mkContinuous_norm_le zero_le_one hcfc) ?_
    simpa only [hApply, hNormId, hNormOne, mul_one] using
      T₀.le_opNorm (1 : C(spectrum ℂ A, ℂ))
  induction n with
  | zero =>
    exact ⟨T₀, hT₀, fun f => rfl⟩
  | succ n ih =>
    obtain ⟨T, hT, hCompat⟩ := ih
    obtain ⟨U, hU, _, hExtend⟩ := extendOperatorToBidual (iteratedBidual (spectralFunctions A) n) T
    refine ⟨U, hU.trans hT, fun f => ?_⟩
    exact (hExtend (iteratedInclusion (spectralFunctions A) n f)).trans (hCompat f)
