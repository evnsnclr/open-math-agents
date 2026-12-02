import OMAStatements.S_mo_308954

/- Crux: for every pair of universe levels u and v, let K be ULift.{u} ℝ
   and V be ULift.{v} ℝ. For every x : lp (fun _ : ℕ => V) 2 and every t : V,
   (x, t) belongs to the norm closure of the K-linear span of
   { (lp.single 2 i (1 : V), 0) | i : ℕ } if and only if t = 0. -/

open OMA.S_mo_308954
open scoped BigOperators ENNReal

namespace Counterexample308954

noncomputable section

universe u v

private abbrev Scalar := ULift.{u} ℝ
private abbrev Component := ULift.{v} ℝ
private abbrev SequenceSpace := lp (fun _ : ℕ => Component.{v}) 2
private abbrev Ambient := SequenceSpace.{v} × Component.{v}

scoped instance liftedReal : RCLike Scalar.{u} where
  toDenselyNormedField := {
    toNormedField := {
      toNorm := ULift.norm
      toField := ULift.field
      toMetricSpace := inferInstance
      dist_eq a b := NormedField.dist_eq a.down b.down
      norm_mul a b := norm_mul a.down b.down
    }
    lt_norm_lt a b ha hab := by
      obtain ⟨r, hr⟩ := DenselyNormedField.lt_norm_lt (α := ℝ) a b ha hab
      exact ⟨ULift.up r, hr⟩
  }
  toStarRing := starRingOfComm
  toNormedAlgebra := inferInstance
  toCompleteSpace := inferInstance
  re := (ULift.ringEquiv : Scalar.{u} ≃+* ℝ).toAddMonoidHom
  im := 0
  I := 0
  I_re_ax := rfl
  I_mul_I_ax := Or.inl rfl
  re_add_im_ax z := by
    change ULift.up z.down + 0 * 0 = z
    simp
  ofReal_re_ax _ := rfl
  ofReal_im_ax _ := rfl
  mul_re_ax z w := by
    change z.down * w.down = z.down * w.down - 0 * 0
    simp
  mul_im_ax z w := by
    change (0 : ℝ) = z.down * 0 + 0 * w.down
    simp
  conj_re_ax _ := rfl
  conj_im_ax _ := by change (0 : ℝ) = -0; simp
  conj_I_ax := by change (0 : Scalar.{u}) = -0; simp
  norm_sq_eq_def_ax z := by
    change ‖z.down‖ ^ 2 = z.down * z.down + 0 * 0
    rw [zero_mul, add_zero, Real.norm_eq_abs, sq, ← abs_mul, abs_mul_self]
  mul_im_I_ax _ := by change (0 : ℝ) * 0 = 0; simp
  toPartialOrder := PartialOrder.lift ULift.down ULift.down_injective
  le_iff_re_im := (and_iff_left rfl).symm
  toDecidableEq := Classical.decEq _

scoped instance liftedModule : NormedSpace Scalar.{u} Component.{v} where
  toModule := ULift.module
  norm_smul_le a b := by
    change ‖a.down • b.down‖ ≤ ‖a.down‖ * ‖b.down‖
    exact norm_smul_le a.down b.down

private noncomputable def toScalar : Component.{v} →L[Scalar.{u}] Scalar.{u} :=
  ({ toFun := fun x => ULift.up x.down
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl } : Component.{v} →ₗ[Scalar.{u}] Scalar.{u}).mkContinuous 1
    fun x => by change ‖x.down‖ ≤ 1 * ‖x.down‖; rw [one_mul]

private theorem toScalar_smul_one (x : Component.{v}) :
    toScalar.{u, v} x • (1 : Component.{v}) = x := by
  apply ULift.down_injective
  change x.down * 1 = x.down
  exact mul_one _

private theorem smul_single_one (i : ℕ) (x : Component.{v}) :
    toScalar.{u, v} x • lp.single (E := fun _ : ℕ => Component.{v}) 2 i 1 =
      lp.single 2 i x := by
  exact (lp.single_smul 2 i (toScalar.{u, v} x) (1 : Component.{v})).symm.trans
    (congrArg (lp.single (E := fun _ : ℕ => Component.{v}) 2 i) (toScalar_smul_one.{u, v} x))

private noncomputable def basisVector (i : ℕ) : Ambient.{v} :=
  (lp.single 2 i 1, 0)

private noncomputable abbrev BasisSpan : Submodule Scalar.{u} Ambient.{v} :=
  Submodule.span Scalar.{u} (Set.range basisVector)

private theorem mem_closed_span (x : SequenceSpace.{v}) (t : Component.{v}) :
    (x, t) ∈ BasisSpan.{u, v}.topologicalClosure ↔ t = 0 := by
  let second := ContinuousLinearMap.snd Scalar.{u} SequenceSpace.{v} Component.{v}
  constructor
  · intro h
    change (x, t) ∈ second.ker
    apply BasisSpan.{u, v}.topologicalClosure_minimal _ second.isClosed_ker h
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rfl
  · rintro rfl
    let inject := ContinuousLinearMap.inl Scalar.{u} SequenceSpace.{v} Component.{v}
    have hs := (lp.hasSum_single (p := 2) (by norm_num) x).map inject inject.continuous
    refine BasisSpan.{u, v}.isClosed_topologicalClosure.mem_of_tendsto hs ?_
    exact Filter.Eventually.of_forall fun s =>
      BasisSpan.{u, v}.le_topologicalClosure <| Submodule.sum_mem _ fun i _ => by
        have hi : inject (lp.single 2 i (x i)) = toScalar.{u, v} (x i) • basisVector i := by
          exact (congrArg inject (smul_single_one.{u, v} i (x i)).symm).trans (map_smul inject _ _)
        rw [Function.comp_apply, hi]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private noncomputable def coordinate (i : ℕ) : Ambient.{v} →L[Scalar.{u}] Scalar.{u} :=
  toScalar.{u, v}.comp ((lp.evalCLM Scalar.{u} (fun _ : ℕ => Component.{v}) 2 i).comp
    (ContinuousLinearMap.fst Scalar.{u} SequenceSpace.{v} Component.{v}))

private noncomputable def extendedCoordinate (i : ℕ) : Ambient.{v} →L[Scalar.{u}] Scalar.{u} :=
  coordinate.{u, v} i + (ULift.up ((i : ℝ) + 1) : Scalar.{u}) • toScalar.{u, v}.comp
    (ContinuousLinearMap.snd Scalar.{u} SequenceSpace.{v} Component.{v})

private theorem extendedCoordinate_basisVector (i j : ℕ) :
    extendedCoordinate.{u, v} i (basisVector.{v} j) = if i = j then 1 else 0 := by
  change toScalar.{u, v} (lp.single (E := fun _ : ℕ => Component.{v}) 2 j 1 i) +
    ULift.up ((i : ℝ) + 1) * toScalar.{u, v} 0 = _
  rw [map_zero, mul_zero, add_zero, lp.single_apply, Pi.single_apply]
  split_ifs <;> rfl

private theorem basisVector_basic : IsBasicSequence (𝕜 := Scalar.{u}) basisVector.{v} := by
  let S := BasisSpan.{u, v}.topologicalClosure
  let inject := (ContinuousLinearMap.inl Scalar.{u} SequenceSpace.{v} Component.{v}).codRestrict S
    (fun x => (mem_closed_span.{u, v} x 0).2 rfl)
  refine ⟨{
    basis := fun i => inject (lp.single 2 i 1)
    coord := fun i => (coordinate.{u, v} i).domRestrict S
    ortho := fun i j => by
      change toScalar.{u, v} (lp.single (E := fun _ : ℕ => Component.{v}) 2 j 1 i) = _
      simp only [lp.single_apply, Pi.single_apply]
      split_ifs <;> rfl
    expansion := fun x => ?_
  }, fun i => rfl⟩
  change HasSum (fun i : ℕ => toScalar.{u, v} ((x : Ambient.{v}).1 i) •
    inject (lp.single 2 i 1)) x
    (SummationFilter.conditional ℕ)
  have hx : inject (x : Ambient.{v}).1 = x := by
    apply Subtype.ext
    change ((x : Ambient.{v}).1, 0) = (x : Ambient.{v})
    exact Prod.ext rfl ((mem_closed_span.{u, v} _ _).1 x.property).symm
  have hs := (lp.hasSum_single (p := 2) (by norm_num) (x : Ambient.{v}).1).map
    inject inject.continuous
  rw [hx] at hs
  simp only [← map_smul, smul_single_one]
  unfold HasSum
  exact hs.mono_left (SummationFilter.le_atTop (L := SummationFilter.conditional ℕ))

private theorem projections_unbounded :
    ¬ ∃ C : ℝ, ∀ N : ℕ, 0 < N →
      ‖partialProjection basisVector.{v} extendedCoordinate.{u, v} N‖ ≤ C := by
  rintro ⟨C, hC⟩
  let P (N : ℕ) :=
    partialProjection (𝕜 := Scalar.{u}) basisVector.{v} extendedCoordinate.{u, v} N
  let x : Ambient.{v} := (0, 1)
  have hx : ‖x‖ ≤ 1 := by
    change max ‖(0 : SequenceSpace.{v})‖ ‖(1 : ℝ)‖ ≤ 1
    simp
  have hnorm (i : ℕ) : ‖basisVector.{v} i‖ = 1 := by
    rw [basisVector, Prod.norm_mk, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
    change max ‖(1 : ℝ)‖ ‖(0 : ℝ)‖ = 1
    simp
  obtain ⟨m, hm⟩ := exists_nat_gt (C + C)
  let n := m + 1
  have hn : 0 < n := Nat.succ_pos m
  have hcoord : extendedCoordinate.{u, v} n x = ULift.up ((n : ℝ) + 1) := by
    change toScalar.{u, v} ((0 : SequenceSpace.{v}) n) +
      ULift.up ((n : ℝ) + 1) * toScalar.{u, v} (1 : Component.{v}) = _
    have hOne : toScalar.{u, v} (1 : Component.{v}) = 1 := rfl
    simp [hOne]
  have heval : (P (n + 1) - P n) x =
      (ULift.up ((n : ℝ) + 1) : Scalar.{u}) • basisVector.{v} n := by
    simp only [P, partialProjection, Finset.sum_range_succ, add_sub_cancel_left]
    exact congrArg (fun c : Scalar.{u} => c • basisVector.{v} n) hcoord
  apply (not_le_of_gt hm)
  calc
    (m : ℝ) ≤ (n : ℝ) + 1 := by dsimp [n]; push_cast; linarith
    _ = ‖(P (n + 1) - P n) x‖ := by
      rw [heval]
      change (n : ℝ) + 1 = ‖((n : ℝ) + 1) • basisVector.{v} n‖
      rw [norm_smul, hnorm, mul_one, Real.norm_of_nonneg (by positivity)]
    _ ≤ ‖P (n + 1) - P n‖ := (P (n + 1) - P n).unit_le_opNorm x hx
    _ ≤ ‖P (n + 1)‖ + ‖P n‖ := norm_sub_le _ _
    _ ≤ C + C := add_le_add (hC (n + 1) (Nat.succ_pos n)) (hC n hn)

end

end Counterexample308954

open Counterexample308954 in
open scoped Counterexample308954 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308954.main) := by
  intro h
  exact projections_unbounded
    ((h Scalar Ambient basisVector extendedCoordinate extendedCoordinate_basisVector).mp
      basisVector_basic)
