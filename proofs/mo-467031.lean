import OMAStatements.S_mo_467031

-- Crux. For every integer s and every degree-s linear map f from
-- F = ⨁ (i : ℕ), ℚ[x] e_i to ℚ[x], where e_i has degree -i,
-- there exists a degree-s linear map g from F to ℚ[x] such that for every
-- i : ℕ, g (e_i - x • e_(i+1)) = f e_i. The recurrence is finite because
-- the values of both maps on e_i vanish for i > s.

noncomputable section

open OMA.S_mo_467031 MulOpposite
open scoped DirectSum

namespace OMA.MO467031

universe u v

private abbrev K := ULift.{u} ℚ
private abbrev A := AddMonoidAlgebra K.{u} ℕ
private abbrev R : Type u := A.{u}ᵐᵒᵖ
private abbrev F : Type u := ℕ →₀ R.{u}

-- Give instance search the universe-specialized instances used by the quotient.
local instance : Ring R.{u} := inferInstance
local instance : CommRing R.{u} := inferInstance
local instance : AddCommGroup F.{u} := inferInstance
local instance : AddCommMonoid F.{u} := inferInstance
local instance : Module R.{u} F.{u} := inferInstance

private def natDegree : ℕ →+ ℤ where
  toFun n := n
  map_zero' := rfl
  map_add' := Int.natCast_add

private abbrev B : ℤ → Submodule K.{u} A.{u} := AddMonoidAlgebra.gradeBy K.{u} natDegree
private abbrev grades : ℤ → Set A.{u} := fun j => B j

private lemma ringGrade {a : A.{u}} {j : ℤ} :
    a ∈ B.{u} j ↔ ∀ t : ℕ, a.coeff t ≠ 0 → (t : ℤ) = j := by
  change (∀ t, t ∈ a.coeff.support → (t : ℤ) = j) ↔ _
  simp only [Finsupp.mem_support_iff]

private lemma negative (j : ℤ) (hj : j < 0) : B.{u} j = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  rw [Submodule.mem_bot]
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro t
  change a.coeff t = 0
  by_contra ht
  have := ringGrade.mp ha t ht
  omega

private lemma finite (j : ℕ) : Module.Finite K.{u} (B.{u} (j : ℤ)) := by
  have he : B (j : ℤ) = AddMonoidAlgebra.grade K.{u} j := by
    ext a
    change (∀ t ∈ a.coeff.support, (t : ℤ) = (j : ℤ)) ↔
      (∀ t ∈ a.coeff.support, t = j)
    simp only [Int.natCast_inj]
  rw [he, AddMonoidAlgebra.grade_eq_lsingle_range]
  infer_instance

private def pairDegree : ℕ × ℕ →+ ℤ where
  toFun p := (p.2 : ℤ) - p.1
  map_zero' := by simp
  map_add' := by intro a b; simp; omega

private abbrev pairGrade : ℤ → Submodule K.{u} (AddMonoidAlgebra K.{u} (ℕ × ℕ)) :=
  AddMonoidAlgebra.gradeBy K.{u} pairDegree

private def freeCoeff : F.{u} ≃+ AddMonoidAlgebra K.{u} (ℕ × ℕ) :=
  (Finsupp.mapRange.addEquiv
    ((MulOpposite.opAddEquiv : A.{u} ≃+ R.{u}).symm.trans AddMonoidAlgebra.coeffAddEquiv)).trans
    (Finsupp.curryAddEquiv.symm.trans AddMonoidAlgebra.coeffAddEquiv.symm)

private lemma freeCoeff_apply (y : F.{u}) (i t : ℕ) :
    (freeCoeff.{u} y).coeff (i, t) = (unop (y i)).coeff t := rfl

private def freePiece (j : ℤ) : AddSubgroup F.{u} :=
  (pairGrade j).toAddSubgroup.comap freeCoeff.toAddMonoidHom

private lemma freeGrade {y : F.{u}} {j : ℤ} :
    y ∈ freePiece.{u} j ↔ ∀ i t : ℕ, (unop (y i)).coeff t ≠ 0 → (t : ℤ) - i = j := by
  change (∀ p : ℕ × ℕ, p ∈ (freeCoeff y).coeff.support → pairDegree p = j) ↔ _
  simp only [Finsupp.mem_support_iff, Prod.forall, freeCoeff_apply]
  rfl

private def freePieceEquiv (j : ℤ) : freePiece.{u} j ≃+ pairGrade.{u} j where
  toFun y := ⟨freeCoeff y, y.property⟩
  invFun y := ⟨freeCoeff.symm y, by
    change freeCoeff (freeCoeff.symm y) ∈ pairGrade j
    simpa only [AddEquiv.apply_symm_apply] using y.property⟩
  left_inv y := Subtype.ext (freeCoeff.symm_apply_apply y)
  right_inv y := Subtype.ext (freeCoeff.apply_symm_apply y)
  map_add' y z := Subtype.ext (map_add freeCoeff (y : F.{u}) (z : F.{u}))

set_option maxHeartbeats 600000 in
private def freeDecomposition : DirectSum.Decomposition freePiece.{u} := by
  apply DirectSum.IsInternal.chooseDecomposition
  let g : (⨁ j, freePiece.{u} j) ≃+ (⨁ j, pairGrade.{u} j) :=
    DFinsupp.mapRange.addEquiv freePieceEquiv.{u}
  have he : (DirectSum.coeAddMonoidHom pairGrade.{u}).comp g.toAddMonoidHom =
      freeCoeff.{u}.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom freePiece.{u}) := by
    apply DirectSum.addHom_ext
    intro j y
    have hg : g (DirectSum.of _ j y) =
        DirectSum.of _ j (freePieceEquiv.{u} j y) := by
      exact DFinsupp.mapRange_single (f := fun i => freePieceEquiv.{u} i)
        (hf := fun i => map_zero (freePieceEquiv.{u} i))
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    change (DirectSum.coeAddMonoidHom pairGrade.{u}) (g (DirectSum.of _ j y)) = _
    rw [hg, DirectSum.coeAddMonoidHom_of]
    rfl
  have hb : Function.Bijective
      ((DirectSum.coeAddMonoidHom pairGrade.{u}).comp g.toAddMonoidHom) :=
    (DirectSum.Decomposition.isInternal pairGrade.{u}).comp g.bijective
  rw [he] at hb
  exact (Function.Bijective.of_comp_iff' freeCoeff.{u}.bijective
    (DirectSum.coeAddMonoidHom freePiece.{u})).mp hb

private lemma free_smul {a : A.{u}} {i j : ℤ} {y : F.{u}} (ha : a ∈ B.{u} i)
    (hy : y ∈ freePiece.{u} j) : op a • y ∈ freePiece.{u} (j + i) := by
  rw [freeGrade] at hy ⊢
  intro n t ht
  change ((unop (y n)) * a).coeff t ≠ 0 at ht
  have h := AddMonoidAlgebra.support_coeff_mul_subset (unop (y n)) a
    (Finsupp.mem_support_iff.mpr ht)
  obtain ⟨p, hp, q, hq, rfl⟩ := Finset.mem_add.mp h
  have h₁ := hy n p (Finsupp.mem_support_iff.mp hp)
  have h₂ := ringGrade.mp ha q (Finsupp.mem_support_iff.mp hq)
  push_cast
  omega

private abbrev free : GradedRightModule grades.{u} where
  carrier := ModuleCat.of R.{u} F.{u}
  piece := freePiece
  decomposition := freeDecomposition
  smul_mem := free_smul

private def e (i : ℕ) : F.{u} := Finsupp.single i 1

private lemma e_mem (i : ℕ) : e.{u} i ∈ free.piece (-(i : ℤ)) := by
  change e i ∈ freePiece (-(i : ℤ))
  rw [freeGrade]
  intro n t ht
  by_cases hn : i = n
  · subst n
    simp only [e, Finsupp.single_eq_same, unop_one, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.coeff_single] at ht
    have ht0 : t = 0 := by
      by_contra h
      exact ht (Finsupp.single_eq_of_ne h)
    subst t
    simp
  · exact False.elim (ht (by simp [e, Finsupp.single_eq_of_ne (Ne.symm hn)]))

private lemma coeff_grade {y : F.{u}} {j : ℤ} (hy : y ∈ freePiece.{u} j) (i : ℕ) :
    unop (y i) ∈ B.{u} (j + i) := by
  apply ringGrade.mpr
  intro t ht
  have := freeGrade.mp hy i t ht
  omega

private lemma free_ext {X : Type u} [AddCommGroup X] [Module R.{u} X] {f g : F.{u} →ₗ[R.{u}] X}
    (h : ∀ i, f (e.{u} i) = g (e.{u} i)) : f = g := by
  apply Finsupp.lhom_ext
  intro i a
  have he : Finsupp.single i a = a • e i := by simp [e, Finsupp.smul_single]
  rw [he, map_smul, map_smul, h]

private lemma combination_e {X : Type u} [AddCommGroup X] [Module R.{u} X] (v : ℕ → X) (i : ℕ) :
    Finsupp.linearCombination R.{u} v (e.{u} i) = v i := by
  simp [e, Finsupp.linearCombination_single]

private def component {M : GradedRightModule grades.{u}} (j : ℤ) (y : M.carrier) : M.piece j :=
  letI := M.decomposition
  DirectSum.decompose M.piece y j

private lemma component_map {M N : GradedRightModule grades.{u}} (f : GradedHom M N)
    (j : ℤ) (y : M.carrier) :
    f.val (component.{u} j y) = (component.{u} j (f.val y) : N.carrier) := by
  letI := M.decomposition
  letI := N.decomposition
  change f.val (DirectSum.decompose M.piece y j : M.carrier) =
    (DirectSum.decompose N.piece (f.val y) j : N.carrier)
  refine DirectSum.Decomposition.inductionOn M.piece ?_ ?_ ?_ y
  · simp
  · intro i z
    by_cases h : i = j
    · subst i
      rw [DirectSum.decompose_of_mem_same M.piece z.property,
        DirectSum.decompose_of_mem_same N.piece (f.property j z z.property)]
    · rw [DirectSum.decompose_of_mem_ne M.piece z.property h,
        DirectSum.decompose_of_mem_ne N.piece (f.property i z z.property) h, map_zero]
  · intro x y hx hy
    rw [map_add f.val, DirectSum.decompose_add M.piece,
      DirectSum.decompose_add N.piece]
    change f.val ((DirectSum.decompose M.piece x j : M.carrier) +
        (DirectSum.decompose M.piece y j : M.carrier)) =
      (DirectSum.decompose N.piece (f.val x) j : N.carrier) +
        (DirectSum.decompose N.piece (f.val y) j : N.carrier)
    rw [map_add, hx, hy]

private lemma combination_graded {X : GradedRightModule grades.{u}}
    (v : ℕ → X.carrier) (hv : ∀ i : ℕ, v i ∈ X.piece (-(i : ℤ))) :
    ∀ j y, y ∈ free.piece j → Finsupp.linearCombination R.{u} v y ∈ X.piece j := by
  intro j y hy
  change (Finsupp.linearCombination R.{u} v (y : F.{u})) ∈ X.piece j
  rw [Finsupp.linearCombination_apply]
  apply AddSubgroup.sum_mem
  intro i hi
  have hh := X.smul_mem (coeff_grade hy i) (hv i)
  have hj : -(i : ℤ) + (j + i) = j := by omega
  rw [hj] at hh
  exact hh

private lemma free_projective : GradedProjective free.{u} := by
  intro X Y p f hp
  choose v hv using fun i : ℕ => hp (f.val (e i))
  let w : ℕ → X.carrier := fun i => component (-(i : ℤ)) (v i)
  refine ⟨⟨Finsupp.linearCombination R.{u} w, combination_graded w
    (fun i => (component (-(i : ℤ)) (v i)).property)⟩, ?_⟩
  apply free_ext
  intro i
  change p.val (Finsupp.linearCombination R.{u} w (e i)) = f.val (e i)
  rw [combination_e]
  change p.val (component (-(i : ℤ)) (v i)) = _
  rw [component_map p, hv]
  letI := Y.decomposition
  exact DirectSum.decompose_of_mem_same Y.piece (f.property _ _ (e_mem i))

private def x : R.{u} := op (AddMonoidAlgebra.single 1 1)

private lemma x_mem : unop x.{u} ∈ B.{u} 1 :=
  AddMonoidAlgebra.single_mem_gradeBy natDegree 1 1

private def shift : F.{u} →ₗ[R.{u}] F.{u} := Finsupp.lmapDomain R.{u} R.{u} Nat.succ

private def diff : F.{u} →ₗ[R.{u}] F.{u} where
  toFun y := y - x.{u} • shift.{u} y
  map_add' y z := by rw [map_add, smul_add]; abel
  map_smul' a y := by
    change a • y - x.{u} • shift.{u} (a • y) = a • (y - x.{u} • shift.{u} y)
    rw [map_smul, smul_comm x.{u} a]
    exact (smul_sub a y (x.{u} • shift.{u} y)).symm

private lemma diff_e (i : ℕ) : diff.{u} (e.{u} i) = e.{u} i - x.{u} • e.{u} (i + 1) := by
  simp [diff, shift, e, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Nat.succ_eq_add_one]

private lemma diff_zero_coord (y : F.{u}) : diff.{u} y 0 = y 0 := by
  have h : (0 : ℕ) ∉ Set.range Nat.succ := by simp
  simp [diff, shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range y 0 h]

private lemma diff_succ_coord (y : F.{u}) (i : ℕ) : diff.{u} y (i + 1) = y (i + 1) - x.{u} * y i := by
  change y (Nat.succ i) - x * (Finsupp.mapDomain Nat.succ y) (Nat.succ i) = _
  rw [Finsupp.mapDomain_apply Nat.succ_injective]

private lemma diff_injective : Function.Injective diff.{u} := by
  intro y z hyz
  have h : diff.{u} (y - z) = 0 := by rw [map_sub, hyz, sub_self]
  apply sub_eq_zero.mp
  apply Finsupp.ext
  intro i
  induction i with
  | zero => simpa only [diff_zero_coord, Finsupp.zero_apply] using congrArg (fun w : F.{u} => w 0) h
  | succ i hi =>
    have hi' : (y - z) i = 0 := hi.trans Finsupp.zero_apply
    have hs : diff.{u} (y - z) (i + 1) = 0 :=
      (congrArg (fun w : F.{u} => w (i + 1)) h).trans Finsupp.zero_apply
    rw [diff_succ_coord, hi', mul_zero, sub_zero] at hs
    exact hs

private lemma diff_graded : ∀ j y, y ∈ free.piece j → diff.{u} y ∈ free.piece j := by
  have he : diff = Finsupp.linearCombination R.{u} (fun i => e i - x • e (i + 1)) :=
    free_ext (X := F.{u}) (f := diff.{u}) fun i => (diff_e i).trans (combination_e (fun j => e j - x • e (j + 1)) i).symm
  rw [he]
  apply combination_graded
  intro i
  apply (free.piece (-(i : ℤ))).sub_mem (e_mem i)
  have h := free.smul_mem x_mem (e_mem (i + 1))
  have hj : -((i + 1 : ℕ) : ℤ) + 1 = -(i : ℤ) := by omega
  rw [hj] at h
  exact h

private def differential : GradedHom free.{u} free.{u} := ⟨diff, diff_graded⟩

private abbrev image : Submodule R.{u} F.{u} :=
  LinearMap.range (R := R.{u}) (R₂ := R.{u}) (M := F.{u}) (M₂ := F.{u}) diff.{u}

private abbrev Q : Type u := F.{u} ⧸ image.{u}
private abbrev q : F.{u} →ₗ[R.{u}] Q.{u} := image.{u}.mkQ

private lemma q_diff (y : F.{u}) : q.{u} (diff.{u} y) = 0 := by
  have hy : diff y ∈ LinearMap.ker q := by
    rw [Submodule.ker_mkQ]
    exact ⟨y, rfl⟩
  exact hy

private def cokerPiece (j : ℤ) : AddSubgroup Q.{u} :=
  (freePiece j).map q.toAddMonoidHom

private def qPiece (j : ℤ) : freePiece.{u} j →+ cokerPiece.{u} j where
  toFun y := ⟨q y, AddSubgroup.mem_map_of_mem q.toAddMonoidHom y.property⟩
  map_zero' := Subtype.ext (map_zero q)
  map_add' y z := Subtype.ext (map_add q (y : F.{u}) (z : F.{u}))

private def cokerDecompose : Q.{u} →+ ⨁ j, cokerPiece.{u} j := by
  letI : DirectSum.Decomposition freePiece := freeDecomposition
  refine QuotientAddGroup.lift image.{u}.toAddSubgroup
    ((DirectSum.map qPiece).comp (DirectSum.decomposeAddEquiv freePiece).toAddMonoidHom) ?_
  rintro _ ⟨z, rfl⟩
  change DirectSum.map qPiece (DirectSum.decompose freePiece (diff z)) = 0
  apply DirectSum.ext
  intro j
  rw [DirectSum.map_apply, DFinsupp.zero_apply]
  apply Subtype.ext
  change q ((component (M := free) j (differential.{u}.val z)) : F.{u}) = 0
  rw [← component_map differential]
  exact q_diff _

private lemma cokerDecompose_q (z : F.{u}) :
    letI := freeDecomposition.{u}
    cokerDecompose (q z) = DirectSum.map qPiece (DirectSum.decompose freePiece z) := rfl

private def cokerDecomposition : DirectSum.Decomposition cokerPiece.{u} := by
  letI := freeDecomposition
  apply DirectSum.Decomposition.ofAddHom cokerPiece.{u} cokerDecompose.{u}
  · have hc : (DirectSum.coeAddMonoidHom cokerPiece).comp (DirectSum.map qPiece) =
        q.toAddMonoidHom.comp (DirectSum.coeAddMonoidHom freePiece) := by
      apply DirectSum.addHom_ext
      intro j y
      simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
      rfl
    ext y
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective image.{u} y
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, cokerDecompose_q]
    rw [← AddMonoidHom.comp_apply, hc, AddMonoidHom.comp_apply]
    exact congrArg q ((DirectSum.decompose freePiece).left_inv z)
  · apply DirectSum.addHom_ext
    intro j y
    obtain ⟨z, hz, hzy⟩ := AddSubgroup.mem_map.mp y.property
    have he : qPiece j ⟨z, hz⟩ = y := Subtype.ext hzy
    rw [← he]
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply]
    change cokerDecompose (q z) = DirectSum.of _ j (qPiece j ⟨z, hz⟩)
    rw [cokerDecompose_q, DirectSum.decompose_of_mem _ hz, DirectSum.map_of]

private abbrev cokerModule : GradedRightModule grades.{u} where
  carrier := ModuleCat.of R.{u} Q.{u}
  piece := cokerPiece.{u}
  decomposition := cokerDecomposition.{u}
  smul_mem := by
    intro i j a y ha hy
    obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.mp hy
    refine AddSubgroup.mem_map.mpr ⟨op a • z, free_smul ha hz, ?_⟩
    exact map_smul q (op a) z

private def quotient : GradedHom free.{u} cokerModule.{u} :=
  ⟨q, fun _ _ hy => AddSubgroup.mem_map_of_mem q.toAddMonoidHom hy⟩

private lemma q_e_zero_ne : q.{u} (e.{u} 0) ≠ 0 := by
  intro h
  have hk : e 0 ∈ LinearMap.ker q := h
  rw [Submodule.ker_mkQ] at hk
  obtain ⟨y, hy⟩ := hk
  have hall : ∀ i, y i = x ^ i := by
    intro i
    induction i with
    | zero =>
      simpa [diff_zero_coord, e] using congrArg (fun z : F.{u} => z 0) hy
    | succ i hi =>
      have hs := congrArg (fun z : F.{u} => z (i + 1)) hy
      change diff y (i + 1) = e 0 (i + 1) at hs
      rw [diff_succ_coord, hi, e, Finsupp.single_eq_of_ne (by omega), sub_eq_zero] at hs
      simpa only [pow_succ'] using hs
  obtain ⟨i, hi⟩ := y.support.exists_notMem
  have hx : x ≠ 0 := by
    intro hz
    have hh := congrArg (fun a : R.{u} => (unop a).coeff 1) hz
    simpa [x, AddMonoidAlgebra.coeff_single] using hh
  exact pow_ne_zero i hx ((hall i).symm.trans (Finsupp.notMem_support_iff.mp hi))

private lemma coker_nontrivial : Nontrivial cokerModule.carrier :=
  ⟨⟨q (e 0), 0, q_e_zero_ne⟩⟩

private lemma no_projectivity : ¬ GradedProjective cokerModule.{u} := by
  intro hp
  obtain ⟨f, hf⟩ := hp free cokerModule quotient ⟨LinearMap.id, fun _ _ h => h⟩
    (Submodule.mkQ_surjective _)
  let y : ℕ → F.{u} := fun i => f.val (q (e i))
  have hy (i : ℕ) : y i ∈ freePiece (-(i : ℤ)) :=
    f.property _ _ (quotient.property _ _ (e_mem i))
  have hs (i : ℕ) : y i = x • y (i + 1) := by
    have h := q_diff (e i)
    rw [diff_e, map_sub, map_smul, sub_eq_zero] at h
    exact (congrArg f.val h).trans (map_smul f.val _ _)
  have horbit (i : ℕ) : y 0 = x ^ i • y i := by
    induction i with
    | zero => simp
    | succ i hi => rw [hi, hs i, smul_smul, pow_succ]
  have hzero : y 0 = 0 := by
    ext i
    change y 0 i = 0
    have hc := coeff_grade (hy (i + 1)) i
    rw [negative _ (by omega), Submodule.mem_bot] at hc
    have hc' : y (i + 1) i = 0 := MulOpposite.unop_injective hc
    rw [horbit (i + 1), Finsupp.smul_apply, hc', smul_zero]
  have hh : q (y 0) = q (e 0) := LinearMap.congr_fun hf (q (e 0))
  exact q_e_zero_ne (hh.symm.trans (by rw [hzero, map_zero]))

private lemma projective_of_length_zero {M : GradedRightModule grades.{u}}
    (h : HasResolutionOfLength M 0) : GradedProjective M := by
  obtain ⟨P, hP⟩ := h
  have hsub := hP 1 (by omega)
  have hi : Function.Injective P.augmentation.val := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    obtain ⟨w, rfl⟩ := (P.exact₀ z).mp hz
    rw [hsub.elim w 0, map_zero]
  let f := LinearEquiv.ofBijective P.augmentation.val ⟨hi, P.surjective⟩
  let g : GradedHom M (P.term 0) := ⟨f.symm.toLinearMap, by
    intro j z hz
    have hcomp := component_map P.augmentation j (f.symm z)
    change f (component j (f.symm z)) =
      (component j (f (f.symm z)) : M.carrier) at hcomp
    rw [f.apply_symm_apply] at hcomp
    letI := M.decomposition
    have he : f (component j (f.symm z)) = z :=
      hcomp.trans (DirectSum.decompose_of_mem_same M.piece hz)
    have hf : (component j (f.symm z) : (P.term 0).carrier) = f.symm z :=
      f.injective (he.trans (f.apply_symm_apply z).symm)
    exact hf ▸ (component j (f.symm z)).property⟩
  intro X Y p m hp
  let mg : GradedHom (P.term 0) Y :=
    ⟨m.val.comp P.augmentation.val, fun j z hz => m.property j _ (P.augmentation.property j z hz)⟩
  obtain ⟨l, hl⟩ := P.projective 0 X Y p mg hp
  refine ⟨⟨l.val.comp g.val, fun j z hz => l.property j _ (g.property j z hz)⟩, ?_⟩
  ext z
  have hh := LinearMap.congr_fun hl (f.symm z)
  change p.val (l.val (f.symm z)) = m.val (f (f.symm z)) at hh
  rw [f.apply_symm_apply] at hh
  exact hh

private abbrev zeroPieces : ℤ → AddSubgroup PUnit.{u+1} := fun _ => ⊤

private def zeroDecomposition : DirectSum.Decomposition zeroPieces.{u} := by
  refine ⟨fun _ => 0, fun _ => Subsingleton.elim _ _, ?_⟩
  intro y
  apply DirectSum.ext
  intro j
  exact Subtype.ext (Subsingleton.elim (α := PUnit) _ _)

private abbrev zeroModule : GradedRightModule grades.{u} where
  carrier := ModuleCat.of R.{u} PUnit
  piece := zeroPieces
  decomposition := zeroDecomposition
  smul_mem := fun _ _ => trivial

private def zeroHom (M N : GradedRightModule grades.{u}) : GradedHom M N :=
  ⟨0, fun j _ _ => (N.piece j).zero_mem⟩

private lemma zero_projective : GradedProjective zeroModule.{u} := by
  intro X Y p f _
  refine ⟨zeroHom _ _, ?_⟩
  ext z
  rw [Subsingleton.elim z 0, map_zero, map_zero]

private def term : ℕ → GradedRightModule grades.{u}
  | 0 => free.{u}
  | 1 => free.{u}
  | _ + 2 => zeroModule.{u}

private def d : (i : ℕ) → GradedHom (term.{u} (i + 1)) (term.{u} i)
  | 0 => differential.{u}
  | i + 1 => zeroHom.{u} (term.{u} (i + 2)) (term.{u} (i + 1))

private def resolution : ProjectiveResolution cokerModule.{u} where
  term := term
  projective
    | 0 => free_projective
    | 1 => free_projective
    | _ + 2 => zero_projective
  d := d
  augmentation := quotient
  surjective := Submodule.mkQ_surjective _
  exact₀ := LinearMap.exact_iff.mpr (Submodule.ker_mkQ _)
  exact
    | 0 => (LinearMap.exact_zero_iff_injective PUnit.{u+1} diff).mpr diff_injective
    | i + 1 => fun y => by
      constructor
      · intro h
        exact ⟨0, Subsingleton.elim (α := PUnit) _ _⟩
      · intro h
        rfl

private def backward (v : ℕ → R.{u}) : ℕ → ℕ → R.{u}
  | 0, _ => 0
  | n + 1, i => v i + x.{u} * backward v n (i + 1)

private lemma backward_grade (s : ℤ) (v : ℕ → R.{u})
    (hv : ∀ i : ℕ, unop (v i) ∈ B.{u} (-(i : ℤ) + s)) (n i : ℕ) :
    unop (backward.{u} v n i) ∈ B.{u} (-(i : ℤ) + s) := by
  induction n generalizing i with
  | zero => exact (B _).zero_mem
  | succ n ih =>
    change unop (v i) + unop (backward v n (i + 1)) * unop x ∈ B (-(i : ℤ) + s)
    have h := SetLike.mul_mem_graded (A := B) (ih (i + 1)) x_mem
    have he : -((i + 1 : ℕ) : ℤ) + s + 1 = -(i : ℤ) + s := by omega
    rw [he] at h
    exact (B _).add_mem (hv i) h

private lemma toRegular_combination (s : ℤ) (v : ℕ → R.{u})
    (hv : ∀ i : ℕ, unop (v i) ∈ B.{u} (-(i : ℤ) + s)) :
    ∀ j y, y ∈ free.piece j →
      unop (Finsupp.linearCombination R.{u} v y) ∈ B.{u} (j + s) := by
  intro j y hy
  rw [Finsupp.linearCombination_apply]
  let unop' : R.{u} ≃+ A := (MulOpposite.opAddEquiv : A.{u} ≃+ R.{u}).symm
  change unop' (∑ i ∈ (y : F.{u}).support, (y : F.{u}) i • v i) ∈ B (j + s)
  rw [map_sum]
  apply Submodule.sum_mem
  intro i hi
  change unop (v i) * unop ((y : F.{u}) i) ∈ B (j + s)
  have h := SetLike.mul_mem_graded (A := B) (hv i) (coeff_grade hy i)
  have he : -(i : ℤ) + s + (j + i) = j + s := by omega
  rwa [he] at h

private lemma telescope_hom (s : ℤ) (f : ToRegular free.{u} s) :
    ∃ g : ToRegular free.{u} s, g.val.comp diff.{u} = f.val := by
  let v : ℕ → R.{u} := fun i => f.val (e i)
  have hv (i : ℕ) : unop (v i) ∈ B (-(i : ℤ) + s) :=
    f.property _ _ (e_mem i)
  let bound := s.toNat + 1
  let w : ℕ → R.{u} := fun i => backward v (bound - i) i
  have hstep (i : ℕ) : w i - x * w (i + 1) = v i := by
    by_cases hi : i < bound
    · have he : bound - i = (bound - (i + 1)) + 1 := by omega
      dsimp only [w]
      rw [he, backward, add_sub_cancel_right]
    · have he : bound - i = 0 := by omega
      have he' : bound - (i + 1) = 0 := by omega
      have hn : -(i : ℤ) + s < 0 := by dsimp [bound] at hi; omega
      have hz := hv i
      rw [negative _ hn, Submodule.mem_bot] at hz
      have hz' : v i = 0 := MulOpposite.unop_injective hz
      simp [w, he, he', backward, hz']
  refine ⟨⟨Finsupp.linearCombination R.{u} w, toRegular_combination s w
    (fun i => backward_grade s v hv _ i)⟩, ?_⟩
  apply free_ext
  intro i
  change Finsupp.linearCombination R.{u} w (diff (e i)) = v i
  rw [diff_e, map_sub, map_smul, combination_e, combination_e]
  exact hstep i

private lemma has_length_one : HasResolutionOfLength cokerModule.{u} 1 := by
  refine ⟨resolution, ?_⟩
  intro i hi
  cases i with
  | zero => omega
  | succ i =>
    cases i with
    | zero => omega
    | succ i => exact inferInstanceAs (Subsingleton PUnit)

private lemma vanishes (i : ℕ) (hi : i ≠ 0) : GradedExtVanishes cokerModule.{u} i := by
  refine ⟨resolution, ?_⟩
  cases i with
  | zero => exact (hi rfl).elim
  | succ i =>
    cases i with
    | zero =>
      intro s f _
      exact telescope_hom s f
    | succ i =>
      intro s f _
      refine ⟨⟨0, fun _ _ _ => (B _).zero_mem⟩, ?_⟩
      apply LinearMap.ext
      intro y
      have h : y = 0 := Subsingleton.elim (α := PUnit) y 0
      rw [h, map_zero, map_zero]

private theorem counterexample :
    ∃ alg : Algebra K.{v} A.{u},
      letI : Module K.{v} A.{u} := alg.toModule
      ∃ (C : ℤ → Submodule K.{v} A.{u}) (_ : GradedRing C),
        (∀ j < 0, C j = ⊥) ∧
        (∀ j : ℕ, @Module.Finite K.{v} (C (j : ℤ)) _ _ (C (j : ℤ)).module) ∧
        ∃ M : GradedRightModule (fun j => (C j : Set A.{u})),
          Nontrivial M.carrier ∧ HasResolutionOfLength M 1 ∧
          (∀ i, i ≠ 0 → GradedExtVanishes M i) ∧ ¬ HasResolutionOfLength M 0 := by
  let h : K.{v} ≃+* K.{u} := ULift.ringEquiv.trans ULift.ringEquiv.symm
  let hAlg : Algebra K.{v} K.{u} := h.toRingHom.toAlgebra
  letI : Algebra K.{v} K.{u} := hAlg
  letI : Module K.{v} K.{u} := hAlg.toModule
  letI : SMul K.{v} K.{u} := hAlg.toSMul
  let alg : Algebra K.{v} A.{u} := Algebra.compHom A.{u} h.toRingHom
  letI : Algebra K.{v} A.{u} := alg
  letI : Module K.{v} A.{u} := alg.toModule
  letI : SMul K.{v} A.{u} := alg.toSMul
  letI : IsScalarTower K.{v} K.{u} A.{u} := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C : ℤ → Submodule K.{v} A.{u} := fun j => (B.{u} j).restrictScalars K.{v}
  have hC : GradedRing C :=
    { one_mem := SetLike.one_mem_graded (A := B.{u})
      mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded (A := B.{u}) ha hb
      toDecomposition := by
        obtain ⟨decompose, left, right⟩ := (inferInstance : DirectSum.Decomposition B.{u})
        exact ⟨decompose, left, right⟩ }
  refine ⟨alg, C, hC, ?_, ?_, cokerModule, coker_nontrivial,
    has_length_one, vanishes, fun hh => no_projectivity (projective_of_length_zero hh)⟩
  · intro j hj
    change (B.{u} j).restrictScalars K.{v} = ⊥
    rw [negative j hj, Submodule.restrictScalars_bot]
  · intro j
    letI : Module.Finite K.{v} K.{u} :=
      Module.Finite.of_surjective (Algebra.linearMap K.{v} K.{u}) h.surjective
    exact Module.Finite.iff_fg.mpr
      ((Module.Finite.iff_fg.mp (finite j : Module.Finite K.{u} (B.{u} (j : ℤ)))).restrictScalars)

end OMA.MO467031

open OMA.MO467031 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467031.main) := by
  intro h
  obtain ⟨alg, C, hC, hn, hf, M, hM, hdim, hext, hzero⟩ := counterexample
  exact hzero ((@h _ _ _ _ alg C hC hn hf M hM ⟨1, hdim⟩ 0 hext).1)
