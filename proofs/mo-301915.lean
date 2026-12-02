import OMAStatements.S_mo_301915

/- Crux. For every universe u, let q be the quotient of the simplicial interval
Δ[1] in SSet.{u} identifying its two constant simplices in every degree, and
let R = AddCommGrpCat.of (ULift.{u} ℤ). There exist group morphisms
l : H₁(codomain q; R) ⟶ R and c : R ⟶ H₁(codomain q; R) such that
H₁(q; R) ≫ l = 0 and c ≫ l = 𝟙 R. -/

namespace OMA.MO301915

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_mo_301915

universe u

private abbrev Simp (A : SimplexCategory) := A ⟶ ⦋1⦌

private def Flat {A : SimplexCategory} (a : Simp A) : Prop :=
  ∃ i : Fin 2, a = SimplexCategory.const A ⦋1⦌ i

private def circleSetoid (A : SimplexCategory) : Setoid (Simp A) where
  r a b := a = b ∨ (Flat a ∧ Flat b)
  iseqv := ⟨fun a => Or.inl rfl, by
    rintro a b (h | ⟨ha, hb⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨hb, ha⟩, by
    rintro a b c (rfl | ⟨ha, hb⟩) h
    · exact h
    · rcases h with rfl | ⟨_, hc⟩
      · exact Or.inr ⟨ha, hb⟩
      · exact Or.inr ⟨ha, hc⟩⟩

private theorem flat_precomp {A B : SimplexCategory} (f : A ⟶ B)
    {a : Simp B} (h : Flat a) : Flat (f ≫ a) := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, by ext j; rfl⟩

private def circlePull {A B : SimplexCategory} (f : A ⟶ B) :
    Quotient (circleSetoid B) → Quotient (circleSetoid A) :=
  Quotient.map (fun a => f ≫ a) (by
    rintro a b (rfl | ⟨ha, hb⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨flat_precomp f ha, flat_precomp f hb⟩)

private abbrev interval : SSet.{u} where
  obj A := ULift.{u} (Simp A.unop)
  map f := TypeCat.ofHom fun a => ⟨f.unop ≫ a.down⟩
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro a
    change ULift.up (𝟙 _ ≫ a.down) = a
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    change ULift.up ((g.unop ≫ f.unop) ≫ a.down) =
      ULift.up (g.unop ≫ f.unop ≫ a.down)
    rw [Category.assoc]

private abbrev circle : SSet.{u} where
  obj A := ULift.{u} (Quotient (circleSetoid A.unop))
  map f := TypeCat.ofHom fun a => ⟨circlePull f.unop a.down⟩
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro a
    obtain ⟨a⟩ := a
    induction a using Quotient.inductionOn with
    | _ a =>
      change ULift.up (Quotient.mk _ (𝟙 _ ≫ a)) = ULift.up (Quotient.mk _ a)
      rw [Category.id_comp]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    obtain ⟨a⟩ := a
    induction a using Quotient.inductionOn with
    | _ a =>
      change ULift.up (Quotient.mk _ ((g.unop ≫ f.unop) ≫ a)) =
        ULift.up (Quotient.mk _ (g.unop ≫ f.unop ≫ a))
      rw [Category.assoc]

private def collapse : interval.{u} ⟶ circle.{u} where
  app _ := TypeCat.ofHom fun a => ⟨Quotient.mk _ a.down⟩
  naturality _ _ _ := rfl

private theorem collapse_surjective (A : SimplexCategoryᵒᵖ) :
    Function.Surjective (collapse.{u}.app A) := by
  rintro ⟨a⟩
  induction a using Quotient.inductionOn with
  | _ a => exact ⟨⟨a⟩, rfl⟩

private abbrev Coeff := AddCommGrpCat.of (ULift.{u} ℤ)

private def vertexWeight (v : Fin 2) : Coeff.{u} ⟶ Coeff.{u} :=
  (v.val : ℤ) • 𝟙 _

private def edgeWeight (a : Simp ⦋1⦌) : Coeff.{u} ⟶ Coeff.{u} :=
  vertexWeight (a.toOrderHom 1) - vertexWeight (a.toOrderHom 0)

private def circleWeight (x : circle.{u} _⦋1⦌) : Coeff.{u} ⟶ Coeff.{u} :=
  Quotient.lift edgeWeight (by
    rintro a b (rfl | ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩)
    · rfl
    · simp [edgeWeight]) x.down

private noncomputable def cochain (X : SSet.{u}) (n : ℕ)
    (w : X _⦋n⦌ → (Coeff.{u} ⟶ Coeff.{u})) :
    (X.chainComplex Coeff.{u}).X n ⟶ Coeff.{u} :=
  Sigma.desc w

private theorem ι_cochain (X : SSet.{u}) (n : ℕ)
    (w : X _⦋n⦌ → (Coeff.{u} ⟶ Coeff.{u})) (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ cochain X n w = w x :=
  Sigma.ι_desc w x

private theorem circleCochain_closed :
    (circle.{u}.chainComplex Coeff.{u}).d 2 1 ≫ cochain circle.{u} 1 circleWeight = 0 := by
  apply SSet.chainComplex_hom_ext
  rintro ⟨a⟩
  induction a using Quotient.inductionOn with
  | _ a =>
    rw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, comp_zero, Fin.sum_univ_three]
    simp only [Preadditive.zsmul_comp, ι_cochain]
    norm_num
    change (vertexWeight (a.toOrderHom 2) - vertexWeight (a.toOrderHom 1)) -
      (vertexWeight (a.toOrderHom 2) - vertexWeight (a.toOrderHom 0)) +
      (vertexWeight (a.toOrderHom 1) - vertexWeight (a.toOrderHom 0)) = 0
    abel

private def intervalWeight (x : interval.{u} _⦋0⦌) : Coeff.{u} ⟶ Coeff.{u} :=
  vertexWeight (x.down.toOrderHom 0)

private theorem pullback_cochain :
    (SSet.chainComplexMap collapse.{u} Coeff.{u}).f 1 ≫ cochain circle.{u} 1 circleWeight =
      (interval.{u}.chainComplex Coeff.{u}).d 1 0 ≫ cochain interval.{u} 0 intervalWeight := by
  apply SSet.chainComplex_hom_ext
  rintro ⟨a⟩
  rw [SSet.ι_chainComplexMap_f_assoc, ι_cochain, SSet.ιChainComplex_d_assoc,
    Preadditive.sum_comp, Fin.sum_univ_two]
  simp only [Preadditive.zsmul_comp, ι_cochain]
  norm_num
  rfl

private def loopEdge : circle.{u} _⦋1⦌ := ⟨Quotient.mk _ (𝟙 ⦋1⦌)⟩

private theorem loop_faces : circle.{u}.δ (0 : Fin 2) loopEdge = circle.{u}.δ 1 loopEdge := by
  change ULift.up (Quotient.mk (circleSetoid ⦋0⦌) (SimplexCategory.δ (0 : Fin 2) ≫ 𝟙 _)) =
    ULift.up (Quotient.mk (circleSetoid ⦋0⦌) (SimplexCategory.δ (1 : Fin 2) ≫ 𝟙 _))
  rw [Category.comp_id, Category.comp_id, SimplexCategory.δ_zero_eq_const,
    SimplexCategory.δ_one_eq_const]
  exact congrArg ULift.up (Quotient.sound (Or.inr ⟨⟨1, rfl⟩, ⟨0, rfl⟩⟩))

private theorem loop_cycle :
    circle.{u}.ιChainComplex (R := Coeff.{u}) loopEdge ≫
      (circle.{u}.chainComplex Coeff.{u}).d 1 0 = 0 := by
  rw [SSet.ιChainComplex_d, Fin.sum_univ_two, loop_faces]
  norm_num

private theorem detector :
    ∃ (l : circle.{u}.homology Coeff.{u} 1 ⟶ Coeff.{u})
      (c : Coeff.{u} ⟶ circle.{u}.homology Coeff.{u} 1),
      SSet.homologyMap collapse.{u} Coeff.{u} 1 ≫ l = 0 ∧ c ≫ l = 𝟙 _ := by
  let K := circle.{u}.chainComplex Coeff.{u}
  let L := interval.{u}.chainComplex Coeff.{u}
  let w := cochain circle.{u} 1 circleWeight
  have hw : (K.sc 1).toCycles ≫ K.iCycles 1 ≫ w = 0 := by
    change (K.sc 1).toCycles ≫ (K.sc 1).iCycles ≫ w = 0
    erw [ShortComplex.toCycles_i_assoc]
    change K.d ((ComplexShape.down ℕ).prev 1) 1 ≫ w = 0
    rw [ChainComplex.prev]
    exact circleCochain_closed
  let l : K.homology 1 ⟶ Coeff.{u} :=
    (K.sc 1).descHomology (K.iCycles 1 ≫ w) hw
  have hl : K.homologyπ 1 ≫ l = K.iCycles 1 ≫ w :=
    ShortComplex.π_descHomology (K.sc 1) _ hw
  let c := K.liftCycles (circle.{u}.ιChainComplex loopEdge) 0
    (ChainComplex.next_nat_succ 0) loop_cycle
  refine ⟨l, c ≫ K.homologyπ 1, ?_, ?_⟩
  · change HomologicalComplex.homologyMap (SSet.chainComplexMap collapse.{u} Coeff.{u}) 1 ≫ l = 0
    rw [← cancel_epi (L.homologyπ 1), HomologicalComplex.homologyπ_naturality_assoc, hl,
      HomologicalComplex.cyclesMap_i_assoc, pullback_cochain,
      HomologicalComplex.iCycles_d_assoc, zero_comp, comp_zero]
  · rw [Category.assoc, hl]
    dsimp only [c, w]
    rw [HomologicalComplex.liftCycles_i_assoc, ι_cochain]
    change edgeWeight (𝟙 ⦋1⦌) = _
    simp [edgeWeight, vertexWeight]

private abbrev innerConst : Type u ⥤ SSet.{u} := Functor.const SimplexCategoryᵒᵖ

private theorem slice_surjective (n k : ℕ) :
    Function.Surjective
      (SSet.homologyMap (Functor.whiskerRight collapse.{u} innerConst.{u} |>.app (op ⦋n⦌))
        Coeff.{u} k) := by
  classical
  let A := op ⦋n⦌
  let s : circle.{u}.obj A ⟶ interval.{u}.obj A :=
    TypeCat.ofHom (fun x => Classical.choose (collapse_surjective A x))
  have hs : s ≫ collapse.{u}.app A = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Classical.choose_spec (collapse_surjective A x)
  have hs' : innerConst.{u}.map s ≫ innerConst.{u}.map (collapse.{u}.app A) = 𝟙 _ := by
    rw [← innerConst.{u}.map_comp, hs, innerConst.{u}.map_id]
  intro y
  refine ⟨SSet.homologyMap (innerConst.{u}.map s) Coeff.{u} k y, ?_⟩
  have he := congrArg (fun f => SSet.homologyMap f Coeff.{u} k) hs'
  rw [SSet.homologyMap_comp, SSet.homologyMap_id] at he
  exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom he) y

private def diagInnerConst (X : SSet.{u}) : diagonal (X ⋙ innerConst.{u}) ≅ X :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B f
    change (X.map f ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ X.map f
    simp)

private theorem diag_collapse :
    diagonalMap (Functor.whiskerRight collapse.{u} innerConst.{u}) ≫
      (diagInnerConst circle.{u}).hom =
    (diagInnerConst interval.{u}).hom ≫ collapse.{u} := by
  ext A x
  rfl

set_option maxHeartbeats 600000 in
private theorem diagonal_not_surjective :
    ¬ Function.Surjective (SSet.homologyMap
      (diagonalMap (Functor.whiskerRight collapse.{u} innerConst.{u})) Coeff.{u} 1) := by
  intro hsurj
  have hepi : Epi (SSet.homologyMap
      (diagonalMap (Functor.whiskerRight collapse.{u} innerConst.{u})) Coeff.{u} 1) :=
    (AddCommGrpCat.epi_iff_surjective _).2 hsurj
  obtain ⟨l, c, hc, hl⟩ := detector.{u}
  have hd := congrArg (fun f => SSet.homologyMap f Coeff.{u} 1) diag_collapse.{u}
  rw [SSet.homologyMap_comp, SSet.homologyMap_comp] at hd
  have hz : SSet.homologyMap (diagInnerConst circle.{u}).hom Coeff.{u} 1 ≫ l = 0 := by
    apply (cancel_epi (SSet.homologyMap
      (diagonalMap (Functor.whiskerRight collapse.{u} innerConst.{u})) Coeff.{u} 1)).1
    rw [← Category.assoc, hd, Category.assoc, hc, comp_zero, comp_zero]
  have hiso : IsIso (SSet.homologyMap (diagInnerConst circle.{u}).hom Coeff.{u} 1) :=
    inferInstanceAs (IsIso ((SSet.homologyFunctor Coeff.{u} 1).map
      (diagInnerConst circle.{u}).hom))
  have hzero : l = 0 := (cancel_epi (SSet.homologyMap
    (diagInnerConst circle.{u}).hom Coeff.{u} 1)).1 (by rw [hz, comp_zero])
  have hi : (𝟙 Coeff.{u}) = 0 := by rw [← hl, hzero, comp_zero]
  have hone := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom hi) (1 : ULift.{u} ℤ)
  exact one_ne_zero hone

end OMA.MO301915

open CategoryTheory OMA.MO301915

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_301915.main) := by
  intro h
  exact diagonal_not_surjective
    (h _ _ (Functor.whiskerRight collapse innerConst) slice_surjective 1)
