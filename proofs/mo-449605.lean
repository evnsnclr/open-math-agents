import OMAStatements.S_mo_449605

/- Crux. For every C : Type u with instances Category.{v} C,
MonoidalCategory C, and BraidedCategory C, every A : C with instances
MonObj A and IsCommMonObj A, and every M : C with instance ModObj A M,
let L := ModObj.smul (M := A) (X := M) and R := (β_ M A).hom ≫ L. Then
  (L ▷ A) ≫ R = (α_ A M A).hom ≫ (A ◁ R) ≫ L.
-/

open CategoryTheory MonoidalCategory BraidedCategory OMA.S_mo_449605

universe v u

namespace OMA.Mo449605

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
variable (A M : C)

private theorem moveCount {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
    (move : BraidMove A M s t f) : s.markedInputs = t.markedInputs := by
  induction move <;> simp_all [TensorTree.markedInputs, Nat.add_assoc, Nat.add_comm]

variable [MonObj A] [ModObj A M]

private def rightAction : M ⊗ A ⟶ M :=
  (β_ M A).hom ≫ ModObj.smul (M := A) (X := M)

private theorem mixedAssoc [IsCommMonObj A] :
    (ModObj.smul (M := A) (X := M) ▷ A) ≫ rightAction A M =
      (α_ A M A).hom ≫ (A ◁ rightAction A M) ≫ ModObj.smul (M := A) (X := M) := by
  simp only [rightAction, braiding_naturality_left_assoc, whiskerLeft_comp, Category.assoc]
  change (β_ (A ⊗ M) A).hom ≫ (A ◁ ModObj.smul (M := A) (X := M)) ≫
      ModObj.smul (M := A) (X := M) = _
  simp only [braiding_tensor_left_hom, Category.assoc]
  rw [← ModObj.mul_smul_self A M, ← comp_whiskerRight_assoc,
    IsCommMonObj.mul_comm, ModObj.mul_smul_self A M]
  simp only [Iso.inv_hom_id_assoc]

private theorem rightAssoc [IsCommMonObj A] :
    (rightAction A M ▷ A) ≫ rightAction A M =
      (α_ M A A).hom ≫ (M ◁ MonObj.mul (X := A)) ≫ rightAction A M := by
  conv_lhs =>
    rw [show rightAction A M ▷ A =
      ((β_ M A).hom ▷ A) ≫ (ModObj.smul (M := A) (X := M) ▷ A) from
        comp_whiskerRight _ _ _, Category.assoc, mixedAssoc]
  conv_rhs =>
    simp only [rightAction, braiding_naturality_right_assoc, braiding_tensor_right_hom,
      Category.assoc, Iso.hom_inv_id_assoc]
  simp only [rightAction, whiskerLeft_comp, Category.assoc, ModObj.mul_smul_self_flip]

private def binary (a b c : Bool) (h : a.toNat + b.toNat = c.toNat) :
    colorObject A M a ⊗ colorObject A M b ⟶ colorObject A M c := by
  cases a <;> cases b <;> cases c
  · exact MonObj.mul (X := A)
  · contradiction
  · contradiction
  · exact ModObj.smul (M := A) (X := M)
  · contradiction
  · exact rightAction A M
  · contradiction
  · contradiction

private theorem binaryAssoc [IsCommMonObj A] (a b c ab bc d : Bool)
    (hab : a.toNat + b.toNat = ab.toNat) (hbc : b.toNat + c.toNat = bc.toNat)
    (hl : ab.toNat + c.toNat = d.toNat) (hr : a.toNat + bc.toNat = d.toNat) :
    (binary A M a b ab hab ▷ colorObject A M c) ≫ binary A M ab c d hl =
      (α_ (colorObject A M a) (colorObject A M b) (colorObject A M c)).hom ≫
        (colorObject A M a ◁ binary A M b c bc hbc) ≫ binary A M a bc d hr := by
  cases a <;> cases b <;> cases c <;> cases ab <;> cases bc <;> cases d <;>
    try contradiction
  · exact MonObj.mul_assoc A
  · exact ModObj.mul_smul_self A M
  · exact mixedAssoc A M
  · exact rightAssoc A M

private theorem binaryCross [IsCommMonObj A]
    (locality : (β_ A M).hom ≫ rightAction A M = ModObj.smul (M := A) (X := M))
    (a b c : Bool) (h : a.toNat + b.toNat = c.toNat)
    (h' : b.toNat + a.toNat = c.toNat) :
    (β_ (colorObject A M a) (colorObject A M b)).hom ≫ binary A M b a c h' =
      binary A M a b c h := by
  cases a <;> cases b <;> cases c <;> try contradiction
  · exact IsCommMonObj.mul_comm A
  · exact locality
  · rfl

private theorem binaryLeftUnit (b : Bool) :
    (MonObj.one (X := A) ▷ colorObject A M b) ≫ binary A M false b b (Nat.zero_add _) =
      (λ_ (colorObject A M b)).hom := by
  cases b
  · exact MonObj.one_mul A
  · exact ModObj.one_smul_self A M

private theorem binaryRightUnit (b : Bool) :
    (colorObject A M b ◁ MonObj.one (X := A)) ≫ binary A M b false b (Nat.add_zero _) =
      (ρ_ (colorObject A M b)).hom := by
  cases b
  · exact MonObj.mul_one A
  · change (M ◁ MonObj.one (X := A)) ≫ rightAction A M = (ρ_ M).hom
    simp only [rightAction, braiding_naturality_right_assoc, ModObj.one_smul_self,
      braiding_leftUnitor]

private def inputColor (t : TensorTree) : Bool := decide (t.markedInputs = 1)

private theorem inputColor_eq {t : TensorTree} {c : Bool}
    (h : t.markedInputs = c.toNat) : inputColor t = c := by
  cases c <;> simp [inputColor, h, Bool.toNat]

private theorem inputColor_count (t : TensorTree) (h : t.markedInputs ≤ 1) :
    t.markedInputs = (inputColor t).toNat := by
  by_cases h₁ : t.markedInputs = 1
  · simp [inputColor, h₁]
  · have h₀ : t.markedInputs = 0 := by omega
    simp [inputColor, h₀]

private theorem toNat_le_one (c : Bool) : c.toNat ≤ 1 := by cases c <;> decide

private theorem leftCount {s t : TensorTree} {c : Bool}
    (h : (TensorTree.node s t).markedInputs = c.toNat) :
    s.markedInputs = (inputColor s).toNat := by
  apply inputColor_count
  have := toNat_le_one c
  change s.markedInputs + t.markedInputs = c.toNat at h
  omega

private theorem rightCount {s t : TensorTree} {c : Bool}
    (h : (TensorTree.node s t).markedInputs = c.toNat) :
    t.markedInputs = (inputColor t).toNat := by
  apply inputColor_count
  have := toNat_le_one c
  change s.markedInputs + t.markedInputs = c.toNat at h
  omega

private theorem nodeCount {s t : TensorTree} {a b c : Bool}
    (hs : s.markedInputs = a.toNat) (ht : t.markedInputs = b.toNat)
    (h : a.toNat + b.toNat = c.toNat) : (TensorTree.node s t).markedInputs = c.toNat := by
  change s.markedInputs + t.markedInputs = c.toNat
  rw [hs, ht, h]

private theorem childSum {s t : TensorTree} {c : Bool}
    (h : (TensorTree.node s t).markedInputs = c.toNat) :
    (inputColor s).toNat + (inputColor t).toNat = c.toNat := by
  rw [← leftCount h, ← rightCount h]
  exact h

private def treeOp (t : TensorTree) (c : Bool) (h : t.markedInputs = c.toNat) :
    t.eval A M ⟶ colorObject A M c := by
  cases t with
  | unit =>
    cases c
    · exact MonObj.one (X := A)
    · contradiction
  | leaf b =>
    cases c <;> cases b <;> first | exact 𝟙 _ | contradiction
  | node s t =>
    exact (treeOp s (inputColor s) (leftCount h) ⊗ₘ
      treeOp t (inputColor t) (rightCount h)) ≫
        binary A M (inputColor s) (inputColor t) c (childSum h)

private theorem treeNode (s t : TensorTree) (a b c : Bool)
    (hs : s.markedInputs = a.toNat) (ht : t.markedInputs = b.toNat)
    (h : a.toNat + b.toNat = c.toNat) :
    treeOp A M (.node s t) c (nodeCount hs ht h) =
      (treeOp A M s a hs ⊗ₘ treeOp A M t b ht) ≫ binary A M a b c h := by
  obtain rfl := (inputColor_eq hs).symm
  obtain rfl := (inputColor_eq ht).symm
  rfl


private theorem treeLeaf (c : Bool) :
    treeOp A M (.leaf c) c rfl = 𝟙 (colorObject A M c) := by
  cases c <;> rfl

private theorem treeBinary (a b c : Bool) (h : a.toNat + b.toNat = c.toNat) :
    treeOp A M (.node (.leaf a) (.leaf b)) c h = binary A M a b c h := by
  rw [treeNode A M (.leaf a) (.leaf b) a b c rfl rfl h]
  simp only [treeLeaf]
  dsimp only [TensorTree.eval]
  rw [id_tensorHom, whiskerLeft_id, Category.id_comp]

private theorem treeEquivariance [IsCommMonObj A]
    (locality : (β_ A M).hom ≫ rightAction A M = ModObj.smul (M := A) (X := M))
    {s t : TensorTree} {f : s.eval A M ⟶ t.eval A M}
    (move : BraidMove A M s t f) (c : Bool)
    (hs : s.markedInputs = c.toNat) (ht : t.markedInputs = c.toNat) :
    f ≫ treeOp A M t c ht = treeOp A M s c hs := by
  induction move generalizing c with
  | reassociate s t r =>
    have hst := leftCount hs
    have hr := rightCount hs
    have hs' := leftCount ht
    have htr := rightCount ht
    have ht' := rightCount hst
    rw [treeNode A M s (.node t r) _ _ c hs' htr (childSum ht),
      treeNode A M (.node s t) r _ _ c hst hr (childSum hs),
      treeNode A M s t _ _ _ hs' ht' (childSum hst),
      treeNode A M t r _ _ _ ht' hr (childSum htr)]
    dsimp only [TensorTree.eval]
    simp only [← tensorHom_comp_whiskerRight, ← tensorHom_comp_whiskerLeft, Category.assoc,
      ← associator_naturality_assoc]
    rw [← binaryAssoc A M _ _ _ _ _ _ (childSum hst) (childSum htr)
      (childSum hs) (childSum ht)]
  | cross s t =>
    have hl := leftCount hs
    have hr := rightCount hs
    have h := childSum hs
    have h' := (Nat.add_comm _ _).trans h
    rw [treeNode A M t s _ _ c hr hl h', treeNode A M s t _ _ c hl hr h]
    dsimp only [TensorTree.eval]
    rw [← braiding_naturality_assoc, binaryCross A M locality _ _ _ h h']
  | removeLeftUnit s =>
    rw [treeNode A M .unit s false c c rfl ht (Nat.zero_add _)]
    change _ = (MonObj.one (X := A) ⊗ₘ treeOp A M s c ht) ≫ _
    rw [tensorHom_def']
    exact (leftUnitor_naturality (treeOp A M s c ht)).symm.trans
      ((congrArg ((𝟙_ C ◁ treeOp A M s c ht) ≫ ·) (binaryLeftUnit A M c)).symm.trans
        (Category.assoc _ _ _).symm)
  | removeRightUnit s =>
    rw [treeNode A M s .unit c false c ht rfl (Nat.add_zero _)]
    change _ = (treeOp A M s c ht ⊗ₘ MonObj.one (X := A)) ≫ _
    rw [MonoidalCategory.tensorHom_def]
    exact (rightUnitor_naturality (treeOp A M s c ht)).symm.trans
      ((congrArg ((treeOp A M s c ht ▷ 𝟙_ C) ≫ ·) (binaryRightUnit A M c)).symm.trans
        (Category.assoc _ _ _).symm)
  | tensorLeft r move ih =>
    rename_i s t f
    have hl := leftCount hs
    have hSrc := rightCount hs
    have hTgt := (moveCount A M move).symm.trans hSrc
    have h := childSum hs
    rw [treeNode A M r t _ _ c hl hTgt h, treeNode A M r s _ _ c hl hSrc h]
    dsimp only [TensorTree.eval]
    rw [whiskerLeft_comp_tensorHom_assoc, ih (inputColor s) hSrc hTgt]
  | tensorRight r move ih =>
    rename_i s t f
    have hSrc := leftCount hs
    have hTgt := (moveCount A M move).symm.trans hSrc
    have hr := rightCount hs
    have h := childSum hs
    rw [treeNode A M t r _ _ c hTgt hr h, treeNode A M s r _ _ c hSrc hr h]
    dsimp only [TensorTree.eval]
    rw [whiskerRight_comp_tensorHom_assoc, ih (inputColor s) hSrc hTgt]

end OMA.Mo449605

open OMA.Mo449605 in
theorem OMA.solution : type_of% @OMA.S_mo_449605.main := by
  intro C _ _ _ A _ _ M _
  constructor
  · intro locality
    refine ⟨{
      operation := treeOp A M
      identity := treeLeaf A M
      unit := rfl
      multiplication := treeBinary A M false false false rfl
      leftAction := treeBinary A M false true true rfl
      substitution := ?_
      equivariance := treeEquivariance A M locality }⟩
    intro s t a b c hs ht h
    rw [treeBinary]
    exact treeNode A M s t a b c hs ht h
  · rintro ⟨moduleStructure⟩
    have h₁ := moduleStructure.equivariance
      (BraidMove.cross (.leaf false) (.leaf true)) true rfl rfl
    have h₂ := moduleStructure.equivariance
      (BraidMove.cross (.leaf true) (.leaf false)) true rfl rfl
    have h₁' : (β_ A M).hom ≫
        moduleStructure.operation (.node (.leaf true) (.leaf false)) true rfl =
        ModObj.smul (M := A) (X := M) := h₁.trans moduleStructure.leftAction
    have h₂' : (β_ M A).hom ≫ ModObj.smul (M := A) (X := M) =
        moduleStructure.operation (.node (.leaf true) (.leaf false)) true rfl :=
      (congrArg (fun k : A ⊗ M ⟶ M => (β_ M A).hom ≫ k) moduleStructure.leftAction).symm.trans h₂
    exact (congrArg ((β_ A M).hom ≫ ·) h₂').trans h₁'
