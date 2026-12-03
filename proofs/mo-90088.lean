import OMAStatements.S_mo_90088

/- Crux. For every field k and every ring equivalence k ≃+* ZMod 3, the
   Weierstrass curves y² = x³ + x and y² = x³ - x each have exactly four
   k-rational points including infinity. The subtype of k-rational
   points P satisfying P + P = 0 has cardinality two for the first
   curve and four for the second. -/

section

open WeierstrassCurve OMA.S_mo_90088

universe u v

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance : IsLocalRing (ULift.{v} ℤ_[3]) :=
  ULift.ringEquiv.symm.isLocalRing

local instance : FiniteDimensional ℚ_[3] (ULift.{u} ℚ_[3]) :=
  (ULift.algEquiv (R := ℚ_[3])).symm.toLinearEquiv.finiteDimensional

local instance : IsScalarTower ℤ_[3] ℚ_[3] (ULift.{u} ℚ_[3]) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

noncomputable local instance : Algebra (ULift.{v} ℤ_[3]) (ULift.{u} ℚ_[3]) :=
  ULift.algebra' ℤ_[3] (ULift.{u} ℚ_[3])

local instance : IsIntegralClosure (ULift.{v} ℤ_[3]) ℤ_[3] (ULift.{u} ℚ_[3]) where
  algebraMap_injective x y h := ULift.down_injective <|
    IsIntegralClosure.algebraMap_injective ℤ_[3] ℤ_[3] ℚ_[3] (congrArg ULift.down h)
  isIntegral_iff {x} := by
    let e : ULift.{u} ℚ_[3] ≃ₐ[ℤ_[3]] ℚ_[3] := ULift.algEquiv
    rw [← isIntegral_algEquiv e, IsIntegralClosure.isIntegral_iff (A := ℤ_[3])]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨ULift.up y, ULift.down_injective hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨y.down, congrArg ULift.down hy⟩

private def short {A : Type*} [CommRing A] (a : A) : WeierstrassCurve A :=
  ⟨0, 0, 0, a, 0⟩

private theorem short_map {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (a : A) : (short a).map f = short (f a) := by
  simp [short, WeierstrassCurve.map]

private theorem short_elliptic {A : Type*} [CommRing A] (a : A)
    (htwo : IsUnit (2 : A)) (ha : IsUnit a) : (short a).IsElliptic := by
  constructor
  have hdelta : (short a).Δ = -(2 : A) ^ 6 * a ^ 3 := by
    simp only [short, Δ, b₂, b₄, b₆, b₈]
    ring
  rw [hdelta]
  exact ((htwo.pow 6).neg).mul (ha.pow 3)

private theorem short_j {A : Type*} [CommRing A] (a : A)
    [(short a).IsElliptic] : (short a).j = 1728 := by
  have hc6 : (short a).c₆ = 0 := by simp [short, c₆, b₂, b₄, b₆]
  have hc : (short a).c₄ ^ 3 = (short a).Δ * 1728 := by
    simpa only [hc6, pow_two, mul_zero, sub_zero, mul_comm] using
      (short a).c_relation.symm
  rw [j, hc, ← coe_Δ', (short a).Δ'.inv_mul_cancel_left]

private theorem short_equation_mod3 {k : Type*} [Field k] (e : k ≃+* ZMod 3)
    (a x y : k) : (short a).toAffine.Equation x y ↔
      (e y) ^ 2 = (e x) ^ 3 + e a * e x := by
  rw [Affine.equation_iff]
  simp only [short, zero_mul, add_zero]
  rw [← map_pow, ← map_pow, ← map_mul, ← map_add, e.injective.eq_iff]

private theorem short_double {k : Type*} [Field k] [DecidableEq k]
    (h₂ : (2 : k) ≠ 0) (a x y : k) [(short a).IsElliptic]
    (h : (short a).toAffine.Equation x y) :
    (Affine.Point.mk h + Affine.Point.mk h = 0) ↔ y = 0 := by
  unfold Affine.Point.mk
  rw [← eq_neg_iff_add_eq_zero, Affine.Point.neg_some, Affine.Point.some.injEq]
  simp only [true_and, Affine.negY, short, zero_mul, sub_zero]
  rw [eq_neg_iff_add_eq_zero, ← two_mul, mul_eq_zero]
  simp [h₂]

private theorem short_point_card {k : Type*} [Field k] (e : k ≃+* ZMod 3)
    (a : k) [(short a).IsElliptic] :
    Nat.card (short a).toAffine.Point =
      Nat.card (Option {xy : ZMod 3 × ZMod 3 // xy.2 ^ 2 = xy.1 ^ 3 + e a * xy.1}) := by
  refine Nat.card_congr ((short a).toAffine.pointEquiv.trans
    (((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv ?_).optionCongr))
  exact fun xy => short_equation_mod3 e a xy.1 xy.2

private theorem short_torsion_card {k : Type*} [Field k] (e : k ≃+* ZMod 3)
    (a : k) [(short a).IsElliptic] :
    let := Classical.decEq k
    Nat.card {P : (short a).toAffine.Point // P + P = 0} =
      Nat.card (Option {xy : ZMod 3 × ZMod 3 //
        xy.2 ^ 2 = xy.1 ^ 3 + e a * xy.1 ∧ xy.2 = 0}) := by
  let := Classical.decEq k
  have h₂ : (2 : k) ≠ 0 := by
    intro h
    have hn : (2 : ZMod 3) ≠ 0 := by decide
    apply hn
    simpa only [map_ofNat, map_zero] using congrArg e h
  let p : (short a).toAffine.Point → Prop := fun P => P + P = 0
  have p0 : p .zero := by
    change (0 : (short a).toAffine.Point) + 0 = 0
    exact zero_add 0
  refine Nat.card_congr ((Affine.pointEquivSubtype p0).trans
    (((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv ?_).optionCongr))
  intro xy
  have h := short_equation_mod3 e a xy.1 xy.2
  change (∃ he : (short a).toAffine.Equation xy.1 xy.2, p (.mk he)) ↔
    (e xy.2) ^ 2 = (e xy.1) ^ 3 + e a * e xy.1 ∧ e xy.2 = 0
  simp only [p, short_double h₂, h, map_eq_zero, exists_prop]

private theorem counts_mod3 :
    Nat.card (Option {xy : ZMod 3 × ZMod 3 // xy.2 ^ 2 = xy.1 ^ 3 + 1 * xy.1}) = 4 ∧
    Nat.card (Option {xy : ZMod 3 × ZMod 3 // xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1}) = 4 ∧
    Nat.card (Option {xy : ZMod 3 × ZMod 3 //
      xy.2 ^ 2 = xy.1 ^ 3 + 1 * xy.1 ∧ xy.2 = 0}) = 2 ∧
    Nat.card (Option {xy : ZMod 3 × ZMod 3 //
      xy.2 ^ 2 = xy.1 ^ 3 + (-1) * xy.1 ∧ xy.2 = 0}) = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype] <;> decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90088.main) := by
  intro h
  let K := ULift ℚ_[3]
  let R := ULift ℤ_[3]
  have hK := h 3 (by decide) K R 0
  let e := (IsLocalRing.ResidueField.mapEquiv (ULift.ringEquiv : R ≃+* ℤ_[3])).trans
    (PadicInt.residueField (p := 3))
  let r := IsLocalRing.residue R
  have hk : Nat.card (IsLocalRing.ResidueField R) = 3 :=
    (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 3)
  obtain ⟨n, _, hn⟩ := hK hk
  have htwo : IsUnit (2 : R) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro hz
    have ht : (2 : ZMod 3) ≠ 0 := by decide
    apply ht
    simpa only [map_ofNat, map_zero] using congrArg e (show r 2 = 0 from hz)
  let W₁ := short (1 : R)
  let W₂ := short (-1 : R)
  let : W₁.IsElliptic := short_elliptic 1 htwo isUnit_one
  let : W₂.IsElliptic := short_elliptic (-1) htwo isUnit_one.neg
  have hW₁ : W₁.j = 1728 := short_j 1
  have hW₂ : W₂.j = 1728 := short_j (-1)
  have hmap (a : R) [(short a).IsElliptic] :
      Nat.card ((short a).map r).toAffine.Point =
        Nat.card (Option {xy : ZMod 3 × ZMod 3 //
          xy.2 ^ 2 = xy.1 ^ 3 + e (r a) * xy.1}) ∧
      (FullRationalTwoTorsion ((short a).map r) ↔
        Nat.card (Option {xy : ZMod 3 × ZMod 3 //
          xy.2 ^ 2 = xy.1 ^ 3 + e (r a) * xy.1 ∧ xy.2 = 0}) = 4) := by
    let : (short (r a)).IsElliptic := short_map r a ▸
      inferInstanceAs (((short a).map r).IsElliptic)
    rw [short_map]
    exact ⟨short_point_card e (r a), by
      unfold FullRationalTwoTorsion
      rw [short_torsion_card e (r a)]⟩
  obtain ⟨hp₁, hp₂, ht₁, ht₂⟩ := counts_mod3
  obtain ⟨hc₁, hb₁⟩ := hmap 1
  obtain ⟨hc₂, hb₂⟩ := hmap (-1)
  have hm₁ : e (r 1) = 1 := map_one (e.toRingHom.comp r)
  have hm₂ : e (r (-1)) = -1 :=
    (map_neg (e.toRingHom.comp r) (1 : R)).trans (congrArg Neg.neg hm₁)
  rw [hm₁] at hc₁ hb₁
  rw [hm₂] at hc₂ hb₂
  have hs₁ : SpecialReduction (W₁.map r) := by
    exact ⟨hc₁.trans (hp₁.trans (by rw [hk])), by rw [map_j, hW₁, map_ofNat]⟩
  have hs₂ : SpecialReduction (W₂.map r) := by
    exact ⟨hc₂.trans (hp₂.trans (by rw [hk])), by rw [map_j, hW₂, map_ofNat]⟩
  have hd : W₁.j - W₂.j ∈ (IsLocalRing.maximalIdeal R) ^ n := by
    rw [hW₁, hW₂, sub_self]
    exact Submodule.zero_mem _
  have hf := hn W₁ W₂ hs₁ hs₂ hd
  have ht := hb₁.mp (hf.mpr (hb₂.mpr ht₂))
  rw [ht₁] at ht
  exact (by decide : (2 : ℕ) ≠ 4) ht

end
