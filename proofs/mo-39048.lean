import OMAStatements.S_mo_39048

/- Crux. There exist a division ring A, rings B and C, ring homomorphisms
f : B →+* A and g : C →+* A, and functions u : Bool → Bˣ and v : Bool → Cˣ
such that for every b : B and c : C, f b and g c commute. Put
U := (Units.map f.toMonoidHom).comp (FreeGroup.lift u) and
V := (Units.map g.toMonoidHom).comp (FreeGroup.lift v). For all
p q p' q' : FreeGroup Bool, U p * V q = U p' * V q' implies p = p' and q = q'. -/

namespace Mo39048

open Multiplicative

private structure Twisted (A H : Type*) (c : H → H → A) where
  value : A
  base : H

private theorem Twisted.ext {A H : Type*} {c : H → H → A} {x y : Twisted A H c}
    (hv : x.value = y.value) (hb : x.base = y.base) : x = y := by
  cases x
  cases y
  cases hv
  cases hb
  rfl

private abbrev act {A H : Type*} [Ring A] [Group H] (ρ : H →* Aˣ) (g : H) (a : A) :=
  (ρ g : A) * a

section Twisted

variable {A H : Type*} [Ring A] [Group H]
variable (ρ : H →* Aˣ) (c : H → H → A)
variable (cl : ∀ g, c 1 g = 0) (cr : ∀ g, c g 1 = 0)
variable (cc : ∀ g h k, c g h + c (g * h) k = act ρ g (c h k) + c g (h * k))

private abbrev twistedGroup : Group (Twisted A H c) := by
  letI : One (Twisted A H c) := ⟨⟨0, 1⟩⟩
  letI : Mul (Twisted A H c) :=
    ⟨fun x y ↦ ⟨x.value + act ρ x.base y.value + c x.base y.base, x.base * y.base⟩⟩
  letI : Inv (Twisted A H c) :=
    ⟨fun x ↦ ⟨-(act ρ x.base⁻¹ x.value + c x.base⁻¹ x.base), x.base⁻¹⟩⟩
  refine Group.ofLeftAxioms ?_ ?_ ?_
  · intro a b d
    apply Twisted.ext
    · change a.value + act ρ a.base b.value + c a.base b.base +
        act ρ (a.base * b.base) d.value + c (a.base * b.base) d.base =
        a.value + act ρ a.base (b.value + act ρ b.base d.value + c b.base d.base) +
          c a.base (b.base * d.base)
      simp only [act, map_mul, Units.val_mul, mul_assoc, mul_add]
      have hc := cc a.base b.base d.base
      change c a.base b.base + c (a.base * b.base) d.base =
        (ρ a.base : A) * c b.base d.base + c a.base (b.base * d.base) at hc
      calc
        _ = a.value + (ρ a.base : A) * b.value + (ρ a.base : A) * ((ρ b.base : A) * d.value) +
            (c a.base b.base + c (a.base * b.base) d.base) := by abel
        _ = _ := by rw [hc]; abel
    · exact mul_assoc _ _ _
  · intro a
    cases a
    apply Twisted.ext
    · change 0 + act ρ 1 _ + c 1 _ = _
      simp [act, cl]
    · exact one_mul _
  · intro a
    apply Twisted.ext
    · change -(act ρ a.base⁻¹ a.value + c a.base⁻¹ a.base) +
        act ρ a.base⁻¹ a.value + c a.base⁻¹ a.base = 0
      abel
    · exact inv_mul_cancel _

private def twistedExtension (inj : Function.Injective ρ) :
    letI := twistedGroup ρ c cl cc
    GroupExtension (Multiplicative A) (Twisted A H c) ρ.range := by
  letI := twistedGroup ρ c cl cc
  refine
    { inl := { toFun := fun a ↦ ⟨a.toAdd, 1⟩, map_one' := rfl, map_mul' := ?_ }
      rightHom := ρ.rangeRestrict.comp { toFun := Twisted.base, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
      inl_injective := ?_
      range_inl_eq_ker_rightHom := ?_
      rightHom_surjective := ?_ }
  · intro x y
    apply Twisted.ext
    · change x.toAdd + y.toAdd = x.toAdd + act ρ 1 y.toAdd + c 1 1
      simp [act, cl]
    · exact (one_mul _).symm
  · intro x y h
    exact congrArg Twisted.value h
  · ext x
    change (∃ a : Multiplicative A, (⟨a.toAdd, 1⟩ : Twisted A H c) = x) ↔
      ρ.rangeRestrict x.base = 1
    constructor
    · rintro ⟨a, rfl⟩
      exact map_one _
    · intro h
      have hb : x.base = 1 := inj ((congrArg Subtype.val h).trans (map_one ρ).symm)
      exact ⟨ofAdd x.value, by cases x; cases hb; rfl⟩
  · intro x
    obtain ⟨g, hg⟩ := ρ.rangeRestrict_surjective x
    exact ⟨⟨0, g⟩, hg⟩

include cr in
private theorem twisted_conj (inj : Function.Injective ρ) (e : Twisted A H c) (a : A) :
    letI := twistedGroup ρ c cl cc
    let S := twistedExtension ρ c cl cc inj
    e * S.inl (ofAdd a) * e⁻¹ =
      S.inl (ofAdd (((S.rightHom e : ρ.range) : Aˣ).val * a)) := by
  letI := twistedGroup ρ c cl cc
  let S := twistedExtension ρ c cl cc inj
  apply (mul_inv_eq_iff_eq_mul).mpr
  have hin (b : A) : S.inl (ofAdd b) = ⟨b, 1⟩ := rfl
  have hright : (((S.rightHom e : ρ.range) : Aˣ).val : A) = (ρ e.base : A) := rfl
  change e * S.inl (ofAdd a) = S.inl (ofAdd (((S.rightHom e : ρ.range) : Aˣ).val * a)) * e
  rw [hright, hin, hin]
  apply Twisted.ext
  · change e.value + act ρ e.base a + c e.base 1 =
      act ρ e.base a + act ρ 1 e.value + c 1 e.base
    simp only [act, cl, cr, map_one, Units.val_one, one_mul, add_zero]
    exact add_comm _ _
  · change e.base * 1 = 1 * e.base
    simp

end Twisted

private def affineAction (B : Type*) [Ring B] : Bˣ →* MulAut (Multiplicative B) where
  toFun u :=
    { toFun := fun x ↦ ofAdd ((u : B) * x.toAdd)
      invFun := fun x ↦ ofAdd (((u⁻¹ : Bˣ) : B) * x.toAdd)
      left_inv := fun x ↦ by
        change ((u⁻¹ : Bˣ) : B) * ((u : B) * x.toAdd) = x.toAdd
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun x ↦ by
        change (u : B) * (((u⁻¹ : Bˣ) : B) * x.toAdd) = x.toAdd
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      map_mul' := fun x y ↦ mul_add (u : B) x.toAdd y.toAdd }
  map_one' := by
    ext x
    exact one_mul x.toAdd
  map_mul' := by
    intro u v
    ext x
    exact mul_assoc (u : B) (v : B) x.toAdd

private abbrev F := FreeGroup Bool

private def affineLift {B : Type*} [Ring B] (u : Bool → Bˣ) :
    F →* (Multiplicative B ⋊[affineAction B] Bˣ) :=
  FreeGroup.lift fun i ↦ ⟨ofAdd (if i then 1 else 0), u i⟩

private def delta {B : Type*} [Ring B] (u : Bool → Bˣ) (p : F) : B :=
  (affineLift u p).left.toAdd

private theorem delta_mul {B : Type*} [Ring B] (u : Bool → Bˣ) (p q : F) :
    delta u (p * q) = delta u p + (FreeGroup.lift u p : Bˣ).val * delta u q := by
  have h : ((SemidirectProduct.rightHom (φ := affineAction B)).comp (affineLift u)) = FreeGroup.lift u := by
    apply FreeGroup.ext_hom
    intro i
    simp [affineLift]
  have hp : (affineLift u p).right = FreeGroup.lift u p :=
    DFunLike.congr_fun h p
  rw [delta, map_mul]
  change delta u p + ((affineLift u p).right : B) * delta u q = _
  rw [hp]

private theorem delta_one {B : Type*} [Ring B] (u : Bool → Bˣ) : delta u 1 = 0 := by
  rw [delta, map_one]
  rfl

private theorem delta_of {B : Type*} [Ring B] (u : Bool → Bˣ) (i : Bool) :
    delta u (FreeGroup.of i) = if i then 1 else 0 := by
  simp [delta, affineLift]

section Obstruction

variable {A B C : Type*} [DivisionRing A] [Ring B] [Ring C]
variable (f : B →+* A) (g : C →+* A)
variable (u : Bool → Bˣ) (v : Bool → Cˣ)
variable (comm : ∀ x y, Commute (f x) (g y))

private abbrev α (p : F) : A := f (FreeGroup.lift u p : Bˣ).val
private abbrev β (q : F) : A := g (FreeGroup.lift v q : Cˣ).val
private abbrev d (p : F) : A := f (delta u p)
private abbrev e (q : F) : A := g (delta v q)

private def representation : (F × F) →* Aˣ where
  toFun x := Units.map f.toMonoidHom (FreeGroup.lift u x.1) *
    Units.map g.toMonoidHom (FreeGroup.lift v x.2)
  map_one' := by simp
  map_mul' := by
    intro x y
    apply Units.ext
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Units.val_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    have h := (comm (FreeGroup.lift u y.1 : Bˣ).val (FreeGroup.lift v x.2 : Cˣ).val).eq
    simp only [mul_assoc]
    rw [← mul_assoc (β g v x.2), ← h, mul_assoc]

private theorem rep_val (x : F × F) :
    (representation f g u v comm x : A) = α f u x.1 * β g v x.2 := rfl

-- The two crossed homomorphisms give a cocycle on the direct product.
private def cocycle (x y : F × F) : A := α f u x.1 * d f u y.1 * e g v x.2

private theorem cocycle_left (x : F × F) : cocycle f g u v 1 x = 0 := by
  simp [cocycle, d, e, delta_one]

private theorem cocycle_right (x : F × F) : cocycle f g u v x 1 = 0 := by
  simp [cocycle, d, e, delta_one]

private theorem cocycle_condition (x y z : F × F) :
    cocycle f g u v x y + cocycle f g u v (x * y) z =
    act (representation f g u v comm) x (cocycle f g u v y z) + cocycle f g u v x (y * z) := by
  have hc : Commute (α f u y.1 * d f u z.1) (β g v x.2) :=
    (comm _ _).mul_left (comm _ _)
  simp only [cocycle, act, rep_val, Prod.fst_mul, Prod.snd_mul]
  simp only [α, β, d, e, delta_mul, map_mul, Units.val_mul, map_add]
  simp only [mul_assoc, mul_add, add_mul]
  rw [← mul_assoc (β g v x.2) (α f u y.1),
    ← mul_assoc (β g v x.2 * α f u y.1), mul_assoc (β g v x.2) (α f u y.1),
    ← hc.eq]
  noncomm_ring

private abbrev first (i : Bool) : F × F := (FreeGroup.of i, 1)
private abbrev second (j : Bool) : F × F := (1, FreeGroup.of j)

private theorem obstruction
    (inj : Function.Injective (representation f g u v comm)) :
    letI := twistedGroup (representation f g u v comm) (cocycle f g u v)
      (cocycle_left f g u v) (cocycle_condition f g u v comm)
    ¬ Nonempty (twistedExtension (representation f g u v comm) (cocycle f g u v)
      (cocycle_left f g u v) (cocycle_condition f g u v comm) inj).Splitting := by
  let ρ := representation f g u v comm
  let c := cocycle f g u v
  letI := twistedGroup ρ c (cocycle_left f g u v) (cocycle_condition f g u v comm)
  let S := twistedExtension ρ c (cocycle_left f g u v) (cocycle_condition f g u v comm) inj
  change ¬ Nonempty S.Splitting
  rintro ⟨s⟩
  let t := s.toMonoidHom.comp ρ.rangeRestrict
  have tbase (x : F × F) : (t x).base = x := by
    apply (MonoidHom.rangeRestrict_injective_iff.mpr inj)
    change S.rightHom (s (ρ.rangeRestrict x)) = ρ.rangeRestrict x
    exact s.rightHom_splitting (ρ.rangeRestrict x)
  let a (i : Bool) := α f u (FreeGroup.of i)
  let b (i : Bool) := β g v (FreeGroup.of i)
  have ra (i : Bool) : (ρ (first i) : A) = a i := by simp [ρ, rep_val, a, β]
  have rb (i : Bool) : (ρ (second i) : A) = b i := by simp [ρ, rep_val, b, α]
  have ha : a false - 1 ≠ 0 := by
    intro h
    have hu : ρ (first false) = 1 := Units.ext (by rw [ra]; exact sub_eq_zero.mp h)
    have he : first false = 1 := inj (hu.trans (map_one ρ).symm)
    exact FreeGroup.of_ne_one false (congrArg Prod.fst he)
  have hb : b false - 1 ≠ 0 := by
    intro h
    have hu : ρ (second false) = 1 := Units.ext (by rw [rb]; exact sub_eq_zero.mp h)
    have he : second false = 1 := inj (hu.trans (map_one ρ).symm)
    exact FreeGroup.of_ne_one false (congrArg Prod.snd he)
  -- Conjugate the proposed section so that its first generator has zero kernel coordinate.
  let k : A := (a false - 1)⁻¹ * (t (first false)).value
  let K : Twisted A (F × F) c := ⟨k, 1⟩
  let t' := (MulAut.conj K).toMonoidHom.comp t
  have t'base (x : F × F) : (t' x).base = x := by
    change (1 * (t x).base) * 1⁻¹ = x
    simp [tbase]
  have t'zero : (t' (first false)).value = 0 := by
    have hh : t' (first false) = ⟨0, first false⟩ := by
      change K * t (first false) * K⁻¹ = _
      apply (mul_inv_eq_iff_eq_mul).mpr
      apply Twisted.ext
      · change k + act ρ 1 (t (first false)).value + c 1 (t (first false)).base =
          0 + act ρ (first false) k + c (first false) 1
        have hk : (a false - 1) * k = (t (first false)).value := by
          simp [k, ha]
        rw [sub_mul, one_mul] at hk
        simp only [act, ra, map_one, Units.val_one, one_mul, c, cocycle_left,
          cocycle_right, add_zero, zero_add]
        rw [← hk]
        abel
      · change 1 * (t (first false)).base = first false * 1
        simp [tbase]
    exact congrArg Twisted.value hh
  have equations (i j : Bool) :
      (a i - 1) * (t' (second j)).value - (b j - 1) * (t' (first i)).value =
        if i && j then 1 else 0 := by
    have hc : first i * second j = second j * first i := by
      ext <;> simp [first, second]
    have h := congrArg (fun x ↦ (t' x).value) hc
    rw [map_mul, map_mul] at h
    change (t' (first i)).value + act ρ (t' (first i)).base (t' (second j)).value +
      c (t' (first i)).base (t' (second j)).base =
      (t' (second j)).value + act ρ (t' (second j)).base (t' (first i)).value +
        c (t' (second j)).base (t' (first i)).base at h
    simp only [t'base, act, ra, rb] at h
    have hl : c (first i) (second j) = 0 := by simp [c, cocycle, d, e, delta_one]
    have hr : c (second j) (first i) = if i && j then 1 else 0 := by
      cases i <;> cases j <;> simp [c, cocycle, α, d, e, delta_of]
    rw [hl, hr, add_zero] at h
    rw [sub_mul, sub_mul, one_mul, one_mul]
    have heq := congrArg (fun x : A ↦ x - ((t' (second j)).value + b j * (t' (first i)).value)) h
    convert heq using 1 <;> abel
  have vv (j : Bool) : (t' (second j)).value = 0 := by
    have h := equations false j
    simp only [t'zero, mul_zero, sub_zero, Bool.false_and, Bool.false_eq_true, if_false] at h
    exact (mul_eq_zero.mp h).resolve_left ha
  have uu : (t' (first true)).value = 0 := by
    have h := equations true false
    simp [vv] at h
    exact h.resolve_left hb
  have hf := equations true true
  simp [vv, uu] at hf

end Obstruction

-- Transport the concrete counterexample to the two universes in the statement.
private theorem liftedContradiction.{u,v} {A E : Type} [DivisionRing A] [Group E]
    (G : Subgroup Aˣ) (S : GroupExtension (Multiplicative A) E G)
    (actS : ∀ (e : E) (a : A), e * S.inl (ofAdd a) * e⁻¹ =
      S.inl (ofAdd (((S.rightHom e : G) : Aˣ).val * a)))
    (nonsplit : ¬ Nonempty S.Splitting) (h : type_of% @OMA.S_mo_39048.main.{u,v}) :
    False := by
  let m : E ≃* ULift.{v} E :=
    { Equiv.ulift.symm with map_mul' := fun _ _ ↦ rfl }
  let n : Multiplicative (ULift.{u} A) ≃* Multiplicative A :=
    { toFun := fun a ↦ ofAdd a.toAdd.down
      invFun := fun a ↦ ofAdd ⟨a.toAdd⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let U : Aˣ ≃* (ULift.{u} A)ˣ := Units.mapEquiv ULift.ringEquiv.symm.toMulEquiv
  let G' := G.map U.toMonoidHom
  let j : G ≃* G' := G.equivMapOfInjective U.toMonoidHom U.injective
  let S' : GroupExtension (Multiplicative (ULift.{u} A)) (ULift.{v} E) G' := {
    inl := m.toMonoidHom.comp (S.inl.comp n.toMonoidHom)
    rightHom := j.toMonoidHom.comp (S.rightHom.comp m.symm.toMonoidHom)
    inl_injective := m.injective.comp (S.inl_injective.comp n.injective)
    range_inl_eq_ker_rightHom := by
      ext z
      change (∃ x, m (S.inl (n x)) = z) ↔ j (S.rightHom (m.symm z)) = 1
      constructor
      · rintro ⟨x, rfl⟩
        rw [m.symm_apply_apply, ← map_one j]
        apply congrArg j
        have hz : S.inl (n x) ∈ S.inl.range := ⟨_, rfl⟩
        rwa [S.range_inl_eq_ker_rightHom] at hz
      · intro hz
        have hk : m.symm z ∈ S.rightHom.ker := j.injective (hz.trans (map_one j).symm)
        rw [← S.range_inl_eq_ker_rightHom] at hk
        obtain ⟨x, hx⟩ := hk
        exact ⟨n.symm x, by rw [n.apply_symm_apply, hx, m.apply_symm_apply]⟩
    rightHom_surjective := j.surjective.comp (S.rightHom_surjective.comp m.symm.surjective) }
  obtain ⟨s⟩ := h (ULift.{u} A) G' (ULift.{v} E) S' (by
    intro e a
    apply m.symm.injective
    exact actS e.down a.down)
  apply nonsplit
  refine ⟨{ toMonoidHom := m.symm.toMonoidHom.comp (s.toMonoidHom.comp j.toMonoidHom)
            rightInverse_rightHom := ?_ }⟩
  intro x
  apply j.injective
  exact s.rightHom_splitting (j x)


open Multiplicative
open scoped MonoidAlgebra nonZeroDivisors

-- Work over the rational group algebra of two copies of the Klein bottle group.
private def kleinAction : Multiplicative ℤ →* MulAut (Multiplicative ℤ) where
  toFun n :=
    if n.toAdd % 2 = 0 then 1 else
      { toFun := Inv.inv
        invFun := Inv.inv
        left_inv := inv_inv
        right_inv := inv_inv
        map_mul' := mul_inv }
  map_one' := by rfl
  map_mul' := by
    intro a b
    have hab : (a * b).toAdd = a.toAdd + b.toAdd := rfl
    simp only [hab]
    by_cases ha : a.toAdd % 2 = 0 <;> by_cases hb : b.toAdd % 2 = 0
    · rw [if_pos (by omega), if_pos ha, if_pos hb, mul_one]
    · rw [if_neg (by omega), if_pos ha, if_neg hb, one_mul]
    · rw [if_neg (by omega), if_neg ha, if_pos hb, mul_one]
    · rw [if_pos (by omega), if_neg ha, if_neg hb]
      ext x
      exact (inv_inv x).symm

private abbrev K := Multiplicative ℤ ⋊[kleinAction] Multiplicative ℤ

private def kleinCoords : K ≃ ℤ × ℤ where
  toFun x := (x.right.toAdd, x.left.toAdd)
  invFun x := ⟨ofAdd x.2, ofAdd x.1⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl

private theorem klein_mul_right (x y : K) :
    (kleinCoords (x * y)).1 = (kleinCoords x).1 + (kleinCoords y).1 := rfl

private theorem klein_mul_left (x y : K) :
    (kleinCoords (x * y)).2 = (kleinCoords x).2 +
      if (kleinCoords x).1 % 2 = 0 then (kleinCoords y).2 else -(kleinCoords y).2 := by
  change x.left.toAdd + (kleinAction x.right y.left).toAdd =
    x.left.toAdd + if x.right.toAdd % 2 = 0 then y.left.toAdd else -y.left.toAdd
  unfold kleinAction
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  split <;> rfl

private instance : UniqueProds K := by
  letI : LinearOrder K := LinearOrder.lift' (fun x ↦ toLex (kleinCoords x))
    (toLex.injective.comp kleinCoords.injective)
  letI : MulRightStrictMono K := ⟨by
    intro z x y h
    change toLex (kleinCoords x) < toLex (kleinCoords y) at h
    change toLex (kleinCoords (x * z)) < toLex (kleinCoords (y * z))
    simp only [Prod.Lex.lt_iff, ofLex_toLex, klein_mul_right, klein_mul_left] at h ⊢
    rcases h with h | ⟨h₁, h₂⟩
    · exact Or.inl (add_lt_add_left h _)
    · exact Or.inr ⟨by rw [h₁], by rw [h₁]; exact add_lt_add_left h₂ _⟩⟩
  infer_instance

private abbrev KG := K × K
private abbrev R := MonoidAlgebra ℚ KG

private def coords : KG ≃ (ℤ × ℤ) × (ℤ × ℤ) :=
  Equiv.prodCongr kleinCoords kleinCoords

private noncomputable def interval (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n

private noncomputable def box (n : ℕ) : Finset KG :=
  let i := interval n
  ((i.product i).product (i.product i)).map coords.symm.toEmbedding

private theorem mem_box (z : KG) (n : ℕ) :
    z ∈ box n ↔
      (kleinCoords z.1).1 ∈ interval n ∧ (kleinCoords z.1).2 ∈ interval n ∧
      (kleinCoords z.2).1 ∈ interval n ∧ (kleinCoords z.2).2 ∈ interval n := by
  simp [box, coords, and_assoc]

private theorem box_mul {x y : KG} {m n : ℕ} (hx : x ∈ box m) (hy : y ∈ box n) :
    x * y ∈ box (m + n) := by
  simp only [mem_box, interval, Finset.mem_Icc] at hx hy ⊢
  simp only [Prod.fst_mul, Prod.snd_mul, klein_mul_right, klein_mul_left, Nat.cast_add]
  rcases hx with ⟨hx₁, hx₂, hx₃, hx₄⟩
  rcases hy with ⟨hy₁, hy₂, hy₃, hy₄⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> omega

private theorem card_box (n : ℕ) : (box n).card = (2 * n + 1)^4 := by
  have hn : (interval n).card = 2 * n + 1 := by
    rw [interval, Int.card_Icc]
    omega
  rw [box, Finset.card_map]
  change ((interval n ×ˢ interval n) ×ˢ (interval n ×ˢ interval n)).card = _
  simp only [Finset.card_product, hn]
  ring

private theorem bounded_support (r s : R) : ∃ n : ℕ,
    r.coeff.support ⊆ box n ∧ s.coeff.support ⊆ box n := by
  classical
  let bound (x : KG) : ℕ :=
    (kleinCoords x.1).1.natAbs + (kleinCoords x.1).2.natAbs +
      (kleinCoords x.2).1.natAbs + (kleinCoords x.2).2.natAbs
  let T := r.coeff.support ∪ s.coeff.support
  refine ⟨T.sup bound, ?_, ?_⟩
  all_goals
    intro x hx
    have ht : x ∈ T := by simp [T, hx]
    have h := Finset.le_sup (f := bound) ht
    change (kleinCoords x.1).1.natAbs + (kleinCoords x.1).2.natAbs +
      (kleinCoords x.2).1.natAbs + (kleinCoords x.2).2.natAbs ≤ T.sup bound at h
    simp only [mem_box, interval, Finset.mem_Icc]
    omega

private noncomputable def coeffs : R ≃ₗ[ℚ] (KG →₀ ℚ) :=
  { MonoidAlgebra.coeffAddEquiv with map_smul' := fun _ _ ↦ rfl }

private noncomputable def boxSpace (n : ℕ) : Submodule ℚ R :=
  (Finsupp.supported ℚ ℚ (box n : Set KG)).comap coeffs.toLinearMap

private theorem mem_boxSpace (n : ℕ) (x : R) :
    x ∈ boxSpace n ↔ x.coeff.support ⊆ box n := Iff.rfl

private noncomputable def boxEquiv (n : ℕ) : boxSpace n ≃ₗ[ℚ] (↥(box n) →₀ ℚ) :=
  (coeffs.submoduleMap (boxSpace n)).trans <|
    (LinearEquiv.ofEq _ _ (Submodule.map_comap_eq_of_surjective
      coeffs.surjective _)).trans <|
    Finsupp.supportedEquivFinsupp _

private instance (n : ℕ) : Module.Finite ℚ (boxSpace n) :=
  Module.Finite.of_injective (boxEquiv n).toLinearMap (boxEquiv n).injective

private theorem rank_box (n : ℕ) : Module.finrank ℚ (boxSpace n) = (2 * n + 1)^4 := by
  rw [(boxEquiv n).finrank_eq, Module.finrank_finsupp_self, Fintype.card_coe, card_box]

private theorem boxSpace_mul {m n : ℕ} {x y : R}
    (hx : x ∈ boxSpace m) (hy : y ∈ boxSpace n) : x * y ∈ boxSpace (m+n) := by
  classical
  rw [mem_boxSpace]
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset x y hz)
  exact box_mul ((mem_boxSpace m x).mp hx ha) ((mem_boxSpace n y).mp hy hb)

private theorem ore_exists (r s : R) (hs : s ≠ 0) :
    ∃ a b : R, a ≠ 0 ∧ a * r = b * s := by
  classical
  obtain ⟨m, hr, hsupp⟩ := bounded_support r s
  -- Two copies of the smaller support box have greater dimension than the product box.
  let n := 16*m
  let mulRight (z : R) : R →ₗ[ℚ] R := LinearMap.mulRight ℚ z
  let L : boxSpace n × boxSpace n →ₗ[ℚ] R :=
    ((mulRight r).comp (boxSpace n).subtype).comp (LinearMap.fst ℚ _ _) -
    ((mulRight s).comp (boxSpace n).subtype).comp (LinearMap.snd ℚ _ _)
  have hL (x : boxSpace n × boxSpace n) : L x ∈ boxSpace (n+m) := by
    exact (boxSpace (n+m)).sub_mem (boxSpace_mul x.1.property ((mem_boxSpace m r).mpr hr))
      (boxSpace_mul x.2.property ((mem_boxSpace m s).mpr hsupp))
  let L' := L.codRestrict (boxSpace (n+m)) hL
  have hdim : Module.finrank ℚ (boxSpace (n+m)) <
      Module.finrank ℚ (boxSpace n × boxSpace n) := by
    rw [Module.finrank_prod, rank_box, rank_box]
    have h : 16 * (2 * (n + m) + 1) ≤ 17 * (2 * n + 1) := by dsimp [n]; omega
    have hp := Nat.pow_le_pow_left h 4
    rw [mul_pow, mul_pow] at hp
    norm_num at hp
    have hpos : 0 < (2*n+1)^4 := by positivity
    omega
  obtain ⟨⟨a,b⟩, hab, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L') hdim)
  have hab' : (a : R) * r = (b : R) * s := by
    apply sub_eq_zero.mp
    exact congrArg Subtype.val (LinearMap.mem_ker.mp hab)
  refine ⟨a,b,?_,hab'⟩
  intro ha
  have hb : (b : R) = 0 := by
    rw [ha, zero_mul] at hab'
    exact (mul_eq_zero.mp hab'.symm).resolve_right hs
  exact hn (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

private noncomputable instance : OreLocalization.OreSet (nonZeroDivisors R) := by
  classical
  have H (r : R) (s : nonZeroDivisors R) :
      ∃ b : R, ∃ a : nonZeroDivisors R, (a : R) * r = b * s := by
    have hs := mem_nonZeroDivisors_iff_ne_zero.mp s.property
    obtain ⟨a,b,ha,hab⟩ := ore_exists r s hs
    exact ⟨b, ⟨a, mem_nonZeroDivisors_iff_ne_zero.mpr ha⟩, hab⟩
  exact
    { ore_right_cancel := fun r₁ r₂ s h ↦
        ⟨1, by
          have he := mul_right_cancel₀ (mem_nonZeroDivisors_iff_ne_zero.mp s.property) h
          simp [he]⟩
      oreNum := fun r s ↦ (H r s).choose
      oreDenom := fun r s ↦ (H r s).choose_spec.choose
      ore_eq := fun r s ↦ (H r s).choose_spec.choose_spec }

private abbrev D := OreLocalization (nonZeroDivisors R) R

private noncomputable def embed : R →+* D := OreLocalization.numeratorRingHom

private theorem embed_injective : Function.Injective embed :=
  OreLocalization.numeratorHom_inj (fun _ h ↦ h.1)


open Matrix

private abbrev Letter := Bool × Bool
private abbrev M₂ (A : Type*) := Matrix (Fin 2) (Fin 2) A

private def letterMatrix (a : Letter) : M₂ ℤ :=
  match a with
  | (false, true) => !![9, 0; 0, 1]
  | (false, false) => !![1, 0; 0, 9]
  | (true, true) => !![2, 1; 1, 2]
  | (true, false) => !![2, -1; -1, 2]

private def col3 (a : Letter) : Fin 2 → ZMod 3 :=
  match a with
  | (false, true) => ![0, 1]
  | (false, false) => ![1, 0]
  | (true, true) => ![1, -1]
  | (true, false) => ![1, 1]

private def row3 (a : Letter) : Fin 2 → ZMod 3 :=
  match a with
  | (false, true) => ![0, 1]
  | (false, false) => ![1, 0]
  | (true, true) => ![-1, 1]
  | (true, false) => ![-1, -1]

private abbrev modMat : M₂ ℤ →+* M₂ (ZMod 3) := (Int.castRingHom (ZMod 3)).mapMatrix
private abbrev ratMat : M₂ ℤ →+* M₂ ℚ := (Int.castRingHom ℚ).mapMatrix

private theorem letterMod (a : Letter) : modMat (letterMatrix a) = vecMulVec (col3 a) (row3 a) := by
  rcases a with ⟨a, b⟩
  cases a <;> cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;> decide

private theorem adjacentDot (a b : Letter) (h : a.1 = b.1 → a.2 = b.2) :
    row3 a ⬝ᵥ col3 b ≠ 0 := by
  rcases a with ⟨a, e⟩
  rcases b with ⟨c,d⟩
  cases a <;> cases e <;> cases c <;> cases d <;> first | decide | cases h rfl

-- Each reduced word retains a nonzero rank-one reduction modulo three.
private theorem wordMod (a : Letter) (L : List Letter) (h : FreeGroup.IsReduced (a :: L)) :
    ∃ b k, k ≠ (0 : ZMod 3) ∧
      modMat (((a :: L).map letterMatrix).prod) = k • vecMulVec (col3 a) (row3 b) := by
  induction L generalizing a with
  | nil => exact ⟨a, 1, one_ne_zero, by simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, one_smul] using letterMod a⟩
  | cons d L ih =>
    have ⟨had, hd⟩ := FreeGroup.isReduced_cons_cons.mp h
    obtain ⟨b, k, hk, hb⟩ := ih d hd
    refine ⟨b, k * (row3 a ⬝ᵥ col3 d), mul_ne_zero hk (adjacentDot a d had), ?_⟩
    change modMat (letterMatrix a * ((d :: L).map letterMatrix).prod) = _
    rw [map_mul, hb, letterMod, Matrix.mul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul, smul_smul]

private theorem outer_not_scalar (a b : Letter) (k s : ZMod 3) (hk : k ≠ 0) :
    k • vecMulVec (col3 a) (row3 b) ≠ scalar (Fin 2) s := by
  suffices ∀ a b : Letter, ∀ k s : ZMod 3, k ≠ 0 →
      k • vecMulVec (col3 a) (row3 b) ≠ scalar (Fin 2) s from this a b k s hk
  decide

private theorem mod_scalar (s : ℤ) : modMat (scalar (Fin 2) s) = scalar (Fin 2) (s : ZMod 3) := by
  ext i j
  by_cases h : i = j <;> simp [RingHom.mapMatrix, h]

private theorem not_scalar_rat (a : Letter) (L : List Letter) (h : FreeGroup.IsReduced (a :: L))
    (s : ℚ) : ratMat (((a :: L).map letterMatrix).prod) ≠ scalar (Fin 2) s := by
  intro he
  let M := ((a :: L).map letterMatrix).prod
  have hs : (M 0 0 : ℚ) = s := by
    simpa [M, RingHom.mapMatrix] using congrFun₂ he 0 0
  have h' : M = scalar (Fin 2) (M 0 0) := by
    ext i j
    apply (Int.cast_injective (α := ℚ))
    change (M i j : ℚ) = ((scalar (Fin 2) (M 0 0) : M₂ ℤ) i j : ℚ)
    have hh := congrFun₂ he i j
    change (M i j : ℚ) = scalar (Fin 2) s i j at hh
    rw [← hs] at hh
    by_cases hij : i = j <;>
      simpa only [scalar_apply, diagonal_apply, hij, if_true, if_false, Int.cast_zero] using hh
  obtain ⟨b, k, hk, hb⟩ := wordMod a L h
  exact outer_not_scalar a b k (M 0 0 : ZMod 3) hk
    (hb.symm.trans ((congrArg modMat h').trans (mod_scalar (M 0 0))))

open Matrix

private def diagUnit : (M₂ ℚ)ˣ where
  val := !![(3 : ℚ), 0; 0, 3⁻¹]
  inv := !![(3 : ℚ)⁻¹, 0; 0, 3]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def swapUnit : (M₂ ℚ)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem swap_sq : swapUnit ^ (2 : ℤ) = 1 := by
  rw [zpow_ofNat, pow_two]
  exact swapUnit.val_inv |> Units.ext

private theorem swap_zpow (n : ℤ) :
    swapUnit ^ n = if n % 2 = 0 then 1 else swapUnit := by
  by_cases hn : n % 2 = 0
  · rw [if_pos hn, show n = 2 * (n / 2) by omega, _root_.zpow_mul, swap_sq, _root_.one_zpow]
  · rw [if_neg hn, show n = 2 * (n / 2) + 1 by omega, _root_.zpow_add, _root_.zpow_mul,
      swap_sq, _root_.one_zpow, one_mul, zpow_one]

private theorem swap_conj : MulAut.conj swapUnit diagUnit = diagUnit⁻¹ := by
  apply Units.ext
  change (!![0, 1; 1, 0] : M₂ ℚ) * !![3, 0; 0, 3⁻¹] * !![0, 1; 1, 0] = !![3⁻¹, 0; 0, 3]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private def kleinMatrix : K →* (M₂ ℚ)ˣ :=
  SemidirectProduct.lift (zpowersHom _ diagUnit) (zpowersHom _ swapUnit) (by
    intro n
    apply MonoidHom.ext
    intro x
    change diagUnit ^ (kleinAction n x).toAdd = MulAut.conj (swapUnit ^ n.toAdd) (diagUnit ^ x.toAdd)
    rw [swap_zpow]
    unfold kleinAction
    dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases h : n.toAdd % 2 = 0
    · rw [if_pos h, if_pos h]
      simp
    · rw [if_neg h, if_neg h, map_zpow, swap_conj, _root_.inv_zpow]
      exact _root_.zpow_neg _ _)

private def xK : K := SemidirectProduct.inl (ofAdd 1)
private def yK : K := SemidirectProduct.inr (ofAdd 1)

private theorem kleinMatrix_x : kleinMatrix xK = diagUnit := by
  simp [kleinMatrix, xK]

private theorem kleinMatrix_y : kleinMatrix yK = swapUnit := by
  simp [kleinMatrix, yK]

private def side (i : Bool) : K →* KG where
  toFun x := if i then (1,x) else (x,1)
  map_one' := by cases i <;> rfl
  map_mul' := by cases i <;> intro x y <;> ext <;> simp

private def proj (i : Bool) : KG →* K :=
  if i then MonoidHom.snd K K else MonoidHom.fst K K

private theorem proj_side (i j : Bool) (x : K) : proj i (side j x) = if i = j then x else 1 := by
  cases i <;> cases j <;> rfl

private noncomputable def mon (z : KG) : R := MonoidAlgebra.of ℚ KG z

private noncomputable def spec (i : Bool) : R →+* M₂ ℚ :=
  (MonoidAlgebra.lift ℚ (M₂ ℚ) KG
    ((Units.coeHom _).comp (kleinMatrix.comp (proj i)))).toRingHom

private theorem spec_mon (i j : Bool) (x : K) :
    spec i (mon (side j x)) = if i = j then ↑(kleinMatrix x) else 1 := by
  change (MonoidAlgebra.lift ℚ (M₂ ℚ) KG
    ((Units.coeHom _).comp (kleinMatrix.comp (proj i)))) (MonoidAlgebra.of ℚ KG (side j x)) = _
  rw [MonoidAlgebra.lift_of]
  change (kleinMatrix (proj i (side j x)) : M₂ ℚ) = _
  rw [proj_side]
  split <;> simp

private noncomputable def X (i : Bool) : R := mon (side i xK)
private noncomputable def Xi (i : Bool) : R := mon (side i xK⁻¹)
private noncomputable def Y (i : Bool) : R := mon (side i yK)

private theorem spec_X (i j : Bool) :
    spec i (X j) = if i = j then diagUnit.val else 1 := by
  rw [X, spec_mon, kleinMatrix_x]

private theorem spec_Xi (i j : Bool) :
    spec i (Xi j) = if i = j then (diagUnit⁻¹ : (M₂ ℚ)ˣ).val else 1 := by
  rw [Xi, spec_mon, map_inv, kleinMatrix_x]

private theorem spec_Y (i j : Bool) :
    spec i (Y j) = if i = j then swapUnit.val else 1 := by
  rw [Y, spec_mon, kleinMatrix_y]

private theorem XXi (i : Bool) : X i * Xi i = 1 := by
  rw [X, Xi, mon, mon, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]

private theorem XiX (i : Bool) : Xi i * X i = 1 := by
  rw [X, Xi, mon, mon, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]

private theorem ysq_commutes (x : K) : Commute (yK ^ 2) x := by
  apply kleinCoords.injective
  have hy : kleinCoords (yK ^ 2) = (2, 0) := rfl
  apply Prod.ext
  · simp only [klein_mul_right, hy]
    omega
  · simp only [klein_mul_left, hy]
    split <;> omega

private theorem Ysq_commutes (i : Bool) (r : R) : Commute (Y i ^ 2) r := by
  rw [Y, mon, ← map_pow, ← map_pow]
  apply MonoidAlgebra.of_commute
  intro z
  rcases z with ⟨z,w⟩
  cases i
  · exact Prod.ext (ysq_commutes z).eq (one_mul w |>.trans (mul_one w).symm)
  · exact Prod.ext (one_mul z |>.trans (mul_one z).symm) (ysq_commutes w).eq

private theorem Yspec_sq (i j : Bool) : spec i (Y j) ^ 2 = 1 := by
  rw [spec_Y]
  split
  · rw [pow_two]
    exact swapUnit.val_inv
  · exact one_pow _

private theorem X_ne_zero (i : Bool) : X i ≠ 0 := by
  intro h
  have hh := XXi i
  rw [h, zero_mul] at hh
  exact zero_ne_one hh

private theorem plus_ne_zero (i : Bool) : (2 : R) + Y i ≠ 0 := by
  intro h
  have hh := congrArg (fun z : R ↦ spec i z 0 0) h
  rw [map_add, spec_Y, if_pos rfl, map_zero] at hh
  have hval : (spec i (2 : R) + swapUnit.val) 0 0 = 2 := by
    rw [map_ofNat]
    norm_num [Matrix.ofNat_apply, Matrix.one_apply, swapUnit]
  exact (by decide : (2 : ℚ) ≠ 0) (hval.symm.trans hh)

private noncomputable def gen (i a : Bool) : Dˣ :=
  if a then Units.mk0 (embed (2 + Y i))
    (fun h ↦ plus_ne_zero i (embed_injective (h.trans (map_zero embed).symm)))
  else Units.mk0 (embed (X i))
    (fun h ↦ X_ne_zero i (embed_injective (h.trans (map_zero embed).symm)))

private theorem gen_false_val (i : Bool) : (gen i false : D) = embed (X i) := rfl
private theorem gen_true_val (i : Bool) : (gen i true : D) = embed (2 + Y i) := rfl

private theorem gen_false_inv (i : Bool) : ((gen i false)⁻¹ : Dˣ).val = embed (Xi i) := by
  apply mul_left_cancel₀ (Units.ne_zero (gen i false))
  rw [Units.mul_inv, gen_false_val, ← map_mul, XXi, map_one]

private noncomputable def num (i : Bool) (a : Letter) : R :=
  match a with
  | (false, true) => 3 * X i
  | (false, false) => 3 * Xi i
  | (true, true) => 2 + Y i
  | (true, false) => 2 - Y i

private noncomputable def den (i : Bool) (a : Letter) : R :=
  match a with
  | (false, _) => 3
  | (true, true) => 1
  | (true, false) => 4 - Y i ^ 2

private noncomputable def letterUnit (i : Bool) (a : Letter) : Dˣ :=
  cond a.2 (gen i a.1) (gen i a.1)⁻¹

private theorem clear_letter (i : Bool) (a : Letter) :
    embed (den i a) * (letterUnit i a : D) = embed (num i a) := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b
  · change embed 3 * ((gen i false)⁻¹ : Dˣ).val = embed (3 * Xi i)
    rw [gen_false_inv, map_mul]
  · change embed 3 * (gen i false : D) = embed (3 * X i)
    rw [gen_false_val, map_mul]
  · change embed (4 - Y i ^ 2) * ((gen i true)⁻¹ : Dˣ).val = embed (2 - Y i)
    have h : (2 - Y i) * (2 + Y i) = 4 - Y i ^ 2 := by
      noncomm_ring
      norm_num [nsmul_eq_mul, zsmul_eq_mul, add_comm]
    rw [← h, map_mul, ← gen_true_val, mul_assoc, Units.mul_inv, mul_one]
  · change embed 1 * (gen i true : D) = embed (2 + Y i)
    rw [map_one, one_mul, gen_true_val]

private theorem den_commutes (i : Bool) (a : Letter) (r : R) : Commute (den i a) r := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b
  · exact Nat.cast_commute 3 r
  · exact Nat.cast_commute 3 r
  · exact (Nat.cast_commute 4 r).sub_left (Ysq_commutes i r)
  · exact Commute.one_left r

private theorem den_commutes_unit (i : Bool) (a : Letter) (j : Bool) (b : Letter) :
    Commute (embed (den i a)) (letterUnit j b : D) := by
  have hg (e : Bool) : Commute (embed (den i a)) (gen j e : D) := by
    cases e
    · rw [gen_false_val]
      exact (den_commutes i a _).map embed
    · rw [gen_true_val]
      exact (den_commutes i a _).map embed
  rcases b with ⟨b,c⟩
  cases c
  · exact (hg b).units_inv_right
  · exact hg b

private abbrev Labeled := Bool × Letter

private noncomputable def N (L : List Labeled) : R := (L.map fun a ↦ num a.1 a.2).prod
private noncomputable def Q (L : List Labeled) : R := (L.map fun a ↦ den a.1 a.2).prod
private noncomputable def W (L : List Labeled) : Dˣ := (L.map fun a ↦ letterUnit a.1 a.2).prod

private theorem unit_comm_Q (i : Bool) (a : Letter) (L : List Labeled) :
    Commute (letterUnit i a : D) (embed (Q L)) := by
  induction L with
  | nil => simp [Q]
  | cons b L ih =>
    change Commute (letterUnit i a : D) (embed (den b.1 b.2 * Q L))
    rw [map_mul]
    exact (den_commutes_unit b.1 b.2 i a).symm.mul_right ih

-- Clear central denominators in the division ring before specializing the group algebra.
private theorem clear_word (L : List Labeled) :
    embed (Q L) * (W L : D) = embed (N L) := by
  induction L with
  | nil => simp [N,Q,W]
  | cons a L ih =>
    change embed (den a.1 a.2 * Q L) * ((letterUnit a.1 a.2 : D) * (W L : D)) =
      embed (num a.1 a.2 * N L)
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (embed (Q L)),
      (unit_comm_Q a.1 a.2 L).eq.symm, mul_assoc, ← mul_assoc (embed (den a.1 a.2)),
      clear_letter, ih]

private theorem opposite_monomials (x y : K) :
    Commute (mon (side false x)) (mon (side true y)) := by
  apply (show Commute (side false x) (side true y) from
    Prod.ext (by simp [side]) (by simp [side])).map (MonoidAlgebra.of ℚ KG)

private theorem gen_commutes (a b : Bool) : Commute (gen false a) (gen true b) := by
  apply Units.ext
  change Commute ((gen false a : Dˣ) : D) ((gen true b : Dˣ) : D)
  cases a <;> cases b
  · rw [gen_false_val, gen_false_val]
    exact (opposite_monomials xK xK).map embed
  · rw [gen_false_val, gen_true_val]
    exact ((Nat.cast_commute 2 (X false)).symm.add_right (opposite_monomials xK yK)).map embed
  · rw [gen_true_val, gen_false_val]
    exact ((Nat.cast_commute 2 (X true)).add_left (opposite_monomials yK xK)).map embed
  · rw [gen_true_val, gen_true_val]
    exact ((Nat.cast_commute 2 (2 + Y true)).add_left
      ((Nat.cast_commute 2 (Y false)).symm.add_right (opposite_monomials yK yK))).map embed

private theorem spec_num_self (i : Bool) (a : Letter) :
    spec i (num i a) = ratMat (letterMatrix a) := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b
  · change spec i (3 * Xi i) = ratMat (letterMatrix (false,false))
    rw [map_mul, map_ofNat, spec_Xi, if_pos rfl]
    ext j k
    fin_cases j <;> fin_cases k <;> norm_num [letterMatrix, RingHom.mapMatrix,
      diagUnit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply, Matrix.one_apply]
  · change spec i (3 * X i) = ratMat (letterMatrix (false,true))
    rw [map_mul, map_ofNat, spec_X, if_pos rfl]
    ext j k
    fin_cases j <;> fin_cases k <;> norm_num [letterMatrix, RingHom.mapMatrix,
      diagUnit, Matrix.mul_apply, Fin.sum_univ_two, Matrix.ofNat_apply, Matrix.one_apply]
  · change spec i (2 - Y i) = ratMat (letterMatrix (true,false))
    rw [map_sub, map_ofNat, spec_Y, if_pos rfl]
    ext j k
    fin_cases j <;> fin_cases k <;> norm_num [letterMatrix, RingHom.mapMatrix,
      swapUnit, Matrix.ofNat_apply, Matrix.one_apply]
  · change spec i (2 + Y i) = ratMat (letterMatrix (true,true))
    rw [map_add, map_ofNat, spec_Y, if_pos rfl]
    ext j k
    fin_cases j <;> fin_cases k <;> norm_num [letterMatrix, RingHom.mapMatrix,
      swapUnit, Matrix.ofNat_apply, Matrix.one_apply]

private theorem spec_num_other (i j : Bool) (h : i ≠ j) (a : Letter) :
    ∃ s : ℚ, s ≠ 0 ∧ spec i (num j a) = scalar (Fin 2) s := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b
  · refine ⟨3, by norm_num, ?_⟩
    change spec i (3 * Xi j) = _
    rw [map_mul, spec_Xi, if_neg h, mul_one, map_ofNat, map_ofNat]
  · refine ⟨3, by norm_num, ?_⟩
    change spec i (3 * X j) = _
    rw [map_mul, spec_X, if_neg h, mul_one, map_ofNat, map_ofNat]
  · refine ⟨1, one_ne_zero, ?_⟩
    change spec i (2 - Y j) = _
    rw [map_sub, spec_Y, if_neg h, map_ofNat, map_one]
    norm_num
  · refine ⟨3, by norm_num, ?_⟩
    change spec i (2 + Y j) = _
    rw [map_add, spec_Y, if_neg h, map_ofNat, map_ofNat]
    exact (show (2 : ℕ) + 1 = 3 by decide) |> congrArg (fun n : ℕ ↦ (n : M₂ ℚ))
      |> fun hh ↦ by simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hh

private theorem spec_den (i j : Bool) (a : Letter) :
    ∃ s : ℚ, spec i (den j a) = scalar (Fin 2) s := by
  rcases a with ⟨a,b⟩
  cases a <;> cases b
  · exact ⟨3, by change spec i 3 = _; rw [map_ofNat, map_ofNat]⟩
  · exact ⟨3, by change spec i 3 = _; rw [map_ofNat, map_ofNat]⟩
  · refine ⟨4 - 1, ?_⟩
    change spec i (4 - Y j ^ 2) = _
    rw [map_sub, map_pow, Yspec_sq, map_sub, map_one, map_ofNat, map_ofNat]
  · exact ⟨1, by change spec i 1 = _; rw [map_one, map_one]⟩

private def label (i : Bool) (L : List Letter) : List Labeled := L.map (fun a ↦ (i,a))

private theorem spec_N_self (i : Bool) (L : List Letter) :
    spec i (N (label i L)) = ratMat ((L.map letterMatrix).prod) := by
  induction L with
  | nil => simp [N, label]
  | cons a L ih =>
    change spec i (num i a * N (label i L)) = ratMat (letterMatrix a * (L.map letterMatrix).prod)
    rw [map_mul, map_mul, spec_num_self, ih]

private theorem spec_N_other (i j : Bool) (h : i ≠ j) (L : List Letter) :
    ∃ s : ℚ, s ≠ 0 ∧ spec i (N (label j L)) = scalar (Fin 2) s := by
  induction L with
  | nil => exact ⟨1, one_ne_zero, by simp [N, label]⟩
  | cons a L ih =>
    obtain ⟨s, hs, he⟩ := spec_num_other i j h a
    obtain ⟨t, ht, hf⟩ := ih
    refine ⟨s*t, mul_ne_zero hs ht, ?_⟩
    change spec i (num j a * N (label j L)) = _
    rw [map_mul, he, hf, map_mul]

private theorem spec_Q (i : Bool) (L : List Labeled) :
    ∃ s : ℚ, spec i (Q L) = scalar (Fin 2) s := by
  induction L with
  | nil => exact ⟨1, by simp [Q]⟩
  | cons a L ih =>
    obtain ⟨s, hs⟩ := spec_den i a.1 a.2
    obtain ⟨t, ht⟩ := ih
    refine ⟨s*t, ?_⟩
    change spec i (den a.1 a.2 * Q L) = _
    rw [map_mul, hs, ht, map_mul]

private theorem W_lift (i : Bool) (x : FreeGroup Bool) :
    W (label i x.toWord) = FreeGroup.lift (gen i) x := by
  conv_rhs => rw [← FreeGroup.mk_toWord (x := x), FreeGroup.lift_mk]
  simp only [W, label, List.map_map]
  rfl

private theorem both_words_empty (p q : FreeGroup Bool)
    (h : FreeGroup.lift (gen false) p * FreeGroup.lift (gen true) q = 1) : p = 1 ∧ q = 1 := by
  let P := label false p.toWord
  let T := label true q.toWord
  have hn : N (P ++ T) = Q (P ++ T) := by
    apply embed_injective
    have hc := clear_word (P ++ T)
    have hw : W (P ++ T) = 1 := by
      have eq : W (P ++ T) = W P * W T := by simp only [W, List.map_append, List.prod_append]
      rw [eq, show W P = _ from W_lift false p, show W T = _ from W_lift true q, h]
    rw [hw, Units.val_one, mul_one] at hc
    exact hc.symm
  have hh (i : Bool) : spec i (N P) * spec i (N T) = spec i (Q (P ++ T)) := by
    rw [← map_mul, ← hn]
    congr 1
    simp only [N, List.map_append, List.prod_append]
  constructor
  · obtain ⟨s, hs, hT⟩ := spec_N_other false true (by decide) q.toWord
    obtain ⟨t, ht⟩ := spec_Q false (P ++ T)
    have eq := hh false
    change spec false (N (label false p.toWord)) * spec false (N (label true q.toWord)) = _ at eq
    rw [spec_N_self, hT, ht] at eq
    have hunit : IsUnit (scalar (Fin 2) s) := (isUnit_iff_ne_zero.mpr hs).map (scalar (Fin 2))
    have he : ratMat ((p.toWord.map letterMatrix).prod) = scalar (Fin 2) (t/s) := by
      apply hunit.mul_right_cancel
      rwa [← map_mul, div_mul_cancel₀ t hs]
    apply FreeGroup.toWord_eq_nil_iff.mp
    cases hp : p.toWord with
    | nil => rfl
    | cons a L =>
      rw [hp] at he
      exact (not_scalar_rat a L (hp ▸ FreeGroup.isReduced_toWord) (t/s) he).elim
  · obtain ⟨s, hs, hP⟩ := spec_N_other true false (by decide) p.toWord
    obtain ⟨t, ht⟩ := spec_Q true (P ++ T)
    have eq := hh true
    change spec true (N (label false p.toWord)) * spec true (N (label true q.toWord)) = _ at eq
    rw [hP, spec_N_self, ht] at eq
    have hunit : IsUnit (scalar (Fin 2) s) := (isUnit_iff_ne_zero.mpr hs).map (scalar (Fin 2))
    have he : ratMat ((q.toWord.map letterMatrix).prod) = scalar (Fin 2) (t/s) := by
      apply hunit.mul_left_cancel
      rwa [← map_mul, mul_comm s, div_mul_cancel₀ t hs]
    apply FreeGroup.toWord_eq_nil_iff.mp
    cases hq : q.toWord with
    | nil => rfl
    | cons a L =>
      rw [hq] at he
      exact (not_scalar_rat a L (hq ▸ FreeGroup.isReduced_toWord) (t/s) he).elim

private def restrictUnit {A : Type*} [Ring A] (B : Subring A) (x : Aˣ)
    (hx : (x : A) ∈ B) (hi : ((x⁻¹ : Aˣ) : A) ∈ B) : Bˣ where
  val := ⟨x, hx⟩
  inv := ⟨((x⁻¹ : Aˣ) : A), hi⟩
  val_inv := Subtype.ext x.val_inv
  inv_val := Subtype.ext x.inv_val

private theorem lift_restrictUnit {A : Type*} [Ring A] (B : Subring A) (u : Bool → Aˣ)
    (h : ∀ i, (u i : A) ∈ B) (h' : ∀ i, (((u i)⁻¹ : Aˣ) : A) ∈ B) :
    (Units.map B.subtype.toMonoidHom).comp
      (FreeGroup.lift (fun i ↦ restrictUnit B (u i) (h i) (h' i))) = FreeGroup.lift u := by
  apply FreeGroup.ext_hom
  intro i
  simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
  exact Units.ext rfl

private theorem witness_of_units {A : Type} [DivisionRing A] (u v : Bool → Aˣ)
    (hc : ∀ i j, Commute (u i) (v j))
    (hi : ∀ p q : F, FreeGroup.lift u p * FreeGroup.lift v q = 1 → p = 1 ∧ q = 1) :
    ∃ (A B C : Type) (_ : DivisionRing A) (_ : Ring B) (_ : Ring C)
      (f : B →+* A) (g : C →+* A) (u : Bool → Bˣ) (v : Bool → Cˣ)
      (comm : ∀ x y, Commute (f x) (g y)), Function.Injective (representation f g u v comm) := by
  let B := Subring.centralizer (Set.range fun i ↦ (v i : A))
  let C := Subring.centralizer (B : Set A)
  have hb (i : Bool) : (u i : A) ∈ B := by
    rw [Subring.mem_centralizer_iff]
    rintro z ⟨j, rfl⟩
    exact congrArg Units.val ((hc i j).symm.eq)
  have hb' (i : Bool) : ((u i)⁻¹ : Aˣ).val ∈ B := by
    rw [Subring.mem_centralizer_iff]
    rintro z ⟨j, rfl⟩
    exact congrArg Units.val ((hc i j).symm.inv_right.eq)
  have hd (j : Bool) : (v j : A) ∈ C := by
    rw [Subring.mem_centralizer_iff]
    intro z hz
    exact ((Subring.mem_centralizer_iff.mp hz) _ (Set.mem_range_self j)).symm
  have hd' (j : Bool) : ((v j)⁻¹ : Aˣ).val ∈ C := by
    rw [Subring.mem_centralizer_iff]
    intro z hz
    have hzv : Commute z (v j : A) :=
      ((Subring.mem_centralizer_iff.mp hz) _ (Set.mem_range_self j)).symm
    exact hzv.units_inv_right.eq
  let uB i := restrictUnit B (u i) (hb i) (hb' i)
  let vC j := restrictUnit C (v j) (hd j) (hd' j)
  have comm (x : B) (y : C) : Commute (B.subtype x) (C.subtype y) :=
    Subring.mem_centralizer_iff.mp y.property x x.property
  refine ⟨A, B, C, inferInstance, inferInstance, inferInstance, B.subtype, C.subtype,
    uB, vC, comm, ?_⟩
  let ρ := representation B.subtype C.subtype uB vC comm
  apply (injective_iff_map_eq_one ρ).mpr
  rintro ⟨p, q⟩ hpq
  have hu := DFunLike.congr_fun (lift_restrictUnit B u hb hb') p
  have hv := DFunLike.congr_fun (lift_restrictUnit C v hd hd') q
  change Units.map B.subtype.toMonoidHom (FreeGroup.lift uB p) *
    Units.map C.subtype.toMonoidHom (FreeGroup.lift vC q) = 1 at hpq
  change Units.map B.subtype.toMonoidHom (FreeGroup.lift uB p) = FreeGroup.lift u p at hu
  change Units.map C.subtype.toMonoidHom (FreeGroup.lift vC q) = FreeGroup.lift v q at hv
  rw [hu, hv] at hpq
  exact Prod.ext (hi p q hpq).1 (hi p q hpq).2

private theorem witness :
    ∃ (A B C : Type) (_ : DivisionRing A) (_ : Ring B) (_ : Ring C)
      (f : B →+* A) (g : C →+* A) (u : Bool → Bˣ) (v : Bool → Cˣ)
      (comm : ∀ x y, Commute (f x) (g y)), Function.Injective (representation f g u v comm) := by
  exact witness_of_units (gen false) (gen true) gen_commutes both_words_empty

end Mo39048

open Mo39048 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_39048.main) := by
  intro h
  obtain ⟨A, B, C, hA, hB, hC, f, g, u, v, comm, inj⟩ := witness
  let ρ := representation f g u v comm
  let c := cocycle f g u v
  letI := twistedGroup ρ c (cocycle_left f g u v) (cocycle_condition f g u v comm)
  let S := twistedExtension ρ c (cocycle_left f g u v) (cocycle_condition f g u v comm) inj
  exact liftedContradiction ρ.range S (twisted_conj ρ c (cocycle_left f g u v)
    (cocycle_right f g u v) (cocycle_condition f g u v comm) inj)
    (obstruction f g u v comm inj) h
