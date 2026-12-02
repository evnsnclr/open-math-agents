import OMAStatements.S_mo_161149

/- Crux. For every commutative group G in which each element is a square,
and every abelian group A such that a + a = 0 for all a : A, every function
f : G × G → A satisfying
∀ g h k : G, f (g * h, k) + f (g, h) = f (h, k) + f (g, h * k)
is symmetric: ∀ g h : G, f (g, h) = f (h, g).
The difference between f and its transpose is additive in the first variable.
The resulting abelian extension can serve as a trivial coefficient module
in which f becomes a boundary. -/

namespace OMA.Mo161149

open CategoryTheory OMA.S_mo_161149 groupCohomology
open ProfiniteGrp.ProfiniteCompletion

universe u

private theorem cocycle_symmetric {G A : Type u} [CommGroup G] [AddCommGroup A]
    (hsq : ∀ g : G, ∃ t : G, t * t = g) (hA : ∀ a : A, a + a = 0)
    (f : G × G → A)
    (hf : ∀ g h k : G, f (g * h, k) + f (g, h) = f (h, k) + f (g, h * k)) :
    ∀ g h : G, f (g, h) = f (h, g) := by
  intro g h
  obtain ⟨t, rfl⟩ := hsq g
  have h₁ := hf t t h
  have h₂ := hf h t t
  have h₃ := hf t h t
  rw [mul_comm h t] at h₂ h₃
  have h₄ := hA (f (t, h) - f (h, t))
  linear_combination (norm := abel) h₁ + h₂ - h₃ + h₄

private abbrev QZ := ULift.{u} (AddCircle (1 : ℚ))
private abbrev D := Multiplicative QZ.{u}
private abbrev DG : GrpCat.{u} := GrpCat.of D
private abbrev K := completion DG.{u}
private abbrev etaD : D.{u} →* K.{u} := (eta DG).hom

private theorem qz_root (n : ℕ) (hn : n ≠ 0) (x : QZ.{u}) : ∃ y : QZ.{u}, n • y = x := by
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn
  obtain ⟨y, hy⟩ := DivisibleBy.surjective_smul (AddCircle (1 : ℚ)) ℤ hn' x.down
  exact ⟨ULift.up y, congrArg ULift.up (by simpa using hy)⟩

private theorem d_square (x : D.{u}) : ∃ y : D.{u}, y * y = x := by
  obtain ⟨y, hy⟩ := qz_root 2 (by decide) x.toAdd
  have h' : y + y = x.toAdd := by simpa only [two_nsmul] using hy
  exact ⟨Multiplicative.ofAdd y, congrArg Multiplicative.ofAdd h'⟩

private theorem completion_subsingleton : Subsingleton K.{u} := by
  have hη (x : D) : etaFn DG x = etaFn DG 1 := by
    apply Subtype.ext
    funext H
    change QuotientGroup.mk x = (QuotientGroup.mk (1 : D) : D ⧸ H.toSubgroup)
    let m := Nat.card (D ⧸ H.toSubgroup)
    have hm : m ≠ 0 := Nat.ne_of_gt Nat.card_pos
    obtain ⟨y, hy⟩ := qz_root m hm x.toAdd
    have hp : (Multiplicative.ofAdd y : D) ^ m = x := hy
    rw [← hp, ← QuotientGroup.mk'_apply, map_pow, pow_card_eq_one', QuotientGroup.mk_one]
  have hr : Set.range (etaFn DG) ⊆ {etaFn DG 1} := by
    rintro _ ⟨x, rfl⟩
    exact hη x
  have hall : (Set.univ : Set K) ⊆ {etaFn DG 1} := by
    rw [← (denseRange DG).closure_range]
    exact closure_minimal hr isClosed_singleton
  exact ⟨fun x y => (hall (Set.mem_univ x)).trans (hall (Set.mem_univ y)).symm⟩

private def doubleMap : QZ.{u} →+ QZ.{u} where
  toFun x := 2 • x
  map_zero' := nsmul_zero _
  map_add' x y := nsmul_add x y _

private abbrev TwoTorsion := doubleMap.{u}.ker

private theorem two_torsion (a : TwoTorsion.{u}) : a + a = 0 := by
  apply Subtype.ext
  exact (two_nsmul a.val).symm.trans a.property

private theorem finite_two_torsion : Finite TwoTorsion.{u} := by
  have hr : IsSMulRegular ℚ (2 : ℕ) := by
    intro a b h
    simp only [two_nsmul] at h
    linarith
  have : Finite {x : AddCircle (1 : ℚ) // 2 • x = 0} :=
    (AddCircle.finite_torsion_of_isSMulRegular (1 : ℚ) 2 hr).to_subtype
  exact Finite.of_injective
    (fun a : TwoTorsion.{u} => (⟨a.val.down, congrArg ULift.down a.property⟩ :
      {x : AddCircle (1 : ℚ) // 2 • x = 0}))
    (fun _ _ h => Subtype.ext (ULift.ext _ _ (congrArg Subtype.val h)))

local instance coefficientModuleOfAddCommGroup (V : Type u) [AddCommGroup V] :
    Module CoefficientRing.{u} V :=
  Module.compHom V (ULift.ringEquiv.toRingHom : CoefficientRing →+* ℤ)

private abbrev trivialCoefficients (L : Type u) [Group L] (V : Type u) [AddCommGroup V] :
    CoefficientModule L := Rep.trivial CoefficientRing L V

private theorem continuous_trivial (L : Type u) [Group L] [TopologicalSpace L]
    (V : Type u) [AddCommGroup V] : IsContinuousModule (trivialCoefficients L V) := by
  unfold IsContinuousModule
  dsimp only
  let _ : TopologicalSpace V := ⊥
  exact continuous_snd

private abbrev A := trivialCoefficients K.{u} TwoTorsion.{u}

private theorem first_zero (x : H1 (Rep.res etaD.{u} A)) : x = 0 := by
  induction x using H1_induction_on with
  | h f =>
    have hf (g : D) : f g = 0 := by
      obtain ⟨t, rfl⟩ := d_square g
      have ht := (mem_cocycles₁_iff f).mp f.property t t
      exact ht.trans (two_torsion _)
    have he : f = 0 := cocycles₁_ext hf
    rw [he, map_zero]

private theorem comparison_zero (hA : IsContinuousModule A.{u})
    (y : (continuousCochains A hA).homology 2) : comparison etaD A hA 2 y = 0 := by
  have := completion_subsingleton.{u}
  have hz (x : H2 A) : x = 0 := by
    induction x using H2_induction_on with
    | h f =>
      apply (H2π_eq_zero_iff f).mpr
      refine ⟨fun _ => f (1, 1), ?_⟩
      funext p
      have hp : p = (1, 1) := Subsingleton.elim _ _
      subst p
      change f (1, 1) - f (1, 1) + f (1, 1) = f (1, 1)
      simp
  unfold comparison
  rw [HomologicalComplex.homologyMap_comp]
  set z : H2 A := HomologicalComplex.homologyMap (forgetContinuity A hA) 2 y
  change map etaD (𝟙 (Rep.res etaD A)) 2 z = 0
  rw [hz z, map_zero]

private def circleCarry (s : D.{u} → QZ.{u}) (hs : ∀ g, doubleMap (s g) = g.toAdd)
    (p : D.{u} × D.{u}) : TwoTorsion.{u} :=
  ⟨s p.2 - s (p.1 * p.2) + s p.1, by
    change doubleMap (s p.2 - s (p.1 * p.2) + s p.1) = 0
    rw [map_add, map_sub, hs, hs, hs]
    change p.2.toAdd - (p.1.toAdd + p.2.toAdd) + p.1.toAdd = 0
    abel⟩

private theorem second_nonzero : ∃ x : H2 (Rep.res etaD.{u} A), x ≠ 0 := by
  classical
  choose s hs using fun g : D.{u} => qz_root 2 (by decide) g.toAdd
  let c := circleCarry s hs
  have hc : c ∈ cocycles₂ (Rep.res etaD A) := by
    apply (mem_cocycles₂_iff (A := Rep.res etaD A) c).mpr
    intro g h k
    apply Subtype.ext
    change (s k - s ((g * h) * k) + s (g * h)) + (s h - s (g * h) + s g) =
      (s k - s (h * k) + s h) + (s (h * k) - s (g * (h * k)) + s g)
    rw [mul_assoc]
    abel
  let f : cocycles₂ (Rep.res etaD A) := ⟨c, hc⟩
  refine ⟨H2π _ f, fun h => ?_⟩
  obtain ⟨b, hb⟩ := (H2π_eq_zero_iff f).mp h
  let a : D.{u} := Multiplicative.ofAdd (ULift.up (((1 : ℚ) / 2 : ℚ) : AddCircle (1 : ℚ)))
  have ho : addOrderOf a.toAdd.down = 2 :=
    AddCircle.addOrderOf_period_div (p := (1 : ℚ)) (n := 2) (by decide)
  have ha : a * a = 1 := by
    have hzero : a.toAdd.down + a.toAdd.down = 0 := by
      simpa only [ho, two_nsmul] using addOrderOf_nsmul_eq_zero a.toAdd.down
    exact congrArg (fun z => (Multiplicative.ofAdd (ULift.up z) : D.{u})) hzero
  have ha0 : a.toAdd ≠ 0 := by
    intro h0
    have he : a.toAdd.down = 0 := congrArg ULift.down h0
    simp [he] at ho
  have hδ (g h : D.{u}) : b h - b (g * h) + b g = c (g, h) :=
    congrFun hb (g, h)
  have h₁ := hδ a a
  have h₂ := hδ 1 1
  rw [ha] at h₁
  rw [one_mul] at h₂
  have h₃ : c (a, a) = c (1, 1) := by
    linear_combination (norm := abel) -h₁ + h₂ + two_torsion (b a) - two_torsion (b 1)
  have h₄ : s a - s 1 + s a = s 1 - s 1 + s 1 := by
    have hh := congrArg Subtype.val h₃
    change s a - s (a * a) + s a = s 1 - s (1 * 1) + s 1 at hh
    simpa only [ha, one_mul] using hh
  apply ha0
  have h₅ : s a + s a = a.toAdd := (two_nsmul (s a)).symm.trans (hs a)
  have h₆ : s 1 + s 1 = 0 := (two_nsmul (s 1)).symm.trans (hs 1)
  linear_combination (norm := abel) h₄ - h₅ + h₆

private def CocycleExtension {G M : Type u} (_f : G × G → M) := M × G

private abbrev extensionAddCommGroup {G M : Type u} [CommGroup G] [AddCommGroup M]
    (f : G × G → M)
    (hf : ∀ g h k : G, f (g * h, k) + f (g, h) = f (h, k) + f (g, h * k))
    (hs : ∀ g h : G, f (g, h) = f (h, g))
    (h1 : ∀ g : G, f (1, g) = f (1, 1)) : AddCommGroup (CocycleExtension f) := by
  letI : Add (CocycleExtension f) :=
    ⟨fun x y => (x.1 + y.1 + f (x.2, y.2), x.2 * y.2)⟩
  letI : Zero (CocycleExtension f) := ⟨(-f (1, 1), 1)⟩
  letI : Neg (CocycleExtension f) :=
    ⟨fun x => (-x.1 - f (x.2⁻¹, x.2) - f (1, 1), x.2⁻¹)⟩
  let group : AddGroup (CocycleExtension f) := AddGroup.ofLeftAxioms
    (fun x y z => by
      apply Prod.ext
      · change x.1 + y.1 + f (x.2, y.2) + z.1 + f (x.2 * y.2, z.2) =
          x.1 + (y.1 + z.1 + f (y.2, z.2)) + f (x.2, y.2 * z.2)
        linear_combination (norm := abel) hf x.2 y.2 z.2
      · exact mul_assoc _ _ _)
    (fun x => by
      apply Prod.ext
      · change -f (1, 1) + x.1 + f (1, x.2) = x.1
        rw [h1 x.2]
        abel
      · exact one_mul _)
    (fun x => by
      apply Prod.ext
      · change -x.1 - f (x.2⁻¹, x.2) - f (1, 1) + x.1 + f (x.2⁻¹, x.2) =
          -f (1, 1)
        abel
      · exact inv_mul_cancel _)
  exact { group with
    add_comm := fun x y => by
      apply Prod.ext
      · change x.1 + y.1 + f (x.2, y.2) = y.1 + x.1 + f (y.2, x.2)
        rw [hs x.2 y.2, add_comm x.1 y.1]
      · exact mul_comm _ _ }

private theorem second_effaced (x : H2 (Rep.res etaD.{u} A)) :
    ∃ (B : CoefficientModule K) (_ : IsContinuousModule B) (i : A ⟶ B),
      Function.Injective i ∧ map (MonoidHom.id D) (Rep.resMap etaD i) 2 x = 0 := by
  induction x using H2_induction_on with
  | h f =>
    have hf (g h k : D.{u}) : f (g * h, k) + f (g, h) = f (h, k) + f (g, h * k) :=
      (mem_cocycles₂_iff (A := Rep.res etaD A) f).mp f.property g h k
    have hs := cocycle_symmetric d_square two_torsion f hf
    have h1 := cocycles₂_map_one_fst f
    let E := CocycleExtension (⇑f)
    let _ : AddCommGroup E := extensionAddCommGroup f hf hs h1
    let j : TwoTorsion.{u} →+ E :=
      { toFun := fun a => (a - f (1, 1), 1)
        map_zero' := by
          change ((0 - f (1, 1), 1) : TwoTorsion × D) = (-f (1, 1), 1)
          rw [zero_sub]
        map_add' := fun a b => by
          apply Prod.ext
          · change a + b - f (1, 1) =
              (a - f (1, 1)) + (b - f (1, 1)) + f (1, 1)
            abel
          · exact (one_mul (1 : D)).symm }
    let B := trivialCoefficients K E
    let i : A ⟶ B := Rep.ofHom ⟨
      { toFun := j
        map_add' := j.map_add
        map_smul' := fun r a => by
          change j (r.down • a) = r.down • j a
          exact map_zsmul j r.down a }, fun _ => rfl⟩
    refine ⟨B, continuous_trivial K E, i, ?_, ?_⟩
    · intro a b hab
      have he : a - f (1, 1) = b - f (1, 1) :=
        congrArg (fun x : E => x.1) hab
      exact sub_left_inj.mp he
    · change map (MonoidHom.id D) (Rep.resMap etaD i) 2 (H2π _ f) = 0
      rw [H2π_comp_map_apply]
      apply (H2π_eq_zero_iff _).mpr
      let b : D.{u} → E := fun g => (0, g)
      refine ⟨b, ?_⟩
      funext p
      obtain ⟨g, h⟩ := p
      change b h - b (g * h) + b g = j (f (g, h))
      have hsum : b h + b g = j (f (g, h)) + b (g * h) := by
        apply Prod.ext
        · change (0 : TwoTorsion) + 0 + f (h, g) =
            f (g, h) - f (1, 1) + 0 + f (1, g * h)
          rw [h1 (g * h), hs h g]
          abel
        · exact (mul_comm h g).trans (one_mul _).symm
      calc
        b h - b (g * h) + b g = b h + b g - b (g * h) := by abel
        _ = j (f (g, h)) := by rw [hsum, add_sub_cancel_right]

end OMA.Mo161149

open CategoryTheory OMA.S_mo_161149 OMA.Mo161149

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161149.main) := by
  intro h
  have hs := @h DG 2 A (continuous_trivial K TwoTorsion) finite_two_torsion
  have hc := continuous_trivial K TwoTorsion
  obtain ⟨x, hx⟩ := second_nonzero
  have he (q : ℕ) (hq : 1 ≤ q) (hq' : q ≤ 2)
      (v : groupCohomology (Rep.res etaD A) q) :
      ∃ (B : CoefficientModule K) (_ : IsContinuousModule B) (i : A ⟶ B),
        Function.Injective i ∧
          groupCohomology.map (MonoidHom.id D) (Rep.resMap etaD i) q v = 0 := by
    have hcases : q = 1 ∨ q = 2 := by omega
    rcases hcases with rfl | rfl
    · exact ⟨A, hc, 𝟙 A, fun _ _ hv => hv, by rw [first_zero v, map_zero]⟩
    · exact second_effaced v
  obtain ⟨y, hy⟩ := hs he 2 (le_refl _) x
  exact hx (hy.symm.trans (comparison_zero hc y))
