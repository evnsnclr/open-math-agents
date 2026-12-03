import OMAStatements.S_mo_295004

/-!
Crux. For every pair of universes u and v, let L be the group on a and b
with a^4 = b^4, let x : L → C₂ send a to the generator and b to 1,
and let G = (C₂ × L) ⋊ ℤ with the generator of ℤ acting by
(c, l) ↦ (c * x(l), l). There is a natural number k such that for every natural i with k < i there exists
a natural isomorphism between Ext^i over ℤG out of the trivial module
and Ext^(i+2) over ℤG out of the trivial module, on all ℤG-modules
in universe max u v. The ordinary restriction in degree two to C₂
vanishes, so the periodicity has to be established without a degree-two
ordinary cup class.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
universe u v w z

private theorem dim_of_zero_splice {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
    {A X K P B : C}
    {f : A ⟶ X} {g : X ⟶ K} {j : K ⟶ P} {p : P ⟶ B}
    {fg : f ≫ g = 0} {jp : j ≫ p = 0}
    (h₁ : (ShortComplex.mk f g fg).ShortExact)
    (h₂ : (ShortComplex.mk j p jp).ShortExact)
    (a b : ℕ) [HasProjectiveDimensionLT X a] [HasProjectiveDimensionLT P b]
    (hz : h₂.extClass.comp h₁.extClass (rfl : 1 + 1 = 2) = 0) :
    HasProjectiveDimensionLT B (max (a + 1) (max b 2)) := by
  apply HasProjectiveDimensionLT.mk
  intro i hi Y e
  have ha : a ≤ i - 1 := by omega
  have hb : b ≤ i := by omega
  have h₂degree : 1 + (i - 1) = i := by omega
  have h₁degree : 1 + (i - 2) = i - 1 := by omega
  obtain ⟨e₁, rfl⟩ := Ext.contravariant_sequence_exact₃ h₂ Y e
    (((Ext.mk₀ p).comp e (zero_add i)).eq_zero_of_hasProjectiveDimensionLT b hb) h₂degree
  obtain ⟨e₀, rfl⟩ := Ext.contravariant_sequence_exact₃ h₁ Y e₁
    (((Ext.mk₀ g).comp e₁ (zero_add (i - 1))).eq_zero_of_hasProjectiveDimensionLT a ha) h₁degree
  rw [← Ext.comp_assoc _ _ _ (rfl : 1 + 1 = 2) h₁degree (by omega), hz, Ext.zero_comp]

private theorem shortExact_of_exact_pair {C : Type u} [Category.{v} C] [Abelian C]
    {A X P B : C} {f : A ⟶ X} {d : X ⟶ P} {p : P ⟶ B}
    {fd : f ≫ d = 0} {dp : d ≫ p = 0}
    (hx : (ShortComplex.mk f d fd).Exact) (hp : (ShortComplex.mk d p dp).Exact)
    [Mono f] :
    (ShortComplex.mk f (kernel.lift p d dp)
      (by rw [← cancel_mono (kernel.ι p), Category.assoc, kernel.lift_ι, zero_comp, fd])).ShortExact := by
  haveI : Epi (kernel.lift p d dp) := hp.epi_kernelLift
  refine { exact := ?_, mono_f := inferInstanceAs (Mono f), epi_g := inferInstanceAs (Epi (kernel.lift p d dp)) }
  apply ShortComplex.exact_of_f_is_kernel
  apply KernelFork.IsLimit.ofι'
  intro W t ht
  refine ⟨hx.lift t ?_, hx.lift_f _ _⟩
  change t ≫ d = 0
  change t ≫ kernel.lift p d dp = 0 at ht
  calc
    t ≫ d = t ≫ kernel.lift p d dp ≫ kernel.ι p := congrArg (t ≫ ·) (kernel.lift_ι p d dp).symm
    _ = 0 := by rw [← Category.assoc, ht, zero_comp]

private theorem dim_map_of_projective {C : Type u} {D : Type v} [Category C] [Category D]
    [Abelian C] [Abelian D] [EnoughProjectives C] (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ X : C, Projective X → Projective (F.obj X))
    (n : ℕ) (X : C) (h : HasProjectiveDimensionLE X n) : HasProjectiveDimensionLE (F.obj X) n := by
  induction n generalizing X with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero] at h ⊢
    exact hF X h
  | succ n ih =>
    let p := Projective.π X
    haveI : Epi p := inferInstanceAs (Epi (Projective.π X))
    let S := ShortComplex.kernelSequence p
    have hS : S.ShortExact :=
      { exact := ShortComplex.kernelSequence_exact p, epi_g := inferInstanceAs (Epi p), mono_f := inferInstanceAs (Mono (kernel.ι p)) }
    have hP : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
    have hK : HasProjectiveDimensionLE S.X₁ n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n hP).mp h
    exact ((hS.map_of_exact F).hasProjectiveDimensionLT_X₃_iff n (hF _ hP)).mpr
      (ih _ hK)

private theorem no_exact_five {C : Type u} {D : Type v} [Category C] [Category D]
    [Abelian C] [Abelian D] [EnoughProjectives C] [HasExt.{w} C] [HasExt.{z} D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (hF : ∀ X : C, Projective X → Projective (F.obj X))
    (T : C) (hz : ∀ e : Ext.{w} T T 2, (e.mapExactFunctor F : Ext.{z} (F.obj T) (F.obj T) 2) = 0)
    (hinf : ∀ n, ¬ HasProjectiveDimensionLT (F.obj T) n)
    (S : ComposableArrows C 5) (hs : S.Exact) (hl : IsZero S.left) (hr : IsZero S.right)
    (e₁ : S.obj' 1 ≅ T) (e₄ : S.obj' 4 ≅ T)
    (n : ℕ) (hx : HasProjectiveDimensionLE (S.obj' 2) n) (hp : Projective (S.obj' 3)) :
    False := by
  haveI : Mono (S.map' 1 2) := (hs.exact' 0 1 2).mono_g (hl.eq_of_src _ 0)
  haveI : Epi (S.map' 3 4) := (hs.exact' 3 4 5).epi_f (hr.eq_of_tgt _ 0)
  let p := S.map' 3 4
  let h₁ := shortExact_of_exact_pair (hs.exact' 1 2 3) (hs.exact' 2 3 4)
  have h₂ : (ShortComplex.mk (kernel.ι p) p (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact p, mono_f := inferInstanceAs (Mono (kernel.ι p)), epi_g := inferInstanceAs (Epi (S.map' 3 4)) }
  let e : Ext.{w} (S.obj' 4) (S.obj' 1) 2 := h₂.extClass.comp h₁.extClass (rfl : 1 + 1 = 2)
  have he : (e.mapExactFunctor F : Ext.{z} (F.obj (S.obj' 4)) (F.obj (S.obj' 1)) 2) = 0 := by
    let e' := ((Ext.mk₀ e₄.inv).comp e (zero_add 2)).comp (Ext.mk₀ e₁.hom) (add_zero 2)
    have he' := hz e'
    change (((Ext.mk₀ e₄.inv).comp e (zero_add 2)).comp
      (Ext.mk₀ e₁.hom) (add_zero 2)).mapExactFunctor F = 0 at he'
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀] at he'
    have hh := congrArg (fun x => ((Ext.mk₀ (F.map e₄.hom)).comp x (zero_add 2)).comp
      (Ext.mk₀ (F.map e₁.inv)) (add_zero 2)) he'
    simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀, ← F.map_comp,
      Iso.hom_inv_id, Iso.inv_hom_id, F.map_id, Ext.mk₀_id_comp, Ext.comp_mk₀_id,
      Ext.comp_zero, Ext.zero_comp] using hh
  have hzero : ((h₂.map_of_exact F).extClass.comp (h₁.map_of_exact F).extClass
      (rfl : 1 + 1 = 2) : Ext.{z} (F.obj (S.obj' 4)) (F.obj (S.obj' 1)) 2) = 0 := by
    dsimp only [e] at he
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass] at he
    exact he
  haveI : HasProjectiveDimensionLE (F.obj (S.obj' 2)) n := dim_map_of_projective F hF n _ hx
  haveI : Projective (F.obj (S.obj' 3)) := hF _ hp
  haveI hdim := dim_of_zero_splice (h₁.map_of_exact F) (h₂.map_of_exact F) (n + 1) 1 hzero
  exact hinf (max ((n + 1) + 1) (max 1 2))
    (hasProjectiveDimensionLT_of_iso (F.mapIso e₄) (max ((n + 1) + 1) (max 1 2)))

namespace PeriodicWindow

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {T : C}
variable (P : ProjectiveResolution T)
variable {p n p' n' : ℕ} (h : p + 1 = n) (h' : p' + 1 = n')
variable (a : P.complex.X p ≅ P.complex.X p')
variable (b : P.complex.X n ≅ P.complex.X n')
variable (c : P.complex.X (n + 1) ≅ P.complex.X (n' + 1))
variable (left : b.hom ≫ P.complex.d n' p' = P.complex.d n p ≫ a.hom)
variable (right : c.hom ≫ P.complex.d (n' + 1) n' = P.complex.d (n + 1) n ≫ b.hom)

private abbrev Cyc (Y : C) (i : ℕ) :=
  (Preadditive.leftComp Y (P.complex.d (i + 1) i)).ker

private noncomputable def classMap (Y : C) (i : ℕ) : Cyc P Y i →+ Ext T Y i where
  toFun f := P.extMk f.1 (i + 1) rfl f.2
  map_zero' := P.extMk_zero _ rfl
  map_add' f g := (P.add_extMk f.1 g.1 _ rfl f.2 g.2).symm

private theorem classMap_surj (Y : C) (i : ℕ) : Function.Surjective (classMap P Y i) := by
  intro e
  obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (i + 1) rfl
  exact ⟨⟨f, hf⟩, rfl⟩

include right in
private theorem cycle_inv {Y : C} {f : P.complex.X n ⟶ Y}
    (hf : P.complex.d (n + 1) n ≫ f = 0) :
    P.complex.d (n' + 1) n' ≫ (b.inv ≫ f) = 0 := by
  rw [← cancel_epi c.hom, comp_zero, ← Category.assoc, right, Category.assoc,
    Iso.hom_inv_id_assoc, hf]

private noncomputable def cycleMap (Y : C) : Cyc P Y n →+ Cyc P Y n' where
  toFun f := ⟨b.inv ≫ f.1, cycle_inv P b c right f.2⟩
  map_zero' := Subtype.ext (comp_zero)
  map_add' _ _ := Subtype.ext (Preadditive.comp_add ..)

include h h' left in
private theorem classMap_le (Y : C) :
    (classMap P Y n).ker ≤ ((classMap P Y n').comp (cycleMap P b c right Y)).ker := by
  intro f hf
  change P.extMk f.1 _ rfl f.2 = 0 at hf
  obtain ⟨g, hg⟩ := (P.extMk_eq_zero_iff f.1 _ rfl f.2 p h).mp hf
  change P.extMk (b.inv ≫ f.1) _ rfl (cycle_inv P b c right f.2) = 0
  apply (P.extMk_eq_zero_iff _ _ rfl _ p' h').mpr
  refine ⟨a.inv ≫ g, ?_⟩
  rw [← cancel_epi b.hom, ← Category.assoc, left, Category.assoc, Iso.hom_inv_id_assoc,
    hg, Iso.hom_inv_id_assoc]

private noncomputable def shift (Y : C) : Ext T Y n →+ Ext T Y n' :=
  (classMap P Y n).liftOfSurjective (classMap_surj P Y n)
    ⟨_, classMap_le P h h' a b c left right Y⟩

private theorem shift_mk {Y : C} (f : P.complex.X n ⟶ Y)
    (hf : P.complex.d (n + 1) n ≫ f = 0) :
    shift P h h' a b c left right Y (P.extMk f _ rfl hf) =
      P.extMk (b.inv ≫ f) _ rfl (cycle_inv P b c right hf) := by
  exact AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ (⟨f, hf⟩ : Cyc P Y n)

private theorem inverse_comm {X X' Y Y' : C} (e : X ≅ X') (f : Y ≅ Y')
    {d : X ⟶ Y} {d' : X' ⟶ Y'} (comm : e.hom ≫ d' = d ≫ f.hom) :
    e.inv ≫ d = d' ≫ f.inv := by
  rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc, ← Category.assoc, comm,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

set_option maxHeartbeats 600000 in
noncomputable def iso : extFunctorObj T n ≅ extFunctorObj T n' := by
  have li : b.symm.hom ≫ P.complex.d n p = P.complex.d n' p' ≫ a.symm.hom :=
    inverse_comm b a left
  have ri : c.symm.hom ≫ P.complex.d (n + 1) n = P.complex.d (n' + 1) n' ≫ b.symm.hom :=
    inverse_comm c b right
  refine NatIso.ofComponents (fun Y => ?_) ?_
  · refine
      { hom := AddCommGrpCat.ofHom (shift P h h' a b c left right Y)
        inv := AddCommGrpCat.ofHom (shift P h' h a.symm b.symm c.symm li ri Y)
        hom_inv_id := ?_
        inv_hom_id := ?_ }
    · ext e
      obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (n + 1) rfl
      change shift P h' h a.symm b.symm c.symm li ri Y
        (shift P h h' a b c left right Y (P.extMk f _ rfl hf)) = _
      simp only [shift_mk, Iso.symm_inv, Iso.hom_inv_id_assoc]
      rfl
    · ext e
      obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (n' + 1) rfl
      change shift P h h' a b c left right Y
        (shift P h' h a.symm b.symm c.symm li ri Y (P.extMk f _ rfl hf)) = _
      simp only [shift_mk, Iso.symm_inv, Iso.inv_hom_id_assoc]
      rfl
  · intro Y Y' g
    ext e
    obtain ⟨f, hf, rfl⟩ := P.extMk_surjective e (n + 1) rfl
    change shift P h h' a b c left right Y' ((P.extMk f _ rfl hf).comp (Ext.mk₀ g)
      (add_zero _)) = (shift P h h' a b c left right Y (P.extMk f _ rfl hf)).comp
      (Ext.mk₀ g) (add_zero _)
    simp only [ProjectiveResolution.extMk_comp_mk₀, shift_mk, Category.assoc]

end PeriodicWindow

namespace PeriodicMatrices

variable {R : Type u} [Ring R]

abbrev Four (R : Type u) := R × R × R × R

structure Coeff (R : Type u) [Ring R] where
  s : R
  n : R
  a : R
  b : R
  d : R
  e : R
  t : R
  x : R
  y : R
  z : R
  sn : s * n = 0
  ns : n * s = 0
  horizontal : d * a = e * b
  sa : Commute s a
  sb : Commute s b
  sd : Commute s d
  se : Commute s e
  na : Commute n a
  nb : Commute n b
  nd : Commute n d
  ne : Commute n e
  st : Commute s t
  nt : Commute n t
  bt : Commute b t
  et : Commute e t
  xs : Commute x s
  ys : Commute y s
  sz : s * z = 0
  lift_a : a * t = t * a + t * x * s
  lift_d : t * d = d * t + t * y * s
  lift_corner : d * t * x = t * z * n + t * y * a

variable (r : Coeff R)

private def vd (v p q : R) : Four R →ₗ[R] Four R where
  toFun x := (x.1 * v + x.2.1 * r.a + x.2.2.1 * r.b,
    -(x.2.1 * p) + x.2.2.2 * r.d, -(x.2.2.1 * p) - x.2.2.2 * r.e, x.2.2.2 * q)
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, add_mul, neg_add, sub_eq_add_neg] <;> abel
  map_smul' a x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add, mul_sub,
      mul_neg, mul_assoc, Prod.smul_mk]

private abbrev vdiff (k : ℕ) : R := if Even k then r.n else r.s

noncomputable def diff (k : ℕ) : Four R →ₗ[R] Four R :=
  vd r (vdiff r (k + 1)) (if k = 0 then 0 else vdiff r k)
    (if k ≤ 1 then 0 else vdiff r (k + 1))

private def feven : Four R →ₗ[R] Four R where
  toFun x := (x.1 * r.t + x.2.2.2 * (r.t * r.z),
    x.2.1 * r.t + x.2.2.2 * (r.t * r.y), x.2.2.1 * r.t, x.2.2.2 * r.t)
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, add_mul] <;> abel
  map_smul' a x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add,
      mul_assoc, Prod.smul_mk]

private def fodd : Four R →ₗ[R] Four R where
  toFun x := (x.1 * r.t + x.2.1 * (r.t * r.x), x.2.1 * r.t, x.2.2.1 * r.t, x.2.2.2 * r.t)
  map_add' x y := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, add_mul] <;> abel
  map_smul' a x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_add,
      mul_assoc, Prod.smul_mk]

noncomputable def lift (k : ℕ) : Four R →ₗ[R] Four R :=
  if Even k then feven r else fodd r

def term (k : ℕ) : Submodule R (Four R) where
  carrier := { x | (k = 0 → x.2.1 = 0 ∧ x.2.2.1 = 0) ∧ (k ≤ 1 → x.2.2.2 = 0) }
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨fun h => by simp [(hx h).1, (hx h).2, (hy h).1, (hy h).2],
      fun h => by simp [hx' h, hy' h]⟩
  smul_mem' := by
    rintro a x ⟨hx, hx'⟩
    exact ⟨fun h => by simp [(hx h).1, (hx h).2], fun h => by simp [hx' h]⟩

private theorem diff_mem (k : ℕ) (x : term (R := R) (k + 1)) :
    diff r k x.1 ∈ term (R := R) k := by
  change (_ → _ ∧ _) ∧ (_ → _)
  constructor
  · intro h
    subst h
    have hx := x.2.2 (by omega)
    simp [diff, vd, hx]
  · intro h
    simp [diff, vd, h]

private theorem lift_mem (k : ℕ) (x : term (R := R) k) :
    lift r k x.1 ∈ term (R := R) k := by
  change (_ → _ ∧ _) ∧ (_ → _)
  constructor
  · intro h
    subst h
    obtain ⟨hx, hx'⟩ := x.2.1 rfl
    have hw := x.2.2 (by omega)
    simp [lift, feven, hx, hx', hw]
  · intro h
    have hw := x.2.2 h
    by_cases he : Even k <;> simp [lift, feven, fodd, he, hw]

noncomputable def d (k : ℕ) : term (R := R) (k + 1) →ₗ[R] term (R := R) k :=
  ((diff r k).comp (term _).subtype).codRestrict _ (diff_mem r k)

noncomputable def f (k : ℕ) : term (R := R) k →ₗ[R] term (R := R) k :=
  ((lift r k).comp (term _).subtype).codRestrict _ (lift_mem r k)

private theorem diff_squared_aux (v p q : R)
    (hvp : v * p = 0) (hpv : p * v = 0) (hvq : v * q = 0)
    (ha : Commute r.a p) (hb : Commute r.b p)
    (hd : Commute r.d v) (he : Commute r.e v) (x : Four R) :
    vd r p v q (vd r v p v x) = 0 := by
  simp only [vd, LinearMap.coe_mk, AddHom.coe_mk]
  apply Prod.ext
  · simp only [Prod.fst_zero, add_mul, neg_mul, sub_mul, mul_assoc, hvp, hpv, mul_zero, add_zero, zero_add,
      ← ha.eq, ← hb.eq, r.horizontal]
    abel
  · apply Prod.ext
    · simp only [Prod.fst_zero, Prod.snd_zero, add_mul, neg_mul, mul_assoc, hpv, mul_zero, neg_zero, zero_add, hd.eq]
      abel
    · apply Prod.ext
      · simp only [Prod.fst_zero, Prod.snd_zero, sub_mul, neg_mul, mul_assoc, hpv, mul_zero, neg_zero, zero_sub, he.eq]
        abel
      · simp [mul_assoc, hvq]

private theorem diff_squared (k : ℕ) (x : term (R := R) (k + 2)) :
    diff r k (diff r (k + 1) x.1) = 0 := by
  cases k with
  | zero =>
    change vd r r.s 0 0 (vd r r.n r.s 0 x.1) = 0
    simp only [vd, LinearMap.coe_mk, AddHom.coe_mk]
    apply Prod.ext
    · simp only [Prod.fst_zero, add_mul, neg_mul, sub_mul, mul_assoc, r.ns, mul_zero, zero_add,
        r.sa.eq, r.sb.eq, r.horizontal]
      abel
    · simp [vd]
  | succ k =>
    cases k with
    | zero =>
      change vd r r.n r.s 0 (vd r r.s r.n r.s x.1) = 0
      exact diff_squared_aux r _ _ _ r.sn r.ns (mul_zero _) r.na.symm r.nb.symm r.sd.symm
        r.se.symm _
    | succ k =>
      have h₀ : ¬ k + 2 = 0 := by omega
      have h₁ : ¬ k + 2 ≤ 1 := by omega
      have h₂ : ¬ k + 2 + 1 = 0 := by omega
      have h₃ : ¬ k + 2 + 1 ≤ 1 := by omega
      change diff r (k + 2) (diff r (k + 2 + 1) x.1) = _
      by_cases hk : Even (k + 2)
      · simp only [diff, vdiff, if_neg h₀, if_neg h₁, if_neg h₂, if_neg h₃,
          Nat.even_add_one, not_not, hk, if_true, if_false, not_true_eq_false, not_false_eq_true]
        exact diff_squared_aux r _ _ _ r.ns r.sn r.ns r.sa.symm r.sb.symm r.nd.symm r.ne.symm _
      · simp only [diff, vdiff, if_neg h₀, if_neg h₁, if_neg h₂, if_neg h₃,
          Nat.even_add_one, not_not, hk, if_true, if_false, not_true_eq_false, not_false_eq_true]
        exact diff_squared_aux r _ _ _ r.sn r.ns r.sn r.na.symm r.nb.symm r.sd.symm r.se.symm _

theorem d_squared (k : ℕ) : (d r k).comp (d r (k + 1)) = 0 := by
  ext x : 1
  apply Subtype.ext
  exact diff_squared r k x

private theorem lift_diff_odd (p : R) (h : Commute p r.t) (x : Four R) :
    vd r r.s p r.s (fodd r x) = feven r (vd r r.s p r.s x) := by
  have hA : r.a * r.t = r.t * r.a + r.t * (r.x * r.s) := by
    simpa only [mul_assoc] using r.lift_a
  have hD : r.t * r.d = r.d * r.t + r.t * (r.y * r.s) := by
    simpa only [mul_assoc] using r.lift_d
  have hZ : r.s * (r.t * r.z) = 0 := by
    rw [← mul_assoc, r.st.eq, mul_assoc, r.sz, mul_zero]
  have hY : r.s * (r.t * r.y) = r.t * (r.y * r.s) := by
    rw [← mul_assoc, r.st.eq, mul_assoc, r.ys.symm.eq]
  simp only [vd, feven, fodd, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq,
    add_mul, neg_mul, sub_mul, mul_assoc, hA, hD, hZ, hY, r.st.eq, r.bt.eq, r.et.eq, h.eq,
    mul_zero, add_zero, mul_add]
  constructor
  · abel
  · constructor
    · abel
    · trivial

private theorem lift_diff_even (q : R) (h : Commute q r.t) (x : Four R) :
    vd r r.n r.s q (feven r x) = fodd r (vd r r.n r.s q x) := by
  have hA : r.a * r.t = r.t * r.a + r.t * (r.x * r.s) := by
    simpa only [mul_assoc] using r.lift_a
  have hD : r.t * r.d = r.d * r.t + r.t * (r.y * r.s) := by
    simpa only [mul_assoc] using r.lift_d
  have hX : r.s * (r.t * r.x) = r.t * (r.x * r.s) := by
    rw [← mul_assoc, r.st.eq, mul_assoc, r.xs.symm.eq]
  have hM : r.d * (r.t * r.x) = r.t * (r.z * r.n) + r.t * (r.y * r.a) := by
    simpa only [mul_assoc] using r.lift_corner
  simp only [vd, feven, fodd, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq,
    add_mul, neg_mul, sub_mul, mul_assoc, hA, hD, hX, hM, r.st.eq, r.nt.eq, r.bt.eq,
    r.et.eq, h.eq, mul_add, neg_add]
  constructor
  · abel
  · constructor
    · abel
    · trivial

private theorem lift_diff (k : ℕ) (x : term (R := R) (k + 1)) :
    diff r k (lift r (k + 1) x.1) = lift r k (diff r k x.1) := by
  cases k with
  | zero =>
    change vd r r.s 0 0 (fodd r x.1) = feven r (vd r r.s 0 0 x.1)
    have hx := x.2.2 (by omega)
    simpa [vd, feven, fodd, hx] using lift_diff_odd r 0 (Commute.zero_left _) x.1
  | succ k =>
    cases k with
    | zero =>
      change vd r r.n r.s 0 (feven r x.1) = fodd r (vd r r.n r.s 0 x.1)
      exact lift_diff_even r 0 (Commute.zero_left _) x.1
    | succ k =>
      have h₀ : ¬ k + 2 = 0 := by omega
      have h₁ : ¬ k + 2 ≤ 1 := by omega
      change diff r (k + 2) (lift r (k + 2 + 1) x.1) = lift r (k + 2) (diff r (k + 2) x.1)
      by_cases hk : Even (k + 2)
      · simpa only [diff, vdiff, lift, if_neg h₀, if_neg h₁, Nat.even_add_one, hk,
          not_true_eq_false, if_true, if_false] using lift_diff_odd r r.n r.nt x.1
      · simpa only [diff, vdiff, lift, if_neg h₀, if_neg h₁, Nat.even_add_one, hk,
          not_false_eq_true, if_true, if_false] using lift_diff_even r r.n r.nt x.1

theorem f_comm (k : ℕ) : (d r k).comp (f r (k + 1)) = (f r k).comp (d r k) := by
  ext x : 1
  apply Subtype.ext
  exact lift_diff r k x

theorem term_periodic (k : ℕ) (hk : 2 ≤ k) : term (R := R) (k + 2) = term k := by
  have h₀ : ¬ k = 0 := by omega
  have h₁ : ¬ k ≤ 1 := by omega
  have h₂ : ¬ k + 2 = 0 := by omega
  have h₃ : ¬ k + 2 ≤ 1 := by omega
  ext x
  change (((k + 2 = 0) → _) ∧ ((k + 2 ≤ 1) → _)) ↔ ((k = 0 → _) ∧ (k ≤ 1 → _))
  simp [h₀, h₁, h₂, h₃]

private theorem even_periodic (k : ℕ) : Even (k + 2) ↔ Even k := by
  rw [show k + 2 = k + 1 + 1 by omega, Nat.even_add_one, Nat.even_add_one, not_not]

theorem diff_periodic (k : ℕ) (hk : 2 ≤ k) : diff r (k + 2) = diff r k := by
  have h₀ : ¬ k = 0 := by omega
  have h₁ : ¬ k ≤ 1 := by omega
  have h₂ : ¬ k + 2 = 0 := by omega
  have h₃ : ¬ k + 2 ≤ 1 := by omega
  have hp := even_periodic k
  have hp' : Even (k + 2 + 1) ↔ Even (k + 1) := by
    rw [show k + 2 + 1 = (k + 1) + 2 by omega]
    exact even_periodic _
  simp only [diff, vdiff, h₀, h₁, h₂, h₃, if_false, hp, hp']

theorem lift_periodic (k : ℕ) : lift r (k + 2) = lift r k := by
  simp only [lift, even_periodic]


variable {Q : Type u} {B : Type w} [Ring Q] [Ring B] (π : R →+* Q) (ε : Q →+* B)

private def pad (k : ℕ) (x : R) : term (R := R) k :=
  ⟨(x, 0, 0, 0), by exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩⟩

private def ofFour {k : ℕ} (hk : 2 ≤ k) (x : Four R) : term (R := R) k :=
  ⟨x, ⟨fun h => by omega, fun h => by omega⟩⟩

variable (cyc : ∀ m (x : R), x * vdiff r m = 0 ↔ ∃ y, y * vdiff r (m + 1) = x)
  (bottom : ∀ x, π x = 0 ↔ ∃ y, y * r.s = x)
  (one : ∀ a b : Q, a * π r.a + b * π r.b = 0 → ∃ c, c * π r.d = a ∧ -(c * π r.e) = b)
  (two : ∀ c : Q, c * π r.d = 0 → c = 0)
  (sπ : Function.Surjective π)

include cyc in
private theorem fill_first {k : ℕ} (x : term (R := R) (k + 1)) (hx : d r k x = 0)
    (a : term (R := R) (k + 2))
    (ha₁ : (d r (k + 1) a).1.2.1 = x.1.2.1)
    (ha₂ : (d r (k + 1) a).1.2.2.1 = x.1.2.2.1)
    (ha₃ : (d r (k + 1) a).1.2.2.2 = x.1.2.2.2) :
    ∃ y : term (R := R) (k + 2), d r (k + 1) y = x := by
  let z := x - d r (k + 1) a
  have hz : z.1 = (z.1.1, 0, 0, 0) := by
    change (_ - _, _ - _, _ - _, _ - _) = _
    rw [← ha₁, ← ha₂, ← ha₃]
    simp only [sub_self]
    rfl
  have hz' : d r k z = 0 := by
    simp only [z, map_sub, hx, ← LinearMap.comp_apply, d_squared, LinearMap.zero_apply, sub_zero]
  have hV : z.1.1 * vdiff r (k + 1) = 0 := by
    have hh := congrArg (fun v : term (R := R) k => v.1.1) hz'
    change z.1.1 * vdiff r (k + 1) + z.1.2.1 * r.a + z.1.2.2.1 * r.b = 0 at hh
    rw [show z.1.2.1 = 0 from congrArg (fun v : Four R => v.2.1) hz,
      show z.1.2.2.1 = 0 from congrArg (fun v : Four R => v.2.2.1) hz] at hh
    simpa only [zero_mul, add_zero] using hh
  obtain ⟨m, hm⟩ := (cyc (k + 1) z.1.1).mp hV
  have hpad : d r (k + 1) (pad (k + 2) m) = z := by
    apply Subtype.ext
    change diff r (k + 1) (m, 0, 0, 0) = z.1
    rw [hz]
    simp only [diff, vd, LinearMap.coe_mk, AddHom.coe_mk, zero_mul, add_zero,
      neg_zero, sub_zero, hm]
  refine ⟨a + pad (k + 2) m, ?_⟩
  rw [map_add, hpad]
  exact add_sub_cancel _ _

include cyc in
private theorem fill_middle {k : ℕ} (hk : 1 ≤ k)
    (x : term (R := R) (k + 1)) (hx : d r k x = 0) (w : R)
    (hw : w * vdiff r (k + 2) = x.1.2.2.2) :
    ∃ y, d r (k + 1) y = x := by
  let a : term (R := R) (k + 2) := ofFour (by omega) (0, 0, 0, w)
  let z := x - d r (k + 1) a
  have hwa : (d r (k + 1) a).1.2.2.2 = x.1.2.2.2 := by
    change w * (if k + 1 ≤ 1 then 0 else vdiff r (k + 1 + 1)) = _
    rw [if_neg (by omega)]
    exact hw
  have hwz : z.1.2.2.2 = 0 := by
    change x.1.2.2.2 - (d r (k + 1) a).1.2.2.2 = 0
    rw [hwa, sub_self]
  have hz : d r k z = 0 := by
    simp only [z, map_sub, hx, ← LinearMap.comp_apply, d_squared, LinearMap.zero_apply, sub_zero]
  have ha : z.1.2.1 * vdiff r k = 0 := by
    have hh := congrArg (fun v : term (R := R) k => v.1.2.1) hz
    change -(z.1.2.1 * (if k = 0 then 0 else vdiff r k)) + z.1.2.2.2 * r.d = 0 at hh
    simpa [if_neg (by omega : k ≠ 0), hwz] using hh
  have hb : z.1.2.2.1 * vdiff r k = 0 := by
    have hh := congrArg (fun v : term (R := R) k => v.1.2.2.1) hz
    change -(z.1.2.2.1 * (if k = 0 then 0 else vdiff r k)) - z.1.2.2.2 * r.e = 0 at hh
    simpa [if_neg (by omega : k ≠ 0), hwz] using hh
  obtain ⟨y₁, hy₁⟩ := (cyc k z.1.2.1).mp ha
  obtain ⟨y₂, hy₂⟩ := (cyc k z.1.2.2.1).mp hb
  let b : term (R := R) (k + 2) := ofFour (by omega) (0, -y₁, -y₂, 0)
  obtain ⟨y, hy⟩ := fill_first r cyc z hz b
    (by change -(-y₁ * (if k + 1 = 0 then 0 else vdiff r (k + 1))) + 0 * r.d = _
        rw [if_neg (by omega), neg_mul, neg_neg, zero_mul, add_zero, hy₁])
    (by change -(-y₂ * (if k + 1 = 0 then 0 else vdiff r (k + 1))) - 0 * r.e = _
        rw [if_neg (by omega), neg_mul, neg_neg, zero_mul, sub_zero, hy₂])
    (by change 0 * _ = _; rw [hwz, zero_mul])
  exact ⟨y + a, by rw [map_add, hy]; exact sub_add_cancel _ _⟩

include cyc bottom one two sπ in
theorem exact_d (k : ℕ) : Function.Exact (d r (k + 1)) (d r k) := by
  intro x
  refine ⟨?_, ?_⟩
  · intro hx
    cases k with
    | zero =>
      have h : x.1.1 * r.s + x.1.2.1 * r.a + x.1.2.2.1 * r.b = 0 :=
        congrArg (fun v : term (R := R) 0 => v.1.1) hx
      have hπs : π r.s = 0 := (bottom r.s).mpr ⟨1, one_mul _⟩
      have hπ : π x.1.2.1 * π r.a + π x.1.2.2.1 * π r.b = 0 := by
        simpa only [map_add, map_mul, hπs, mul_zero, zero_add, map_zero] using congrArg π h
      obtain ⟨c, hc₁, hc₂⟩ := one _ _ hπ
      obtain ⟨w, hw⟩ := sπ c
      have h₁ : π (w * r.d - x.1.2.1) = 0 := by rw [map_sub, map_mul, hw, hc₁, sub_self]
      have h₂ : π (-(w * r.e) - x.1.2.2.1) = 0 := by
        rw [map_sub, map_neg, map_mul, hw, hc₂, sub_self]
      obtain ⟨y, hy⟩ := (bottom _).mp h₁
      obtain ⟨z, hz⟩ := (bottom _).mp h₂
      refine fill_first r cyc x hx (ofFour (by decide) (0, y, z, w)) ?_ ?_ ?_
      · change -(y * r.s) + w * r.d = x.1.2.1
        rw [hy]
        abel
      · change -(z * r.s) - w * r.e = x.1.2.2.1
        rw [hz]
        abel
      · change w * 0 = x.1.2.2.2
        rw [mul_zero, x.2.2 (by decide)]
    | succ k =>
      cases k with
      | zero =>
        have h : -(x.1.2.1 * r.s) + x.1.2.2.2 * r.d = 0 :=
          congrArg (fun v : term (R := R) 1 => v.1.2.1) hx
        have hπs : π r.s = 0 := (bottom r.s).mpr ⟨1, one_mul _⟩
        have hπ : π x.1.2.2.2 * π r.d = 0 := by
          simpa only [map_add, map_neg, map_mul, hπs, mul_zero, neg_zero, zero_add, map_zero]
            using congrArg π h
        obtain ⟨w, hw⟩ := (bottom _).mp (two _ hπ)
        exact fill_middle r cyc (by decide) x hx w hw
      | succ k =>
        have hh := congrArg (fun v : term (R := R) (k + 2) => v.1.2.2.2) hx
        change x.1.2.2.2 * (if k + 2 ≤ 1 then 0 else vdiff r (k + 2 + 1)) = 0 at hh
        rw [if_neg (by omega)] at hh
        obtain ⟨w, hw⟩ := (cyc _ _).mp hh
        exact fill_middle r cyc (by omega) x hx w hw
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun (d_squared r k) y

include bottom sπ in
theorem exact_aug (hε : ∀ x : Q, ε x = 0 ↔ ∃ a b, a * π r.a + b * π r.b = x) :
    Function.Exact (d r 0) (fun x : term (R := R) 0 => ε (π x.1.1)) := by
  intro x
  refine ⟨?_, ?_⟩
  · intro hx
    obtain ⟨a, b, hab⟩ := (hε _).mp hx
    obtain ⟨y, hy⟩ := sπ a
    obtain ⟨z, hz⟩ := sπ b
    have hh : π (x.1.1 - (y * r.a + z * r.b)) = 0 := by
      rw [map_sub, map_add, map_mul, map_mul, hy, hz, hab, sub_self]
    obtain ⟨w, hw⟩ := (bottom _).mp hh
    let t : term (R := R) 1 := ⟨(w, y, z, 0), ⟨by omega, fun _ => rfl⟩⟩
    refine ⟨t, ?_⟩
    apply Subtype.ext
    have hx₁ := x.2.1 rfl
    have hx₂ := x.2.2 (by decide)
    change (w * r.s + y * r.a + z * r.b, -(y * 0) + 0 * r.d,
      -(z * 0) - 0 * r.e, 0 * 0) = x.1
    rw [hw]
    apply Prod.ext
    · change x.1.1 - (y * r.a + z * r.b) + y * r.a + z * r.b = x.1.1
      abel
    · change (-(y * 0) + 0 * r.d, -(z * 0) - 0 * r.e, 0 * 0) =
        (x.1.2.1, x.1.2.2.1, x.1.2.2.2)
      simp [hx₁.1, hx₁.2, hx₂]
  · rintro ⟨y, rfl⟩
    have hπs : π r.s = 0 := (bottom r.s).mpr ⟨1, one_mul _⟩
    change ε (π (y.1.1 * r.s + y.1.2.1 * r.a + y.1.2.2.1 * r.b)) = 0
    simp only [map_add, map_mul, hπs, mul_zero, zero_add]
    have hh := (hε (π y.1.2.1 * π r.a + π y.1.2.2.1 * π r.b)).mpr ⟨_, _, rfl⟩
    simpa only [map_add, map_mul] using hh

end PeriodicMatrices

namespace PeriodicCone

variable {R : Type u} [Ring R] (P : ℕ → Type v)
  [∀ n, AddCommGroup (P n)] [∀ n, Module R (P n)]

def Obj : ℕ → Type v
  | 0 => P 0
  | n + 1 => P (n + 1) × P n

instance (n : ℕ) : AddCommGroup (Obj P n) := by
  cases n
  · exact inferInstanceAs (AddCommGroup (P 0))
  · exact inferInstanceAs (AddCommGroup (P (_ + 1) × P _))

instance (n : ℕ) : Module R (Obj P n) := by
  cases n
  · exact inferInstanceAs (Module R (P 0))
  · exact inferInstanceAs (Module R (P (_ + 1) × P _))

variable (d : ∀ n, P (n + 1) →ₗ[R] P n) (h : ∀ n, P n →ₗ[R] P n)

def δ : ∀ n, Obj P (n + 1) →ₗ[R] Obj P n
  | 0 => (d 0).coprod (h 0)
  | n + 1 => ((d (n + 1)).coprod (h (n + 1))).prod
      ((-d n).comp (LinearMap.snd R (P (n + 2)) (P (n + 1))))

variable (sq : ∀ n x, d n (d (n + 1) x) = 0)
  (comm : ∀ n x, h n (d n x) = d n (h (n + 1) x))

include sq comm in
theorem square (n : ℕ) (x : Obj P (n + 2)) : δ P d h n (δ P d h (n + 1) x) = 0 := by
  cases n with
  | zero =>
    change d 0 (d 1 x.1 + h 1 x.2) + h 0 (-d 0 x.2) = 0
    rw [map_add, sq, zero_add, map_neg, comm, add_neg_cancel]
  | succ n =>
    change (d (n + 1) (d (n + 2) x.1 + h (n + 2) x.2) +
      h (n + 1) (-d (n + 1) x.2), -d n (-d (n + 1) x.2)) = (0, 0)
    rw [map_add, sq, zero_add, map_neg, comm, add_neg_cancel, map_neg, neg_neg, sq]

variable {A B : Type v} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
  (ε : P 0 →ₗ[R] A) (τ : A →ₗ[R] A) (ε' : A →ₗ[R] B)
  (bottom : Function.Exact (d 0) ε) (hex : ∀ n, Function.Exact (d (n + 1)) (d n))
  (augcomm : ∀ x, ε (h 0 x) = τ (ε x))

include sq comm bottom hex augcomm in
theorem exactAt (inj : Function.Injective τ) (n : ℕ) :
    Function.Exact (δ P d h (n + 1)) (δ P d h n) := by
  intro x
  refine ⟨?_, ?_⟩
  · intro hx
    have aux {j : ℕ} (u : P (j + 1)) (v : P j) (hv : ∃ w, d j w = v)
        (hu : d j u + h j v = 0) :
        ∃ (a : P (j + 2)) (b : P (j + 1)),
          d (j + 1) a + h (j + 1) b = u ∧ -d j b = v := by
      obtain ⟨w, hw⟩ := hv
      have hw' : d j (u + h (j + 1) w) = 0 := by rw [map_add, ← comm, hw, hu]
      obtain ⟨z, hz⟩ := (hex j (u + h (j + 1) w)).mp hw'
      exact ⟨z, -w, by rw [hz, map_neg, add_neg_cancel_right], by rw [map_neg, neg_neg, hw]⟩
    cases n with
    | zero =>
      change d 0 x.1 + h 0 x.2 = 0 at hx
      have hv : ε x.2 = 0 := by
        apply inj
        have hε := congrArg ε hx
        have hzero := (bottom (d 0 x.1)).mpr ⟨x.1, rfl⟩
        rw [map_add, hzero, zero_add, augcomm, map_zero] at hε
        simpa only [map_zero] using hε
      obtain ⟨a, b, ha, hb⟩ := aux x.1 x.2 ((bottom _).mp hv) hx
      exact ⟨(a, b), Prod.ext ha hb⟩
    | succ n =>
      change (_, _) = (0, 0) at hx
      have hu : d (n + 1) x.1 + h (n + 1) x.2 = 0 := congrArg Prod.fst hx
      have hv : d n x.2 = 0 := neg_eq_zero.mp (congrArg Prod.snd hx)
      obtain ⟨a, b, ha, hb⟩ := aux x.1 x.2 ((hex n _).mp hv) hu
      exact ⟨(a, b), Prod.ext ha hb⟩
  · rintro ⟨y, rfl⟩
    exact square P d h sq comm n y

include bottom augcomm in
theorem exactZero (surj : Function.Surjective ε) (hε : Function.Exact τ ε') :
    Function.Exact (δ P d h 0) (ε'.comp ε) := by
  intro x
  change (ε' (ε x) = 0) ↔ x ∈ Set.range (δ P d h 0)
  let x₀ : P 0 := x
  change (ε' (ε x₀) = 0) ↔ x₀ ∈ Set.range (δ P d h 0)
  refine ⟨?_, ?_⟩
  · intro hx
    obtain ⟨a, ha⟩ := (hε (ε x₀)).mp hx
    obtain ⟨y, hy⟩ := surj a
    have hz : ε (x₀ - h 0 y) = 0 := by rw [map_sub, augcomm, hy, ha, sub_self]
    obtain ⟨z, hz⟩ := (bottom _).mp hz
    exact ⟨(z, y), by change d 0 z + h 0 y = x₀; rw [hz, sub_add_cancel]⟩
  · rintro ⟨⟨z, y⟩, rfl⟩
    change ε' (ε (d 0 z + h 0 y)) = 0
    rw [map_add, (bottom _).mpr ⟨z, rfl⟩, zero_add, augcomm]
    exact (hε _).mpr ⟨ε y, rfl⟩

noncomputable abbrev chain : ChainComplex (ModuleCat.{v} R) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of R (Obj P n)) (fun n => ModuleCat.ofHom (δ P d h n))
    (fun n => by ext x; exact square P d h sq comm n x)

noncomputable def resolution (inj : Function.Injective τ)
    (surj : Function.Surjective ε) (surj' : Function.Surjective ε')
    (hε : Function.Exact τ ε') (proj : ∀ n, Projective (ModuleCat.of R (Obj P n))) :
    ProjectiveResolution (ModuleCat.of R B) where
  complex := chain P d h sq comm
  projective := proj
  π := ((chain P d h sq comm).toSingle₀Equiv _).symm
    ⟨ModuleCat.ofHom (ε'.comp ε), by
      change ModuleCat.ofHom (δ P d h 0) ≫ ModuleCat.ofHom (ε'.comp ε) = 0
      ext x
      exact (exactZero P d h ε τ ε' bottom augcomm surj hε _).mpr ⟨x, rfl⟩⟩
  quasiIso :=
    { quasiIsoAt := fun n => by
        cases n with
        | zero =>
          rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
          refine ⟨?_, ?_⟩
          · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
            change Function.Exact (δ P d h 0) (ε'.comp ε)
            exact exactZero P d h ε τ ε' bottom augcomm surj hε
          · rw [ModuleCat.epi_iff_surjective]
            change Function.Surjective (ε'.comp ε)
            exact surj'.comp surj
        | succ n =>
          rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
            HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
            ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
          change Function.Exact
            (ConcreteCategory.hom ((chain P d h sq comm).d (n + 1 + 1) (n + 1)))
            (ConcreteCategory.hom ((chain P d h sq comm).d (n + 1) n))
          unfold chain
          simpa only [ChainComplex.of_d, ModuleCat.hom_ofHom] using
            exactAt P d h sq comm ε τ bottom hex augcomm inj n }

end PeriodicCone

namespace PeriodicAssembly

open PeriodicMatrices

variable {R : Type u} [Ring R] (r : Coeff R)

private def truncate (n : ℕ) : Four R →ₗ[R] term (R := R) n where
  toFun x := ⟨(x.1, if n = 0 then 0 else x.2.1, if n = 0 then 0 else x.2.2.1,
    if n ≤ 1 then 0 else x.2.2.2), by
      exact ⟨fun h => by simp [h], fun h => by simp [h]⟩⟩
  map_add' x y := by
    apply Subtype.ext
    by_cases h₀ : n = 0 <;> by_cases h₁ : n ≤ 1 <;>
      simp [h₀, h₁] <;> rfl
  map_smul' a x := by
    apply Subtype.ext
    by_cases h₀ : n = 0 <;> by_cases h₁ : n ≤ 1 <;>
      simp [h₀, h₁] <;> rfl

private instance (n : ℕ) : Module.Projective R (term (R := R) n : Type u) :=
  Module.Projective.of_split (term (R := R) n).subtype (truncate n) (by
    ext x : 1
    apply Subtype.ext
    have hx₀ := x.2.1
    have hx₁ := x.2.2
    rcases x with ⟨⟨x₀,x₁,x₂,x₃⟩, hx⟩
    change (x₀, if n = 0 then 0 else x₁, if n = 0 then 0 else x₂,
      if n ≤ 1 then 0 else x₃) = (x₀,x₁,x₂,x₃)
    by_cases h₀ : n = 0 <;> by_cases h₁ : n ≤ 1 <;> simp_all)

private abbrev P (R : Type u) [Ring R] (n : ℕ) := ULift.{v} (term (R := R) n)

noncomputable abbrev dd (n : ℕ) : P.{u,v} R (n+1) →ₗ[R] P.{u,v} R n :=
  ULift.moduleEquiv.symm.toLinearMap.comp ((d r n).comp ULift.moduleEquiv.toLinearMap)

noncomputable abbrev hh (n : ℕ) : P.{u,v} R n →ₗ[R] P.{u,v} R n :=
  ULift.moduleEquiv.symm.toLinearMap.comp (((f r n) - LinearMap.id).comp ULift.moduleEquiv.toLinearMap)

theorem sq (n : ℕ) (x : P.{u,v} R (n+2)) : dd r n (dd r (n+1) x) = 0 := by
  apply ULift.ext
  exact LinearMap.congr_fun (d_squared r n) x.down

theorem comm (n : ℕ) (x : P.{u,v} R (n+1)) :
    hh r n (dd r n x) = dd r n (hh r (n+1) x) := by
  apply ULift.ext
  change f r n (d r n x.down) - d r n x.down = d r n (f r (n+1) x.down - x.down)
  rw [map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply, f_comm]

private instance (n : ℕ) :
    Module.Projective R (PeriodicCone.Obj (P.{u,v} R) n) := by
  cases n
  · exact inferInstanceAs (Module.Projective R (P.{u,v} R 0))
  · exact inferInstanceAs (Module.Projective R (P.{u,v} R (_+1) × P.{u,v} R _))

theorem proj (n : ℕ) : Projective (ModuleCat.of R (PeriodicCone.Obj (P.{u,v} R) n)) :=
  inferInstance

private def castTerm {p q : Submodule R (Four R)} (h : p = q) : p ≃ₗ[R] q where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def upPeriod (k : ℕ) (hk : 2 ≤ k) :
    P.{u,v} R k ≃ₗ[R] P.{u,v} R (k+2) :=
  ULift.moduleEquiv.trans
    ((castTerm (term_periodic (R := R) k hk).symm).trans ULift.moduleEquiv.symm)

private theorem upPeriod_val (k : ℕ) (hk : 2 ≤ k) (x : P.{u,v} R k) :
    (upPeriod k hk x).down.1 = x.down.1 := rfl

private theorem ddPeriod (k : ℕ) (hk : 2 ≤ k) (x : P.{u,v} R (k+1)) :
    dd r (k+2) (upPeriod (k+1) (by omega) x) = upPeriod k hk (dd r k x) := by
  apply ULift.ext
  apply Subtype.ext
  change diff r (k+2) (upPeriod (k+1) (by omega) x).down.1 =
    (upPeriod k hk (dd r k x)).down.1
  rw [upPeriod_val, upPeriod_val, diff_periodic r k hk]
  rfl

private theorem hhPeriod (k : ℕ) (hk : 2 ≤ k) (x : P.{u,v} R k) :
    hh r (k+2) (upPeriod k hk x) = upPeriod k hk (hh r k x) := by
  apply ULift.ext
  apply Subtype.ext
  change lift r (k+2) (upPeriod k hk x).down.1 - (upPeriod k hk x).down.1 =
    (upPeriod k hk (hh r k x)).down.1
  rw [upPeriod_val, upPeriod_val, lift_periodic r k]
  rfl

noncomputable def conePeriod (k : ℕ) (hk : 3 ≤ k) :
    PeriodicCone.Obj (P.{u,v} R) k ≃ₗ[R] PeriodicCone.Obj (P.{u,v} R) (k+2) := by
  cases k with
  | zero => omega
  | succ k =>
    exact (upPeriod (k+1) (by omega)).prodCongr (upPeriod k (by omega))

theorem conePeriod_comm (k : ℕ) (hk : 3 ≤ k)
    (x : PeriodicCone.Obj (P.{u,v} R) (k+1)) :
    PeriodicCone.δ _ (dd r) (hh r) (k+2) (conePeriod (k+1) (by omega) x) =
      conePeriod k hk (PeriodicCone.δ _ (dd r) (hh r) k x) := by
  cases k with
  | zero => omega
  | succ k =>
    apply Prod.ext
    · change dd r (k+1+2) (upPeriod (k+2) (by omega) x.1) + hh r (k+1+2) (upPeriod (k+1) (by omega) x.2) =
        upPeriod (k+1) (by omega) (dd r (k+1) x.1 + hh r (k+1) x.2)
      rw [ddPeriod, hhPeriod, map_add]
    · change -dd r (k+2) (upPeriod (k+1) (by omega) x.2) = upPeriod k (by omega) (-dd r k x.2)
      rw [ddPeriod, map_neg]

end PeriodicAssembly

namespace InfiniteCyclic

open scoped MonoidAlgebra

abbrev Z := Multiplicative ℤ
abbrev R := MonoidAlgebra ℤ Z
noncomputable abbrev ofZ : Z →* R := MonoidAlgebra.of ℤ Z
def s : Z := Multiplicative.ofAdd (-1 : ℤ)
noncomputable abbrev augmentation : R →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ Z (1 : Z →* ℤ)).toRingHom

theorem augmentation_of (g : Z) : augmentation (ofZ g) = 1 := by
  change MonoidAlgebra.lift ℤ ℤ Z _ (MonoidAlgebra.single g 1) = 1
  simp

noncomputable def diff : R →ₗ[R] R where
  toFun x := x * (ofZ s - 1)
  map_add' _ _ := by rw [add_mul]
  map_smul' _ _ := by simp [mul_assoc]

theorem injective : Function.Injective diff := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hh : x * ofZ s = x := by
    change x * (ofZ s - 1) = 0 at hx
    rwa [mul_sub, mul_one, sub_eq_zero] at hx
  have h (g : Z) : x.coeff (g*s) = x.coeff g := by
    have hg := congrArg (fun w : R => w.coeff (g*s)) hh
    simpa only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_mul_single_mul, mul_one] using hg.symm
  classical
  ext g
  by_contra hg
  have hg' : x.coeff g ≠ 0 := by simpa only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hg
  have hall (n : ℕ) : x.coeff (g * s^n) = x.coeff g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, h, ih]
  let f : ℕ → x.coeff.support := fun n =>
    ⟨g * s^n, Finsupp.mem_support_iff.mpr (by rw [hall]; exact hg')⟩
  have hf : Function.Injective f := by
    intro k l hkl
    have hpow : s^k = s^l := mul_left_cancel (congrArg (fun y : x.coeff.support => y.1) hkl)
    have hs := congrArg Multiplicative.toAdd hpow
    simp only [s, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_neg, mul_one] at hs
    omega
  letI : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ

private theorem ofZ_sub_mem (g : Z) : ofZ g - 1 ∈ LinearMap.range diff := by
  have hmul (x y : Z) (hx : ofZ x - 1 ∈ LinearMap.range diff)
      (hy : ofZ y - 1 ∈ LinearMap.range diff) :
      ofZ (x*y) - 1 ∈ LinearMap.range diff := by
    have hh := (LinearMap.range diff).smul_mem (ofZ x) hy
    convert Submodule.add_mem _ hh hx using 1
    rw [map_mul, smul_eq_mul]
    noncomm_ring
  have hp : ofZ s - 1 ∈ LinearMap.range diff := ⟨1, by simp [diff]⟩
  have hn : ofZ s⁻¹ - 1 ∈ LinearMap.range diff := by
    refine ⟨-ofZ s⁻¹, ?_⟩
    change -ofZ s⁻¹ * (ofZ s - 1) = ofZ s⁻¹ - 1
    rw [mul_sub, neg_mul, ← map_mul, inv_mul_cancel, map_one, mul_one]
    abel
  rw [show g = s ^ (-g.toAdd) by
    apply Multiplicative.toAdd.injective
    simp [s, toAdd_zpow, zsmul_eq_mul]]
  apply zpow_induction_left (P := fun g => ofZ g - 1 ∈ LinearMap.range diff)
  · rw [map_one, sub_self]
    exact Submodule.zero_mem _
  · exact fun _ => hmul _ _ hp
  · exact fun _ => hmul _ _ hn

theorem exact_aug : Function.Exact diff augmentation := by
  intro x
  have h (x : R) : x - algebraMap ℤ R (augmentation x) ∈ LinearMap.range diff := by
    induction x using MonoidAlgebra.induction_on with
    | of g => simpa only [augmentation_of, map_one] using ofZ_sub_mem g
    | add x y hx hy =>
      convert Submodule.add_mem _ hx hy using 1
      rw [map_add, map_add]
      abel
    | smul z x hx =>
      have hh := (LinearMap.range diff).smul_mem (algebraMap ℤ R z) hx
      convert hh using 1
      simp [Algebra.smul_def, augmentation, mul_sub]
  constructor
  · intro hx
    have hx' := h x
    rw [hx, map_zero, sub_zero] at hx'
    exact hx'
  · rintro ⟨a,rfl⟩
    change augmentation (a*(ofZ s-1)) = 0
    simp [augmentation_of]

theorem augmentation_surjective : Function.Surjective augmentation := by
  intro n
  refine ⟨MonoidAlgebra.single 1 n, ?_⟩
  change MonoidAlgebra.lift ℤ ℤ Z _ (MonoidAlgebra.single 1 n) = n
  simp

end InfiniteCyclic


private theorem dim_reflect_of_projective {C : Type u} {D : Type v} [Category C] [Category D]
    [Abelian C] [Abelian D] [EnoughProjectives C] (F : C ⥤ D)
    [F.Full] [F.Faithful] [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesProjectiveObjects]
    (n : ℕ) (X : C) (h : HasProjectiveDimensionLE (F.obj X) n) : HasProjectiveDimensionLE X n := by
  induction n generalizing X with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero] at h ⊢
    exact F.projective_of_map_projective h
  | succ n ih =>
    let p := Projective.π X
    haveI : Epi p := inferInstanceAs (Epi (Projective.π X))
    let S := ShortComplex.kernelSequence p
    have hS : S.ShortExact :=
      { exact := ShortComplex.kernelSequence_exact p
        epi_g := inferInstanceAs (Epi p)
        mono_f := inferInstanceAs (Mono (kernel.ι p)) }
    have hP : Projective S.X₂ := inferInstanceAs (Projective (Projective.over X))
    have hK : HasProjectiveDimensionLE (F.obj S.X₁) n :=
      ((hS.map_of_exact F).hasProjectiveDimensionLT_X₃_iff n (F.projective_obj_of_projective hP)).mp h
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP).mpr (ih _ hK)


namespace HorizontalLift

open scoped MonoidAlgebra

variable {R : Type u} [Ring R] {K : Type v} [Group K]

private abbrev LiftRing (R : Type u) (K : Type v) [Ring R] := MonoidAlgebra R K

private theorem coeff_right (x : (LiftRing R K)) (d : R) (k : K) :
    (x * MonoidAlgebra.single 1 d).coeff k = x.coeff k * d := by
  rw [MonoidAlgebra.coeff_mul_single_apply, inv_one, mul_one]

private theorem lift_exists (x y : (LiftRing R K)) (P : R → R → R → Prop) (h₀ : P 0 0 0)
    (h : ∀ k : K, ∃ z : R, P (x.coeff k) (y.coeff k) z) :
    ∃ z : (LiftRing R K), ∀ k, P (x.coeff k) (y.coeff k) (z.coeff k) := by
  classical
  choose f hf using h
  let s := x.coeff.support ∪ y.coeff.support
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.onFinset s
    (fun k => if k ∈ s then f k else 0) (by
      intro k hk
      by_contra hn
      exact hk (if_neg hn))), ?_⟩
  intro k
  change P (x.coeff k) (y.coeff k) (if k ∈ s then f k else 0)
  by_cases hk : k ∈ s
  · rw [if_pos hk]
    exact hf k
  · have hx : x.coeff k = 0 := Finsupp.notMem_support_iff.mp (fun h => hk (Finset.mem_union_left _ h))
    have hy : y.coeff k = 0 := Finsupp.notMem_support_iff.mp (fun h => hk (Finset.mem_union_right _ h))
    simpa only [if_neg hk, hx, hy] using h₀

private theorem lift_exists₂ (x : (LiftRing R K)) (P : R → R → R → Prop) (h₀ : P 0 0 0)
    (h : ∀ k : K, ∃ y z : R, P (x.coeff k) y z) :
    ∃ y z : (LiftRing R K), ∀ k, P (x.coeff k) (y.coeff k) (z.coeff k) := by
  classical
  choose f g hfg using h
  let s := x.coeff.support
  let pad (a : K → R) := MonoidAlgebra.ofCoeff (Finsupp.onFinset s
    (fun k => if k ∈ s then a k else 0) (by
      intro k hk
      by_contra hn
      exact hk (if_neg hn)))
  refine ⟨pad f, pad g, ?_⟩
  intro k
  change P (x.coeff k) (if k ∈ s then f k else 0) (if k ∈ s then g k else 0)
  by_cases hk : k ∈ s
  · simpa only [if_pos hk] using hfg k
  · have hx : x.coeff k = 0 := Finsupp.notMem_support_iff.mp hk
    simpa only [if_neg hk, hx] using h₀

theorem exact_one (a b d e : R)
    (h : ∀ x y : R, x*a + y*b = 0 → ∃ z, z*d = x ∧ -(z*e) = y)
    (x y : (LiftRing R K)) (he : x * MonoidAlgebra.single 1 a + y * MonoidAlgebra.single 1 b = 0) :
    ∃ z : (LiftRing R K), z * MonoidAlgebra.single 1 d = x ∧ -(z * MonoidAlgebra.single 1 e) = y := by
  have hl (k : K) : ∃ z : R, z*d = x.coeff k ∧ -(z*e) = y.coeff k := by
    apply h
    have hh := congrArg (fun w : (LiftRing R K) => w.coeff k) he
    simpa only [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_right, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] using hh
  obtain ⟨z, hz⟩ := lift_exists x y (fun x y z => z*d = x ∧ -(z*e) = y)
    (by simp) hl
  refine ⟨z, ?_, ?_⟩
  · ext k
    rw [coeff_right, (hz k).1]
  · ext k
    simp only [MonoidAlgebra.coeff_neg, Finsupp.neg_apply, coeff_right, (hz k).2]

theorem exact_two (d : R) (h : ∀ z : R, z*d = 0 → z = 0)
    (x : (LiftRing R K)) (hx : x * MonoidAlgebra.single 1 d = 0) : x = 0 := by
  ext k
  apply h
  have hh := congrArg (fun w : (LiftRing R K) => w.coeff k) hx
  rw [coeff_right] at hh
  simpa only [MonoidAlgebra.coeff_zero, Finsupp.zero_apply] using hh

theorem exact_aug {B : Type*} [Ring B] (ε : R →+* B) (a b : R)
    (h : ∀ x, ε x = 0 ↔ ∃ y z : R, y*a + z*b = x)
    (x : (LiftRing R K)) : MonoidAlgebra.mapRingHom (M := K) ε x = 0 ↔
      ∃ y z : (LiftRing R K), y * MonoidAlgebra.single 1 a + z * MonoidAlgebra.single 1 b = x := by
  constructor
  · intro hx
    have hl (k : K) : ∃ y z : R, y*a + z*b = x.coeff k := by
      apply (h _).mp
      have hh := congrArg (fun w : MonoidAlgebra B K => w.coeff k) hx
      simpa only [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] using hh
    obtain ⟨y,z,hz⟩ := lift_exists₂ x (fun x y z => y*a + z*b = x) (by simp) hl
    refine ⟨y,z,?_⟩
    ext k
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_right, hz]
  · rintro ⟨y,z,rfl⟩
    ext k
    simp only [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_zero, Finsupp.zero_apply,
      MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_right]
    exact (h _).mpr ⟨_,_,rfl⟩

end HorizontalLift

namespace CocycleExtension

structure Cocycle (G : Type u) [Group G] where
  f : G → G → ℤ
  left_one : ∀ g, f 1 g = 0
  right_one : ∀ g, f g 1 = 0
  cocycle : ∀ g h k, f g h + f (g * h) k = f h k + f g (h * k)

structure Total {G : Type u} [Group G] (F : Cocycle G) where
  exponent : ℤ
  elem : G

variable {G : Type u} [Group G] {F : Cocycle G}

private def product (x y : Total F) : Total F :=
  ⟨x.exponent + y.exponent + F.f x.elem y.elem, x.elem * y.elem⟩

private def unit : Total F := ⟨0, 1⟩

private def inverse (x : Total F) : Total F :=
  ⟨-x.exponent - F.f x.elem x.elem⁻¹, x.elem⁻¹⟩

private theorem Total.eq_of_fields {x y : Total F}
    (h₁ : x.exponent = y.exponent) (h₂ : x.elem = y.elem) : x = y := by
  cases x
  cases y
  congr

instance : Group (Total F) where
  mul := product
  one := unit
  inv := inverse
  mul_assoc x y z := by
    apply Total.eq_of_fields
    · have h := F.cocycle x.elem y.elem z.elem
      change x.exponent + y.exponent + F.f x.elem y.elem + z.exponent + F.f (x.elem * y.elem) z.elem =
        x.exponent + (y.exponent + z.exponent + F.f y.elem z.elem) + F.f x.elem (y.elem * z.elem)
      omega
    · exact mul_assoc _ _ _
  one_mul x := by
    apply Total.eq_of_fields
    · change 0 + x.exponent + F.f 1 x.elem = x.exponent
      rw [F.left_one, zero_add, add_zero]
    · exact one_mul _
  mul_one x := by
    apply Total.eq_of_fields
    · change x.exponent + 0 + F.f x.elem 1 = x.exponent
      rw [F.right_one, add_zero, add_zero]
    · exact mul_one _
  inv_mul_cancel x := by
    apply Total.eq_of_fields
    · have h := F.cocycle x.elem x.elem⁻¹ x.elem
      simp [F.left_one, F.right_one] at h
      change -x.exponent - F.f x.elem x.elem⁻¹ + x.exponent + F.f x.elem⁻¹ x.elem = 0
      omega
    · exact inv_mul_cancel _

def projection : Total F →* G where
  toFun := Total.elem
  map_one' := rfl
  map_mul' _ _ := rfl

theorem projection_surj : Function.Surjective (projection (F := F)) :=
  fun g => ⟨⟨0, g⟩, rfl⟩

def integral : Multiplicative ℤ →* Total F where
  toFun n := ⟨n.toAdd, 1⟩
  map_one' := rfl
  map_mul' m n := by
    apply Total.eq_of_fields
    · change m.toAdd + n.toAdd = m.toAdd + n.toAdd + F.f 1 1
      rw [F.left_one, add_zero]
    · exact (one_mul _).symm

theorem integral_inj : Function.Injective (integral (F := F)) :=
  fun _ _ h => Multiplicative.toAdd.injective (congrArg Total.exponent h)

theorem exact_projection_integral :
    (projection (F := F)).ker = (integral (F := F)).range := by
  ext x
  change x.elem = 1 ↔ ∃ n : Multiplicative ℤ, integral n = x
  constructor
  · intro h
    exact ⟨Multiplicative.ofAdd x.exponent, Total.eq_of_fields rfl h.symm⟩
  · rintro ⟨n, rfl⟩
    rfl

theorem integral_central (n : Multiplicative ℤ) (e : Total F) : Commute (integral n) e := by
  apply Total.eq_of_fields
  · change n.toAdd + e.exponent + F.f 1 e.elem = e.exponent + n.toAdd + F.f e.elem 1
    rw [F.left_one, F.right_one, add_comm n.toAdd e.exponent]
  · exact (one_mul _).trans (mul_one _).symm

theorem cocycle_even_of_lift (g : G) (h : ∃ x : Total F, projection x = g ∧ x ^ 2 = 1) :
    Even (F.f g g) := by
  obtain ⟨x, hx, h₂⟩ := h
  change x.elem = g at hx
  rw [pow_two] at h₂
  have h := congrArg Total.exponent h₂
  change x.exponent + x.exponent + F.f x.elem x.elem = 0 at h
  rw [hx] at h
  refine ⟨-x.exponent, ?_⟩
  omega

end CocycleExtension

namespace RelativeID

theorem short_cokernel {C : Type u} [Category C] [Abelian C] {A B : C}
    (f : A ⟶ B) [Mono f] : (ShortComplex.cokernelSequence f).ShortExact where
  exact := ShortComplex.cokernelSequence_exact f
  mono_f := inferInstanceAs (Mono f)
  epi_g := inferInstanceAs (Epi (cokernel.π f))

theorem map_idim {C : Type u} {D : Type v} [Category C] [Category D]
    [Abelian C] [Abelian D] [EnoughInjectives C] (F : C ⥤ D)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.PreservesInjectiveObjects] (n : ℕ) (X : C) (h : HasInjectiveDimensionLE X n) :
    HasInjectiveDimensionLE (F.obj X) n := by
  induction n generalizing X with
  | zero =>
    exact injective_iff_hasInjectiveDimensionLT_one.mp
      (F.injective_obj_of_injective (injective_iff_hasInjectiveDimensionLT_one.mpr h))
  | succ n ih =>
    let f := Injective.ι X
    let S := ShortComplex.cokernelSequence f
    have hS : S.ShortExact := short_cokernel f
    have hI : Injective S.X₂ := inferInstanceAs (Injective (Injective.under X))
    have hY : HasInjectiveDimensionLE S.X₃ n :=
      (hS.hasInjectiveDimensionLT_X₃_iff n hI).mpr h
    exact ((hS.map_of_exact F).hasInjectiveDimensionLT_X₃_iff n
      (F.injective_obj_of_injective hI)).mp (ih _ hY)

theorem ab_id (A : AddCommGrpCat.{v}) : HasInjectiveDimensionLE A 1 := by
  let J := AddCommGrpCat.of (CharacterModule A → ULift.{v} (AddCircle (1 : ℚ)))
  let f : A ⟶ J := AddCommGrpCat.ofHom ⟨⟨fun a i ↦ ULift.up (i a), by aesop⟩, by aesop⟩
  haveI : Mono f := (AddCommGrpCat.mono_iff_injective _).mpr <|
    (injective_iff_map_eq_zero _).mpr fun _ h0 ↦
      CharacterModule.eq_zero_of_character_apply (congrArg ULift.down <| congr_fun h0 ·)
  let I := cokernel f
  let p : J ⟶ I := cokernel.π f
  letI : DivisibleBy I ℤ :=
    ((AddCommGrpCat.epi_iff_surjective p).mp inferInstance).divisibleBy p.hom (fun a n => map_zsmul p.hom n a)
  have hI : Injective I := AddCommGrpCat.injective_of_divisible I
  exact ((short_cokernel f).hasInjectiveDimensionLT_X₃_iff 0
    (AddCommGrpCat.injective_of_divisible _)).mp
    (injective_iff_hasInjectiveDimensionLT_one.mp hI)

theorem int_id (M : ModuleCat.{v} ℤ) : HasInjectiveDimensionLE M 1 := by
  let E := (forget₂ (ModuleCat.{v} ℤ) AddCommGrpCat.{v}).asEquivalence
  haveI : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  haveI : HasInjectiveDimensionLT ((E.functor ⋙ E.inverse).obj M) 2 :=
    map_idim E.inverse 1 _ (ab_id _)
  exact hasInjectiveDimensionLT_of_iso (E.unitIso.app M).symm 2

noncomputable instance trivialForgetEquiv (k : Type w) [CommRing k] (K : Type u) [Group K] [Subsingleton K] :
    (forget₂ (Rep.{v} k K) (ModuleCat.{v} k)).IsEquivalence := by
  let F := forget₂ (Rep.{v} k K) (ModuleCat.{v} k)
  letI : F.Full := {
    map_surjective {A B} g := ⟨Rep.ofHom ⟨g.hom, fun g₀ => by
      rw [Subsingleton.elim g₀ 1, map_one, map_one]
      rfl⟩, rfl⟩ }
  letI : F.EssSurj := ⟨fun M => ⟨(Rep.trivialFunctor k K).obj M, ⟨Iso.refl M⟩⟩⟩
  change F.IsEquivalence
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem small_id_aux {k : Type w} [CommRing k] {K : Type u} [Group K] [Subsingleton K]
    [EnoughInjectives (ModuleCat.{v} k)]
    (h : ∀ M : ModuleCat.{v} k, HasInjectiveDimensionLE M 1) (A : Rep.{v} k K) :
    HasInjectiveDimensionLE A 1 := by
  let E := (forget₂ (Rep.{v} k K) (ModuleCat.{v} k)).asEquivalence
  haveI : E.inverse.Additive := Functor.additive_of_preserves_binary_products _
  haveI : HasInjectiveDimensionLT ((E.functor ⋙ E.inverse).obj A) 2 :=
    map_idim E.inverse 1 _ (h _)
  exact hasInjectiveDimensionLT_of_iso (E.unitIso.app A).symm 2

theorem small_id {K : Type u} [Group K] [Subsingleton K] (A : Rep.{v} ℤ K) :
    HasInjectiveDimensionLE A 1 := small_id_aux int_id A

noncomputable instance enoughRep (K : Type u) [Group K] :
    EnoughInjectives (Rep.{max u v} ℤ K) :=
  Rep.equivalenceModuleMonoidAlgebra.enoughInjectives_iff.mpr inferInstance

theorem coind_id {K : Type u} [Group K] (S : Subgroup K)
    (n : ℕ) (A : Rep.{max u v} ℤ S) (h : HasInjectiveDimensionLE A n) :
    HasInjectiveDimensionLE ((Rep.coindFunctor ℤ S.subtype).obj A) n := by
  let F := Rep.coindFunctor.{max u v} ℤ S.subtype
  haveI : F.Additive := Functor.additive_of_preserves_binary_products F
  haveI : PreservesFiniteColimits F := by
    apply (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr
    intro T hT
    haveI : Epi T.g := hT.epi_g
    exact ⟨ShortComplex.exact_of_f_is_kernel _
      (KernelFork.mapIsLimit _ hT.fIsKernel F), inferInstance⟩
  haveI : F.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
      (Rep.resCoindAdjunction ℤ S.subtype)
  exact map_idim F n A h

theorem finite_id {K : Type u} [Group K] [Finite K] (P : Rep.{max u v} ℤ K)
    (hP : Projective P) : HasInjectiveDimensionLE P 1 := by
  classical
  let adj := Rep.coindResAdjunction.{v, 0, u} ℤ (⊥ : Subgroup K)
  let f := adj.counit.app P
  haveI : Epi f := inferInstance
  haveI : HasInjectiveDimensionLT
      ((Rep.resFunctor (⊥ : Subgroup K).subtype ⋙ Rep.coindFunctor ℤ (⊥ : Subgroup K).subtype).obj P) 2 :=
    coind_id (⊥ : Subgroup K) 1 _ (small_id ((Rep.resFunctor (⊥ : Subgroup K).subtype).obj P))
  let R : Retract P ((Rep.resFunctor (⊥ : Subgroup K).subtype ⋙ Rep.coindFunctor ℤ (⊥ : Subgroup K).subtype).obj P) :=
    ⟨Projective.factorThru (𝟙 P) f, f, Projective.factorThru_comp _ _⟩
  exact R.hasInjectiveDimensionLT 2


section Dual

variable {k : Type*} [CommRing k] {K : Type u} [Group K] {X Y : Rep.{v} k K}

noncomputable abbrev dual (A P : Rep.{v} k K) : Rep.{v} k K :=
  (Rep.ihom A).obj P

noncomputable def pre (P : Rep.{v} k K) (f : X ⟶ Y) : dual Y P ⟶ dual X P := by
  let l : (Y →ₗ[k] P) →ₗ[k] (X →ₗ[k] P) :=
    { toFun := fun L => L.comp f.hom.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Rep.ofHom ⟨l, ?_⟩
  intro g
  apply LinearMap.ext
  intro L
  apply LinearMap.ext
  intro x
  change P.ρ g (L (Y.ρ g⁻¹ (f.hom x))) = P.ρ g (L (f.hom (X.ρ g⁻¹ x)))
  rw [Rep.hom_comm_apply]

theorem rep_exact {S : ShortComplex (Rep.{v} k K)} (h : Function.Exact S.f.hom S.g.hom) :
    S.Exact := by
  let F := forget₂ (Rep.{v} k K) (ModuleCat.{v} k)
  apply (S.exact_map_iff_of_faithful F).mp
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mpr h

noncomputable abbrev dualSeq (P : Rep.{v} k K) (S : ShortComplex (Rep.{v} k K)) :
    ShortComplex (Rep.{v} k K) :=
  ShortComplex.mk (pre P S.g) (pre P S.f) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro L
    change S.X₃ →ₗ[k] P at L
    change ((L : S.X₃ →ₗ[k] P).comp S.g.hom.toLinearMap).comp S.f.hom.toLinearMap = 0
    apply LinearMap.ext
    intro x
    change (L : S.X₃ →ₗ[k] P) (S.g.hom (S.f.hom x)) = 0
    have h := congrArg (fun a : S.X₁ ⟶ S.X₃ => a.hom x) S.zero
    change S.g.hom (S.f.hom x) = 0 at h
    rw [h, map_zero])

theorem dual_short (P : Rep.{v} k K) (S : ShortComplex (Rep.{v} k K))
    (s : (S.map (forget₂ (Rep.{v} k K) (ModuleCat.{v} k))).Splitting) :
    (dualSeq P S).ShortExact := by
  let F := forget₂ (Rep.{v} k K) (ModuleCat.{v} k)
  let r : S.X₂ →ₗ[k] S.X₁ := s.r.hom
  let j : S.X₃ →ₗ[k] S.X₂ := s.s.hom
  have hsg (x : S.X₃) : S.g.hom (j x) = x :=
    congrArg (fun f : F.obj S.X₃ ⟶ F.obj S.X₃ => f.hom x) s.s_g
  have hfr (x : S.X₁) : r (S.f.hom x) = x :=
    congrArg (fun f : F.obj S.X₁ ⟶ F.obj S.X₁ => f.hom x) s.f_r
  have hsum (x : S.X₂) : S.f.hom (r x) + j (S.g.hom x) = x :=
    congrArg (fun f : F.obj S.X₂ ⟶ F.obj S.X₂ => f.hom x) s.id
  let a (L : S.X₃ →ₗ[k] P) := L.comp S.g.hom.toLinearMap
  let b (L : S.X₂ →ₗ[k] P) := L.comp S.f.hom.toLinearMap
  refine
    { exact := rep_exact ?_
      mono_f := (Rep.mono_iff_injective _).mpr ?_
      epi_g := (Rep.epi_iff_surjective _).mpr ?_ }
  · change Function.Exact a b
    intro L
    constructor
    · intro hL
      refine ⟨L.comp j, ?_⟩
      apply LinearMap.ext
      intro x
      change L (j (S.g.hom x)) = L x
      have h := DFunLike.congr_fun hL (r x)
      change L (S.f.hom (r x)) = 0 at h
      have hx := congrArg (fun y : S.X₂ => L y) (hsum x)
      rw [map_add, h, zero_add] at hx
      exact hx
    · rintro ⟨L, rfl⟩
      apply LinearMap.ext
      intro x
      change L (S.g.hom (S.f.hom x)) = 0
      have h := congrArg (fun a : S.X₁ ⟶ S.X₃ => a.hom x) S.zero
      change S.g.hom (S.f.hom x) = 0 at h
      rw [h, map_zero]
  · change Function.Injective a
    intro L L' h
    apply LinearMap.ext
    intro x
    have hh := DFunLike.congr_fun h (j x)
    change L (S.g.hom (j x)) = L' (S.g.hom (j x)) at hh
    simpa only [hsg] using hh
  · change Function.Surjective b
    intro L
    refine ⟨L.comp r, ?_⟩
    apply LinearMap.ext
    intro x
    change L (r (S.f.hom x)) = L x
    rw [hfr]

end Dual

section Basis

variable {k : Type*} [CommRing k] {K : Type u} {Q : Type w} [Group K] [Group Q]
    (p : K →* Q) (S : Subgroup K) (hS : S = p.ker)
    (r : Q → K) (hr : Function.RightInverse r p)
    (B P : Rep.{max u v} k K) (b : Module.Basis Q k B)
    (hb : ∀ g q, B.ρ g (b q) = b (p g * q))

include hS in
private theorem eq_on_fibers (f : Representation.coindV S.subtype ((Rep.res S.subtype P).ρ))
    {g h : K} (e : p g = p h) :
    P.ρ g (f.1 g⁻¹) = P.ρ h (f.1 h⁻¹) := by
  let s : S := ⟨h⁻¹*g, by rw [hS]; change p (h⁻¹*g) = 1; rw [map_mul, map_inv, e, inv_mul_cancel]⟩
  have e' : g = h * s.1 := by simp [s]
  have hs : f.1 (s.1⁻¹ * h⁻¹) = P.ρ s.1⁻¹ (f.1 h⁻¹) := f.2 s⁻¹ h⁻¹
  rw [e', mul_inv_rev, hs, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]

noncomputable def coind_iso :
    dual B P ≅ Rep.coind S.subtype (Rep.res S.subtype P) := by
  let f : (B →ₗ[k] P) →ₗ[k] (Rep.coind S.subtype (Rep.res S.subtype P)) :=
    (LinearMap.pi fun g : K => P.ρ g ∘ₗ LinearMap.applyₗ (b (p g⁻¹))).codRestrict _ (by
      intro L s g
      change P.ρ (s.1*g) (L (b (p (s.1*g)⁻¹))) = P.ρ s.1 (P.ρ g (L (b (p g⁻¹))))
      have hs : p s.1 = 1 := by
        have h : (s : K) ∈ p.ker := hS ▸ s.2
        exact h
      rw [mul_inv_rev, map_mul p, map_inv p, map_inv p, hs, inv_one, mul_one, map_mul, Module.End.mul_apply])
  have hfg (L : B →ₗ[k] P) (g : K) : (f L).1 g = P.ρ g (L (b (p g⁻¹))) := rfl
  have hcancel (g : K) (x : P) : P.ρ g (P.ρ g⁻¹ x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hf : Function.Bijective f := by
    constructor
    · intro L L' h
      apply b.ext
      intro q
      have hq := congrArg (fun F : Rep.coind S.subtype (Rep.res S.subtype P) =>
        P.ρ (r q) (F.1 (r q)⁻¹)) h
      simpa only [hfg, inv_inv, hr q, hcancel] using hq
    · intro F
      let L : B →ₗ[k] P := b.constr k (fun q => P.ρ (r q) (F.1 (r q)⁻¹))
      refine ⟨L, Subtype.ext (funext fun g => ?_)⟩
      rw [hfg]
      change P.ρ g (b.constr k _ (b (p g⁻¹))) = F.1 g
      rw [Module.Basis.constr_basis, eq_on_fibers p S hS P F (hr (p g⁻¹)), inv_inv]
      exact hcancel _ _
  exact Rep.mkIso (Representation.Equiv.mk (LinearEquiv.ofBijective f hf) (fun g => by
    ext L t
    change (f (P.ρ g ∘ₗ L ∘ₗ B.ρ g⁻¹)).1 t = (f L).1 (t*g)
    rw [hfg, hfg, LinearMap.comp_apply, LinearMap.comp_apply, hb,
      ← Module.End.mul_apply, ← map_mul, mul_inv_rev, map_mul p]))

end Basis

section Bounds

variable {k : Type*} [CommRing k] {K : Type u} [Group K]

noncomputable abbrev forgetRep : Rep.{v} k K ⥤ ModuleCat.{v} k := forget₂ (Rep.{v} k K) (ModuleCat.{v} k)

theorem dual_step (P : Rep.{v} k K) (S : ShortComplex (Rep.{v} k K)) (hS : S.ShortExact)
    (s : (S.map (forgetRep (k := k) (K := K))).Splitting) (n : ℕ)
    (hn : HasInjectiveDimensionLE (dual S.X₁ P) n)
    (hm : HasInjectiveDimensionLE (dual S.X₂ P) n) :
    HasInjectiveDimensionLE (dual S.X₃ P) (n+1) := by
  letI := hm
  exact (dual_short P S s).hasInjectiveDimensionLT_X₁ (n+1) hn
    (hasInjectiveDimensionLT_of_ge _ _ _ (Nat.le_succ _))

noncomputable def split_on_projective (S : ShortComplex (Rep.{v} k K)) (hS : S.ShortExact)
    (h : Projective ((forgetRep (k := k) (K := K)).obj S.X₃)) :
    (S.map (forgetRep (k := k) (K := K))).Splitting := by
  haveI : Projective (S.map (forgetRep (k := k) (K := K))).X₃ := h
  exact (hS.map_of_exact _).splittingOfProjective

theorem splitting_projective (S : ShortComplex (ModuleCat.{v} k)) (s : S.Splitting)
    (h : Projective S.X₂) : Projective S.X₁ := by
  letI := h
  exact (show Retract S.X₁ S.X₂ from ⟨S.f, s.r, s.f_r⟩).projective

noncomputable def trivial_dual_iso (B P : Rep.{v} k K) (b : B ≃ₗ[k] k)
    (hb : ∀ g x, B.ρ g x = x) : dual B P ≅ P := by
  let e : (B →ₗ[k] P) ≃ₗ[k] P :=
    { toFun := fun L => L (b.symm 1)
      invFun := fun x => (LinearMap.toSpanSingleton k P x).comp b.toLinearMap
      left_inv := fun L => by
        apply LinearMap.ext
        intro x
        change b x • L (b.symm 1) = L x
        rw [← map_smul, ← map_smul, smul_eq_mul, mul_one, b.symm_apply_apply]
      right_inv := fun x => by
        change b (b.symm 1) • x = x
        rw [b.apply_symm_apply, one_smul]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Rep.mkIso (Representation.Equiv.mk e ?_)
  intro g
  apply LinearMap.ext
  intro L
  change P.ρ g (L (B.ρ g⁻¹ (b.symm 1))) = P.ρ g (L (b.symm 1))
  rw [hb]

end Bounds


end RelativeID

namespace CounterGroup

abbrev CyclicTwo := Multiplicative (ZMod 2)
abbrev CyclicInfinite := Multiplicative ℤ

def relator : FreeGroup (ULift.{u} Bool) :=
  FreeGroup.of ⟨true⟩ ^ 4 * (FreeGroup.of ⟨false⟩ ^ 4)⁻¹

abbrev L := PresentedGroup ({relator.{u}} : Set (FreeGroup (ULift.{u} Bool)))

def genA : L.{u} := PresentedGroup.of ⟨true⟩

def genB : L.{u} := PresentedGroup.of ⟨false⟩

theorem genA_pow_eq_genB_pow : genA.{u} ^ 4 = genB.{u} ^ 4 := by
  have h := PresentedGroup.one_of_mem (rels := {relator.{u}}) (Set.mem_singleton relator.{u})
  rw [relator, map_mul, map_inv, map_pow, map_pow, mul_inv_eq_one] at h
  exact h

def parityGen (b : ULift.{u} Bool) : CyclicTwo :=
  Multiplicative.ofAdd (if b.down then 1 else 0)

def parity : L.{u} →* CyclicTwo :=
  PresentedGroup.toGroup (f := parityGen) (by
    rintro r (rfl : r = relator)
    simp [relator, parityGen]
    decide)

theorem parity_genA : parity genA.{u} = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of _

theorem parity_genB : parity genB.{u} = 1 :=
  PresentedGroup.toGroup.of _

theorem cyclicTwo_square (c : CyclicTwo) : c ^ 2 = 1 := by decide +revert

def twist : MulAut (CyclicTwo × L.{u}) where
  toFun x := (x.1 * parity x.2, x.2)
  invFun x := (x.1 * parity x.2, x.2)
  left_inv x := by simp [mul_assoc, ← pow_two, cyclicTwo_square]
  right_inv x := by simp [mul_assoc, ← pow_two, cyclicTwo_square]
  map_mul' x y := by simp [mul_mul_mul_comm]

def action : CyclicInfinite →* MulAut (CyclicTwo × L.{u}) := zpowersHom _ twist

abbrev G := SemidirectProduct (CyclicTwo × L.{u}) CyclicInfinite action

def i : CyclicTwo →* G.{u} := SemidirectProduct.inl.comp (MonoidHom.inl _ _)

def a : G.{u} := SemidirectProduct.inl (1, genA)

def b : G.{u} := SemidirectProduct.inl (1, genB)

def c : G.{u} := i (Multiplicative.ofAdd 1)

def t : G.{u} := SemidirectProduct.inr (Multiplicative.ofAdd 1)

theorem i_injective : Function.Injective i.{u} := by
  intro x y h
  exact congrArg Prod.fst (SemidirectProduct.inl_injective h)

theorem a_pow_eq_b_pow : a.{u} ^ 4 = b.{u} ^ 4 := by
  simp [a, b, ← map_pow, Prod.pow_def, genA_pow_eq_genB_pow]

theorem c_square : c.{u} ^ 2 = 1 := by
  rw [c, ← map_pow, cyclicTwo_square, map_one]

theorem c_commute (x : G.{u}) : Commute c x := by
  have hact : action x.right (Multiplicative.ofAdd 1, (1 : L)) =
      (Multiplicative.ofAdd 1, 1) := by
    change (twist ^ x.right.toAdd) _ = _
    have h : (Multiplicative.ofAdd 1, (1 : L)) ∈ MulAction.fixedBy (CyclicTwo × L) twist := by
      change twist _ = _
      simp [twist]
    exact MulAction.mem_fixedBy_zpow h x.right.toAdd
  show c * x = x * c
  apply SemidirectProduct.ext
  · simp only [c, i, MonoidHom.comp_apply, MonoidHom.inl_apply, SemidirectProduct.mul_left,
      SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply, hact]
    change (Multiplicative.ofAdd 1, (1 : L)) * x.left = x.left * action x.right (Multiplicative.ofAdd 1, 1)
    rw [hact]
    exact Prod.ext (mul_comm _ _) (by simp)
  · simp [c, i, SemidirectProduct.mul_right]

theorem t_conj_a : t.{u} * a * t⁻¹ = a * c := by
  rw [t, a, ← map_inv, ← SemidirectProduct.inl_aut, c, i, MonoidHom.comp_apply, ← map_mul]
  simp [action, twist, parity_genA] <;> rfl

theorem t_conj_b : t.{u} * b * t⁻¹ = b := by
  rw [t, b, ← map_inv, ← SemidirectProduct.inl_aut]
  simp [action, twist, parity_genB] <;> rfl


private theorem central_extension_lift {E : Type*} [Group E] (p : E →* G.{u})
    (hp : Function.Surjective p) (z : CyclicInfinite →* E) (hz : Function.Injective z)
    (hker : p.ker = z.range) (hcentral : ∀ n e, Commute (z n) e) :
    ∃ x : E, p x = c ∧ x ^ 2 = 1 := by
  have hexp : ∀ {x y : E}, p x = p y → ∃ n : ℤ, x = y * z (Multiplicative.ofAdd n) := by
    intro x y hxy
    have hw : y⁻¹ * x ∈ p.ker := by
      simp [MonoidHom.mem_ker, hxy]
    rw [hker] at hw
    obtain ⟨n, hn⟩ := hw
    exact ⟨n.toAdd, by change x = y * z n; rw [hn]; group⟩
  have hexp_eq : ∀ {m n : ℤ}, z (Multiplicative.ofAdd m) = z (Multiplicative.ofAdd n) → m = n :=
    fun h => congrArg Multiplicative.toAdd (hz h)
  have zadd (m n : ℤ) : z (Multiplicative.ofAdd m) * z (Multiplicative.ofAdd n) =
      z (Multiplicative.ofAdd (m + n)) := by rw [ofAdd_add, map_mul]
  have zmul (m : ℤ) (n : ℕ) : z (Multiplicative.ofAdd m) ^ n =
      z (Multiplicative.ofAdd ((n : ℤ) * m)) := by
    rw [← map_pow]
    apply congrArg z
    apply Multiplicative.toAdd.injective
    simp [toAdd_pow, nsmul_eq_mul, mul_comm]
  obtain ⟨A, hA⟩ := hp a
  obtain ⟨B, hB⟩ := hp b
  obtain ⟨T, hT⟩ := hp t
  obtain ⟨C, hC⟩ := hp c
  obtain ⟨r, hr⟩ := hexp (x := C ^ 2) (y := 1) (by
    rw [map_pow, hC, c_square, map_one])
  rw [one_mul] at hr
  have hz_conj : ∀ n : ℤ, MulAut.conj T (z (Multiplicative.ofAdd n)) =
      z (Multiplicative.ofAdd n) := by
    intro n
    exact (hcentral _ _).symm.mul_inv_cancel
  have hC_commute : ∀ Y, Commute C Y := by
    intro Y
    obtain ⟨m, hm⟩ := hexp (x := MulAut.conj Y C) (y := C) (by
      simp only [MulAut.conj_apply, map_mul, map_inv, hC]
      exact (c_commute (p Y)).symm.mul_inv_cancel)
    have he : z (Multiplicative.ofAdd r) = z (Multiplicative.ofAdd (r + 2 * m)) := by
      calc
        z (Multiplicative.ofAdd r) = MulAut.conj Y (C ^ 2) := by
          rw [hr]
          exact (hcentral _ _).symm.mul_inv_cancel.symm
        _ = C ^ 2 * z (Multiplicative.ofAdd m) ^ 2 := by
          rw [map_pow, hm, (hcentral _ _).symm.mul_pow]
        _ = _ := by
          rw [hr, zmul, zadd]
          norm_num
    have hm0 : m = 0 := by have := hexp_eq he; omega
    rw [hm0, ofAdd_zero, map_one, mul_one] at hm
    change Commute _ _
    exact (mul_inv_eq_iff_eq_mul.mp hm).symm
  obtain ⟨s, hs⟩ := hexp (x := MulAut.conj T A) (y := A * C) (by
    simp [MulAut.conj_apply, hA, hT, hC, t_conj_a])
  obtain ⟨v, hv⟩ := hexp (x := MulAut.conj T B) (y := B) (by
    simp [MulAut.conj_apply, hB, hT, t_conj_b])
  obtain ⟨w, hw⟩ := hexp (x := A ^ 4) (y := B ^ 4) (by
    simp [hA, hB, a_pow_eq_b_pow])
  have hC4 : C ^ 4 = z (Multiplicative.ofAdd (2 * r)) := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hr, zmul]
    norm_num
  have he : B ^ 4 * z (Multiplicative.ofAdd w) * z (Multiplicative.ofAdd (2 * r + 4 * s)) =
      B ^ 4 * z (Multiplicative.ofAdd w) * z (Multiplicative.ofAdd (4 * v)) := by
    calc
      _ = MulAut.conj T (A ^ 4) := by
        rw [map_pow, hs, (hcentral _ _).symm.mul_pow, (hC_commute A).symm.mul_pow, hC4, hw,
          zmul, mul_assoc (B ^ 4 * _), zadd]
        norm_num
      _ = _ := by
        rw [hw, map_mul, map_pow, hv, (hcentral _ _).symm.mul_pow, hz_conj, zmul]
        rw [mul_assoc, (hcentral _ _).eq, ← mul_assoc]
        norm_num
  have hr_even : r = 2 * (v - s) := by
    have := hexp_eq (mul_left_cancel he)
    omega
  refine ⟨C * z (Multiplicative.ofAdd (s - v)), ?_, ?_⟩
  · have hm : z (Multiplicative.ofAdd (s - v)) ∈ p.ker := by
      rw [hker]
      exact ⟨_, rfl⟩
    rw [map_mul, hC, MonoidHom.mem_ker.mp hm, mul_one]
  · rw [(hcentral _ _).symm.mul_pow, hr, zmul, zadd, ← map_one z]
    have hh : r + 2 * (s - v) = 0 := by omega
    simpa only [Nat.cast_ofNat, hh, ofAdd_zero]


open scoped MonoidAlgebra

private abbrev HR := MonoidAlgebra ℤ L.{u}
private noncomputable abbrev ofL : L.{u} →* HR := MonoidAlgebra.of ℤ L
private noncomputable abbrev A : HR.{u} := ofL genA
private noncomputable abbrev B : HR.{u} := ofL genB

private def geom {R : Type*} [Ring R] (a : R) := 1 + a + a^2 + a^3

private theorem geom_mul_sub {R : Type*} [Ring R] (a : R) :
    geom a * (a - 1) = a^4 - 1 := by
  unfold geom
  noncomm_ring

private theorem A_pow_eq_B_pow : A.{u}^4 = B^4 := by
  rw [← map_pow, ← map_pow, genA_pow_eq_genB_pow]

private noncomputable def horizontalOne : (HR.{u} × HR) →ₗ[HR] HR where
  toFun x := x.1 * (A - 1) + x.2 * (B - 1)
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, add_mul]; abel
  map_smul' _ _ := by simp [mul_add, mul_assoc]

private noncomputable def horizontalTwo : HR.{u} →ₗ[HR] (HR × HR) where
  toFun x := (x * geom A, -(x * geom B))
  map_add' _ _ := by simp only [add_mul, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; congr 1; abel
  map_smul' _ _ := by simp [mul_assoc]

private theorem horizontal_d_squared (x : HR.{u}) :
    horizontalOne (horizontalTwo x) = 0 := by
  change (x * geom A) * (A - 1) + -(x * geom B) * (B - 1) = 0
  rw [mul_assoc, neg_mul, mul_assoc, geom_mul_sub, geom_mul_sub, A_pow_eq_B_pow, add_neg_cancel]

private abbrev HQ := (HR.{u} × HR) ⧸ LinearMap.range horizontalTwo.{u}
private noncomputable abbrev qH : (HR.{u} × HR) →ₗ[HR] HQ := Submodule.mkQ _

private noncomputable def affineAction : L.{u} →* MulAut (Multiplicative HQ.{u}) where
  toFun g :=
    { toFun := fun x => Multiplicative.ofAdd (ofL g • x.toAdd)
      invFun := fun x => Multiplicative.ofAdd (ofL g⁻¹ • x.toAdd)
      left_inv := fun x => Multiplicative.toAdd.injective (by
        change ofL g⁻¹ • (ofL g • x.toAdd) = x.toAdd
        rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul])
      right_inv := fun x => Multiplicative.toAdd.injective (by
        change ofL g • (ofL g⁻¹ • x.toAdd) = x.toAdd
        rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul])
      map_mul' := fun x y => Multiplicative.toAdd.injective (by
        change ofL g • (x.toAdd + y.toAdd) = ofL g • x.toAdd + ofL g • y.toAdd
        exact smul_add _ _ _) }
  map_one' := by
    ext x
    apply Multiplicative.toAdd.injective
    change ofL 1 • x.toAdd = x.toAdd
    rw [map_one, one_smul]
  map_mul' g h := by
    ext x
    apply Multiplicative.toAdd.injective
    change ofL (g * h) • x.toAdd = ofL g • (ofL h • x.toAdd)
    rw [map_mul, mul_smul]

private abbrev Affine := SemidirectProduct (Multiplicative HQ.{u}) L affineAction

private noncomputable def affineGen (b : ULift.{u} Bool) : Affine.{u} :=
  if b.down then ⟨Multiplicative.ofAdd (qH (1, 0)), genA⟩
  else ⟨Multiplicative.ofAdd (qH (0, 1)), genB⟩

private theorem affine_mul_left (x y : Affine.{u}) :
    (x * y).left.toAdd = x.left.toAdd + ofL x.right • y.left.toAdd := by
  rw [SemidirectProduct.mul_left]
  change x.left.toAdd + ofL x.right • y.left.toAdd = _
  rfl

private theorem affine_four (x : Affine.{u}) :
    (x ^ 4).left.toAdd = geom (ofL x.right) • x.left.toAdd := by
  simp only [pow_succ, pow_zero, one_mul, affine_mul_left, SemidirectProduct.mul_right, map_mul,
    geom, add_smul, smul_add, one_smul, pow_two, mul_smul, add_assoc]

private theorem affine_relator :
    FreeGroup.lift affineGen relator.{u} = 1 := by
  change FreeGroup.lift affineGen (FreeGroup.of ⟨true⟩ ^ 4 *
    (FreeGroup.of ⟨false⟩ ^ 4)⁻¹) = 1
  rw [map_mul, map_inv, map_pow, map_pow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
    mul_inv_eq_one]
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    rw [affine_four, affine_four]
    change geom A • qH (1, 0) = geom B • qH (0, 1)
    rw [← sub_eq_zero, ← qH.map_smul, ← qH.map_smul, ← qH.map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨1, ?_⟩
    ext <;> simp [horizontalTwo]
  · change SemidirectProduct.rightHom ((affineGen ⟨true⟩) ^ 4) =
      SemidirectProduct.rightHom ((affineGen ⟨false⟩) ^ 4)
    rw [map_pow, map_pow]
    exact genA_pow_eq_genB_pow

private noncomputable def affineHom : L.{u} →* Affine.{u} :=
  PresentedGroup.toGroup (f := affineGen) (by
    rintro r (rfl : r = relator)
    exact affine_relator)

private theorem affine_right (g : L.{u}) : (affineHom g).right = g := by
  change (SemidirectProduct.rightHom.comp affineHom) g = (MonoidHom.id L) g
  congr 1
  apply PresentedGroup.ext
  intro b
  change (affineHom (PresentedGroup.of b)).right = _
  rw [affineHom, PresentedGroup.toGroup.of]
  rcases b with ⟨(_|_)⟩ <;> rfl

private noncomputable def derivative (g : L.{u}) : HQ.{u} := (affineHom g).left.toAdd

private theorem derivative_mul (g h : L.{u}) :
    derivative (g * h) = derivative g + ofL g • derivative h := by
  simp only [derivative, map_mul, affine_mul_left, affine_right]

private theorem derivative_one : derivative (1 : L.{u}) = 0 := by
  simp [derivative, SemidirectProduct.one_left]

private theorem derivative_A : derivative genA.{u} = qH (1, 0) :=
  congrArg (fun x : Affine => x.left.toAdd) (PresentedGroup.toGroup.of _)

private theorem derivative_B : derivative genB.{u} = qH (0, 1) :=
  congrArg (fun x : Affine => x.left.toAdd) (PresentedGroup.toGroup.of _)

private noncomputable def contraction : HR.{u} →ₗ[ℤ] HQ :=
  (Finsupp.linearCombination ℤ derivative).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

private theorem contraction_single (g : L.{u}) (z : ℤ) :
    contraction (MonoidAlgebra.single g z) = z • derivative g := by
  simp [contraction, Finsupp.linearCombination_single]

private theorem contraction_sub (g : L.{u}) (z : ℤ) (h : L.{u}) :
    contraction (MonoidAlgebra.single g z * (ofL h - 1)) =
      z • (ofL g • derivative h) := by
  simp only [mul_sub, mul_one, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
    mul_one, map_sub, contraction_single, derivative_mul, smul_add]
  abel

private theorem contraction_left (x : HR.{u}) :
    contraction (x * (A - 1)) = qH (x, 0) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change contraction (MonoidAlgebra.single g 1 * (ofL genA - 1)) =
      qH (ofL g, 0)
    rw [contraction_sub, one_smul, derivative_A, ← qH.map_smul]
    simp
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, ← map_add]
    rfl
  | smul z x hx =>
    rw [smul_mul_assoc, map_smul, hx]
    change z • qH (x, 0) = qH (z • x, 0)
    simpa only [Prod.smul_mk, smul_zero, LinearMap.restrictScalars_apply] using
      ((qH.restrictScalars ℤ).map_smul z (x, 0)).symm

private theorem contraction_right (x : HR.{u}) :
    contraction (x * (B - 1)) = qH (0, x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    change contraction (MonoidAlgebra.single g 1 * (ofL genB - 1)) =
      qH (0, ofL g)
    rw [contraction_sub, one_smul, derivative_B, ← qH.map_smul]
    simp
  | add x y hx hy =>
    rw [add_mul, map_add, hx, hy, ← map_add]
    rfl
  | smul z x hx =>
    rw [smul_mul_assoc, map_smul, hx]
    change z • qH (0, x) = qH (0, z • x)
    simpa only [Prod.smul_mk, smul_zero, LinearMap.restrictScalars_apply] using
      ((qH.restrictScalars ℤ).map_smul z (0, x)).symm

private theorem horizontal_exact : Function.Exact horizontalTwo.{u} horizontalOne := by
  rintro ⟨x, y⟩
  constructor
  · intro h
    have hh : contraction (horizontalOne (x, y)) = qH (x, y) := by
      change contraction (x * (A - 1) + y * (B - 1)) = _
      rw [map_add, contraction_left, contraction_right, ← map_add]
      simp
    rw [h, map_zero] at hh
    exact (Submodule.Quotient.mk_eq_zero _).mp hh.symm
  · rintro ⟨r, hr⟩
    rw [← hr]
    exact horizontal_d_squared r


private def expL : L.{u} →* CyclicInfinite :=
  PresentedGroup.toGroup (f := fun _ => Multiplicative.ofAdd 1) (by
    rintro r (rfl : r = relator)
    simp [relator])

private theorem expL_genA : expL genA.{u} = Multiplicative.ofAdd 1 :=
  PresentedGroup.toGroup.of _

private theorem horizontal_injective_aux (x : HR.{u}) (hx : x * geom A = 0) : x = 0 := by
  classical
  have h : x * A^4 = x := by
    have hh := congrArg (fun z : HR.{u} => z * (A - 1)) hx
    change (x * geom A) * (A - 1) = 0 * (A - 1) at hh
    rw [mul_assoc, geom_mul_sub, mul_sub, mul_one, zero_mul, sub_eq_zero] at hh
    exact hh
  have htrans (g : L.{u}) : x.coeff (g * genA^4) = x.coeff g := by
    have hh := congrArg (fun z : HR.{u} => z.coeff (g * genA^4)) h
    change (x * (ofL genA)^4).coeff (g * genA^4) = _ at hh
    rw [← map_pow] at hh
    simpa [ofL, MonoidAlgebra.of_apply] using hh.symm
  ext g
  by_contra hn
  have hn' : x.coeff g ≠ 0 := by simpa using hn
  have hall (n : ℕ) : x.coeff (g * (genA^4)^n) = x.coeff g := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, htrans, ih]
  let f : ℕ → x.coeff.support := fun n =>
    ⟨g * (genA^4)^n, Finsupp.mem_support_iff.mpr (by rw [hall]; exact hn')⟩
  have hf : Function.Injective f := by
    intro k l hkl
    have hh : (genA.{u}^4)^k = (genA^4)^l :=
      mul_left_cancel (congrArg (fun y : x.coeff.support => y.1) hkl)
    have h := congrArg (fun a : L.{u} => (expL a).toAdd) hh
    simp only [map_pow, expL_genA, toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one] at h
    omega
  letI : Finite ℕ := Finite.of_injective f hf
  exact not_finite ℕ


private noncomputable abbrev augL : HR.{u} →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ L (1 : L.{u} →* ℤ)).toRingHom

private theorem augL_of (g : L.{u}) : augL (ofL g) = 1 := by
  change MonoidAlgebra.lift ℤ ℤ L _ (MonoidAlgebra.single g 1) = 1
  simp

private theorem ofL_sub_mem (g : L.{u}) : ofL g - 1 ∈ LinearMap.range horizontalOne := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of : ULift.{u} Bool → L)) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨⟨j⟩, rfl⟩ := hg
    cases j
    · exact ⟨(0, 1), by change 0 * (A - 1) + 1 * (B - 1) = B - 1; simp⟩
    · exact ⟨(1, 0), by change 1 * (A - 1) + 0 * (B - 1) = A - 1; simp⟩
  | one => rw [map_one, sub_self]; exact Submodule.zero_mem _
  | mul g h _ _ ig ih =>
    have hh := (LinearMap.range horizontalOne).smul_mem (ofL g) ih
    convert Submodule.add_mem _ hh ig using 1
    rw [map_mul, smul_eq_mul]
    noncomm_ring
  | inv g _ ig =>
    have hh := (LinearMap.range horizontalOne).smul_mem (-(ofL g⁻¹)) ig
    convert hh using 1
    rw [smul_eq_mul, neg_mul, mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one]
    abel

private theorem horizontal_bottom (x : HR.{u}) :
    augL x = 0 ↔ ∃ a b, a * (A - 1) + b * (B - 1) = x := by
  have h (x : HR.{u}) : x - algebraMap ℤ HR (augL x) ∈ LinearMap.range horizontalOne := by
    induction x using MonoidAlgebra.induction_on with
    | of g => simpa only [augL_of, map_one] using ofL_sub_mem g
    | add x y hx hy =>
      convert Submodule.add_mem _ hx hy using 1
      rw [map_add, map_add]
      abel
    | smul z x hx =>
      have hh := (LinearMap.range horizontalOne).smul_mem (algebraMap ℤ HR z) hx
      convert hh using 1
      simp [Algebra.smul_def, augL, mul_sub]
  constructor
  · intro hx
    have hx' := h x
    rw [hx, map_zero, sub_zero] at hx'
    obtain ⟨⟨a,b⟩, hab⟩ := hx'
    exact ⟨a,b,hab⟩
  · rintro ⟨a,b,rfl⟩
    simp only [map_add, map_mul, map_sub, A, B, augL_of, map_one, sub_self, mul_zero, add_zero]


private abbrev GR := MonoidAlgebra ℤ G.{u}
private noncomputable abbrev ofG : G.{u} →* GR := MonoidAlgebra.of ℤ G

private theorem commute_geom {R : Type*} [Ring R] {c a : R} (h : Commute c a) :
    Commute c (geom a) :=
  (((Commute.one_right c).add_right h).add_right (h.pow_right 2)).add_right (h.pow_right 3)

set_option maxHeartbeats 700000 in
private noncomputable def concreteCoeff : PeriodicMatrices.Coeff GR.{u} := by
  let A := ofG a.{u}
  let B := ofG b.{u}
  let C := ofG c.{u}
  let T := ofG (t.{u}⁻¹)
  let Y := -(A + A^3) + (C + 1) * (A^3 + A^2)
  have ca : Commute C A := (c_commute a).map ofG
  have cb : Commute C B := (c_commute b).map ofG
  have ct : Commute C T := (c_commute t⁻¹).map ofG
  have cs : C^2 = 1 := by change (ofG c)^2 = 1; rw [← map_pow, c_square, map_one]
  have cs' : C * C = 1 := by simpa only [pow_two] using cs
  have sn : (C - 1) * (C + 1) = 0 := by noncomm_ring [cs']
  have ns : (C + 1) * (C - 1) = 0 := by noncomm_ring [cs']
  have n₂ : (C + 1) * (C + 1) = (C + 1) + (C + 1) := by noncomm_ring [cs']
  have at₁ : A * T = T * (C * A) := by
    have ha : a.{u} * t⁻¹ = t⁻¹ * (c * a) := by
      calc
        _ = t⁻¹ * (t * a * t⁻¹) := by group
        _ = _ := by rw [t_conj_a, (c_commute a).eq]
    simpa only [A, T, C, map_mul] using congrArg ofG ha
  have bt₁ : Commute B T := by
    apply Commute.map _ ofG
    show b * t⁻¹ = t⁻¹ * b
    calc
      _ = t⁻¹ * (t * b * t⁻¹) := by group
      _ = _ := by rw [t_conj_b]
  have atn (n : ℕ) : A^n * T = T * (C*A)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        A^(n+1) * T = A * (A^n * T) := by rw [pow_succ', mul_assoc]
        _ = (A * T) * (C*A)^n := by rw [ih, mul_assoc]
        _ = T * (C*A)^(n+1) := by rw [at₁, pow_succ', mul_assoc]
  have at₂ : A^2 * T = T * A^2 := by rw [atn, ca.mul_pow, cs, one_mul]
  have at₃ : A^3 * T = T * (C * A^3) := by
    rw [atn, ca.mul_pow, show C^3 = C^2*C by rw [pow_succ], cs, one_mul]
  have dt : geom A * T = T * (1 + C*A + A^2 + C*A^3) := by
    unfold geom
    simp only [add_mul, one_mul, at₁, at₂, at₃, mul_add, mul_one]
  have chY : Commute C Y :=
    ((ca.add_right (ca.pow_right 3)).neg_right).add_right
      (((Commute.refl C).add_right (Commute.one_right C)).mul_right
        ((ca.pow_right 3).add_right (ca.pow_right 2)))
  have csA (n : ℕ) : Commute (C - 1) (A^n) :=
    (ca.pow_right n).sub_left (Commute.one_left _)
  refine
    { s := C - 1, n := C + 1, a := A - 1, b := B - 1, d := geom A, e := geom B
      t := T, x := A, y := Y, z := (C + 1) * A^2
      sn := sn, ns := ns
      horizontal := ?_
      sa := (ca.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
      sb := (cb.sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
      sd := (commute_geom ca).sub_left (Commute.one_left _)
      se := (commute_geom cb).sub_left (Commute.one_left _)
      na := (ca.add_left (Commute.one_left _)).sub_right (Commute.one_right _)
      nb := (cb.add_left (Commute.one_left _)).sub_right (Commute.one_right _)
      nd := (commute_geom ca).add_left (Commute.one_left _)
      ne := (commute_geom cb).add_left (Commute.one_left _)
      st := ct.sub_left (Commute.one_left _)
      nt := ct.add_left (Commute.one_left _)
      bt := bt₁.sub_left (Commute.one_left _)
      et := (commute_geom bt₁.symm).symm
      xs := (ca.sub_left (Commute.one_left _)).symm
      ys := (chY.sub_left (Commute.one_left _)).symm
      sz := by rw [← mul_assoc, sn, zero_mul]
      lift_a := ?_, lift_d := ?_, lift_corner := ?_ }
  · rw [geom_mul_sub, geom_mul_sub]
    change (ofG a)^4 - 1 = (ofG b)^4 - 1
    rw [← map_pow, ← map_pow, a_pow_eq_b_pow]
  · rw [sub_mul, at₁, ca.eq]
    noncomm_ring
  · have hys : Y * (C - 1) = -((A + A^3) * (C - 1)) := by
      have hh : Commute (C - 1) (A^3 + A^2) := (csA 3).add_right (csA 2)
      change (-(A+A^3)+(C+1)*(A^3+A^2))*(C-1) = _
      rw [add_mul, mul_assoc (C + 1), ← hh.eq, ← mul_assoc (C+1), ns, zero_mul, add_zero, neg_mul]
    have hh : (A+A^3)*(C-1) = C*A + C*A^3 - (A+A^3) := by
      rw [mul_sub, mul_one, add_mul, ← ca.eq, ← (ca.pow_right 3).eq]
    rw [dt, mul_assoc T Y, hys, hh]
    unfold geom
    noncomm_ring
  · have hzn : (C+1)*A^2*(C+1) = ((C+1)+(C+1))*A^2 := by
      rw [mul_assoc, ← ((ca.pow_right 2).add_left (Commute.one_left _)).eq,
        ← mul_assoc, n₂]
    rw [dt, mul_assoc T, mul_assoc T, mul_assoc T, hzn]
    dsimp only [Y]
    noncomm_ring

private theorem c_inv : c.{u}⁻¹ = c := by
  apply inv_eq_of_mul_eq_one_right
  simpa only [pow_two] using c_square

private theorem c_toggles (g : G.{u}) : ((g*c).left.1 = 1) ↔ g.left.1 ≠ 1 := by
  rw [← (c_commute g).eq]
  simp only [c, i, MonoidHom.comp_apply, MonoidHom.inl_apply, SemidirectProduct.mul_left,
    SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply,
    Prod.fst_mul]
  generalize g.left.1 = x
  decide +revert

private theorem coeff_mul_c (x : GR.{u}) (g : G.{u}) :
    (x * ofG c).coeff g = x.coeff (g*c) := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_mul_single_apply, c_inv, mul_one]

private def evenPart (x : GR.{u}) : GR.{u} :=
  MonoidAlgebra.ofCoeff (x.coeff.filter fun g => g.left.1 = 1)

private theorem evenPart_coeff (x : GR.{u}) (g : G.{u}) :
    (evenPart x).coeff g = if g.left.1 = 1 then x.coeff g else 0 :=
  rfl

private theorem cyclic_S (x : GR.{u}) :
    x * (ofG c - 1) = 0 ↔ ∃ y : GR, y * (ofG c + 1) = x := by
  refine ⟨?_, ?_⟩
  · intro hx
    have hinv (g : G.{u}) : x.coeff (g*c) = x.coeff g := by
      have h := congrArg (fun y : GR.{u} => y.coeff g) hx
      simpa only [mul_sub, mul_one, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_zero,
        Finsupp.sub_apply, Finsupp.zero_apply, coeff_mul_c, sub_eq_zero] using h
    refine ⟨evenPart x, ?_⟩
    ext g
    simp only [mul_add, mul_one, MonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_c,
      evenPart_coeff, c_toggles, not_not, hinv]
    split <;> simp_all
  · rintro ⟨y, rfl⟩
    have hh : ofG c.{u} * ofG c = 1 := by
      rw [← map_mul, ← pow_two, c_square, map_one]
    rw [mul_assoc, show (ofG c + 1 : GR) * (ofG c - 1) = 0 by noncomm_ring [hh], mul_zero]

private theorem cyclic_N (x : GR.{u}) :
    x * (ofG c + 1) = 0 ↔ ∃ y : GR, y * (ofG c - 1) = x := by
  refine ⟨?_, ?_⟩
  · intro hx
    have hinv (g : G.{u}) : -x.coeff (g*c) = x.coeff g := by
      have h := congrArg (fun y : GR.{u} => y.coeff g) hx
      simp only [mul_add, mul_one, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero,
        Finsupp.add_apply, Finsupp.zero_apply, coeff_mul_c] at h
      omega
    refine ⟨-evenPart x, ?_⟩
    ext g
    simp only [neg_mul, mul_sub, mul_one, MonoidAlgebra.coeff_neg, Finsupp.neg_apply,
      MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_mul_c, evenPart_coeff, c_toggles,
      not_not]
    by_cases hg : g.left.1 = 1 <;> simp [hg, hinv]
  · rintro ⟨y, rfl⟩
    have hh : ofG c.{u} * ofG c = 1 := by
      rw [← map_mul, ← pow_two, c_square, map_one]
    rw [mul_assoc, show (ofG c - 1 : GR) * (ofG c + 1) = 0 by noncomm_ring [hh], mul_zero]


private theorem twist_inv : twist.{u}⁻¹ = twist := rfl

private theorem action_snd (z : CyclicInfinite) (l : CyclicTwo × L.{u}) :
    (action z l).2 = l.2 := by
  change ((twist ^ z.toAdd) l).2 = l.2
  apply zpow_induction_left (P := fun f : MulAut (CyclicTwo × L.{u}) => (f l).2 = l.2)
  · rfl
  · intro f hf
    exact hf
  · intro f hf
    rw [twist_inv]
    exact hf

private def quotientG : G.{u} →* L.{u} × CyclicInfinite where
  toFun g := (g.left.2, g.right)
  map_one' := rfl
  map_mul' g h := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Prod.mul_def, action_snd]

private def quotientSection (g : L.{u} × CyclicInfinite) : G.{u} :=
  ⟨(1, g.1), g.2⟩

private theorem quotientSection_rightInverse : Function.RightInverse quotientSection quotientG.{u} :=
  fun _ => rfl

private theorem quotient_c : quotientG c.{u} = 1 := rfl

private theorem c_ne_one : c.{u} ≠ 1 := by
  intro h
  have hh := i_injective (h.trans (map_one i).symm)
  exact (by decide : (Multiplicative.ofAdd 1 : CyclicTwo) ≠ 1) hh

private theorem fiberG (h g : G.{u}) :
    quotientG h = quotientG g ↔ h = g ∨ h = g*c := by
  refine ⟨?_, ?_⟩
  · intro e
    have e₁ : h.left.2 = g.left.2 := congrArg Prod.fst e
    have e₂ : h.right = g.right := congrArg Prod.snd e
    by_cases h₁ : h.left.1 = g.left.1
    · exact Or.inl (SemidirectProduct.ext (Prod.ext h₁ e₁) e₂)
    · right
      rw [← (c_commute g).eq]
      apply SemidirectProduct.ext
      · simp only [c, i, MonoidHom.comp_apply, MonoidHom.inl_apply, SemidirectProduct.mul_left,
          SemidirectProduct.left_inl, SemidirectProduct.right_inl, map_one, MulAut.one_apply]
        refine Prod.ext ?_ (by simpa only [Prod.snd_mul, one_mul] using e₁)
        change h.left.1 = (Multiplicative.ofAdd 1 : CyclicTwo) * g.left.1
        exact (by decide : ∀ x y : CyclicTwo, x ≠ y →
          x = (Multiplicative.ofAdd 1 : CyclicTwo) * y) _ _ h₁
      · simpa only [SemidirectProduct.mul_right, c, i, MonoidHom.comp_apply,
          SemidirectProduct.right_inl, one_mul] using e₂
  · rintro (rfl | rfl)
    · rfl
    · rw [map_mul, quotient_c, mul_one]

private abbrev QR := MonoidAlgebra ℤ (L.{u} × CyclicInfinite)
private noncomputable abbrev qG : GR.{u} →+* QR.{u} :=
  MonoidAlgebra.mapDomainRingHom ℤ quotientG

private theorem qG_surjective : Function.Surjective qG.{u} := by
  intro x
  refine ⟨MonoidAlgebra.mapDomain quotientSection x, ?_⟩
  change MonoidAlgebra.mapDomain quotientG (MonoidAlgebra.mapDomain quotientSection x) = x
  ext g
  change Finsupp.mapDomain quotientG (Finsupp.mapDomain quotientSection x.coeff) g = x.coeff g
  rw [← Finsupp.mapDomain_comp]
  have hh : (quotientG.{u} ∘ quotientSection) = id := funext quotientSection_rightInverse
  rw [hh, Finsupp.mapDomain_id]

private theorem qG_coeff (x : GR.{u}) (g : G.{u}) :
    (qG x).coeff (quotientG g) = x.coeff g + x.coeff (g*c) := by
  classical
  induction x using MonoidAlgebra.induction_on with
  | of h =>
    change (MonoidAlgebra.mapDomain quotientG (MonoidAlgebra.single h 1)).coeff (quotientG g) =
      (MonoidAlgebra.single h 1).coeff g + (MonoidAlgebra.single h 1).coeff (g*c)
    rw [MonoidAlgebra.mapDomain_single]
    simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, fiberG]
    have hn : g*c ≠ g := fun e => c_ne_one (mul_left_cancel (e.trans (mul_one g).symm))
    by_cases e₁ : h = g
    · subst h
      simp [hn, Ne.symm hn]
    · by_cases e₂ : h = g*c <;> simp [e₁, e₂, c_ne_one]
  | add x y hx hy =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
    abel
  | smul z x hx =>
    change (qG (z • x)).coeff (quotientG g) = _ 
    rw [map_zsmul, MonoidAlgebra.coeff_smul_apply, hx, smul_add]
    rfl

private theorem qG_exact (x : GR.{u}) :
    qG x = 0 ↔ ∃ y : GR, y * (ofG c - 1) = x := by
  rw [← cyclic_N]
  constructor
  · intro hx
    ext g
    simpa only [mul_add, mul_one, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero,
      Finsupp.add_apply, Finsupp.zero_apply, coeff_mul_c, add_comm] using
      (qG_coeff x g).symm.trans (by rw [hx, MonoidAlgebra.coeff_zero, Finsupp.zero_apply])
  · intro hx
    ext z
    obtain ⟨g, rfl⟩ := quotientSection_rightInverse.surjective z
    rw [qG_coeff]
    have hh := congrArg (fun y : GR.{u} => y.coeff g) hx
    simpa only [mul_add, mul_one, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_zero,
      Finsupp.add_apply, Finsupp.zero_apply, coeff_mul_c, add_comm] using hh


open OMA.S_mo_295004

abbrev centralSubgroup : Subgroup G.{u} := i.range

noncomputable abbrev restriction : ZGroupModule.{u, v} G ⥤ Rep.{max u v} ℤ centralSubgroup :=
  (Rep.equivalenceModuleMonoidAlgebra (k := ℤ) (G := G)).inverse ⋙
    Rep.resFunctor centralSubgroup.subtype

private instance : (restriction.{u, v}).Additive :=
  Functor.additive_of_preserves_binary_products _

open Rep Rep.FiniteCyclicGroup

private abbrev C₂ := CyclicTwo
private def γ : C₂ := Multiplicative.ofAdd 1

private theorem gen : ∀ x : C₂, x ∈ Subgroup.zpowers γ := by
  intro x
  have hx : x = 1 ∨ x = γ := by decide +revert
  rcases hx with rfl | rfl
  · exact (Subgroup.zpowers γ).one_mem
  · exact Subgroup.mem_zpowers γ

private noncomputable abbrev U := Rep.trivial ℤ C₂ ℤ
private noncomputable abbrev W := Rep.leftRegular ℤ C₂

private theorem cycle_aux (f : W ⟶ U) : (Rep.applyAsHom W γ - 𝟙 W) ≫ f = 0 := by
  rw [Preadditive.sub_comp, Rep.applyAsHom_comm, Category.id_comp]
  have h : Rep.applyAsHom U γ = 𝟙 U := by
    ext x
    rfl
  rw [h, Category.comp_id, sub_self]

private theorem degree_even (n : ℕ) : ¬ HasProjectiveDimensionLT U n := by
  intro hn
  letI := HasExt.standard (Rep ℤ C₂)
  let R := Rep.FiniteCyclicGroup.resolution ℤ γ gen
  let d := 2 * (n + 1)
  have hd : Even d := even_two_mul _
  have hd' : ¬ Even (d + 1) := Nat.even_add_one.not_left.mpr hd
  let f : R.complex.X d ⟶ U := Rep.leftRegularHom U 1
  have hf : R.complex.d (d + 1) d ≫ f = 0 := by
    have hrel : (ComplexShape.down ℕ).Rel (d + 1) d := rfl
    change (if _ : (ComplexShape.down ℕ).Rel (d + 1) d then
      (if Even (d + 1) then W.norm else Rep.applyAsHom W γ - 𝟙 W) else 0) ≫ f = 0
    simp only [dif_pos hrel, if_neg hd']
    exact cycle_aux _
  let e := R.extMk f (d + 1) rfl hf
  have hz : e = 0 := e.eq_zero_of_hasProjectiveDimensionLT n (by dsimp [d]; omega)
  obtain ⟨g₀, hg⟩ := (R.extMk_eq_zero_iff f (d + 1) rfl hf (d - 1) (by dsimp [d]; omega)).mp hz
  let g : W ⟶ U := g₀
  have hg' : W.norm ≫ g = f := by
    have hrel : (ComplexShape.down ℕ).Rel d (d - 1) := by simp; dsimp [d]; omega
    change (if _ : (ComplexShape.down ℕ).Rel d (d - 1) then
      (if Even d then W.norm else Rep.applyAsHom W γ - 𝟙 W) else 0) ≫ g = f at hg
    simp only [dif_pos hrel, if_pos hd] at hg
    exact hg
  have hg₁ := congrArg (fun k : W ⟶ U => k.hom (MonoidAlgebra.single 1 1)) hg'
  have hsum : ∑ z : C₂, g.hom (W.ρ z (MonoidAlgebra.single 1 1)) = 1 := by
    rw [Rep.leftRegularHom_hom_single, one_smul, Rep.trivial_ρ_apply] at hg₁
    change g.hom ((∑ z : C₂, W.ρ z) (MonoidAlgebra.single 1 1)) = 1 at hg₁
    change g.hom.toLinearMap ((∑ z : C₂, W.ρ z) (MonoidAlgebra.single 1 1)) = 1 at hg₁
    rw [LinearMap.sum_apply] at hg₁
    exact (map_sum g.hom.toLinearMap
      (fun z : C₂ => W.ρ z (MonoidAlgebra.single 1 1)) Finset.univ).symm.trans hg₁
  have hcard : Fintype.card C₂ = 2 := by decide
  have hs : (∑ z : C₂, g.hom (W.ρ z (MonoidAlgebra.single 1 1))) =
      ∑ _ : C₂, g.hom (MonoidAlgebra.single 1 1) := by
    apply Finset.sum_congr rfl
    intro z _
    exact Rep.hom_comm_apply g z (MonoidAlgebra.single 1 1)
  rw [hs, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  change (2 : ℤ) * g.hom (MonoidAlgebra.single 1 1) = 1 at hsum
  omega

private noncomputable def rangeEquiv : CyclicTwo ≃* centralSubgroup.{u} :=
  MulEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => i_injective (congrArg Subtype.val h), i.rangeRestrict_surjective⟩

noncomputable abbrev smallToLarge : Rep.{0} ℤ CyclicTwo ⥤ Rep.{max u v} ℤ centralSubgroup.{u} :=
  Rep.toModuleMonoidAlgebra ⋙
    ModuleCat.uliftFunctor.{max u v} _ ⋙
    ModuleCat.restrictScalars
      (MonoidAlgebra.mapDomainRingEquiv ℤ rangeEquiv.symm).toRingHom ⋙
    Rep.ofModuleMonoidAlgebra

private instance : (smallToLarge.{u, v}).Additive :=
  Functor.additive_of_preserves_binary_products _

private noncomputable def smallToLarge_trivial :
    smallToLarge.{u, v}.obj U ≅ restriction.{u, v}.obj (trivialModule.{u, v} G) := by
  let A : Rep.{max u v} ℤ centralSubgroup.{u} := smallToLarge.{u, v}.obj U
  let B : Rep.{max u v} ℤ centralSubgroup.{u} :=
    restriction.{u, v}.obj (trivialModule.{u, v} G)
  let M := (ModuleCat.restrictScalars
    (MonoidAlgebra.mapDomainRingEquiv ℤ rangeEquiv.{u}.symm).toRingHom).obj
      ((ModuleCat.uliftFunctor.{max u v} _).obj (Rep.toModuleMonoidAlgebra.obj U))
  let N := trivialModule.{u, v} G
  have hA (g : centralSubgroup.{u}) (x : A.V) : A.ρ g x = x := by
    change Representation.ofModule M g x = x
    simp only [Representation.ofModule, MonoidAlgebra.lift_symm_apply,
      RestrictScalars.lsmul_apply_apply]
    apply ULift.ext
    change ((MonoidAlgebra.mapDomainRingEquiv ℤ rangeEquiv.symm
      (MonoidAlgebra.single g 1)) • x.down : U.ρ.asModule) = x.down
    have hh (y : U.ρ.asModule) :
        (MonoidAlgebra.mapDomainRingEquiv ℤ rangeEquiv.symm
          (MonoidAlgebra.single g 1)) • y = y := by
      rw [MonoidAlgebra.mapDomainRingEquiv_single, Representation.single_smul, one_smul]
      rfl
    exact hh x.down
  have hB (g : centralSubgroup.{u}) (x : B.V) : B.ρ g x = x := by
    change Representation.ofModule N (g : G) x = x
    simp only [Representation.ofModule, MonoidAlgebra.lift_symm_apply,
      RestrictScalars.lsmul_apply_apply]
    change (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)
      (MonoidAlgebra.single (g : G) 1)) • (x : ULift ℤ) = x
    simp
  letI : Module ℤ A.V := A.hV2
  letI : Module ℤ B.V := B.hV2
  let eA : A.V ≃+ B.V :=
    { toFun := fun x => ⟨x.down⟩
      invFun := fun x => ⟨x.down⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun x => by cases x; rfl
      map_add' := fun x y => rfl }
  let e : A.ρ.Equiv B.ρ :=
    { toLinearEquiv := eA.toIntLinearEquiv (modM := A.hV2) (modM₂ := B.hV2)
      isIntertwining' := by
        intro g
        ext x
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hA, hB] }
  change A ≅ B
  exact @Rep.mkIso ℤ centralSubgroup _ _ A.V B.V A.hV1 B.hV1 A.hV2 B.hV2 A.ρ B.ρ e

private theorem restriction_infinite_pd (n : ℕ) :
    ¬ HasProjectiveDimensionLT (restriction.{u, v}.obj (trivialModule.{u, v} G)) n := by
  intro h
  haveI : HasProjectiveDimensionLT (restriction.{u, v}.obj (trivialModule.{u, v} G)) n := h
  have h' := hasProjectiveDimensionLT_of_iso (smallToLarge_trivial.{u, v}).symm n
  haveI : HasProjectiveDimensionLT (smallToLarge.{u, v}.obj U) n := h'
  apply degree_even (n + 1)
  exact dim_reflect_of_projective smallToLarge n U
    (hasProjectiveDimensionLT_of_ge _ n (n + 1) (by omega))


private abbrev LR := MonoidAlgebra HR.{u} CyclicInfinite
private abbrev ZR := MonoidAlgebra ℤ CyclicInfinite

private noncomputable def qrIso : QR.{u} ≃+* LR.{u} :=
  (MonoidAlgebra.mapDomainRingEquiv ℤ ((MulEquiv.prodComm : L × CyclicInfinite ≃* CyclicInfinite × L))).trans
    MonoidAlgebra.curryRingEquiv

private noncomputable abbrev πG : GR.{u} →+* LR.{u} :=
  qrIso.toRingHom.comp qG

private noncomputable abbrev εL : LR.{u} →+* ZR :=
  MonoidAlgebra.mapRingHom CyclicInfinite augL

private theorem πG_of (g : G.{u}) :
    πG (ofG g) = MonoidAlgebra.single g.right (MonoidAlgebra.single g.left.2 1) := by
  change MonoidAlgebra.curryRingEquiv
    (MonoidAlgebra.mapDomainRingEquiv ℤ ((MulEquiv.prodComm : L × CyclicInfinite ≃* CyclicInfinite × L))
      (MonoidAlgebra.mapDomain quotientG (MonoidAlgebra.single g 1))) = _
  rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.mapDomainRingEquiv_single]
  exact MonoidAlgebra.curryRingEquiv_single _ _ _

private noncomputable abbrev HR_incl : HR.{u} →+* LR.{u} :=
  MonoidAlgebra.singleOneRingHom

set_option maxHeartbeats 500000 in
private theorem concrete_exact_aux :
    let r := concreteCoeff.{u}
    (∀ m (x : GR), x * PeriodicMatrices.vdiff r m = 0 ↔
      ∃ y, y * PeriodicMatrices.vdiff r (m + 1) = x) ∧
    (∀ x : GR, πG x = 0 ↔ ∃ y, y * r.s = x) ∧
    (∀ a b : LR, a * πG r.a + b * πG r.b = 0 → ∃ c, c * πG r.d = a ∧ -(c * πG r.e) = b) ∧
    (∀ c : LR, c * πG r.d = 0 → c = 0) ∧
    Function.Surjective πG ∧
    (∀ x : LR, εL x = 0 ↔ ∃ a b, a * πG r.a + b * πG r.b = x) := by
  dsimp only
  have ha : πG (ofG a.{u}) = HR_incl A := πG_of a
  have hb : πG (ofG b.{u}) = HR_incl B := πG_of b
  have ha' : πG concreteCoeff.{u}.a = MonoidAlgebra.single 1 (A-1) := by
    change πG (ofG a - 1) = HR_incl (A - 1)
    rw [map_sub, ha, map_sub, map_one, map_one]
  have hb' : πG concreteCoeff.{u}.b = MonoidAlgebra.single 1 (B-1) := by
    change πG (ofG b - 1) = HR_incl (B - 1)
    rw [map_sub, hb, map_sub, map_one, map_one]
  have hd' : πG concreteCoeff.{u}.d = MonoidAlgebra.single 1 (geom A) := by
    change πG (geom (ofG a)) = HR_incl (geom A)
    simp only [geom, map_add, map_pow, map_one, ha]
  have he' : πG concreteCoeff.{u}.e = MonoidAlgebra.single 1 (geom B) := by
    change πG (geom (ofG b)) = HR_incl (geom B)
    simp only [geom, map_add, map_pow, map_one, hb]
  refine ⟨?_, ?_, ?_, ?_, qrIso.surjective.comp qG_surjective, ?_⟩
  · intro m x
    by_cases hm : Even m
    · simpa only [PeriodicMatrices.vdiff, hm, if_true, Nat.even_add_one, not_true_eq_false,
        if_false, concreteCoeff] using cyclic_N x
    · simpa only [PeriodicMatrices.vdiff, hm, if_false, Nat.even_add_one, not_false_eq_true,
        if_true, concreteCoeff] using cyclic_S x
  · intro x
    change qrIso (qG x) = 0 ↔ _
    rw [← map_zero qrIso, qrIso.injective.eq_iff]
    exact qG_exact x
  · rw [ha', hb', hd', he']
    apply HorizontalLift.exact_one
    intro a b h
    obtain ⟨c, hc⟩ := (horizontal_exact (a,b)).mp h
    exact ⟨c, congrArg Prod.fst hc, congrArg Prod.snd hc⟩
  · rw [hd']
    exact HorizontalLift.exact_two (geom A) horizontal_injective_aux
  · rw [ha', hb']
    exact HorizontalLift.exact_aug augL (A-1) (B-1) horizontal_bottom

private noncomputable abbrev εRing : GR.{u} →+* ZR := εL.comp πG

private noncomputable abbrev trivialAug : GR.{u} →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ)).toRingHom

private theorem trivialAug_of (g : G.{u}) : trivialAug (ofG g) = 1 := by
  change MonoidAlgebra.lift ℤ ℤ G _ (MonoidAlgebra.single g 1) = 1
  simp

private theorem εRing_of (g : G.{u}) :
    εRing (ofG g) = InfiniteCyclic.ofZ g.right := by
  change εL (πG (ofG g)) = _
  rw [πG_of, MonoidAlgebra.mapRingHom_single]
  exact congrArg (MonoidAlgebra.single g.right) (augL_of g.left.2)

private theorem εRing_aug : InfiniteCyclic.augmentation.comp εRing.{u} = trivialAug := by
  apply MonoidAlgebra.ringHom_ext
  · intro n
    change InfiniteCyclic.augmentation (εRing (MonoidAlgebra.single 1 n)) =
      trivialAug (MonoidAlgebra.single 1 n)
    have hn : MonoidAlgebra.single (1 : G) n = n • (1 : GR) := by
      rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hn, map_zsmul, map_zsmul, map_zsmul, map_one, map_one, map_one]
  · intro g
    change InfiniteCyclic.augmentation (εRing (ofG g)) = trivialAug (ofG g)
    rw [εRing_of, InfiniteCyclic.augmentation_of, trivialAug_of]

private noncomputable abbrev A₀ : ZGroupModule.{u, v} G :=
  (ModuleCat.restrictScalars εRing).obj (ModuleCat.of ZR (ULift.{max u v} ZR))

private noncomputable def coneε :
    PeriodicAssembly.P.{u,v} GR 0 →ₗ[GR] A₀.{u,v} where
  toFun x := ⟨εRing x.down.1.1⟩
  map_add' x y := by
    apply ULift.ext
    exact map_add εRing x.down.1.1 y.down.1.1
  map_smul' a x := by
    apply ULift.ext
    exact map_mul εRing a x.down.1.1

private noncomputable def coneτ : A₀.{u,v} →ₗ[GR] A₀.{u,v} where
  toFun x := ⟨InfiniteCyclic.diff x.down⟩
  map_add' _ _ := ULift.down_injective (map_add InfiniteCyclic.diff _ _)
  map_smul' a x := ULift.down_injective (InfiniteCyclic.diff.map_smul (εRing a) x.down)

private noncomputable def coneε' : A₀.{u,v} →ₗ[GR] trivialModule.{u,v} G where
  toFun x := ⟨InfiniteCyclic.augmentation x.down⟩
  map_add' _ _ := ULift.down_injective (map_add InfiniteCyclic.augmentation _ _)
  map_smul' a x := by
    apply ULift.ext
    change InfiniteCyclic.augmentation (εRing a * x.down) =
      trivialAug a * InfiniteCyclic.augmentation x.down
    rw [map_mul]
    exact congrArg (fun f : GR →+* ℤ => f a * InfiniteCyclic.augmentation x.down) εRing_aug

private theorem εRing_surjective : Function.Surjective εRing.{u} := by
  change Function.Surjective (εL ∘ πG)
  apply Function.Surjective.comp _ concrete_exact_aux.{u}.2.2.2.2.1
  intro x
  let f : ℤ →+* HR.{u} := algebraMap ℤ HR
  refine ⟨MonoidAlgebra.mapRingHom CyclicInfinite f x, ?_⟩
  ext g
  simp only [εL, MonoidAlgebra.coeff_mapRingHom]
  change augL (f (x.coeff g)) = x.coeff g
  simp [f]

private theorem coneε_surj : Function.Surjective coneε.{u,v} := by
  intro x
  obtain ⟨r, hr⟩ := εRing_surjective.{u} x.down
  refine ⟨⟨⟨(r,0,0,0), ⟨fun _ => ⟨rfl,rfl⟩, fun _ => rfl⟩⟩⟩, ULift.down_injective hr⟩

private theorem coneτ_inj : Function.Injective coneτ.{u,v} := by
  intro a b h
  apply ULift.ext
  exact InfiniteCyclic.injective (congrArg (fun z : A₀.{u,v} => z.down) h)

private theorem coneε'_surj : Function.Surjective coneε'.{u,v} := by
  intro x
  obtain ⟨y, hy⟩ := InfiniteCyclic.augmentation_surjective x.down
  exact ⟨⟨y⟩, ULift.down_injective hy⟩

private theorem coneτ_exact : Function.Exact coneτ.{u,v} coneε'.{u,v} := by
  intro x
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (InfiniteCyclic.exact_aug x.down).mp (congrArg (fun z : trivialModule.{u,v} G => z.down) h)
    exact ⟨⟨y⟩, ULift.down_injective hy⟩
  · rintro ⟨y, rfl⟩
    exact ULift.down_injective ((InfiniteCyclic.exact_aug _).mpr ⟨y.down, rfl⟩)

private theorem coneε_exact : Function.Exact (PeriodicAssembly.dd.{u,v} concreteCoeff 0) coneε := by
  obtain ⟨_, hb, _, _, hs, hε⟩ := concrete_exact_aux.{u}
  intro x
  have h := PeriodicMatrices.exact_aug concreteCoeff.{u} πG.{u} εL.{u} hb hs hε x.down
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := h.mp (congrArg (fun z : A₀.{u,v} => z.down) hx)
    exact ⟨⟨y⟩, ULift.down_injective hy⟩
  · rintro ⟨y, hy⟩
    exact ULift.down_injective (h.mpr ⟨y.down, congrArg ULift.down hy⟩)

private theorem dd_exact (n : ℕ) :
    Function.Exact (PeriodicAssembly.dd.{u,v} concreteCoeff (n+1))
      (PeriodicAssembly.dd concreteCoeff n) := by
  obtain ⟨hc, hb, ho, ht, hs, _⟩ := concrete_exact_aux.{u}
  intro x
  have h := PeriodicMatrices.exact_d concreteCoeff πG hc hb ho ht hs n x.down
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := h.mp (congrArg (fun z : PeriodicAssembly.P.{u,v} GR n => z.down) hx)
    exact ⟨⟨y⟩, ULift.down_injective hy⟩
  · rintro ⟨y, hy⟩
    exact ULift.down_injective (h.mpr ⟨y.down, congrArg ULift.down hy⟩)

private theorem coneε_comm (x : PeriodicAssembly.P.{u,v} GR 0) :
    coneε (PeriodicAssembly.hh concreteCoeff 0 x) = coneτ (coneε x) := by
  apply ULift.ext
  have hx := x.down.2.2 (by decide)
  change εRing (x.down.1.1 * ofG t⁻¹ +
    x.down.1.2.2.2 * (concreteCoeff.t * concreteCoeff.z) - x.down.1.1) =
    εRing x.down.1.1 * (InfiniteCyclic.ofZ InfiniteCyclic.s - 1)
  rw [hx, zero_mul, add_zero, map_sub, map_mul, εRing_of, mul_sub, mul_one]
  rfl

private noncomputable def counterResolution : ProjectiveResolution (trivialModule.{u,v} G) :=
  PeriodicCone.resolution (A := A₀.{u,v}) (B := (trivialModule.{u,v} G : Type (max u v)))
    (PeriodicAssembly.P.{u,v} GR) (PeriodicAssembly.dd concreteCoeff) (PeriodicAssembly.hh concreteCoeff)
    (PeriodicAssembly.sq concreteCoeff) (PeriodicAssembly.comm concreteCoeff)
    coneε coneτ coneε' coneε_exact dd_exact coneε_comm coneτ_inj coneε_surj coneε'_surj
    coneτ_exact PeriodicAssembly.proj

private noncomputable def windowTerm (n : ℕ) (hn : 3 ≤ n) :
    counterResolution.{u,v}.complex.X n ≅ counterResolution.{u,v}.complex.X (n+2) := by
  change ModuleCat.of GR (PeriodicCone.Obj (PeriodicAssembly.P.{u,v} GR) n) ≅
    ModuleCat.of GR (PeriodicCone.Obj (PeriodicAssembly.P.{u,v} GR) (n+2))
  exact LinearEquiv.toModuleIso (PeriodicAssembly.conePeriod (R := GR) n hn)

private theorem windowComm (n : ℕ) (hn : 3 ≤ n) :
    (windowTerm.{u,v} (n+1) (by omega)).hom ≫ counterResolution.complex.d (n+1+2) (n+2) =
      counterResolution.complex.d (n+1) n ≫ (windowTerm n hn).hom := by
  let C := PeriodicCone.chain (PeriodicAssembly.P.{u,v} GR)
    (PeriodicAssembly.dd concreteCoeff) (PeriodicAssembly.hh concreteCoeff)
    (PeriodicAssembly.sq concreteCoeff) (PeriodicAssembly.comm concreteCoeff)
  change _ ≫ C.d (n+2+1) (n+2) = C.d (n+1) n ≫ _
  unfold C PeriodicCone.chain
  simp only [ChainComplex.of_d]
  ext x
  exact PeriodicAssembly.conePeriod_comm concreteCoeff n hn x

private theorem concrete_periodic : HasPeriodicCohomology.{u,v} G 2 3 := by
  intro i hi
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  refine ⟨?_⟩
  change extFunctorObj (trivialModule.{u,v} G) (n+1) ≅
    extFunctorObj (trivialModule.{u,v} G) (n+1+2)
  exact PeriodicWindow.iso counterResolution.{u,v} rfl rfl
    (windowTerm.{u,v} n (by omega)) (windowTerm (n+1) (by omega)) (windowTerm (n+2) (by omega))
    (windowComm n (by omega)) (windowComm (n+1) (by omega))

private theorem c_commute_ring (r : GR.{u}) : Commute (ofG c) r := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact (c_commute g).map ofG
  | add r s hr hs => exact hr.add_right hs
  | smul n r hr =>
    show (ofG c) * (n • r) = (n • r) * ofG c
    rw [mul_smul_comm, smul_mul_assoc, hr.eq]

private def HasPairExact (M : ZGroupModule.{u,v} G) (a b : GR.{u}) : Prop :=
  ∀ x : M, a • x = 0 → ∃ y : M, b • y = x

private theorem pairExact_projective {M : ZGroupModule.{u,v} G} (hM : Projective M)
    {a b : GR.{u}} (h : ∀ x : GR.{u}, a * x = 0 → ∃ y : GR.{u}, b * y = x) :
    HasPairExact M a b := by
  classical
  letI : Projective M := hM
  obtain ⟨s, hs⟩ := (inferInstance : Module.Projective GR M)
  intro x hx
  have hh : a • s x = 0 := by rw [← map_smul, hx, map_zero]
  have hcoord (i : M) : a * s x i = 0 := congrArg (fun z : M →₀ GR => z i) hh
  choose w hw using fun i : M => h (s x i) (hcoord i)
  let y : M →₀ GR := Finsupp.onFinset (s x).support
    (fun i => if i ∈ (s x).support then w i else 0) (by intro i hi; by_contra h; exact hi (if_neg h))
  have hy : b • y = s x := by
    apply Finsupp.ext
    intro i
    change b * (if i ∈ (s x).support then w i else 0) = s x i
    by_cases hi : i ∈ (s x).support
    · simp only [if_pos hi, hw]
    · simp [hi, Finsupp.notMem_support_iff.mp hi]
  let r : (M →₀ GR) →ₗ[GR] M := Finsupp.linearCombination GR id
  exact ⟨r y, by rw [← map_smul, hy]; exact hs x⟩

private theorem pairExact_quotient {K P M : ZGroupModule.{u,v} G}
    {f : K ⟶ P} {g : P ⟶ M} {fg : f ≫ g = 0}
    (h : (ShortComplex.mk f g fg).ShortExact)
    {a b : GR.{u}} (ab : a * b = 0) (ba : b * a = 0)
    (hK : HasPairExact K b a) (hP : HasPairExact P a b) : HasPairExact M a b := by
  haveI : Epi g := h.epi_g
  haveI : Mono f := h.mono_f
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact
  intro x hx
  obtain ⟨p, rfl⟩ := (ModuleCat.epi_iff_surjective g).mp inferInstance x
  have hgp : g (a • p) = 0 := by rw [map_smul, hx]
  obtain ⟨k, hk⟩ := (he (a • p)).mp hgp
  have hbk : b • k = 0 := (ModuleCat.mono_iff_injective f).mp inferInstance (by
    rw [map_smul, hk, smul_smul, ba, zero_smul, map_zero])
  obtain ⟨k', hk'⟩ := hK k hbk
  have hz : a • (p - f k') = 0 := by rw [smul_sub, ← map_smul, hk', hk, sub_self]
  obtain ⟨q, hq⟩ := hP (p - f k') hz
  have hfg : g (f k') = 0 := (he (f k')).mpr ⟨k', rfl⟩
  exact ⟨g q, by rw [← map_smul, hq, map_sub, hfg, sub_zero]⟩

private theorem pairExact_finitePD {a b : GR.{u}} (ab : a * b = 0) (ba : b * a = 0)
    (h₁ : ∀ x : GR.{u}, a * x = 0 → ∃ y : GR.{u}, b * y = x)
    (h₂ : ∀ x : GR.{u}, b * x = 0 → ∃ y : GR.{u}, a * y = x)
    (n : ℕ) (M : ZGroupModule.{u,v} G) (hM : HasProjectiveDimensionLE M n) :
    HasPairExact M a b ∧ HasPairExact M b a := by
  induction n generalizing M with
  | zero =>
    have hP := (projective_iff_hasProjectiveDimensionLE_zero M).mpr hM
    exact ⟨pairExact_projective hP h₁, pairExact_projective hP h₂⟩
  | succ n ih =>
    let p := Projective.π M
    let S := ShortComplex.kernelSequence p
    have hS : S.ShortExact :=
      { exact := ShortComplex.kernelSequence_exact p, epi_g := inferInstanceAs (Epi (Projective.π M)),
        mono_f := inferInstanceAs (Mono (kernel.ι p)) }
    have hP : Projective S.X₂ := inferInstanceAs (Projective (Projective.over M))
    have hK := ih _ ((hS.hasProjectiveDimensionLT_X₃_iff n hP).mp hM)
    exact ⟨pairExact_quotient hS ab ba hK.2 (pairExact_projective hP h₁),
      pairExact_quotient hS ba ab hK.1 (pairExact_projective hP h₂)⟩

private theorem c_pair (n : ℕ) (M : ZGroupModule.{u,v} G) (hM : HasProjectiveDimensionLE M n) :
    HasPairExact M (ofG c - 1) (ofG c + 1) ∧ HasPairExact M (ofG c + 1) (ofG c - 1) := by
  have hs (x : GR.{u}) := (c_commute_ring x).sub_left (Commute.one_left x)
  have hn (x : GR.{u}) := (c_commute_ring x).add_left (Commute.one_left x)
  apply pairExact_finitePD concreteCoeff.{u}.sn concreteCoeff.{u}.ns _ _ n M hM
  · intro x hx
    obtain ⟨y, hy⟩ := (cyclic_S x).mp ((hs x).eq.symm.trans hx)
    exact ⟨y, (hn y).eq.trans hy⟩
  · intro x hx
    obtain ⟨y, hy⟩ := (cyclic_N x).mp ((hn x).eq.symm.trans hx)
    exact ⟨y, (hs y).eq.trans hy⟩

private theorem trivial_of_smul (g : G.{u}) (x : trivialModule.{u,v} G) :
    ofG g • x = x := by
  apply ULift.ext
  change trivialAug (ofG g) * x.down = x.down
  rw [trivialAug_of, one_mul]

private theorem norm_lift {X P : ZGroupModule.{u,v} G}
    (f : trivialModule.{u,v} G ⟶ X) (d : X ⟶ P) (p : P ⟶ trivialModule.{u,v} G)
    {fd : f ≫ d = 0} {dp : d ≫ p = 0}
    (hf : Mono f) (hp : Epi p) (hd : (ShortComplex.mk f d fd).Exact)
    (he : (ShortComplex.mk d p dp).Exact) :
    ∃ (y : P) (x : X), p y = (⟨1⟩ : ULift ℤ) ∧
      d x = (ofG c - 1 : GR) • y ∧ (ofG c + 1 : GR) • x = 0 := by
  classical
  letI : Mono f := hf
  letI : Epi p := hp
  have hdi := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hd
  have hei := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp he
  obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective p).mp hp (⟨1⟩ : ULift ℤ)
  have hpre (g : G.{u}) : ∃ x : X, d x = ofG g • y - y := by
    apply (hei _).mp
    rw [map_sub, map_smul, trivial_of_smul, sub_self]
  choose χ hχ using hpre
  let x : G.{u} → X := fun g => if g = 1 then 0 else χ g
  have x_one : x 1 = 0 := by simp [x]
  have hx (g : G.{u}) : d (x g) = ofG g • y - y := by
    by_cases hg : g = 1
    · subst g
      rw [x_one, map_zero, map_one, one_smul, sub_self]
    · simpa only [x, if_neg hg] using hχ g
  have hker (g h : G.{u}) :
      ∃ z : trivialModule.{u,v} G, f z = ofG g • x h + x g - x (g*h) := by
    apply (hdi _).mp
    rw [map_sub, map_add, map_smul, hx, hx, hx, smul_sub, smul_smul, map_mul]
    abel
  choose z hz using hker
  have hfinj := (ModuleCat.mono_iff_injective f).mp hf
  let F : CocycleExtension.Cocycle G :=
    { f := fun g h => (z g h).down
      left_one := fun g => by
        change (z 1 g).down = (0 : trivialModule.{u,v} G).down
        apply congrArg (fun w : trivialModule.{u,v} G => w.down)
        apply hfinj
        rw [hz, map_zero, map_one, one_smul, x_one, add_zero, one_mul, sub_self]
      right_one := fun g => by
        change (z g 1).down = (0 : trivialModule.{u,v} G).down
        apply congrArg (fun w : trivialModule.{u,v} G => w.down)
        apply hfinj
        rw [hz, map_zero, x_one, smul_zero, zero_add, mul_one, sub_self]
      cocycle := fun g h k => by
        change (z g h + z (g*h) k).down = (z h k + z g (h*k)).down
        apply congrArg (fun w : trivialModule.{u,v} G => w.down)
        apply hfinj
        have hact : f (z h k) = ofG g • f (z h k) := by rw [← map_smul, trivial_of_smul]
        rw [map_add, map_add, hact, hz g h, hz (g*h) k, hz h k, hz g (h*k),
          smul_sub, smul_add, smul_smul, map_mul, mul_assoc]
        abel }
  obtain ⟨m, hm⟩ := CocycleExtension.cocycle_even_of_lift c
    (central_extension_lift (CocycleExtension.projection (F := F))
      CocycleExtension.projection_surj CocycleExtension.integral CocycleExtension.integral_inj
      CocycleExtension.exact_projection_integral CocycleExtension.integral_central)
  let w : trivialModule.{u,v} G := ⟨m⟩
  have hw : z c c = w + w := ULift.down_injective hm
  have hn : f (z c c) = (ofG c + 1 : GR) • x c := by
    rw [hz, ← pow_two, c_square, x_one, sub_zero, add_smul, one_smul]
  have hfd : d (f w) = 0 := (hdi _).mpr ⟨w, rfl⟩
  refine ⟨y, x c - f w, hy, ?_, ?_⟩
  · rw [map_sub, hx, hfd, sub_zero, sub_smul, one_smul]
  · rw [smul_sub, ← hn, ← map_smul, add_smul, trivial_of_smul, one_smul, ← hw, sub_self]

private theorem no_concrete_splice {X P : ZGroupModule.{u,v} G}
    (f : trivialModule.{u,v} G ⟶ X) (d : X ⟶ P) (p : P ⟶ trivialModule.{u,v} G)
    {fd : f ≫ d = 0} {dp : d ≫ p = 0}
    (hf : Mono f) (hp : Epi p) (hd : (ShortComplex.mk f d fd).Exact)
    (he : (ShortComplex.mk d p dp).Exact)
    (n : ℕ) (hX : HasProjectiveDimensionLE X n) (hP : Projective P) : False := by
  obtain ⟨y, x, hy, hx, hN⟩ := norm_lift f d p hf hp hd he
  obtain ⟨x', hx'⟩ := (c_pair n X hX).2 x hN
  have hh : (ofG c - 1 : GR) • (y - d x') = 0 := by
    rw [smul_sub, ← map_smul, hx', hx, sub_self]
  obtain ⟨y', hy'⟩ := (c_pair 0 P ((projective_iff_hasProjectiveDimensionLE_zero P).mp hP)).1 _ hh
  have hz := congrArg p hy'
  have hdp : p (d x') = 0 := by
    change (d ≫ p) x' = 0
    rw [dp]
    rfl
  have heq : p y - p (d x') = (⟨1⟩ : trivialModule.{u,v} G) := by rw [hdp, sub_zero]; exact hy
  rw [map_smul, map_sub, heq, add_smul, trivial_of_smul, one_smul] at hz
  have hz' := congrArg (fun z : trivialModule.{u,v} G => z.down) hz
  change (p y').down + (p y').down = 1 at hz'
  omega


section RelativeConcrete

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private abbrev Q₀ := L.{u} × CyclicInfinite
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev toRep : ZGroupModule.{u,v} G.{u} ⥤ Rep.{max u v} ℤ G.{u} :=
  Rep.ofModuleMonoidAlgebra
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev forgetG : Rep.{max u v} ℤ G.{u} ⥤ ModuleCat.{max u v} ℤ := RelativeID.forgetRep

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev regₘ : ZGroupModule.{u,v} G.{u} :=
  (ModuleCat.restrictScalars πG.{u}).obj (ModuleCat.of LR.{u} (ULift.{max u v} LR.{u}))
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev reg₂ₘ : ZGroupModule.{u,v} G.{u} :=
  ModuleCat.of GR.{u} (regₘ.{u,v} × regₘ.{u,v})

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev B₀ : Rep.{max u v} ℤ G.{u} := toRep.{u,v}.obj regₘ.{u,v}
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev B₁ : Rep.{max u v} ℤ G.{u} := toRep.{u,v}.obj reg₂ₘ.{u,v}
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev Z₀ : Rep.{max u v} ℤ G.{u} := toRep.{u,v}.obj A₀.{u,v}
set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev T₀ : Rep.{max u v} ℤ G.{u} := toRep.{u,v}.obj (trivialModule.{u,v} G.{u})

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable def hTwoL : regₘ.{u,v} →ₗ[GR.{u}] reg₂ₘ.{u,v} :=
    { toFun := fun x => (⟨x.down * πG.{u} concreteCoeff.{u}.d⟩, ⟨-(x.down * πG.{u} concreteCoeff.{u}.e)⟩)
      map_add' := by
        intro x y
        apply Prod.ext
        · apply ULift.ext
          exact add_mul x.down y.down _
        · apply ULift.ext
          let a : LR.{u} := x.down
          let b : LR.{u} := y.down
          let e : LR.{u} := πG concreteCoeff.e
          change -((a + b) * e) = -(a * e) + -(b * e)
          rw [add_mul, neg_add_rev, add_comm]
      map_smul' := by
        intro n x
        apply Prod.ext
        · apply ULift.ext
          exact mul_assoc (πG n) x.down _
        · apply ULift.ext
          let a : LR.{u} := x.down
          let b : LR.{u} := πG concreteCoeff.e
          let z : LR.{u} := πG n
          change -((z * a) * b) = z * -(a * b)
          calc
            -((z * a) * b) = -(z * (a * b)) := congrArg Neg.neg (mul_assoc z a b)
            _ = z * -(a * b) := (mul_neg z (a * b)).symm }

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev hTwo : regₘ.{u,v} ⟶ reg₂ₘ.{u,v} := ConcreteCategory.ofHom (X := regₘ.{u,v}) (Y := reg₂ₘ.{u,v}) hTwoL.{u,v}

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable def hOneL : reg₂ₘ.{u,v} →ₗ[GR.{u}] regₘ.{u,v} :=
    { toFun := fun x => ⟨x.1.down * πG.{u} concreteCoeff.{u}.a + x.2.down * πG.{u} concreteCoeff.{u}.b⟩
      map_add' := by
        intro x y
        apply ULift.ext
        change (x.1.down + y.1.down) * _ + (x.2.down + y.2.down) * _ =
          (x.1.down * _ + x.2.down * _) + (y.1.down * _ + y.2.down * _)
        rw [add_mul, add_mul, add_add_add_comm]
      map_smul' := by intro n x; apply ULift.ext
                      change (πG n * x.1.down) * _ + (πG n * x.2.down) * _ = πG n * (_ + _)
                      exact ((congrArg₂ (· + ·) (mul_assoc (πG n) x.1.down _)
                        (mul_assoc (πG n) x.2.down _))).trans (mul_add _ _ _).symm }

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev hOne : reg₂ₘ.{u,v} ⟶ regₘ.{u,v} := ConcreteCategory.ofHom (X := reg₂ₘ.{u,v}) (Y := regₘ.{u,v}) hOneL.{u,v}

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable def hAugL : regₘ.{u,v} →ₗ[GR.{u}] A₀.{u,v} :=
    { toFun := fun x => ⟨εL x.down⟩
      map_add' := fun x y => ULift.down_injective (map_add εL _ _)
      map_smul' := fun n x => ULift.down_injective (map_mul εL (πG.{u} n) x.down) }

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable abbrev hAug : regₘ.{u,v} ⟶ A₀.{u,v} := ConcreteCategory.ofHom (X := regₘ.{u,v}) (Y := A₀.{u,v}) hAugL.{u,v}

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem hTwo_exact : Function.Exact hTwo.{u,v} hOne.{u,v} := by
  obtain ⟨_, _, hh, _, _, _⟩ := concrete_exact_aux.{u,u}
  intro x
  constructor
  · intro hx
    obtain ⟨r, hm, hn⟩ := hh x.1.down x.2.down (congrArg ULift.down hx)
    exact ⟨⟨r⟩, Prod.ext (ULift.down_injective hm) (ULift.down_injective hn)⟩
  · rintro ⟨y, rfl⟩
    apply ULift.ext
    let r : LR.{u} := y.down
    change (r * πG.{u} concreteCoeff.{u}.d) * πG.{u} concreteCoeff.{u}.a +
      -(r * πG.{u} concreteCoeff.{u}.e) * πG.{u} concreteCoeff.{u}.b = 0
    have h := congrArg πG.{u} concreteCoeff.{u}.horizontal
    simp only [map_mul] at h
    let a : LR.{u} := πG concreteCoeff.a
    let b : LR.{u} := πG concreteCoeff.b
    let d : LR.{u} := πG concreteCoeff.d
    let e : LR.{u} := πG concreteCoeff.e
    change d * a = e * b at h
    change (r * d) * a + (-(r * e)) * b = 0
    calc
      (r * d) * a + (-(r * e)) * b =
          r * (d * a) + -((r * e) * b) :=
        congrArg₂ (· + ·) (mul_assoc r d a) (neg_mul (r * e) b)
      _ = r * (e * b) + -(r * (e * b)) :=
        congrArg₂ (· + ·) (congrArg (r * ·) h) (congrArg Neg.neg (mul_assoc r e b))
      _ = 0 := add_neg_cancel _

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem hOne_exact : Function.Exact hOne.{u,v} hAug.{u,v} := by
  obtain ⟨_, _, _, _, _, hh⟩ := concrete_exact_aux.{u,u}
  intro x
  have h := hh x.down
  constructor
  · intro hx
    obtain ⟨a, b, hab⟩ := h.mp (congrArg ULift.down hx)
    exact ⟨(⟨a⟩, ⟨b⟩), ULift.down_injective hab⟩
  · rintro ⟨⟨a,b⟩, eq⟩
    exact ULift.down_injective (h.mpr ⟨a.down,b.down, congrArg ULift.down eq⟩)

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem hTwo_mono : Mono hTwo.{u,v} := by
  have hi := concrete_exact_aux.{u,u}.2.2.2.1
  apply (ModuleCat.mono_iff_injective _).mpr
  apply (injective_iff_map_eq_zero hTwo.{u,v}.hom).mpr
  intro x h
  exact ULift.down_injective (hi x.down (congrArg (fun x : reg₂ₘ.{u,v} => x.1.down) h))

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem hAug_epi : Epi hAug.{u,v} := by
  apply (ModuleCat.epi_iff_surjective _).mpr
  intro x
  obtain ⟨r, hr⟩ := εRing_surjective x.down
  exact ⟨⟨πG.{u} r⟩, ULift.down_injective hr⟩

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem exact_of_fun {X Y Z : ZGroupModule.{u,v} G.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (h : Function.Exact f g) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).Exact := by
  have w : f ≫ g = 0 := by
    ext x
    exact (h _).mpr ⟨x, rfl⟩
  exact ⟨w, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr h⟩

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable def intLEquiv {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℤ X] [Module ℤ Y] (e : X ≃+ Y) : X ≃ₗ[ℤ] Y :=
  { __ := e, map_smul' := map_intCast_smul e ℤ ℤ }

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable def regBasis : @Module.Basis Q₀.{u} ℤ (B₀.{u,v}) _ _ B₀.{u,v}.hV2 := by
  letI : Module ℤ (B₀.{u,v}) := B₀.{u,v}.hV2
  exact Finsupp.basisSingleOne.map (intLEquiv <|
    ((MonoidAlgebra.coeffAddEquiv : QR.{u} ≃+ (Q₀.{u} →₀ ℤ)).symm.trans qrIso.{u}.toAddEquiv).trans
      AddEquiv.ulift.symm)

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem regBasis_action (g : G.{u}) (q : Q₀.{u}) :
    B₀.{u,v}.ρ g (regBasis.{u,v} q) = regBasis.{u,v} (quotientG.{u} g * q) := by
  have h (a : Q₀.{u}) : (regBasis.{u,v} a).down = qrIso.{u} (MonoidAlgebra.single a 1) := by
    simp only [regBasis, Module.Basis.map_apply, Finsupp.coe_basisSingleOne]
    rfl
  apply ULift.ext
  change πG.{u} (ofG g) * (regBasis.{u,v} q).down =
    (regBasis.{u,v} (quotientG.{u} g * q)).down
  rw [h, h]
  change qrIso.{u} (qG (ofG g)) * _ = _
  rw [← map_mul]
  exact congrArg qrIso.{u} (by
    change MonoidAlgebra.mapDomain quotientG (MonoidAlgebra.single g 1) *
      MonoidAlgebra.single q 1 = MonoidAlgebra.single (quotientG g * q) 1
    rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul])

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem subgroup_ker : centralSubgroup.{u} = quotientG.{u}.ker := by
  ext g
  change (∃ x, i x = g) ↔ quotientG.{u} g = 1
  rw [← map_one quotientG.{u}, fiberG]
  constructor
  · rintro ⟨x, rfl⟩
    have hx := (by decide : ∀ x : CyclicTwo, x = 1 ∨ x = Multiplicative.ofAdd 1) x
    rcases hx with rfl | rfl
    · exact Or.inl (map_one i)
    · exact Or.inr (one_mul _).symm
  · rintro (rfl | h)
    · exact ⟨1, map_one i⟩
    · exact ⟨Multiplicative.ofAdd 1, (one_mul c).symm.trans h.symm⟩

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem dual_reg_id (P : ZGroupModule.{u,v} G.{u}) (hp : Projective P) :
    HasInjectiveDimensionLE (RelativeID.dual B₀.{u,v} (toRep.{u,v}.obj P)) 1 := by
  letI : Finite centralSubgroup.{u} := Finite.of_equiv CyclicTwo rangeEquiv.toEquiv
  have hS := RelativeID.finite_id (restriction.obj P)
    (restriction.projective_obj_of_projective hp)
  haveI : HasInjectiveDimensionLE (Rep.coind centralSubgroup.{u}.subtype (restriction.{u,v}.obj P)) 1 :=
    RelativeID.coind_id centralSubgroup.{u} 1 _ hS
  have e : RelativeID.dual B₀.{u,v} (toRep.{u,v}.obj P) ≅
      Rep.coind centralSubgroup.{u}.subtype (restriction.{u,v}.obj P) :=
    RelativeID.coind_iso quotientG.{u} centralSubgroup.{u} subgroup_ker.{u} quotientSection.{u}
      quotientSection_rightInverse.{u} B₀.{u,v} (toRep.{u,v}.obj P) regBasis.{u,v} regBasis_action.{u,v}
  exact hasInjectiveDimensionLT_of_iso e.symm 2

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem projective_reg_forget : Projective (forgetG.{u,v}.obj B₀.{u,v}) := by
  exact ModuleCat.projective_of_free regBasis.{u,v}

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem projective_z_forget : Projective (forgetG.{u,v}.obj Z₀.{u,v}) := by
  letI : Module ℤ (Z₀.{u,v}) := Z₀.{u,v}.hV2
  let b : Module.Basis CyclicInfinite ℤ (Z₀.{u,v}) :=
    Finsupp.basisSingleOne.map (intLEquiv <|
      (MonoidAlgebra.coeffAddEquiv : ZR ≃+ (CyclicInfinite →₀ ℤ)).symm.trans
        (AddEquiv.ulift : Z₀.{u,v} ≃+ ZR).symm)
  exact ModuleCat.projective_of_free b

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem projective_t_forget : Projective (forgetG.{u,v}.obj T₀.{u,v}) := by
  letI : Module ℤ (T₀.{u,v}) := T₀.{u,v}.hV2
  exact ModuleCat.projective_of_free ((Module.Basis.singleton Unit ℤ).map
    (intLEquiv (AddEquiv.ulift : T₀.{u,v} ≃+ ℤ).symm))

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable def sumIn : regₘ.{u,v} ⟶ reg₂ₘ.{u,v} :=
  ConcreteCategory.ofHom (X := regₘ.{u,v}) (Y := reg₂ₘ.{u,v})
    (LinearMap.inl GR.{u} (↑regₘ.{u,v}) (↑regₘ.{u,v}))

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private noncomputable def sumOut : reg₂ₘ.{u,v} ⟶ regₘ.{u,v} :=
  ConcreteCategory.ofHom (X := reg₂ₘ.{u,v}) (Y := regₘ.{u,v})
    (LinearMap.snd GR.{u} (↑regₘ.{u,v}) (↑regₘ.{u,v}))

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem dual_sum_id (P : ZGroupModule.{u,v} G.{u}) (h : Projective P) :
    HasInjectiveDimensionLE (RelativeID.dual B₁.{u,v} (toRep.{u,v}.obj P)) 1 := by
  haveI : Mono sumIn.{u,v} := (ModuleCat.mono_iff_injective _).mpr
    (fun _ _ h => congrArg Prod.fst h)
  haveI : Epi sumOut.{u,v} := (ModuleCat.epi_iff_surjective _).mpr fun x => ⟨(0,x), rfl⟩
  obtain ⟨w, he⟩ := exact_of_fun sumIn.{u,v} sumOut.{u,v} (fun x => by
    change x.2 = 0 ↔ ∃ a, (a, 0) = x
    exact ⟨fun hx => ⟨x.1, Prod.ext rfl hx.symm⟩, fun ⟨a,ha⟩ => (congrArg Prod.snd ha).symm⟩)
  have hs : (ShortComplex.mk sumIn.{u,v} sumOut.{u,v} w).ShortExact :=
    { exact := he
      mono_f := inferInstanceAs (Mono sumIn.{u,v})
      epi_g := inferInstanceAs (Epi sumOut.{u,v}) }
  have hs' := hs.map_of_exact toRep.{u,v}
  letI : Projective (forgetG.{u,v}.obj B₀.{u,v}) := projective_reg_forget
  have s := RelativeID.split_on_projective _ hs' projective_reg_forget.{u,v}
  have h₀ := dual_reg_id P h
  exact (RelativeID.dual_short (toRep.{u,v}.obj P) _ s).hasInjectiveDimensionLT_X₂ 2 h₀ h₀

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem dual_Z_id (P : ZGroupModule.{u,v} G.{u}) (hP : Projective P) :
    HasInjectiveDimensionLE (RelativeID.dual Z₀.{u,v} (toRep.{u,v}.obj P)) 3 := by
  obtain ⟨w₁, e₁⟩ := exact_of_fun hTwo.{u,v} hOne.{u,v} hTwo_exact
  obtain ⟨w₂, e₂⟩ := exact_of_fun hOne.{u,v} hAug.{u,v} hOne_exact
  letI := hTwo_mono.{u,v}
  letI := hAug_epi.{u,v}
  let T := ShortComplex.kernelSequence hAug.{u,v}
  have hT : T.ShortExact :=
    { exact := ShortComplex.kernelSequence_exact hAug.{u,v}
      mono_f := inferInstanceAs (Mono (kernel.ι hAug.{u,v}))
      epi_g := hAug_epi.{u,v} }
  have hU := shortExact_of_exact_pair e₁ e₂
  have hT' := hT.map_of_exact toRep.{u,v}
  have hU' := hU.map_of_exact toRep.{u,v}
  letI : Projective (forgetG.{u,v}.obj B₀.{u,v}) := projective_reg_forget
  letI : Projective (forgetG.{u,v}.obj Z₀.{u,v}) := projective_z_forget
  have sT := RelativeID.split_on_projective _ hT' projective_z_forget.{u,v}
  letI : Projective (forgetG.{u,v}.obj (toRep.{u,v}.obj (kernel hAug.{u,v}))) :=
    RelativeID.splitting_projective _ sT projective_reg_forget.{u,v}
  have sU := RelativeID.split_on_projective _ hU' (‹Projective (forgetG.{u,v}.obj (toRep.{u,v}.obj (kernel hAug.{u,v})))›)
  have hK := RelativeID.dual_step _ _ hU' sU 1 (dual_reg_id P hP) (dual_sum_id P hP)
  haveI : HasInjectiveDimensionLE (RelativeID.dual B₀.{u,v} (toRep.{u,v}.obj P)) 1 := dual_reg_id P hP
  have hm : HasInjectiveDimensionLE (RelativeID.dual B₀.{u,v} (toRep.{u,v}.obj P)) 2 :=
    hasInjectiveDimensionLT_of_ge _ 2 3 (by decide)
  exact RelativeID.dual_step _ _ hT' sT 2 hK hm

set_option maxHeartbeats 400000 in
set_option synthInstance.maxHeartbeats 40000 in
private theorem concrete_finite_id : FiniteInjectiveDimensionOfProjectives.{u,v} G.{u} := by
  refine ⟨4, fun P hP => ?_⟩
  let f : A₀.{u,v} ⟶ A₀.{u,v} := ConcreteCategory.ofHom (X := A₀.{u,v}) (Y := A₀.{u,v}) coneτ.{u,v}
  let g : A₀.{u,v} ⟶ trivialModule.{u,v} G.{u} :=
    ConcreteCategory.ofHom (X := A₀.{u,v}) (Y := trivialModule.{u,v} G.{u}) coneε'.{u,v}
  obtain ⟨w, e⟩ := exact_of_fun f g coneτ_exact
  have hm := (ModuleCat.mono_iff_injective f).mpr coneτ_inj
  have he := (ModuleCat.epi_iff_surjective g).mpr coneε'_surj
  have hS : (ShortComplex.mk f g w).ShortExact := { exact := e, mono_f := hm, epi_g := he }
  have hS' := hS.map_of_exact toRep.{u,v}
  have s := RelativeID.split_on_projective _ hS' projective_t_forget.{u,v}
  have h₀ := dual_Z_id P hP
  letI : HasInjectiveDimensionLE (RelativeID.dual T₀.{u,v} (toRep.{u,v}.obj P)) 4 :=
    RelativeID.dual_step _ _ hS' s 3 h₀ h₀
  letI : Module ℤ (T₀.{u,v}) := T₀.{u,v}.hV2
  have e₀ : RelativeID.dual T₀.{u,v} (toRep.{u,v}.obj P) ≅ toRep.{u,v}.obj P :=
    RelativeID.trivial_dual_iso _ _ (intLEquiv (AddEquiv.ulift : T₀.{u,v} ≃+ ℤ))
      (fun g x => trivial_of_smul g x)
  let E : Rep.{max u v} ℤ G.{u} ≌ ZGroupModule.{u,v} G.{u} := Rep.equivalenceModuleMonoidAlgebra
  haveI : HasInjectiveDimensionLE (toRep.{u,v}.obj P) 4 := hasInjectiveDimensionLT_of_iso e₀ 5
  haveI : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  haveI : HasInjectiveDimensionLT ((E.inverse ⋙ E.functor).obj P) 5 :=
    RelativeID.map_idim E.functor 4 (toRep.{u,v}.obj P) inferInstance
  exact hasInjectiveDimensionLT_of_iso (E.counitIso.app P) 5


end RelativeConcrete
end CounterGroup

open OMA.S_mo_295004

private theorem refute
    (h : ∀ (G : Type u) [Group G] (q k : ℕ), 0 < q →
      HasPeriodicCohomology.{u, v} G q k →
      FiniteInjectiveDimensionOfProjectives.{u, v} G →
      HasFiniteProjectiveDimensionExtension.{u, v} G q) : False := by
  obtain ⟨S, hs, hl, hr, ⟨e₁⟩, ⟨e₄⟩, ⟨n, hx⟩, hp⟩ :=
    h CounterGroup.G.{u} 2 3 (by decide) CounterGroup.concrete_periodic CounterGroup.concrete_finite_id
  haveI : Mono (S.map' 1 2) := (hs.exact' 0 1 2).mono_g (hl.eq_of_src _ 0)
  haveI : Epi (S.map' 3 4) := (hs.exact' 3 4 5).epi_f (hr.eq_of_tgt _ 0)
  let f := e₁.inv ≫ S.map' 1 2
  let d := S.map' 2 3
  let p := S.map' 3 4 ≫ e₄.hom
  let S₁ := S.sc' hs.toIsComplex 1 2 3
  let S₂ := S.sc' hs.toIsComplex 2 3 4
  have h₁ : S₁.Exact := hs.exact' 1 2 3
  have h₂ : S₂.Exact := hs.exact' 2 3 4
  have fd : f ≫ d = 0 := by
    dsimp [f, d]
    rw [Category.assoc, (hs.toIsComplex.zero' 1 2 3), comp_zero]
  have dp : d ≫ p = 0 := by
    dsimp [d, p]
    rw [← Category.assoc, (hs.toIsComplex.zero' 2 3 4), zero_comp]
  have hd : (ShortComplex.mk f d fd).Exact :=
    (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := S₁) (S₂ := ShortComplex.mk f d fd) e₁ (Iso.refl _) (Iso.refl _)
      (by simp [S₁, f]) (by simp [S₁, d]))).mp h₁
  have he : (ShortComplex.mk d p dp).Exact :=
    (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := S₂) (S₂ := ShortComplex.mk d p dp) (Iso.refl _) (Iso.refl _) e₄
      (by simp [S₂, d]) (by simp [S₂, p]))).mp h₂
  exact CounterGroup.no_concrete_splice f d p (by dsimp [f]; infer_instance)
    (by dsimp [p]; infer_instance) hd he n hx (hp 0 (by decide))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295004.main) := refute
