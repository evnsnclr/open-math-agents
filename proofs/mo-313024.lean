import OMAStatements.S_mo_313024

/-
Crux. For every universe u and every prime natural number p, let
F = ULift.{u} (ZMod p), k = AlgebraicClosure F, W = WittVector p k,
and A = ℤ localized at (p). The canonical map from A into W identifies A
with a subring B of W, and there exists a subring S of W containing B
such that S is henselian and the zeroth coefficient induces an isomorphism
from its residue field to k. The residue field extension over B is separable.
For every henselian local ring T in Type u, every ring map f : B →+* T,
and every field map r : k →+* ResidueField T with
residue T ∘ f = r ∘ ρ_B, there exists exactly one ring map g : S →+* T
with g restricted to B equal to f and residue T ∘ g = r ∘ ρ_S.
Here ρ_B and ρ_S are the local restrictions of the zeroth coefficient map.
-/

open IsLocalRing Polynomial OMA.S_mo_313024
open scoped nonZeroDivisors

noncomputable section

universe u v

private abbrev ZPrime (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

private instance primeZPrime (p : ℕ) [Fact p.Prime] : (ZPrime p).IsPrime := by
  apply Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero) |>.mpr
  exact Nat.prime_iff_prime_int.mp Fact.out

private abbrev Base₀ (p : ℕ) [Fact p.Prime] := Localization.AtPrime (ZPrime p)

private instance baseDVR₀ (p : ℕ) [Fact p.Prime] : IsDiscreteValuationRing (Base₀ p) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ
    (show ZPrime p ≠ ⊥ by
      exact Ideal.span_singleton_eq_bot.not.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    (Base₀ p)

private abbrev K (p : ℕ) [Fact p.Prime] : Type u := AlgebraicClosure (ULift.{u} (ZMod p))

private abbrev W (p : ℕ) [Fact p.Prime] : Type u := WittVector p (K.{u} p)

private def rho (p : ℕ) [Fact p.Prime] : W.{u} p →+* K.{u} p :=
  WittVector.constantCoeff

private instance rhoLocal (p : ℕ) [Fact p.Prime] : IsLocalHom (rho.{u} p) where
  map_nonunit x h := WittVector.isUnit_of_coeff_zero_ne_zero x (IsUnit.ne_zero h)

private theorem wMaximalIdeal (p : ℕ) [Fact p.Prime] :
    maximalIdeal (W.{u} p) = Ideal.span {(p : W.{u} p)} := by
  rw [← WittVector.ker_constantCoeff]
  exact (IsLocalRing.ker_eq_maximalIdeal (rho p) (WittVector.constantCoeff_surjective p)).symm

private instance wHenselian (p : ℕ) [Fact p.Prime] : HenselianLocalRing (W.{u} p) where
  is_henselian f hf a ha hd := by
    let I : Ideal (W p) := Ideal.span {(p : W p)}
    haveI : HenselianRing (W p) I := inferInstance
    rw [wMaximalIdeal p] at ha ⊢
    exact HenselianRing.is_henselian f hf a ha (hd.map (Ideal.Quotient.mk I))

private abbrev rhoSub {p : ℕ} [Fact p.Prime] (B : Subring (W.{u} p)) : B →+* K p :=
  (rho p).comp B.subtype

private theorem wPzero (p : ℕ) [Fact p.Prime] : rho.{u} p (p : W.{u} p) = 0 :=
  WittVector.coeff_p_zero p (K p)

private theorem subDVR {p : ℕ} [Fact p.Prime] (B : Subring (W.{u} p))
    [IsLocalHom (rhoSub B)] (hB : RingHom.ker (rhoSub B) = Ideal.span {(p : B)}) :
    IsDiscreteValuationRing B := by
  have hp : Irreducible (p : B) := by
    have hi := WittVector.irreducible (k := K.{u} p) p
    refine ⟨fun h ↦ hi.not_isUnit (h.map B.subtype), ?_⟩
    intro a b hab
    have hab' : (p : W p) = (a : W p) * (b : W p) :=
      congrArg B.subtype hab
    exact (hi.isUnit_or_isUnit hab').imp
      (fun h ↦ isUnit_of_map_unit (rhoSub B) _ (h.map (rho p)))
      (fun h ↦ isUnit_of_map_unit (rhoSub B) _ (h.map (rho p)))
  have saturate (n : ℕ) (x : W p) :
      (p : W p) ^ n * x ∈ B → x ∈ B := by
    induction n with
    | zero => simpa
    | succ n ih =>
      intro hx
      rw [pow_succ', mul_assoc] at hx
      let a : B := ⟨_, hx⟩
      have ha : a ∈ RingHom.ker (rhoSub B) := by
        change rho p ((p : W p) * ((p : W p) ^ n * x)) = 0
        simp [wPzero]
      rw [hB] at ha
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ha
      have hb' : (p : W p) * ((p : W p) ^ n * x) = (p : W p) * b :=
        congrArg B.subtype hb
      have he := mul_left_cancel₀ (WittVector.p_nonzero p (K p)) hb'
      exact ih (he ▸ b.property)
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨p, hp, ?_⟩
  intro x hx
  obtain ⟨n, y, hy, he⟩ := WittVector.exists_eq_pow_p_mul (x : W p)
    (fun h ↦ hx (Subtype.ext h))
  let z : B := ⟨y, saturate n y (he ▸ x.property)⟩
  have hz : IsUnit z := isUnit_of_map_unit (rhoSub B) _ (IsUnit.mk0 _ hy)
  obtain ⟨e, he'⟩ := hz
  refine ⟨n, e, ?_⟩
  rw [he']
  apply Subtype.ext
  exact he.symm

private def Compatible {p : ℕ} [Fact p.Prime] {B : Subring (W.{u} p)}
    {T : Type u} [CommRing T] [IsLocalRing T] (r : K p →+* ResidueField T)
    (f : B →+* T) : Prop :=
  (residue T).comp f = r.comp (rhoSub B)

private theorem compatibleRestrict {p : ℕ} [Fact p.Prime]
    {B D : Subring (W.{u} p)} (h : B ≤ D) {T : Type u} [CommRing T] [IsLocalRing T]
    {r : K p →+* ResidueField T} {f : D →+* T} (hf : Compatible r f) :
    Compatible r (f.comp (Subring.inclusion h)) := by
  exact congrArg (fun g : D →+* ResidueField T => g.comp (Subring.inclusion h)) hf


-- These subrings have unique compatible lifts from the base and have uniformizer p.
private structure Good {p : ℕ} [Fact p.Prime] (B₀ B : Subring (W.{u} p)) : Prop where
  le : B₀ ≤ B
  localHom : IsLocalHom (rhoSub B)
  uniformizer : RingHom.ker (rhoSub B) = Ideal.span {(p : B)}
  universal :
    ∀ (T : Type u) [CommRing T] [HenselianLocalRing T] (r : K p →+* ResidueField T)
      (f : B₀ →+* T), Compatible r f →
        ∃! g : B →+* T, g.comp (Subring.inclusion le) = f ∧ Compatible r g

private theorem goodBase {p : ℕ} [Fact p.Prime] (B₀ : Subring (W.{u} p))
    (hl : IsLocalHom (rhoSub B₀)) (hp : RingHom.ker (rhoSub B₀) = Ideal.span {(p : B₀)}) :
    Good B₀ B₀ := by
  refine ⟨le_rfl, hl, hp, ?_⟩
  intro T _ _ r f hf
  exact ⟨f, ⟨rfl, hf⟩, fun _ h ↦ h.1⟩

private theorem goodExtend {p : ℕ} [Fact p.Prime] {B₀ B D : Subring (W.{u} p)}
    (hB : Good B₀ B) (hBD : B ≤ D) (hl : IsLocalHom (rhoSub D))
    (hp : RingHom.ker (rhoSub D) = Ideal.span {(p : D)})
    (hExt : ∀ (T : Type u) [CommRing T] [HenselianLocalRing T] (r : K p →+* ResidueField T)
        (f : B →+* T), Compatible r f →
          ∃! g : D →+* T, g.comp (Subring.inclusion hBD) = f ∧ Compatible r g) :
    Good B₀ D := by
  refine ⟨hB.le.trans hBD, hl, hp, ?_⟩
  intro T _ _ r f hf
  obtain ⟨b, hb, hbUnique⟩ := hB.universal T r f hf
  obtain ⟨d, hd, hdUnique⟩ := hExt T r b hb.2
  have hcomp (g : D →+* T) :
      g.comp (Subring.inclusion (hB.le.trans hBD)) =
        (g.comp (Subring.inclusion hBD)).comp (Subring.inclusion hB.le) := rfl
  refine ⟨d, ⟨by rw [hcomp, hd.1, hb.1], hd.2⟩, ?_⟩
  intro g hg
  apply hdUnique
  exact ⟨hbUnique _ ⟨(hcomp g).symm.trans hg.1, compatibleRestrict hBD hg.2⟩, hg.2⟩

private theorem goodSup {p : ℕ} [Fact p.Prime] {B₀ : Subring (W.{u} p)}
    (c : Set (Subring (W.{u} p))) (hc : ∀ D ∈ c, Good B₀ D)
    (hdir : DirectedOn (· ≤ ·) c) (y : Subring (W.{u} p)) (hy : y ∈ c) :
    Good B₀ (sSup c) := by
  classical
  let S := sSup c
  have memS {x : W p} : x ∈ S ↔ ∃ D ∈ c, x ∈ D :=
    Subring.mem_sSup_of_directedOn ⟨y, hy⟩ hdir
  have hinc {D : Subring (W p)} (hD : D ∈ c) : D ≤ S := le_sSup hD
  let inc {D : Subring (W p)} (hD : D ∈ c) : D →+* S := Subring.inclusion (hinc hD)
  let h₀ : B₀ ≤ S := (hc y hy).le.trans (hinc hy)
  refine ⟨h₀, ?_, ?_, ?_⟩
  · constructor
    intro a ha
    obtain ⟨D, hD, hmem⟩ := memS.mp a.property
    let b : D := ⟨a, hmem⟩
    haveI : IsLocalHom (rhoSub D) := (hc D hD).localHom
    have hb := isUnit_of_map_unit (rhoSub D) b ha
    exact hb.map (inc hD)
  · apply le_antisymm
    · intro a ha
      obtain ⟨D, hD, hmem⟩ := memS.mp a.property
      let b : D := ⟨a, hmem⟩
      have hb : b ∈ RingHom.ker (rhoSub D) := ha
      rw [(hc D hD).uniformizer, Ideal.mem_span_singleton] at hb
      apply Ideal.mem_span_singleton.mpr
      change (p : S) ∣ inc hD b
      simpa only [map_natCast] using map_dvd (inc hD) hb
    · apply Ideal.span_le.mpr
      rintro _ rfl
      exact wPzero p
  · intro T _ _ r f hf
    have all {D : Subring (W p)} (hD : D ∈ c) :
        ∃! g : D →+* T, g.comp (Subring.inclusion (hc D hD).le) = f ∧ Compatible r g :=
      (hc D hD).universal T r f hf
    let φ {D : Subring (W p)} (hD : D ∈ c) : D →+* T := (all hD).exists.choose
    have φspec {D : Subring (W p)} (hD : D ∈ c) :
        (φ hD).comp (Subring.inclusion (hc D hD).le) = f ∧ Compatible r (φ hD) :=
      (all hD).exists.choose_spec
    have φuniq {D : Subring (W p)} (hD : D ∈ c) (g : D →+* T)
        (hg : g.comp (Subring.inclusion (hc D hD).le) = f ∧ Compatible r g) : g = φ hD :=
      (all hD).unique hg (φspec hD)
    have coh {D E : Subring (W p)} (hD : D ∈ c) (hE : E ∈ c) (hDE : D ≤ E) (a : D) :
        φ hE (Subring.inclusion hDE a) = φ hD a := by
      apply RingHom.congr_fun (φuniq hD ((φ hE).comp (Subring.inclusion hDE)) _)
      exact ⟨(φspec hE).1, compatibleRestrict hDE (φspec hE).2⟩
    -- Maps on two stages agree on their overlap by uniqueness on a common stage.
    let pick (a : S) : { D // D ∈ c ∧ (a : W p) ∈ D } :=
      ⟨(memS.mp a.property).choose, (memS.mp a.property).choose_spec⟩
    let F (a : S) : T := φ (pick a).property.1 ⟨a, (pick a).property.2⟩
    have Fstage {D : Subring (W p)} (hD : D ∈ c) (a : D) : F (inc hD a) = φ hD a := by
      let b := pick (inc hD a)
      obtain ⟨E, hE, hbE, hDE⟩ := hdir b.val b.property.1 D hD
      exact (coh b.property.1 hE hbE ⟨a, b.property.2⟩).symm.trans (coh hD hE hDE a)
    have pair (a b : S) : ∃ (D : Subring (W p)) (hD : D ∈ c) (a' b' : D),
        inc hD a' = a ∧ inc hD b' = b := by
      obtain ⟨D, hD, ha, hb⟩ := hdir (pick a).val (pick a).property.1 (pick b).val (pick b).property.1
      exact ⟨D, hD, ⟨a, ha (pick a).property.2⟩, ⟨b, hb (pick b).property.2⟩, rfl, rfl⟩
    let g : S →+* T :=
      { toFun := F
        map_one' := by simpa using Fstage hy 1
        map_zero' := by simpa using Fstage hy 0
        map_add' := by
          intro a b
          obtain ⟨D, hD, a', b', rfl, rfl⟩ := pair a b
          rw [← map_add, Fstage hD, Fstage hD, Fstage hD, map_add]
        map_mul' := by
          intro a b
          obtain ⟨D, hD, a', b', rfl, rfl⟩ := pair a b
          rw [← map_mul, Fstage hD, Fstage hD, Fstage hD, map_mul] }
    have restrict {D : Subring (W p)} (hD : D ∈ c) : g.comp (inc hD) = φ hD :=
      RingHom.ext (Fstage hD)
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · exact RingHom.ext (fun a ↦ (Fstage hy (Subring.inclusion (hc y hy).le a)).trans
        (RingHom.congr_fun (φspec hy).1 a))
    · apply RingHom.ext
      intro a
      let b := pick a
      let t : b.val := ⟨a, b.property.2⟩
      exact (congrArg (residue T) (Fstage b.property.1 t)).trans
        (RingHom.congr_fun (φspec b.property.1).2 t)
    · intro g' hg'
      apply RingHom.ext
      intro a
      let b := pick a
      let t : b.val := ⟨a, b.property.2⟩
      have he : g'.comp (inc b.property.1) = φ b.property.1 :=
        φuniq b.property.1 _ ⟨hg'.1, compatibleRestrict (hinc b.property.1) hg'.2⟩
      exact RingHom.congr_fun (he.trans (restrict b.property.1).symm) t

private theorem injectiveOfUniformizer {p : ℕ} [Fact p.Prime]
    {L : Type*} [CommRing L] [IsLocalRing L] [IsNoetherianRing L]
    (e : L →+* W.{u} p)
    (hker : RingHom.ker ((rho p).comp e) = maximalIdeal L)
    (hm : maximalIdeal L = Ideal.span {(p : L)}) : Function.Injective e := by
  apply (RingHom.injective_iff_ker_eq_bot e).mpr
  apply le_antisymm _ bot_le
  intro a ha
  change e a = 0 at ha
  -- Cancellation of p makes any kernel element divisible by every power of p.
  have haus : IsHausdorff (maximalIdeal L) L := inferInstance
  apply haus.haus'
  intro n
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, hm, Ideal.span_singleton_pow]
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    have ha' : a ∈ maximalIdeal L := by
      rw [← hker]
      change rho p (e a) = 0
      simp [ha]
    rw [hm] at ha'
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha'
    have hb : e b = 0 := by
      rw [map_mul, map_natCast] at ha
      exact (mul_eq_zero.mp ha).resolve_left (WittVector.p_nonzero p (K p))
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (ih hb)
    exact Ideal.mem_span_singleton.mpr ⟨c, by rw [hc, pow_succ']; ring⟩

private theorem rangeData {p : ℕ} [Fact p.Prime]
    {L : Type*} [CommRing L] [IsLocalRing L] (e : L →+* W.{u} p)
    (heInj : Function.Injective e)
    (hker : RingHom.ker ((rho p).comp e) = maximalIdeal L)
    (hm : maximalIdeal L = Ideal.span {(p : L)}) :
    IsLocalHom (rhoSub e.range) ∧
      RingHom.ker (rhoSub e.range) = Ideal.span {(p : e.range)} := by
  let D := e.range
  let E : L ≃+* D := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h ↦ heInj (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  have Eapply (a : L) : (E a : W p) = e a := rfl
  have hlocal : IsLocalHom (rhoSub D) := by
    constructor
    intro a ha
    let b := E.symm a
    have hb : b ∉ maximalIdeal L := by
      rw [← hker]
      intro h
      change rho p (e b) = 0 at h
      have heb : e b = (a : W p) := (Eapply b).symm.trans (congrArg Subtype.val (E.apply_symm_apply a))
      apply ha.ne_zero
      change rho p (a : W p) = 0
      rwa [← heb]
    have hh := (IsLocalRing.notMem_maximalIdeal.mp hb).map E
    simpa [b] using hh
  have hD : RingHom.ker (rhoSub D) = Ideal.span {(p : D)} := by
    ext a
    let b := E.symm a
    have heb : e b = (a : W p) := (Eapply b).symm.trans (congrArg Subtype.val (E.apply_symm_apply a))
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change rho p (a : W p) = 0 ↔ _
    rw [← heb, ← show (rho p).comp e b = rho p (e b) from rfl, ← RingHom.mem_ker,
      hker, hm, Ideal.mem_span_singleton]
    constructor
    · intro h
      simpa [b] using map_dvd E h
    · intro h
      simpa [b] using map_dvd E.symm h
  exact ⟨hlocal, hD⟩

private theorem baseStage (p : ℕ) [Fact p.Prime] :
    ∃ (B : Subring (W.{u} p)), Nonempty (Base₀ p ≃+* B) ∧
      IsLocalHom (rhoSub B) ∧ RingHom.ker (rhoSub B) = Ideal.span {(p : B)} := by
  let j : ℤ →+* W.{u} p := Int.castRingHom _
  let c : ℤ →+* ZMod p := Int.castRingHom _
  let i : ZMod p →+* K.{u} p := (algebraMap _ _).comp ULift.ringEquiv.symm.toRingHom
  have hi : Function.Injective i :=
    (algebraMap (ULift.{u} (ZMod p)) (K p)).injective.comp ULift.ringEquiv.symm.injective
  have hker0 : RingHom.ker ((rho p).comp j) = ZPrime p := by
    rw [show (rho p).comp j = i.comp c from Subsingleton.elim _ _]
    ext a
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff _ hi, Ideal.mem_span_singleton]
    exact ZMod.intCast_zmod_eq_zero_iff_dvd a p
  have units (a : (ZPrime p).primeCompl) : IsUnit (j a) := by
    apply isUnit_of_map_unit (rho p)
    apply IsUnit.mk0
    intro h
    apply a.property
    exact (SetLike.ext_iff.mp hker0 (a : ℤ)).mp h
  let e : Base₀ p →+* W.{u} p := IsLocalization.lift units
  have he : e.comp (algebraMap ℤ (Base₀ p)) = j := IsLocalization.lift_comp units
  have hker : RingHom.ker ((rho p).comp e) = maximalIdeal (Base₀ p) := by
    apply Localization.AtPrime.eq_maximalIdeal_iff_under_eq.mp
    rw [Ideal.under, RingHom.comap_ker, RingHom.comp_assoc, he, hker0]
  have hm : maximalIdeal (Base₀ p) = Ideal.span {(p : Base₀ p)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := ZPrime p)]
    simp only [ZPrime, Ideal.map_span, Set.image_singleton, map_natCast]
  have heInj := injectiveOfUniformizer e hker hm
  let E : Base₀ p ≃+* e.range := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h ↦ heInj (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  exact ⟨e.range, ⟨E⟩, rangeData e heInj hker hm⟩

private theorem rootStep {p : ℕ} [Fact p.Prime] (B : Subring (W.{u} p))
    [IsLocalHom (rhoSub B)] (hB : RingHom.ker (rhoSub B) = Ideal.span {(p : B)})
    (f : B[X]) (hf : f.Monic) (x : W p) (hx : f.eval₂ B.subtype x = 0)
    (hd : rho p (f.derivative.eval₂ B.subtype x) ≠ 0) :
    ∃ (D : Subring (W p)) (hBD : B ≤ D), x ∈ D ∧ IsLocalHom (rhoSub D) ∧
      RingHom.ker (rhoSub D) = Ideal.span {(p : D)} ∧
      ∀ (T : Type u) [CommRing T] [HenselianLocalRing T] (r : K p →+* ResidueField T)
        (b : B →+* T), Compatible r b →
          ∃! g : D →+* T, g.comp (Subring.inclusion hBD) = b ∧ Compatible r g := by
  letI : IsDiscreteValuationRing B := subDVR B hB
  let j : AdjoinRoot f →+* W p := AdjoinRoot.lift B.subtype x hx
  let P := RingHom.ker ((rho p).comp j)
  letI : P.IsPrime := RingHom.ker_isPrime _
  let L := Localization.AtPrime P
  let i : AdjoinRoot f →+* L := algebraMap _ _
  have unitsC (y : P.primeCompl) : IsUnit (j y) :=
    isUnit_of_map_unit (rho p) _ (IsUnit.mk0 _ y.property)
  let e : L →+* W p := IsLocalization.lift unitsC
  have he : e.comp i = j := IsLocalization.lift_comp unitsC
  have hjroot : j (AdjoinRoot.root f) = x := AdjoinRoot.lift_root ..
  have hjbase (a : B) : j (AdjoinRoot.of f a) = a := AdjoinRoot.lift_of hx
  have hker : RingHom.ker ((rho p).comp e) = maximalIdeal L := by
    have hcomap : Ideal.comap i (RingHom.ker ((rho p).comp e)) = P := by
      rw [RingHom.comap_ker, RingHom.comp_assoc, he]
    exact (Localization.AtPrime.eq_maximalIdeal_iff_under_eq (I := P)).mp hcomap
  have hm : maximalIdeal L = Ideal.span {(p : L)} := by
    letI : IsLocalRing B := (rhoSub B).domain_isLocalRing
    let σ := residue B
    let τ := ResidueField.lift (rhoSub B)
    letI : Algebra (ResidueField B) (K p) := τ.toAlgebra
    let a := rho p x
    have hτ : (algebraMap (ResidueField B) (K p)).comp σ = rhoSub B :=
      ResidueField.lift_comp_residue (rhoSub B)
    have ev (g : B[X]) : aeval a (g.map σ) = rho p (g.eval₂ B.subtype x) := by
      rw [aeval_def, eval₂_map, hom_eval₂, hτ]
    have Mzero : aeval a (minpoly (ResidueField B) a) = 0 := minpoly.aeval _ _
    obtain ⟨m, hmapm⟩ := Polynomial.map_surjective σ residue_surjective (minpoly (ResidueField B) a)
    have hfm : minpoly (ResidueField B) a ∣ f.map σ := by
      apply minpoly.dvd
      rw [ev, hx, map_zero]
    obtain ⟨qbar, hqbar⟩ := hfm
    obtain ⟨q, hmapq⟩ := Polynomial.map_surjective σ residue_surjective qbar
    have hmapf : f.map σ = (m * q).map σ := by rw [Polynomial.map_mul, hmapm, hmapq, hqbar]
    have hq : rho p (q.eval₂ B.subtype x) ≠ 0 := by
      intro h
      apply hd
      rw [← ev, ← derivative_map, hmapf, Polynomial.map_mul, derivative_mul,
        map_add, map_mul, map_mul, ev, h, mul_zero, hmapm, Mzero, zero_mul, add_zero]
    have hqP : AdjoinRoot.mk f q ∉ P := by
      change rho p (j (AdjoinRoot.mk f q)) ≠ 0
      rwa [AdjoinRoot.lift_mk]
    let J : Ideal L := Ideal.span {(p : L)}
    let Q : B[X] →+* L ⧸ J := (Ideal.Quotient.mk J).comp (i.comp (AdjoinRoot.mk f))
    have hQp : Q (C (p : B)) = 0 := by
      change Ideal.Quotient.mk J (i (AdjoinRoot.mk f (C (p : B)))) = 0
      rw [AdjoinRoot.mk_C]
      change Ideal.Quotient.mk J (i (p : AdjoinRoot f)) = 0
      rw [map_natCast]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    have hQf : Q f = 0 := by
      change Ideal.Quotient.mk J (i (AdjoinRoot.mk f f)) = 0
      rw [AdjoinRoot.mk_self, map_zero, map_zero]
    have hQ {g : B[X]} (hg : g.map σ = 0) : Q g = 0 := by
      have h : C (p : B) ∣ g := by
        rw [C_dvd_iff_dvd_coeff]
        intro n
        apply Ideal.mem_span_singleton.mp
        rw [← hB]
        change rhoSub B (g.coeff n) = 0
        rw [← ResidueField.lift_residue_apply (rhoSub B)]
        have hh := congrArg (fun q : (ResidueField B)[X] => q.coeff n) hg
        rw [coeff_map, coeff_zero] at hh
        rw [hh, map_zero]
      obtain ⟨g', rfl⟩ := h
      rw [map_mul, hQp, zero_mul]
    have hQm : Q m = 0 := by
      have hzero : Q (f - m * q) = 0 := hQ (by rw [Polynomial.map_sub, hmapf, sub_self])
      have hu : IsUnit (Q q) :=
        (IsLocalization.map_units L (⟨AdjoinRoot.mk f q, hqP⟩ : P.primeCompl)).map (Ideal.Quotient.mk J)
      rw [map_sub, hQf, map_mul, zero_sub, neg_eq_zero] at hzero
      exact hu.mul_left_inj.mp (by simpa only [zero_mul] using hzero)
    apply le_antisymm
    · rw [← Localization.AtPrime.map_eq_maximalIdeal (I := P), Ideal.map_le_iff_le_comap]
      intro z hz
      obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective (g := f) z
      have hg : aeval a (g.map σ) = 0 := by
        change rho p (j (AdjoinRoot.mk f g)) = 0 at hz
        rw [ev]
        simpa only [j, AdjoinRoot.lift_mk] using hz
      obtain ⟨rbar, hrbar⟩ := minpoly.dvd _ _ hg
      obtain ⟨r, hmapr⟩ := Polynomial.map_surjective σ residue_surjective rbar
      have hgr : Q (g - m * r) = 0 := hQ (by
        rw [Polynomial.map_sub, Polynomial.map_mul, hrbar, hmapm, hmapr, sub_self])
      rw [map_sub, map_mul, hQm, zero_mul, sub_zero] at hgr
      change i (AdjoinRoot.mk f g) ∈ J
      exact Ideal.Quotient.eq_zero_iff_mem.mp hgr
    · apply Ideal.span_le.mpr
      rintro _ rfl
      rw [← hker]
      change rho p (e (p : L)) = 0
      rw [map_natCast, wPzero]
  have heInj := injectiveOfUniformizer e hker hm
  let D := e.range
  let E : L ≃+* D := RingEquiv.ofBijective e.rangeRestrict
    ⟨fun _ _ h ↦ heInj (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  have hBD : B ≤ D := by
    intro a ha
    exact ⟨i (AdjoinRoot.of f ⟨a, ha⟩), (RingHom.congr_fun he _).trans (hjbase _)⟩
  have hxD : x ∈ D := ⟨i (AdjoinRoot.root f), (RingHom.congr_fun he _).trans hjroot⟩
  obtain ⟨hlocal, hD⟩ := rangeData e heInj hker hm
  refine ⟨D, hBD, hxD, hlocal, hD, ?_⟩
  intro T _ _ r b hb
  let a := r (rho p x)
  have ev (g : B[X]) :
      (g.map b).eval₂ (residue T) a = r (rho p (g.eval₂ B.subtype x)) := by
    rw [eval₂_map, hom_eval₂, hom_eval₂]
    exact congrArg (fun q : B →+* ResidueField T => g.eval₂ q a) hb
  have hroot : (f.map b).eval₂ (residue T) a = 0 := by rw [ev, hx, map_zero, map_zero]
  have hsimple : (f.map b).derivative.eval₂ (residue T) a ≠ 0 := by
    rw [derivative_map, ev]
    exact fun h ↦ hd (r.injective (h.trans r.map_zero.symm))
  have hH := (HenselianLocalRing.TFAE T).out 0 2 |>.mp (inferInstance : HenselianLocalRing T)
  obtain ⟨t, ht, hta⟩ := hH (residue T) residue_surjective (f.map b) (hf.map b) a hroot hsimple
  have htf : f.eval₂ b t = 0 := by
    simpa [IsRoot.def, eval_map] using ht
  let jT : AdjoinRoot f →+* T := AdjoinRoot.lift b t htf
  have hRed : (residue T).comp jT = r.comp ((rho p).comp j) := by
    apply RingHom.ext
    intro z
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective (g := f) z
    change residue T (jT (AdjoinRoot.mk f g)) = r (rho p (j (AdjoinRoot.mk f g)))
    rw [show jT (AdjoinRoot.mk f g) = g.eval₂ b t from AdjoinRoot.lift_mk ..,
      show j (AdjoinRoot.mk f g) = g.eval₂ B.subtype x from AdjoinRoot.lift_mk ..,
      hom_eval₂, hta]
    exact congrArg (fun q : B →+* ResidueField T => g.eval₂ q a) hb |>.trans
      (by rw [hom_eval₂, hom_eval₂])
  have unitsT (y : P.primeCompl) : IsUnit (jT y) := by
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [show residue T (jT y) = r (((rho p).comp j) y) from RingHom.congr_fun hRed y]
    exact fun h ↦ y.property (r.injective (h.trans r.map_zero.symm))
  let eT : L →+* T := IsLocalization.lift unitsT
  have heT : eT.comp i = jT := IsLocalization.lift_comp unitsT
  have hComm : (residue T).comp eT = r.comp ((rho p).comp e) := by
    apply IsLocalization.ringHom_ext P.primeCompl
    change (residue T).comp (eT.comp i) = r.comp ((rho p).comp (e.comp i))
    rw [heT, he, hRed]
  let g : D →+* T := eT.comp E.symm.toRingHom
  have hEbase (z : B) : E (i (AdjoinRoot.of f z)) = Subring.inclusion hBD z :=
    Subtype.ext ((RingHom.congr_fun he _).trans (hjbase z))
  have hEy : E (i (AdjoinRoot.root f)) = (⟨x, hxD⟩ : D) :=
    Subtype.ext ((RingHom.congr_fun he _).trans hjroot)
  refine ⟨g, ⟨?_, ?_⟩, ?_⟩
  · apply RingHom.ext
    intro z
    change eT (E.symm (Subring.inclusion hBD z)) = b z
    rw [← hEbase, RingEquiv.symm_apply_apply]
    exact (RingHom.congr_fun heT _).trans (AdjoinRoot.lift_of htf)
  · apply RingHom.ext
    intro z
    have h : e (E.symm z) = z := congrArg Subtype.val (E.apply_symm_apply z)
    refine (RingHom.congr_fun hComm (E.symm z)).trans ?_
    change r (rho p (e (E.symm z))) = r (rho p (z : W p))
    rw [h]
  · intro g' hg'
    have hcoeff : g'.comp (Subring.inclusion hBD) = b := hg'.1
    let s : D := ⟨x, hxD⟩
    have hpoly (q : B[X]) :
        E (i (AdjoinRoot.mk f q)) = q.eval₂ (Subring.inclusion hBD) s := by
      have hpolyHom : (E.toRingHom.comp i).comp (AdjoinRoot.mk f) =
          Polynomial.eval₂RingHom (Subring.inclusion hBD) s := by
        apply Polynomial.ringHom_ext
        · intro z
          change E (i (AdjoinRoot.mk f (C z))) = (C z).eval₂ (Subring.inclusion hBD) s
          rw [AdjoinRoot.mk_C, eval₂_C]
          exact hEbase z
        · change E (i (AdjoinRoot.mk f X)) = X.eval₂ (Subring.inclusion hBD) s
          rw [AdjoinRoot.mk_X, eval₂_X]
          exact hEy
      exact RingHom.congr_fun hpolyHom q
    have ht' : (f.map b).eval (g' s) = 0 := by
      rw [eval_map, ← hcoeff, ← hom_eval₂, ← hpoly, AdjoinRoot.mk_self]
      simp
    have hr' : residue T (g' s) = a := RingHom.congr_fun hg'.2 s
    have hdiff : ¬ IsUnit (g' s - t) := by
      rw [← residue_ne_zero_iff_isUnit, map_sub, hr', hta, sub_self]
      simp
    have htunit : IsUnit ((f.map b).derivative.eval (g' s)) := by
      apply (residue_ne_zero_iff_isUnit _).mp
      rwa [← eval₂_at_apply, hr']
    have hs : g' s = t :=
      IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub ht' ht hdiff htunit
    have heq : g'.comp E.toRingHom = eT := by
      apply IsLocalization.ringHom_ext P.primeCompl
      rw [heT]
      apply RingHom.ext
      intro z
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective (g := f) z
      change g' (E (i (AdjoinRoot.mk f q))) = jT (AdjoinRoot.mk f q)
      rw [hpoly, hom_eval₂, hcoeff, hs, AdjoinRoot.lift_mk]
    apply RingHom.ext
    intro z
    have heq' := RingHom.congr_fun heq (E.symm z)
    simpa [g] using heq'

private theorem residueSeparable {p : ℕ} [Fact p.Prime]
    {B : Subring (W.{u} p)} [IsLocalRing B] [IsLocalHom (rhoSub B)] :
    letI : Algebra (ResidueField B) (K p) := (ResidueField.lift (rhoSub B)).toAlgebra
    Algebra.IsSeparable (ResidueField B) (K p) := by
  let F := ULift.{u} (ZMod p)
  let τ := ResidueField.lift (rhoSub B)
  letI : Algebra (ResidueField B) (K p) := τ.toAlgebra
  letI : CharP (ResidueField B) p := (τ.charP_iff_charP p).mpr inferInstance
  let e : ZMod p ≃+* F := ULift.ringEquiv.symm
  let c : F →+* ResidueField B := (ZMod.castHom (dvd_refl p) _).comp e.symm.toRingHom
  letI : Algebra F (ResidueField B) := c.toAlgebra
  have ht : τ.comp c = algebraMap F (K p) := by
    apply RingHom.ext
    intro x
    obtain ⟨z, rfl⟩ := e.surjective x
    exact RingHom.congr_fun (RingHom.ext_zmod ((τ.comp c).comp e.toRingHom)
      ((algebraMap F (K p)).comp e.toRingHom)) z
  have htower : IsScalarTower F (ResidueField B) (K p) := IsScalarTower.of_algebraMap_eq' ht.symm
  have hsep : Algebra.IsSeparable F (K p) := inferInstanceAs
    (Algebra.IsSeparable F (AlgebraicClosure F))
  exact @Algebra.isSeparable_tower_top_of_isSeparable F (ResidueField B) _
    (K p) _ _ _ _ _ htower hsep

private theorem maximalStage {p : ℕ} [Fact p.Prime] {B₀ : Subring (W.{u} p)}
    (h₀ : Good B₀ B₀) :
    ∃ S : Subring (W.{u} p), Good B₀ S ∧
      ∀ (f : S[X]), f.Monic → ∀ a : K p,
        f.eval₂ (rhoSub S) a = 0 → f.derivative.eval₂ (rhoSub S) a ≠ 0 →
        ∃ x : S, f.IsRoot x ∧ rhoSub S x = a := by
  -- A maximal stage contains the simple roots furnished by the ambient Witt ring.
  obtain ⟨S, -, hS⟩ := zorn_le_nonempty₀ {D | Good B₀ D}
    (fun c hc hch y hy ↦ ⟨sSup c, goodSup c (fun D hD ↦ hc hD) hch.directedOn y hy,
      fun D hD ↦ le_sSup hD⟩) B₀ h₀
  have hs : Good B₀ S := hS.1
  letI : IsLocalHom (rhoSub S) := hs.localHom
  refine ⟨S, hs, ?_⟩
  intro f hf a haz had
  have hw := (HenselianLocalRing.TFAE (W p)).out 0 2 |>.mp (wHenselian p)
  have hz : (f.map S.subtype).eval₂ (rho p) a = 0 := by rw [eval₂_map]; exact haz
  have hd : (f.map S.subtype).derivative.eval₂ (rho p) a ≠ 0 := by
    rw [derivative_map, eval₂_map]
    exact had
  obtain ⟨x, hx, ha⟩ := hw (rho p) (WittVector.constantCoeff_surjective p)
    (f.map S.subtype) (hf.map _) a hz hd
  have hx' : f.eval₂ S.subtype x = 0 := by simpa only [IsRoot.def, eval_map] using hx
  have hd' : rho p (f.derivative.eval₂ S.subtype x) ≠ 0 := by
    rw [hom_eval₂, ha]
    exact had
  obtain ⟨D, hSD, hxD, hl, hp, hU⟩ := rootStep S hs.uniformizer f hf x hx' hd'
  have hDS : D ≤ S := hS.2 (goodExtend hs hSD hl hp hU) hSD
  refine ⟨⟨x, hDS hxD⟩, ?_, ha⟩
  change f.eval (⟨x, hDS hxD⟩ : S) = 0
  apply S.subtype_injective
  rw [← eval₂_at_apply, map_zero]
  exact hx'

private theorem strictStage {p : ℕ} [Fact p.Prime] {B : Subring (W.{u} p)}
    (hl : IsLocalHom (rhoSub B)) (hp : RingHom.ker (rhoSub B) = Ideal.span {(p : B)}) :
    letI : IsLocalHom (rhoSub B) := hl
    letI : IsLocalRing B := (rhoSub B).domain_isLocalRing
    ∃ (S : Subring (W.{u} p)) (_ : IsLocalRing S)
      (i : B →+* S) (_ : IsLocalHom i),
      IsStrictHenselization i ∧ Function.Surjective (rhoSub S) := by
  letI : IsLocalHom (rhoSub B) := hl
  letI : IsLocalRing B := (rhoSub B).domain_isLocalRing
  obtain ⟨S, hS, liftRoot⟩ := maximalStage (goodBase B hl hp)
  letI : IsLocalHom (rhoSub S) := hS.localHom
  letI : IsLocalRing S := (rhoSub S).domain_isLocalRing
  let i := Subring.inclusion hS.le
  letI : IsLocalHom ((rhoSub S).comp i) := hl
  letI : IsLocalHom i := isLocalHom_of_comp i (rhoSub S)
  let τ := ResidueField.lift (rhoSub B)
  letI : Algebra (ResidueField B) (K p) := τ.toAlgebra
  haveI : Algebra.IsSeparable (ResidueField B) (K p) := residueSeparable
  have hs : Function.Surjective (rhoSub S) := by
    intro a
    let m := minpoly (ResidueField B) a
    have hm : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral a)
    let q := m.map (ResidueField.map i)
    obtain ⟨f, hfq, -, hf⟩ := lifts_and_natDegree_eq_and_monic
      (⟨_, Polynomial.map_surjective (residue S) residue_surjective q |>.choose_spec⟩ : q ∈ lifts (residue S))
      (hm.map _)
    have hcomp : (ResidueField.lift (rhoSub S)).comp (ResidueField.map i) = τ := by
      ext z
      obtain ⟨b, rfl⟩ := residue_surjective z
      rfl
    have hfmap : f.map (rhoSub S) = m.map τ := by
      rw [← ResidueField.lift_comp_residue (rhoSub S), ← Polynomial.map_map, hfq]
      exact (Polynomial.map_map _ _ _).trans (congrArg (m.map ·) hcomp)
    have hz : f.eval₂ (rhoSub S) a = 0 := by
      rw [← eval_map, hfmap, eval_map]
      exact minpoly.aeval _ _
    have hd : f.derivative.eval₂ (rhoSub S) a ≠ 0 := by
      rw [← eval_map, ← derivative_map, hfmap, derivative_map, eval_map]
      exact (Algebra.IsSeparable.isSeparable (ResidueField B) a).aeval_derivative_ne_zero
        (minpoly.aeval _ _)
    obtain ⟨x, -, hx⟩ := liftRoot f hf a hz hd
    exact ⟨x, hx⟩
  have hH : HenselianLocalRing S := by
    constructor
    intro f hf a hz hd
    rw [← ker_eq_maximalIdeal (rhoSub S) hs, RingHom.mem_ker, ← eval₂_at_apply] at hz
    have hd' : f.derivative.eval₂ (rhoSub S) (rhoSub S a) ≠ 0 := by
      rw [eval₂_at_apply]
      exact (hd.map (rhoSub S)).ne_zero
    obtain ⟨x, hx, hxa⟩ := liftRoot f hf (rhoSub S a) hz hd'
    refine ⟨x, hx, ?_⟩
    rw [← ker_eq_maximalIdeal (rhoSub S) hs, RingHom.mem_ker, map_sub, hxa, sub_self]
  let e : ResidueField S ≃+* K p := RingEquiv.ofBijective (ResidueField.lift (rhoSub S))
    ⟨(ResidueField.lift (rhoSub S)).injective, fun a ↦
      let ⟨x, hx⟩ := hs a
      ⟨residue S x, hx⟩⟩
  have he (x : S) : e (residue S x) = rhoSub S x := rfl
  refine ⟨S, inferInstance, i, inferInstance, ?_, hs⟩
  unfold IsStrictHenselization
  letI : Algebra (ResidueField B) (ResidueField S) := (ResidueField.map i).toAlgebra
  letI : IsAlgClosed (ResidueField S) := IsAlgClosed.of_ringEquiv (K p) _ e.symm
  let eA : ResidueField S →ₐ[ResidueField B] K p :=
    { e.toRingHom with
      commutes' := fun z ↦ by
        obtain ⟨x, rfl⟩ := residue_surjective z
        rfl }
  refine ⟨hH, inferInstance, Algebra.IsSeparable.of_algHom _ _ eA, ?_⟩
  intro T _ _ f _ r hr
  let r' := r.comp e.symm.toRingHom
  have he' (x : S) : r' (rhoSub S x) = r (residue S x) := by
    rw [← he]
    exact congrArg r (e.symm_apply_apply _)
  have hf : Compatible r' f := by
    apply RingHom.ext
    intro b
    exact (RingHom.congr_fun hr (residue B b)).symm.trans (he' (i b)).symm
  obtain ⟨g, hg, hgUnique⟩ := hS.universal T r' f hf
  have hgl : IsLocalHom g := by
    constructor
    intro x hx
    apply isUnit_of_map_unit (rhoSub S)
    apply IsUnit.mk0
    intro hz
    have hx' := RingHom.congr_fun hg.2 x
    have hh : residue T (g x) = 0 := by
      rw [show residue T (g x) = r' (rhoSub S x) from hx', hz, map_zero]
    exact ((residue_ne_zero_iff_isUnit _).mpr hx) hh
  have hgr : ResidueField.map g = r := by
    ext z
    obtain ⟨x, rfl⟩ := residue_surjective z
    exact (RingHom.congr_fun hg.2 x).trans (he' x)
  refine ⟨g, ⟨hgl, hg.1, hgr⟩, ?_⟩
  rintro g' ⟨hgl', hcomp, hres⟩
  refine hgUnique g' ⟨hcomp, ?_⟩
  apply RingHom.ext
  intro x
  exact (RingHom.congr_fun hres (residue S x)).trans (he' x).symm

private theorem monicCyclo (R : Type*) [CommRing R] [Nontrivial R] :
    ((X : R[X]) ^ 2 + X + 1).Monic := by
  rw [add_assoc]
  apply monic_X_pow_add
  apply lt_of_le_of_lt (degree_add_le _ _)
  simp

private theorem existsTwoRoot [Fact (Nat.Prime 2)] (S : Subring (W.{u} 2)) [IsLocalRing S]
    [HenselianLocalRing S] (hs : Function.Surjective ((rho 2).comp S.subtype)) :
    ∃ x : FractionRing S, x ^ 2 + x + 1 = 0 := by
  let f : S[X] := X ^ 2 + X + 1
  let σ := (rho 2).comp S.subtype
  have hf : f.Monic := monicCyclo S
  have hdeg : (f.map σ).degree ≠ 0 := by
    simp only [f, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_one, add_assoc]
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    · decide
    · rw [degree_X_pow]
      apply lt_of_le_of_lt (degree_add_le _ _)
      simp
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hdeg
  have hzero : f.eval₂ σ a = 0 := by
    simpa only [IsRoot.def, eval_map] using ha
  have hderiv : f.derivative.eval₂ σ a ≠ 0 := by
    have h2 : (2 : K 2) = 0 := CharP.cast_eq_zero _ 2
    have h2' : σ (2 : S) = 0 := by simpa only [map_ofNat] using h2
    simp [f, derivative_pow, h2']
  have hH := (HenselianLocalRing.TFAE S).out 0 2 |>.mp (inferInstance : HenselianLocalRing S)
  obtain ⟨b, hb, -⟩ := hH σ hs f hf a hzero hderiv
  refine ⟨algebraMap S _ b, ?_⟩
  have hb' : b ^ 2 + b + 1 = 0 := by simpa [f, IsRoot.def] using hb
  simpa only [map_add, map_pow, map_one, map_zero] using congrArg (algebraMap S (FractionRing S)) hb'

private theorem noThreeRoot [Fact (Nat.Prime 3)] (S : Subring (W.{u} 3)) :
    ¬ ∃ x : FractionRing S, x ^ 2 + x + 1 = 0 := by
  rintro ⟨x, hx⟩
  let g : S →+* FractionRing (W 3) := (algebraMap _ _).comp S.subtype
  have hg : Function.Injective g :=
    (IsFractionRing.injective (W 3) _).comp S.subtype_injective
  let G : FractionRing S →+* FractionRing (W 3) := IsFractionRing.lift (g := g) hg
  have hx' : G x ^ 2 + G x + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg G hx
  have hint : IsIntegral (W 3) (G x) := by
    refine ⟨X ^ 2 + X + 1, monicCyclo _, ?_⟩
    simpa using hx'
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have H : y ^ 2 + y + 1 = 0 := by
    apply IsFractionRing.injective (W 3) (FractionRing (W 3))
    simpa [hy] using hx'
  -- The only possible residue is 1, but substituting 1 + 3z forces 1 = 0 modulo 3.
  have h3 : (3 : K.{u} 3) = 0 := CharP.cast_eq_zero _ 3
  have Hred : (rho 3 y) ^ 2 + rho 3 y + 1 = 0 := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg (rho 3) H
  have hy₁ : rho 3 y = 1 := by
    by_contra h
    apply pow_ne_zero 2 (sub_ne_zero.mpr h)
    linear_combination Hred - (rho 3 y) * h3
  have hm : y - 1 ∈ Ideal.span {(3 : W 3)} := by
    change y - 1 ∈ Ideal.span {((3 : ℕ) : W.{u} 3)}
    rw [← WittVector.ker_constantCoeff (p := 3) (k := K.{u} 3)]
    change rho 3 (y - 1) = 0
    simp [hy₁]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp hm
  have hyz : y = 3 * z + 1 := by linear_combination hz
  have hh : (3 : W 3) * (3 * (z ^ 2 + z) + 1) = 0 := by
    rw [hyz] at H
    linear_combination H
  have hh' := (mul_eq_zero.mp hh).resolve_left (WittVector.p_nonzero 3 (K 3))
  have hcon := congrArg (rho 3) hh'
  have h : rho 3 (3 : W.{u} 3) = 0 := WittVector.coeff_p_zero 3 (K.{u} 3)
  rw [map_add, map_mul, h, zero_mul, zero_add, map_one, map_zero] at hcon
  exact one_ne_zero hcon

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_313024.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨B, ⟨eB⟩, hlB, hpB⟩ := baseStage 2
  obtain ⟨C, ⟨eC⟩, hlC, hpC⟩ := baseStage 3
  letI : IsLocalHom (rhoSub B) := hlB
  letI : IsLocalHom (rhoSub C) := hlC
  letI : IsDiscreteValuationRing B := subDVR B hpB
  letI : IsDiscreteValuationRing C := subDVR C hpC
  obtain ⟨S, _, i, _, hSi, hs⟩ := strictStage hlB hpB
  obtain ⟨T, _, j, _, hTj, -⟩ := strictStage hlC hpC
  let e₂ : FractionRing B ≃+* FractionRing ℤ :=
    IsFractionRing.ringEquivOfRingEquiv eB.symm
  let e₃ : FractionRing ℤ ≃+* FractionRing C :=
    IsFractionRing.ringEquivOfRingEquiv eC
  let e := e₂.trans e₃
  obtain ⟨g⟩ := h B S C T i j hSi hTj ⟨e⟩
  haveI : HenselianLocalRing S := by
    unfold IsStrictHenselization at hSi
    exact hSi.1
  obtain ⟨x, hx⟩ := existsTwoRoot S hs
  exact noThreeRoot T ⟨g x, by simpa only [map_add, map_pow, map_one, map_zero] using congrArg g hx⟩
