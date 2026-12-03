import OMAStatements.S_mo_125213

/-
Crux (coefficient-prime witness selection).
For every group Q, ring A, unit grading D of A by Q with left Noetherian
identity component B, and prime two-sided ideal P of A, let J consist of the
a ∈ A for which D.proj q a ∈ P for every q ∈ Q. For every a,b ∈ A with
a ∉ J and b ∉ J and with a * r * b ∈ J for every r ∈ A, there exist a
prime two-sided ideal p of B containing P ∩ B, a finite-index subgroup K
of Q, and a',b' ∈ A such that:
  • for every q ∈ K and c ∈ B, c ∉ p implies u_q * c * u_q⁻¹ ∉ p;
  • D.proj 1 a' ∉ P and D.proj 1 b' ∉ P;
  • for every q ∈ Q and x ∈ {a',b'}, if D.proj q x ∉ P then q ∈ K and
    D.proj q x * u_q⁻¹ ∉ p;
  • for every r ∈ A, a' * r * b' ∈ J.
Here the u_q are the chosen homogeneous units of D.
-/

open scoped Pointwise BigOperators
open OMA.S_mo_125213

namespace Mo125213

variable {G : Type*} [Group G]

private theorem conjFiberFiniteIndex {L C : Subgroup G} [L.FiniteIndex]
    (h : (C.subgroupOf L).FiniteIndex) : C.FiniteIndex := by
  let H := C ⊓ L
  have hm : H.relIndex L = (C.subgroupOf L).index := Subgroup.inf_relIndex_right C L
  have hH : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, ← Subgroup.relIndex_mul_index (show H ≤ L from inf_le_right), hm]
    exact mul_ne_zero h.index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := L))
  exact Subgroup.finiteIndex_of_le (H := H) inf_le_left

private theorem avoidConjugates {ι : Type*} [Finite ι]
    (L : Subgroup G) [L.FiniteIndex] (a b : ι → G)
    (hinf : ∀ i, ¬ (Subgroup.centralizer {a i}).FiniteIndex) :
    ∃ g ∈ L, ∀ i, g * a i * g⁻¹ ≠ b i := by
  classical
  letI := Fintype.ofFinite ι
  let H (i : ι) := (Subgroup.centralizer {a i}).subgroupOf L
  let good (i : ι) (x : L) := (x : G) * a i * (x : G)⁻¹ = b i
  let rep (i : ι) : L := if h : ∃ x, good i x then h.choose else 1
  by_contra! h
  have hcover : ⋃ i ∈ (Finset.univ : Finset ι), rep i • (H i : Set L) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨i, hi⟩ := h (x : G) x.property
    have hrep : good i (rep i) := by
      have he : ∃ x, good i x := ⟨x, hi⟩
      simpa only [rep, dif_pos he] using he.choose_spec
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, ?_⟩
    rw [mem_leftCoset_iff]
    change (rep i : G)⁻¹ * (x : G) ∈ Subgroup.centralizer {a i}
    rw [Subgroup.mem_centralizer_singleton_iff, eq_comm]
    dsimp [good] at hrep
    have heq := hrep.trans hi.symm
    calc
      a i * ((rep i : G)⁻¹ * (x : G)) =
          (rep i : G)⁻¹ * (((rep i : G) * a i * (rep i : G)⁻¹) * (x : G)) := by group
      _ = ((rep i : G)⁻¹ * (x : G)) * a i := by rw [heq]; group
  obtain ⟨i, -, hi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcover
  exact hinf i (conjFiberFiniteIndex hi)

private theorem centralizerFiniteIndex {s : Finset G}
    (h : ∀ x ∈ s, (Subgroup.centralizer {x}).FiniteIndex) :
    (Subgroup.centralizer (s : Set G)).FiniteIndex := by
  rw [Subgroup.centralizer_eq_iInf]
  exact Subgroup.finiteIndex_iInf' _ h

private theorem finiteIndexCentralizer_mul {a b : G}
    (ha : (Subgroup.centralizer {a}).FiniteIndex)
    (hb : (Subgroup.centralizer {b}).FiniteIndex) :
    (Subgroup.centralizer {a * b}).FiniteIndex := by
  letI := ha
  letI := hb
  apply Subgroup.finiteIndex_of_le (H := Subgroup.centralizer {a} ⊓ Subgroup.centralizer {b})
  intro g hg
  have ha' : g ∈ Subgroup.centralizer {a} := hg.1
  have hb' : g ∈ Subgroup.centralizer {b} := hg.2
  rw [Subgroup.mem_centralizer_singleton_iff] at ha' hb' ⊢
  rw [← mul_assoc, ha', mul_assoc, hb', ← mul_assoc]

private theorem finiteIndexCentralizer_conj {b : G}
    (hb : (Subgroup.centralizer {b}).FiniteIndex) (a : G) :
    (Subgroup.centralizer {a * b * a⁻¹}).FiniteIndex := by
  let E := MulAut.conj a
  let C := Subgroup.centralizer ({a * b * a⁻¹} : Set G)
  have he : C.comap E.toMonoidHom = Subgroup.centralizer {b} := by
    ext g
    change E g ∈ Subgroup.centralizer {E b} ↔ g ∈ Subgroup.centralizer {b}
    simp only [Subgroup.mem_centralizer_singleton_iff, ← map_mul, EmbeddingLike.apply_eq_iff_eq]
  change C.FiniteIndex
  rw [Subgroup.finiteIndex_iff] at *
  rw [← C.index_comap_of_surjective (f := E.toMonoidHom) E.surjective, he]
  exact hb

private def fc (G : Type*) [Group G] : Subgroup G where
  carrier := {a | (Subgroup.centralizer {a}).FiniteIndex}
  one_mem' := by
    change (Subgroup.centralizer ({1} : Set G)).FiniteIndex
    rw [show Subgroup.centralizer ({1} : Set G) = ⊤ by
      ext g; simp [Subgroup.mem_centralizer_singleton_iff]]
    infer_instance
  mul_mem' := finiteIndexCentralizer_mul
  inv_mem' := by
    intro a ha
    change (Subgroup.centralizer {a}).FiniteIndex at ha
    change (Subgroup.centralizer {a⁻¹}).FiniteIndex
    rw [show Subgroup.centralizer {a⁻¹} = Subgroup.centralizer {a} by
      ext g
      simp only [Subgroup.mem_centralizer_singleton_iff]
      exact (Commute.inv_right_iff : Commute g a⁻¹ ↔ Commute g a)]
    exact ha

private theorem fc_normal : (fc G).Normal where
  conj_mem _ hb a := finiteIndexCentralizer_conj hb a


/- Choose a degree in a finite-index subgroup making the leading pair unique. -/
private theorem isolateSupport
    [LinearOrder (fc G)] [MulLeftStrictMono (fc G)] [MulRightStrictMono (fc G)]
    (K : Subgroup G) [K.FiniteIndex] (S T : Finset G)
    (x y : fc G)
    (hx : ∀ s : fc G, (s : G) ∈ S → s ≤ x)
    (hy : ∀ t : fc G, (t : G) ∈ T → t ≤ y) :
    ∃ g ∈ K, ∀ s ∈ S, ∀ t ∈ T,
      (s * (g * t * g⁻¹) = (x : G) * (y : G)) ↔ s = x ∧ t = y := by
  classical
  -- Include y explicitly so that the converse also holds if y is outside T.
  let U := insert (y : G) (T.filter fun t => t ∈ fc G)
  let C := Subgroup.centralizer (U : Set G)
  letI : C.FiniteIndex := centralizerFiniteIndex fun t ht => by
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact y.property
    · exact (Finset.mem_filter.mp ht).2
  let ι := {s // s ∈ S} × {t // t ∈ T ∧ t ∉ fc G}
  haveI : Finite {t // t ∈ T ∧ t ∉ fc G} :=
    Finite.of_injective (fun t => (⟨t.1, t.2.1⟩ : {t // t ∈ T})) fun _ _ h =>
      Subtype.ext (congrArg (fun u : {t // t ∈ T} => (u : G)) h)
  let a (i : ι) : G := i.2.1
  let b (i : ι) : G := i.1.1⁻¹ * ((x : G) * (y : G))
  obtain ⟨g, hg, havoid⟩ := avoidConjugates (K ⊓ C) a b fun i => i.2.2.2
  have hgK : g ∈ K := hg.1
  have hgC : g ∈ C := hg.2
  have central (t : G) (ht : t ∈ U) : g * t * g⁻¹ = t := by
    have hcomm := Subgroup.mem_centralizer_iff.mp hgC t ht
    rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨g, hgK, fun s hs t ht => ⟨?_, ?_⟩⟩
  · intro heq
    by_cases htf : t ∈ fc G
    · have htC := central t (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨ht, htf⟩))
      rw [htC] at heq
      have hsf : s ∈ fc G := by
        have hmem := (fc G).mul_mem ((fc G).mul_mem x.property y.property) ((fc G).inv_mem htf)
        rwa [← heq, mul_assoc, mul_inv_cancel, mul_one] at hmem
      let s' : fc G := ⟨s, hsf⟩
      let t' : fc G := ⟨t, htf⟩
      have hxy : s' * t' = x * y := Subtype.ext heq
      have hxs := hx s' hs
      have hyt := hy t' ht
      have h1 : s' = x := by
        by_contra hne
        have hslt := mul_lt_mul_left (lt_of_le_of_ne hxs hne) t'
        exact (ne_of_lt (hslt.trans_le (by
          rcases lt_or_eq_of_le hyt with hlt | heq
          · exact (mul_lt_mul_right hlt x).le
          · rw [heq]))) hxy
      have h2 : t' = y := by simpa only [h1, mul_right_inj] using hxy
      exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · exact False.elim (havoid (⟨s, hs⟩, ⟨t, ht, htf⟩) (by
        change g * t * g⁻¹ = s⁻¹ * ((x : G) * (y : G))
        rw [← heq, inv_mul_cancel_left]))
  · rintro ⟨rfl, rfl⟩
    rw [central _ (Finset.mem_insert_self _ _)]


private theorem fgExtension {D E : Type*} [Group D] [Group E] (f : D →* E)
    (hker : f.ker.FG) (hrange : Group.FG f.range) : Group.FG D := by
  classical
  obtain ⟨s, hs, hfin⟩ := Group.fg_iff.mp hrange
  let lift : f.range → D := fun y => y.property.choose
  have hf (y : f.range) : f.rangeRestrict (lift y) = y :=
    Subtype.ext y.property.choose_spec
  let L := f.ker ⊔ Subgroup.closure (lift '' s)
  have hL : L.FG := hker.sup ((Subgroup.fg_iff _).mpr
    ⟨_, rfl, hfin.image lift⟩)
  have hmap : L.map f.rangeRestrict = ⊤ := by
    rw [eq_top_iff, ← hs, Subgroup.closure_le]
    intro y hy
    exact ⟨lift y, (show Subgroup.closure (lift '' s) ≤ L from le_sup_right)
      (Subgroup.subset_closure ⟨y, hy, rfl⟩), hf y⟩
  have heq : L = ⊤ := by
    rw [eq_top_iff]
    intro d _
    have hd : f.rangeRestrict d ∈ L.map f.rangeRestrict := hmap ▸ Subgroup.mem_top _
    obtain ⟨l, hl, hld⟩ := hd
    have hdker : l⁻¹ * d ∈ f.ker := by
      change f (l⁻¹ * d) = 1
      have hlv : f l = f d := congrArg (fun u : f.range => (u : E)) hld
      rw [map_mul, map_inv, hlv, inv_mul_cancel]
    simpa using L.mul_mem hl ((show f.ker ≤ L from le_sup_left) hdker)
  exact ⟨heq ▸ hL⟩

private theorem fgExtensionSubgroup {G E : Type*} [Group G] [Group E]
    (S : Subgroup G) (f : S →* E)
    (hker : (f.ker.map S.subtype).FG) (hrange : Group.FG f.range) : S.FG := by
  let e := f.ker.equivMapOfInjective S.subtype S.subtype_injective
  letI := (Group.fg_iff_subgroup_fg _).mpr hker
  have hfg : Group.FG f.ker := Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  exact (Group.fg_iff_subgroup_fg S).mp
    (fgExtension f ((Group.fg_iff_subgroup_fg _).mp hfg) hrange)

private theorem cyclicFg (D : Type*) [Group D] [IsCyclic D] : Group.FG D := by
  obtain ⟨d, hd⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic D)
  exact Group.fg_iff.mpr ⟨{d}, (Subgroup.zpowers_eq_closure d).symm.trans hd,
    Set.finite_singleton d⟩

private theorem polycyclicSubgroupFg {G : Type*} [Group G]
    (hG : IsPolycyclic G) (S : Subgroup G) : S.FG := by
  obtain ⟨n, series, htop, hbot, hstep⟩ := hG
  have aux (k i : ℕ) (hi : i + k = n) (T : Subgroup G) (hT : T ≤ series i) : T.FG := by
    induction k generalizing i T with
    | zero =>
      have hi' : i = n := by omega
      have hEq : T = ⊥ := le_antisymm (by simpa only [hi', hbot] using hT) bot_le
      rw [hEq]
      exact (Group.fg_iff_subgroup_fg _).mp inferInstance
    | succ k ih =>
      obtain ⟨hle, hnormal, hcyc⟩ := hstep i (by omega)
      let N := (series (i + 1)).subgroupOf (series i)
      letI : N.Normal := hnormal
      letI : IsCyclic (series i ⧸ N) := hcyc
      let f := (QuotientGroup.mk' N).comp (Subgroup.inclusion hT)
      apply fgExtensionSubgroup T f _ (cyclicFg f.range)
      apply ih (i + 1) (by omega)
      rintro t ⟨u, hu, rfl⟩
      change f u = 1 at hu
      exact (QuotientGroup.eq_one_iff (Subgroup.inclusion hT u)).mp hu
  exact aux n 0 (by omega) S (by rw [htop]; exact le_top)

private theorem virtuallyPolycyclicSubgroupFg {G : Type*} [Group G]
    (hG : IsPolycyclicByFinite G) (S : Subgroup G) : S.FG := by
  obtain ⟨N, hN, hfin, hpoly⟩ := hG
  letI : N.Normal := hN
  letI : N.FiniteIndex := hfin
  let f := (QuotientGroup.mk' N).comp S.subtype
  apply fgExtensionSubgroup S f _ (inferInstance : Group.FG f.range)
  let K := f.ker.map S.subtype
  have hKN : K ≤ N := by
    rintro x ⟨y, hy, rfl⟩
    exact (QuotientGroup.eq_one_iff _).mp hy
  have hfg := polycyclicSubgroupFg hpoly (K.subgroupOf N)
  have hm : (K.subgroupOf N).map N.subtype = K := Subgroup.map_subgroupOf_eq_of_le hKN
  letI : Group.FG (K.subgroupOf N) := (Group.fg_iff_subgroup_fg _).mpr hfg
  change K.FG
  rw [← hm]
  let e := (K.subgroupOf N).equivMapOfInjective N.subtype N.subtype_injective
  exact (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)


private theorem subgroupFgOfMap {D E : Type*} [Group D] [Group E]
    (f : D →* E) (hf : Function.Injective f)
    (h : ∀ S : Subgroup E, S.FG) (S : Subgroup D) : S.FG := by
  let e := S.equivMapOfInjective f hf
  letI := (Group.fg_iff_subgroup_fg _).mpr (h (S.map f))
  exact (Group.fg_iff_subgroup_fg _).mp
    (Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective)

private theorem subgroupFgOfSurjective {D E : Type*} [Group D] [Group E]
    (f : D →* E) (hf : Function.Surjective f)
    (h : ∀ S : Subgroup D, S.FG) (S : Subgroup E) : S.FG := by
  let T := S.comap f
  letI := (Group.fg_iff_subgroup_fg _).mpr (h T)
  let p : T →* S := (f.comp T.subtype).codRestrict S fun t => t.property
  have hp : Function.Surjective p := by
    intro s
    obtain ⟨t, ht⟩ := hf s
    exact ⟨⟨t, show f t ∈ S from ht.symm ▸ s.property⟩, Subtype.ext ht⟩
  exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f := p) hp)

private theorem fcCenterFiniteIndex (h : Group.FG (fc G)) :
    (Subgroup.center (fc G)).FiniteIndex := by
  obtain ⟨s, hgen, hfin⟩ := Group.fg_iff.mp h
  rw [Subgroup.center_eq_infi' hgen]
  letI : Finite s := hfin
  apply Subgroup.finiteIndex_iInf
  intro x
  have heq : Subgroup.centralizer {(x : fc G)} =
      (Subgroup.centralizer {((x : fc G) : G)}).subgroupOf (fc G) := by
    ext y
    simp only [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_subgroupOf]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  rw [heq]
  letI : (Subgroup.centralizer {((x : fc G) : G)}).FiniteIndex := (x : fc G).property
  infer_instance

private theorem mapFiniteOrder {D E : Type*} [Group D] [Group E]
    (f : D →* E) {x : D} (h : IsOfFinOrder x) : IsOfFinOrder (f x) := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, he, map_one]⟩

private theorem finiteOrderMapIff {D E : Type*} [Group D] [Group E]
    (f : D →* E) (hf : Function.Injective f) (x : D) :
    IsOfFinOrder (f x) ↔ IsOfFinOrder x := by
  refine ⟨fun h => ?_, mapFiniteOrder f⟩
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hf (by rw [map_pow, he, map_one])⟩

private local instance centerComm {D : Type*} [Group D] :
    CommGroup (Subgroup.center D) :=
  Group.commGroupOfCenterEqTop Subgroup.center_eq_top

private noncomputable def fcTransfer [(Subgroup.center (fc G)).FiniteIndex] :
    fc G →* (Subgroup.center (fc G) ⧸ CommGroup.torsion (Subgroup.center (fc G))) :=
  (QuotientGroup.mk' _).comp (MonoidHom.transferCenterPow (fc G))

private theorem mem_fcTransfer_ker [(Subgroup.center (fc G)).FiniteIndex] (x : fc G) :
    x ∈ (fcTransfer (G := G)).ker ↔ IsOfFinOrder x := by
  change QuotientGroup.mk (MonoidHom.transferCenterPow (fc G) x) = 1 ↔ _
  rw [QuotientGroup.eq_one_iff, CommGroup.mem_torsion]
  have heq : (MonoidHom.transferCenterPow (fc G) x : fc G) =
      x ^ (Subgroup.center (fc G)).index := MonoidHom.transferCenterPow_apply x
  rw [← finiteOrderMapIff _ (Subgroup.center (fc G)).subtype_injective]
  change IsOfFinOrder (↑(MonoidHom.transferCenterPow (fc G) x) : fc G) ↔ _
  rw [heq]
  exact ⟨fun h => h.of_pow Subgroup.FiniteIndex.index_ne_zero, fun h => h.pow⟩

private theorem finiteNormalFcTorsion (h : ∀ S : Subgroup G, S.FG) :
    ∃ (H : Subgroup G), H.Normal ∧ Finite H ∧
      ∀ x : G, x ∈ H ↔ x ∈ fc G ∧ IsOfFinOrder x := by
  letI := fcCenterFiniteIndex ((Group.fg_iff_subgroup_fg _).mpr (h (fc G)))
  let C := Subgroup.center (fc G)
  let T := CommGroup.torsion C
  let F := fcTransfer (G := G)
  let H := F.ker.map (fc G).subtype
  have hchar (x : G) : x ∈ H ↔ x ∈ fc G ∧ IsOfFinOrder x := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, mapFiniteOrder (fc G).subtype ((mem_fcTransfer_ker y).mp hy)⟩
    · rintro ⟨hx, horder⟩
      exact ⟨⟨x, hx⟩, (mem_fcTransfer_ker _).mpr
        ((finiteOrderMapIff _ (fc G).subtype_injective ⟨x, hx⟩).mp horder), rfl⟩
  have hnorm : H.Normal := by
    constructor
    intro x hx g
    obtain ⟨hfc, horder⟩ := (hchar x).mp hx
    refine (hchar _).mpr ⟨(fc_normal (G := G)).conj_mem x hfc g, ?_⟩
    exact mapFiniteOrder (MulAut.conj g).toMonoidHom horder
  have hfgC := subgroupFgOfMap ((fc G).subtype.comp C.subtype)
    ((fc G).subtype_injective.comp C.subtype_injective) h T
  letI : Group.FG T := (Group.fg_iff_subgroup_fg _).mpr hfgC
  letI : Finite T := CommGroup.finite_of_fg_isMulTorsion T fun t =>
    (finiteOrderMapIff _ T.subtype_injective t).mp t.property
  let V := C.subgroupOf F.ker
  have hv : ∀ v : V, (v.1.1 : fc G) ∈ C := fun v => v.property
  let toT (v : V) : T := ⟨⟨v.1.1, hv v⟩,
    (finiteOrderMapIff _ C.subtype_injective ⟨v.1.1, hv v⟩).mp
      ((mem_fcTransfer_ker v.1.1).mp v.1.property)⟩
  have hfinV : Finite V := Finite.of_injective toT fun _ _ hh =>
    Subtype.ext (Subtype.ext (congrArg (fun t : T => (t.1 : fc G)) hh))
  haveI : Finite F.ker := (Subgroup.finite_iff_finite_and_finiteIndex V).mpr
    ⟨hfinV, inferInstance⟩
  exact ⟨H, hnorm, Finite.of_surjective _ (F.ker.equivMapOfInjective _ 
    (fc G).subtype_injective).surjective, hchar⟩

private theorem finiteConjugatesIff (x : G) :
    x ∈ fc G ↔ (Set.range fun g : G => g * x * g⁻¹).Finite := by
  have hset : (Set.range fun g : G => g * x * g⁻¹) =
      MulAction.orbit (ConjAct G) x := rfl
  rw [hset]
  change (Subgroup.centralizer {x}).FiniteIndex ↔ _
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  let e := (MulAction.orbitEquivQuotientStabilizer (ConjAct G) x).trans
    (Subgroup.quotientEquivOfEq (ConjAct.stabilizer_eq_centralizer x))
  exact e.finite_iff.symm

private theorem fcQuotientMembership (H : Subgroup G) [H.Normal] [Finite H] (x : G) :
    QuotientGroup.mk' H x ∈ fc (G ⧸ H) ↔ x ∈ fc G := by
  rw [finiteConjugatesIff, finiteConjugatesIff]
  let f := QuotientGroup.mk' H
  let S := Set.range fun g : G => g * x * g⁻¹
  have heq : Set.range (fun g : G ⧸ H => g * f x * g⁻¹) = f '' S := by
    rw [← Set.range_comp]
    ext y
    simp only [Set.mem_range, Function.comp_apply, map_mul, map_inv]
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H g
      exact ⟨a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨f a, rfl⟩
  rw [heq]
  refine ⟨fun himage => Set.Finite.of_finite_fibers f himage ?_, fun hs => hs.image f⟩
  intro y _
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H y
  refine ((Set.toFinite (H : Set G)).image (a * ·)).subset ?_
  rintro b ⟨_, hb⟩
  have hba : a⁻¹ * b ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change f (a⁻¹ * b) = 1
    change f b = f a at hb
    simp [hb]
  exact ⟨a⁻¹ * b, hba, mul_inv_cancel_left a b⟩

private theorem fcQuotientFiniteOrder {H : Subgroup G} [H.Normal] [Finite H]
    (hH : ∀ x : G, x ∈ H ↔ x ∈ fc G ∧ IsOfFinOrder x)
    (x : fc (G ⧸ H)) (hx : IsOfFinOrder x) : x = 1 := by
  let f := QuotientGroup.mk' H
  obtain ⟨a, ha⟩ := QuotientGroup.mk'_surjective H (x : G ⧸ H)
  have hfca : a ∈ fc G := (fcQuotientMembership H a).mp (ha.symm ▸ x.property)
  have hfx : IsOfFinOrder (f a) := ha.symm ▸ mapFiniteOrder (fc (G ⧸ H)).subtype hx
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfx
  have hp : a ^ n ∈ H := (QuotientGroup.eq_one_iff _).mp (by rw [← map_pow f] at hpow; exact hpow)
  have hfa := ((hH _).mp hp).2.of_pow hn.ne'
  apply Subtype.ext
  exact ha.symm.trans ((QuotientGroup.eq_one_iff _).mpr ((hH a).mpr ⟨hfca, hfa⟩))

private theorem orderFcQuotient (h : ∀ S : Subgroup G, S.FG)
    {H : Subgroup G} [H.Normal] [Finite H]
    (hH : ∀ x : G, x ∈ H ↔ x ∈ fc G ∧ IsOfFinOrder x) :
    ∃ o : LinearOrder (fc (G ⧸ H)),
      @MulLeftStrictMono (fc (G ⧸ H)) _ o.toLT ∧
      @MulRightStrictMono (fc (G ⧸ H)) _ o.toLT := by
  classical
  let D := fc (G ⧸ H)
  let C := Subgroup.center D
  have hql := subgroupFgOfSurjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H) h
  letI : C.FiniteIndex := fcCenterFiniteIndex ((Group.fg_iff_subgroup_fg _).mpr (hql D))
  let f := MonoidHom.transferCenterPow D
  have hinj : Function.Injective f := by
    apply (MonoidHom.ker_eq_bot_iff f).mp
    refine eq_bot_iff.mpr fun x hx => ?_
    have hf : f x = 1 := hx
    have hpow : x ^ C.index = 1 := by
      rw [← MonoidHom.transferCenterPow_apply x, hf]
      rfl
    exact fcQuotientFiniteOrder hH x (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨C.index, Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, hpow⟩)
  letI : CommGroup C := centerComm
  have hfg := subgroupFgOfMap D.subtype D.subtype_injective hql C
  letI : Group.FG C := (Group.fg_iff_subgroup_fg _).mpr hfg
  letI : IsMulTorsionFree C := isMulTorsionFree_iff_not_isOfFinOrder.mpr fun c hc ho =>
    hc (Subtype.ext (fcQuotientFiniteOrder hH c (mapFiniteOrder C.subtype ho)))
  let V := Additive C
  letI : Module.Finite ℤ V := Module.Finite.iff_addGroup_fg.mpr
    (GroupFG.iff_add_fg.mp (inferInstance : Group.FG C))
  let e := (Module.finBasis ℤ V).equivFun
  let N := Fin (Module.finrank ℤ V)
  let m : D →* Multiplicative (Lex (N → ℤ)) :=
    { toFun := fun x => Multiplicative.ofAdd (toLex (e (Additive.ofMul (f x))))
      map_one' := by
        change e (Additive.ofMul (f 1)) = 0
        rw [map_one]
        exact map_zero e
      map_mul' := fun x y => by
        change e (Additive.ofMul (f (x * y))) =
          e (Additive.ofMul (f x)) + e (Additive.ofMul (f y))
        rw [map_mul]
        exact map_add e _ _ }
  have hm : Function.Injective m := fun x y hxy => hinj (e.injective hxy)
  have hAdd (a b c : Lex (N → ℤ)) (hbc : b < c) : a + b < a + c := by
    obtain ⟨i, hi, hlt⟩ := hbc
    refine ⟨i, ?_, ?_⟩
    · intro j hj
      exact congrArg (fun z : ℤ => ofLex a j + z) (hi j hj)
    · change ofLex a i + ofLex b i < ofLex a i + ofLex c i
      exact add_lt_add_right hlt _
  letI o : LinearOrder D := LinearOrder.lift' m hm
  refine ⟨o, ⟨?_⟩, ⟨?_⟩⟩
  · intro a b c hbc
    change m (a * b) < m (a * c)
    rw [map_mul, map_mul]
    exact hAdd (m a).toAdd (m b).toAdd (m c).toAdd hbc
  · intro a b c hbc
    change m (b * a) < m (c * a)
    rw [map_mul, map_mul]
    change (m b).toAdd + (m a).toAdd < (m c).toAdd + (m a).toAdd
    rw [add_comm (m b).toAdd (m a).toAdd, add_comm (m c).toAdd (m a).toAdd]
    exact hAdd (m a).toAdd (m b).toAdd (m c).toAdd hbc



variable {B : Type*} [Ring B]

private def twMul (I J : TwoSidedIdeal B) : TwoSidedIdeal B :=
  (I.asIdeal * J.asIdeal).toTwoSided

private theorem twMulLe {I J K : TwoSidedIdeal B} :
    twMul I J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x * y ∈ K := by
  change (twMul I J).asIdeal ≤ K.asIdeal ↔ _
  rw [twMul, Ideal.asIdeal_toTwoSided, Ideal.mul_le]
  simp only [TwoSidedIdeal.mem_asIdeal]

private theorem twMulMono {I I' J J' : TwoSidedIdeal B} (hI : I ≤ I') (hJ : J ≤ J') :
    twMul I J ≤ twMul I' J' :=
  twMulLe.mpr fun x hx y hy => twMulLe.mp le_rfl x (hI hx) y (hJ hy)

private theorem twMulAssoc (I J K : TwoSidedIdeal B) :
    twMul (twMul I J) K = twMul I (twMul J K) := by
  apply (show Function.Injective (TwoSidedIdeal.asIdeal (R := B)) from
    fun _ _ h => SetLike.coe_injective (congrArg (fun I : Ideal B => (I : Set B)) h))
  simp only [twMul, Ideal.asIdeal_toTwoSided, Ideal.mul_assoc]

private theorem twMulTop (I : TwoSidedIdeal B) : twMul I ⊤ = I := by
  apply (show Function.Injective (TwoSidedIdeal.asIdeal (R := B)) from
    fun _ _ h => SetLike.coe_injective (congrArg (fun I : Ideal B => (I : Set B)) h))
  simp only [twMul, Ideal.asIdeal_toTwoSided, TwoSidedIdeal.top_asIdeal, Ideal.mul_top]

private theorem twTopMul (I : TwoSidedIdeal B) : twMul ⊤ I = I := by
  apply (show Function.Injective (TwoSidedIdeal.asIdeal (R := B)) from
    fun _ _ h => SetLike.coe_injective (congrArg (fun I : Ideal B => (I : Set B)) h))
  simp only [twMul, Ideal.asIdeal_toTwoSided, TwoSidedIdeal.top_asIdeal, Ideal.top_mul]

private theorem primeTwMul {P I J : TwoSidedIdeal B} (hP : IsPrimeTwoSided P)
    (h : twMul I J ≤ P) : I ≤ P ∨ J ≤ P := by
  by_contra! hn
  obtain ⟨x, hx, hxp⟩ := SetLike.not_le_iff_exists.mp hn.1
  obtain ⟨y, hy, hyp⟩ := SetLike.not_le_iff_exists.mp hn.2
  exact (hP.2 x y fun r => twMulLe.mp h _ (I.mul_mem_right _ _ hx) _ hy).elim hxp hyp

private theorem spanSandwich {s t : Set B} {I : TwoSidedIdeal B}
    (h : ∀ a ∈ s, ∀ b ∈ t, ∀ r, a * r * b ∈ I) :
    twMul (TwoSidedIdeal.span s) (TwoSidedIdeal.span t) ≤ I := by
  have left (b : B) (hb : b ∈ t) {a : B} (ha : a ∈ TwoSidedIdeal.span s) :
      ∀ r, a * r * b ∈ I := by
    induction ha using TwoSidedIdeal.span_induction with
    | mem a ha => exact fun r => h a ha b hb r
    | zero => simp
    | add a a' ha ha' ih ih' =>
      intro r
      simpa only [add_mul] using I.add_mem (ih r) (ih' r)
    | neg a ha ih =>
      intro r
      simpa only [neg_mul] using I.neg_mem (ih r)
    | left_absorb c a ha ih =>
      intro r
      simpa only [mul_assoc] using I.mul_mem_left c _ (ih r)
    | right_absorb c a ha ih =>
      intro r
      simpa only [mul_assoc] using ih (c * r)
  apply twMulLe.mpr
  intro a ha b hb
  have hh : ∀ r, a * r * b ∈ I := by
    induction hb using TwoSidedIdeal.span_induction with
    | mem b hb => exact left b hb ha
    | zero => simp
    | add b b' hb hb' ih ih' =>
      intro r
      simpa only [mul_add] using I.add_mem (ih r) (ih' r)
    | neg b hb ih =>
      intro r
      simpa only [mul_neg] using I.neg_mem (ih r)
    | left_absorb c b hb ih =>
      intro r
      simpa only [mul_assoc] using ih (r * c)
    | right_absorb c b hb ih =>
      intro r
      simpa only [mul_assoc] using I.mul_mem_right _ c (ih r)
  simpa only [mul_one] using hh 1

private def primeListProduct (L : List (TwoSidedIdeal B)) : TwoSidedIdeal B :=
  L.foldr twMul ⊤

private theorem primeListProductAppend (L M : List (TwoSidedIdeal B)) :
    primeListProduct (L ++ M) = twMul (primeListProduct L) (primeListProduct M) := by
  induction L with
  | nil => simp [primeListProduct, twTopMul]
  | cons I L ih =>
    change twMul I (primeListProduct (L ++ M)) = twMul (twMul I (primeListProduct L)) _
    rw [ih, twMulAssoc]

private theorem twoSidedIdealWellFoundedGT (B : Type*) [Ring B] [IsNoetherian B B] :
    WellFounded ((· > ·) : TwoSidedIdeal B → TwoSidedIdeal B → Prop) := by
  have hm : StrictMono (TwoSidedIdeal.asIdeal (R := B)) := by
    intro I J h
    refine lt_of_le_of_ne (TwoSidedIdeal.asIdeal.monotone h.le) ?_
    intro he
    exact h.ne (congrArg (fun I : Ideal B => (I : Set B)) he |> SetLike.coe_injective)
  exact Subrelation.wf (fun h => hm h)
    (InvImage.wf (TwoSidedIdeal.asIdeal (R := B)) (wellFounded_gt (α := Ideal B)))

private theorem finitePrimeList [IsNoetherian B B] (I : TwoSidedIdeal B) :
    ∃ L : List (TwoSidedIdeal B),
      (∀ P ∈ L, IsPrimeTwoSided P ∧ I ≤ P) ∧ primeListProduct L ≤ I := by
  classical
  induction I using (twoSidedIdealWellFoundedGT B).induction with
  | h I ih =>
    by_cases ht : I = ⊤
    · exact ⟨[], by simp, ht.ge⟩
    by_cases hp : IsPrimeTwoSided I
    · exact ⟨[I], by simpa, by change twMul I ⊤ ≤ I; rw [twMulTop]⟩
    obtain ⟨a, b, h, ha, hb⟩ : ∃ a b : B,
        (∀ r : B, a * r * b ∈ I) ∧ a ∉ I ∧ b ∉ I := by
      simp only [IsPrimeTwoSided, ht, ne_eq, not_false_eq_true, true_and,
        not_forall, Classical.not_imp, not_or] at hp
      obtain ⟨a, b, h, ha, hb⟩ := hp
      exact ⟨a, b, h, ha, hb⟩
    let J := TwoSidedIdeal.span ((I : Set B) ∪ {a})
    let K := TwoSidedIdeal.span ((I : Set B) ∪ {b})
    have hIJ : I < J := by
      refine lt_of_le_of_ne (fun x hx => TwoSidedIdeal.subset_span (Or.inl hx)) ?_
      intro he
      exact ha (he ▸ TwoSidedIdeal.subset_span (s := (I : Set B) ∪ {a}) (Or.inr rfl))
    have hIK : I < K := by
      refine lt_of_le_of_ne (fun x hx => TwoSidedIdeal.subset_span (Or.inl hx)) ?_
      intro he
      exact hb (he ▸ TwoSidedIdeal.subset_span (s := (I : Set B) ∪ {b}) (Or.inr rfl))
    have hJK : twMul J K ≤ I := by
      apply spanSandwich
      rintro x (hx | rfl) y (hy | rfl) r
      · exact I.mul_mem_left _ _ hy
      · exact I.mul_mem_right _ _ (I.mul_mem_right _ _ hx)
      · exact I.mul_mem_left _ _ hy
      · exact h r
    obtain ⟨L, hL, hLL⟩ := ih _ hIJ
    obtain ⟨M, hM, hMM⟩ := ih _ hIK
    refine ⟨L ++ M, ?_, ?_⟩
    · intro P hmem
      rcases List.mem_append.mp hmem with hm | hm
      · exact ⟨(hL P hm).1, hIJ.le.trans (hL P hm).2⟩
      · exact ⟨(hM P hm).1, hIK.le.trans (hM P hm).2⟩
    · rw [primeListProductAppend]
      exact (twMulMono hLL hMM).trans hJK

private theorem primeOverContainsListed {P : TwoSidedIdeal B} (hP : IsPrimeTwoSided P)
    (L : List (TwoSidedIdeal B)) (hL : primeListProduct L ≤ P) :
    ∃ Q ∈ L, Q ≤ P := by
  induction L with
  | nil => exact False.elim (hP.1 (top_le_iff.mp hL))
  | cons Q L ih =>
    change twMul Q (primeListProduct L) ≤ P at hL
    rcases primeTwMul hP hL with h | h
    · exact ⟨Q, List.mem_cons_self, h⟩
    · obtain ⟨Q', hQ', h⟩ := ih h
      exact ⟨Q', List.mem_cons_of_mem _ hQ', h⟩



variable {R G A Q : Type*} [Ring R] [Group G] [Ring A] [Group Q]

private structure UnitGrading (Q : Type*) (A : Type*) [Group Q] [Ring A] where
  component : Q → AddSubgroup A
  proj : Q → A →+ A
  proj_mem : ∀ q a, proj q a ∈ component q
  proj_homogeneous : ∀ {q a}, a ∈ component q → ∀ r, proj r a = (by classical exact if q = r then a else 0)
  expand : ∀ a : A, ∃ s : Finset Q, (∑ q ∈ s, proj q a) = a
  one_mem : (1 : A) ∈ component 1
  mul_mem : ∀ {q r a b}, a ∈ component q → b ∈ component r → a * b ∈ component (q * r)
  unit_mem : ∀ q, ∃ u : Aˣ, (u : A) ∈ component q

private def coarseComponent (X : CrossedProduct R G A) (f : G →* Q) (q : Q) :
    AddSubgroup A := ⨆ g : {g // f g = q}, X.component g

private theorem origMemCoarse (X : CrossedProduct R G A) (f : G →* Q)
    {g : G} {a : A} (ha : a ∈ X.component g) : a ∈ coarseComponent X f (f g) :=
  (le_iSup (fun t : {t // f t = f g} => X.component t) ⟨g, rfl⟩ :
    X.component g ≤ coarseComponent X f (f g)) ha

private noncomputable def coarseProj (X : CrossedProduct R G A) (f : G →* Q) (q : Q) :
    A →+ A := by
  classical
  letI := X.directSum.chooseDecomposition
  exact (DirectSum.toAddMonoid
    (fun g => if f g = q then (X.component g).subtype else 0)).comp
    (DirectSum.decomposeAddEquiv X.component).toAddMonoidHom

private theorem coarseProjOrig (X : CrossedProduct R G A) (f : G →* Q)
    {g : G} {a : A} (ha : a ∈ X.component g) (q : Q) :
    coarseProj X f q a = (by classical exact if f g = q then a else 0) := by
  classical
  letI := X.directSum.chooseDecomposition
  change DirectSum.toAddMonoid (fun g => if f g = q then (X.component g).subtype else 0)
    (DirectSum.decompose X.component a) = _
  rw [DirectSum.decompose_of_mem _ ha, DirectSum.toAddMonoid_of]
  split_ifs <;> rfl

private theorem coarseProjMem (X : CrossedProduct R G A) (f : G →* Q) (q : Q) (a : A) :
    coarseProj X f q a ∈ coarseComponent X f q := by
  classical
  letI := X.directSum.chooseDecomposition
  induction a using DirectSum.Decomposition.inductionOn X.component with
  | zero => simpa only [map_zero] using (coarseComponent X f q).zero_mem
  | homogeneous a =>
    rw [coarseProjOrig X f a.property]
    split_ifs with h
    · rw [← h]
      exact origMemCoarse X f a.property
    · exact (coarseComponent X f q).zero_mem
  | add a b ha hb =>
    rw [map_add]
    exact (coarseComponent X f q).add_mem ha hb

private theorem coarseProjHomogeneous (X : CrossedProduct R G A) (f : G →* Q)
    {q : Q} {a : A} (ha : a ∈ coarseComponent X f q) (r : Q) :
    coarseProj X f r a = (by classical exact if q = r then a else 0) := by
  classical
  refine AddSubgroup.iSup_induction _ (C := fun a =>
    coarseProj X f r a = if q = r then a else 0) ha ?_ ?_ ?_
  · intro i a ha
    rw [coarseProjOrig X f ha, i.property]
  · simp
  · intro x y hx hy
    rw [map_add, hx, hy]
    split_ifs <;> simp

private theorem sumCoarseProj (X : CrossedProduct R G A) (f : G →* Q) (a : A) :
    ∃ s : Finset Q, (∑ q ∈ s, coarseProj X f q a) = a := by
  classical
  letI := X.directSum.chooseDecomposition
  let t := (DirectSum.decompose X.component a).support
  let v (g : G) : A := DirectSum.decompose X.component a g
  have hv (g : G) : v g ∈ X.component g := (DirectSum.decompose X.component a g).property
  have ht : (∑ g ∈ t, v g) = a := DirectSum.sum_support_decompose _ _
  refine ⟨t.image f, ?_⟩
  conv_lhs => rw [← ht]
  simp only [map_sum, coarseProjOrig X f (hv _)]
  rw [Finset.sum_comm]
  calc
    (∑ g ∈ t, ∑ q ∈ t.image f, if f g = q then v g else 0) =
        ∑ g ∈ t, v g := by
      apply Finset.sum_congr rfl
      intro g hg
      simp only [eq_comm (a := f g)]
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_image_of_mem _ hg)]
    _ = a := ht

private theorem coarseMulMem (X : CrossedProduct R G A) (f : G →* Q)
    {q r : Q} {a b : A} (ha : a ∈ coarseComponent X f q) (hb : b ∈ coarseComponent X f r) :
    a * b ∈ coarseComponent X f (q * r) := by
  refine AddSubgroup.iSup_induction _ (C := fun a =>
    a * b ∈ coarseComponent X f (q * r)) ha ?_ ?_ ?_
  · intro g a ha
    refine AddSubgroup.iSup_induction _ (C := fun b =>
      a * b ∈ coarseComponent X f (q * r)) hb ?_ ?_ ?_
    · intro h b hb
      have hh : f ((g : G) * h) = q * r := by rw [map_mul, g.property, h.property]
      rw [← hh]
      exact origMemCoarse X f (X.mul_mem ha hb)
    · simp
    · intro x y hx hy
      rw [mul_add]
      exact (coarseComponent X f _).add_mem hx hy
  · simp
  · intro x y hx hy
    rw [add_mul]
    exact (coarseComponent X f _).add_mem hx hy

private noncomputable def coarsen (X : CrossedProduct R G A) (f : G →* Q)
    (hf : Function.Surjective f) : UnitGrading Q A where
  component := coarseComponent X f
  proj := coarseProj X f
  proj_mem := coarseProjMem X f
  proj_homogeneous := coarseProjHomogeneous X f
  expand := sumCoarseProj X f
  one_mem := by
    have horig : (1 : A) ∈ X.component 1 := by
      rw [← SetLike.mem_coe, ← X.coeff_range]
      exact ⟨1, map_one _⟩
    simpa only [map_one] using origMemCoarse X f horig
  mul_mem := coarseMulMem X f
  unit_mem q := by
    obtain ⟨g, rfl⟩ := hf q
    obtain ⟨u, hu⟩ := X.unit_mem g
    exact ⟨u, origMemCoarse X f hu⟩

private theorem quotientComponentOne (X : CrossedProduct R G A) (H : Subgroup G) [H.Normal] :
    coarseComponent X (QuotientGroup.mk' H) 1 = subgroupPart X H := by
  apply le_antisymm
  · refine iSup_le fun g => ?_
    exact le_iSup (fun h : H => X.component h)
      ⟨g, (QuotientGroup.eq_one_iff (g : G)).mp g.property⟩
  · refine iSup_le fun g => ?_
    exact le_iSup (fun h : {g : G // QuotientGroup.mk' H g = 1} => X.component h)
      ⟨g, (QuotientGroup.eq_one_iff (g : G)).mpr g.property⟩


private theorem projMulLeft (D : UnitGrading Q A) {q : Q} {a : A}
    (ha : a ∈ D.component q) (r : Q) (b : A) :
    D.proj (q * r) (a * b) = a * D.proj r b := by
  classical
  obtain ⟨s, hs⟩ := D.expand b
  rw [← hs, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [D.proj_homogeneous (D.mul_mem ha (D.proj_mem t b)),
    D.proj_homogeneous (D.proj_mem t b)]
  simp only [mul_right_inj]
  split_ifs <;> simp

private theorem projMulRight (D : UnitGrading Q A) {r : Q} {b : A}
    (hb : b ∈ D.component r) (q : Q) (a : A) :
    D.proj (q * r) (a * b) = D.proj q a * b := by
  classical
  obtain ⟨s, hs⟩ := D.expand a
  rw [← hs, Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t ht
  rw [D.proj_homogeneous (D.mul_mem (D.proj_mem t a) hb),
    D.proj_homogeneous (D.proj_mem t a)]
  simp only [mul_left_inj]
  split_ifs <;> simp

private theorem unitInvMem (D : UnitGrading Q A) {q : Q} {u : Aˣ}
    (hu : (u : A) ∈ D.component q) : (↑u⁻¹ : A) ∈ D.component q⁻¹ := by
  classical
  have h := projMulLeft D hu q⁻¹ (↑u⁻¹ : A)
  rw [mul_inv_cancel, Units.mul_inv, D.proj_homogeneous D.one_mem, if_pos rfl] at h
  have heq : D.proj q⁻¹ (↑u⁻¹ : A) = (↑u⁻¹ : A) := by
    calc
      _ = (↑u⁻¹ : A) * (u * D.proj q⁻¹ (↑u⁻¹ : A)) := by simp [← mul_assoc]
      _ = _ := by rw [← h, mul_one]
  exact heq ▸ D.proj_mem _ _

private def coefficientRing (D : UnitGrading Q A) : Subring A where
  toAddSubgroup := D.component 1
  one_mem' := D.one_mem
  mul_mem' := by
    intro a b ha hb
    change a * b ∈ D.component 1
    simpa only [one_mul] using D.mul_mem ha hb

private noncomputable def gradedPartIdeal (D : UnitGrading Q A) (P : TwoSidedIdeal A) :
    TwoSidedIdeal A :=
  TwoSidedIdeal.mk' {a | ∀ q, D.proj q a ∈ P}
    (by simp)
    (fun ha hb q => by simpa only [map_add] using P.add_mem (ha q) (hb q))
    (fun ha q => by simpa only [map_neg] using P.neg_mem (ha q))
    (fun {a b} hb q => by
      change ∀ r, D.proj r b ∈ P at hb
      change D.proj q (a * b) ∈ P
      obtain ⟨s, hs⟩ := D.expand a
      rw [← hs, Finset.sum_mul, map_sum]
      apply sum_mem
      intro r hr
      have he := projMulLeft D (D.proj_mem r a) (r⁻¹ * q) b
      rw [mul_inv_cancel_left] at he
      rw [he]
      exact P.mul_mem_left _ _ (hb _))
    (fun {a b} ha q => by
      change ∀ r, D.proj r a ∈ P at ha
      change D.proj q (a * b) ∈ P
      obtain ⟨s, hs⟩ := D.expand b
      rw [← hs, Finset.mul_sum, map_sum]
      apply sum_mem
      intro r hr
      have he := projMulRight D (D.proj_mem r b) (q * r⁻¹) a
      rw [inv_mul_cancel_right] at he
      rw [he]
      exact P.mul_mem_right _ _ (ha _))

private theorem memGradedPartIdeal (D : UnitGrading Q A) (P : TwoSidedIdeal A) (a : A) :
    a ∈ gradedPartIdeal D P ↔ ∀ q, D.proj q a ∈ P := by
  rw [gradedPartIdeal, TwoSidedIdeal.mem_mk']
  rfl

private theorem gradedPartIdealLe (D : UnitGrading Q A) (P : TwoSidedIdeal A) :
    gradedPartIdeal D P ≤ P := by
  intro a ha
  obtain ⟨s, hs⟩ := D.expand a
  rw [← hs]
  exact sum_mem fun q _ => (memGradedPartIdeal D P a).mp ha q

private theorem gradedPartIdealSpan (D : UnitGrading Q A) (P : TwoSidedIdeal A) :
    (gradedPartIdeal D P).asIdeal = Ideal.span ((P : Set A) ∩ (D.component 1 : Set A)) := by
  classical
  apply le_antisymm
  · intro a ha
    have hpa := (memGradedPartIdeal D P a).mp (TwoSidedIdeal.mem_asIdeal.mp ha)
    obtain ⟨s, hs⟩ := D.expand a
    rw [← hs]
    apply sum_mem
    intro q _
    obtain ⟨u, hu⟩ := D.unit_mem q
    have hc := D.mul_mem (unitInvMem D hu) (D.proj_mem q a)
    rw [inv_mul_cancel] at hc
    have h := Ideal.subset_span (s := (P : Set A) ∩ (D.component 1 : Set A))
      ⟨P.mul_mem_left _ _ (hpa q), hc⟩
    simpa [← mul_assoc] using (Ideal.span ((P : Set A) ∩ (D.component 1 : Set A))).mul_mem_left
      (u : A) h
  · apply Ideal.span_le.mpr
    rintro a ⟨ha, hc⟩
    apply TwoSidedIdeal.mem_asIdeal.mpr
    apply (memGradedPartIdeal D P a).mpr
    intro q
    rw [D.proj_homogeneous hc]
    split_ifs
    · exact ha
    · exact P.zero_mem

private theorem controlsOfGradedPrime (X : CrossedProduct R G A) (H : Subgroup G) [H.Normal]
    (P : TwoSidedIdeal A) (hP : Minimal IsPrimeTwoSided P)
    (hJ : IsPrimeTwoSided (gradedPartIdeal (coarsen X (QuotientGroup.mk' H)
      (QuotientGroup.mk'_surjective H)) P)) :
    Controls X H P.asIdeal := by
  let D := coarsen X (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  have heq : gradedPartIdeal D P = P :=
    le_antisymm (gradedPartIdealLe D P) (hP.2 hJ (gradedPartIdealLe D P))
  unfold Controls
  rw [← quotientComponentOne X H]
  change Ideal.span ((P : Set A) ∩ (D.component 1 : Set A)) = P.asIdeal
  rw [← gradedPartIdealSpan, heq]


section Bridge

variable {R G A Q : Type*} [Ring R] [Group G] [Ring A] [Group Q]

private theorem coefficientNoetherian (X : CrossedProduct R G A) [IsNoetherian R R]
    (H : Subgroup G) [H.Normal] [Finite H] :
    IsNoetherian (coefficientRing (coarsen X (QuotientGroup.mk' H)
      (QuotientGroup.mk'_surjective H)))
      (coefficientRing (coarsen X (QuotientGroup.mk' H)
        (QuotientGroup.mk'_surjective H))) := by
  classical
  let f := QuotientGroup.mk' H
  let D := coarsen X f (QuotientGroup.mk'_surjective H)
  let B := coefficientRing D
  have hB : B.toAddSubgroup = subgroupPart X H := quotientComponentOne X H
  have hco (r : R) : X.coeff r ∈ B := by
    change X.coeff r ∈ coarseComponent X f 1
    have hr : X.coeff r ∈ X.component 1 := by
      rw [← SetLike.mem_coe, ← X.coeff_range]
      exact ⟨r, rfl⟩
    simpa only [map_one] using origMemCoarse X f hr
  let c := X.coeff.codRestrict B hco
  letI : Module R B := Module.compHom B c
  letI : SMul R B := (inferInstance : Module R B).toSMul
  letI : IsScalarTower R B B := ⟨fun r x y => mul_assoc (c r) x y⟩
  let u (g : G) : Aˣ := (X.unit_mem g).choose
  have hu (g : G) : (u g : A) ∈ X.component g := (X.unit_mem g).choose_spec
  let w (g : H) : B := ⟨u g, by
    change (u g : A) ∈ B.toAddSubgroup
    rw [hB]
    exact AddSubgroup.mem_iSup_of_mem g (hu g)⟩
  let M := Submodule.span R (Set.range w)
  have hMT : M = ⊤ := by
    apply eq_top_iff.mpr
    intro a _
    have ha : (a : A) ∈ subgroupPart X H := hB ▸ a.property
    have hv (g : H) (b : A) (hb : b ∈ X.component g) :
        ∃ v : B, (v : A) = b ∧ v ∈ M := by
      let E := coarsen X (MonoidHom.id G) (fun x => ⟨x, rfl⟩)
      have he (q : G) : E.component q = X.component q := by
        apply le_antisymm
        · refine iSup_le fun i => ?_
          exact le_of_eq (congrArg X.component i.property)
        · exact le_iSup (fun i : {i // MonoidHom.id G i = q} => X.component i) ⟨q, rfl⟩
      have huinv : (↑(u g)⁻¹ : A) ∈ X.component ((g : G)⁻¹) := by
        have hgu : (u g : A) ∈ E.component g := (he g).symm ▸ hu g
        exact he _ ▸ unitInvMem E hgu
      have hcoeff := X.mul_mem hb huinv
      rw [mul_inv_cancel] at hcoeff
      have hr : b * (↑(u g)⁻¹ : A) ∈ Set.range X.coeff := by
        rw [X.coeff_range]
        exact hcoeff
      obtain ⟨r, hr⟩ := hr
      refine ⟨r • w g, ?_, M.smul_mem r (Submodule.subset_span ⟨g, rfl⟩)⟩
      change X.coeff r * (u g : A) = b
      rw [hr, mul_assoc, Units.inv_mul, mul_one]
    have hb (x : A) (hx : x ∈ subgroupPart X H) : ∃ v : B, (v : A) = x ∧ v ∈ M := by
      refine AddSubgroup.iSup_induction (fun g : H => X.component g)
        (C := fun x => ∃ v : B, (v : A) = x ∧ v ∈ M) hx hv ?_ ?_
      · exact ⟨0, rfl, M.zero_mem⟩
      · rintro b d ⟨v, rfl, hv⟩ ⟨z, rfl, hz⟩
        exact ⟨v + z, rfl, M.add_mem hv hz⟩
    obtain ⟨v, hv, hm⟩ := hb a ha
    exact (Subtype.ext hv : v = a) ▸ hm
  haveI : Module.Finite R B := Module.finite_def.mpr
    (Submodule.fg_def.mpr ⟨Set.range w, Set.finite_range w, hMT⟩)
  exact isNoetherian_of_tower R (inferInstance : IsNoetherian R B)

private noncomputable def degreeUnit (D : UnitGrading Q A) (q : Q) : Aˣ :=
  (D.unit_mem q).choose

private theorem degreeUnitMem (D : UnitGrading Q A) (q : Q) :
    (degreeUnit D q : A) ∈ D.component q := (D.unit_mem q).choose_spec

private noncomputable def degreeCoeff (D : UnitGrading Q A) (q : Q) (a : A) : coefficientRing D :=
  ⟨D.proj q a * (↑(degreeUnit D q)⁻¹ : A), by
    change D.proj q a * (↑(degreeUnit D q)⁻¹ : A) ∈ D.component 1
    simpa only [mul_inv_cancel] using
      D.mul_mem (D.proj_mem q a) (unitInvMem D (degreeUnitMem D q))⟩

private theorem degreeCoeffMul (D : UnitGrading Q A) (q : Q) (a : A) :
    (degreeCoeff D q a : A) * (degreeUnit D q : A) = D.proj q a := by
  change D.proj q a * (↑(degreeUnit D q)⁻¹ : A) * (degreeUnit D q : A) = _
  rw [mul_assoc, Units.inv_mul, mul_one]

private noncomputable def degreeConj (D : UnitGrading Q A) (q : Q) (c : coefficientRing D) :
    coefficientRing D :=
  ⟨(degreeUnit D q : A) * c * (↑(degreeUnit D q)⁻¹ : A), by
    change (degreeUnit D q : A) * c * (↑(degreeUnit D q)⁻¹ : A) ∈ D.component 1
    have hc : (c : A) ∈ D.component 1 := c.property
    simpa only [mul_one, mul_inv_cancel] using
      D.mul_mem (D.mul_mem (degreeUnitMem D q) hc) (unitInvMem D (degreeUnitMem D q))⟩

end Bridge


section Leading

variable {A Q : Type*} [Ring A] [Group Q]

private theorem maxFcSupport [LinearOrder (fc Q)] (S : Finset Q) (hS : 1 ∈ S) :
    ∃ x : fc Q, (x : Q) ∈ S ∧ ∀ s : fc Q, (s : Q) ∈ S → s ≤ x := by
  classical
  let U := S.preimage (fc Q).subtype (fc Q).subtype_injective.injOn
  have hU : U.Nonempty := ⟨1, Finset.mem_preimage.mpr hS⟩
  exact ⟨U.max' hU, Finset.mem_preimage.mp (U.max'_mem hU),
    fun s hs => U.le_max' s (Finset.mem_preimage.mpr hs)⟩

private theorem isolatedTermMem (D : UnitGrading Q A) (P J : TwoSidedIdeal A)
    (hJ : J = gradedPartIdeal D P) {a b : A}
    (hab : ∀ r : A, a * r * b ∈ J)
    {S T : Finset Q} (hS : ∑ s ∈ S, D.proj s a = a)
    (hT : ∑ t ∈ T, D.proj t b = b)
    {x y g : Q} (hx : x ∈ S) (hy : y ∈ T)
    (hiso : ∀ s ∈ S, ∀ t ∈ T, D.proj s a ∉ P → D.proj t b ∉ P →
      s * (g * t * g⁻¹) = x * y → s = x ∧ t = y)
    (hgxy : x * (g * y * g⁻¹) = x * y)
    {c : A} (hc : c ∈ D.component 1) :
    D.proj x a * (c * degreeUnit D g) * D.proj y b * (↑(degreeUnit D g)⁻¹ : A) ∈ P := by
  classical
  let u := degreeUnit D g
  let F (s t : Q) := D.proj s a * (c * u) * D.proj t b * (↑u⁻¹ : A)
  let k : A →+* A ⧸ P.asIdeal := Ideal.Quotient.mk _
  have hzero (v : A) : k v = 0 ↔ v ∈ P :=
    Ideal.Quotient.eq_zero_iff_mem.trans TwoSidedIdeal.mem_asIdeal
  have hdegree (s t : Q) : F s t ∈ D.component (s * (g * t * g⁻¹)) := by
    have hcg := D.mul_mem hc (degreeUnitMem D g)
    have h := D.mul_mem (D.mul_mem (D.mul_mem (D.proj_mem s a) hcg) (D.proj_mem t b))
      (unitInvMem D (degreeUnitMem D g))
    simpa only [one_mul, mul_assoc, F, u] using h
  have hterm (s t : Q) (hs : s ∈ S) (ht : t ∈ T)
      (hne : s ≠ x ∨ t ≠ y) : k (D.proj (x * y) (F s t)) = 0 := by
    rw [D.proj_homogeneous (hdegree s t)]
    split_ifs with he
    · apply (hzero _).mpr
      by_cases hsa : D.proj s a ∈ P
      · exact P.mul_mem_right _ _ (P.mul_mem_right _ _ (P.mul_mem_right _ _ hsa))
      by_cases htb : D.proj t b ∈ P
      · exact P.mul_mem_right _ _ (P.mul_mem_left _ _ htb)
      exact False.elim (hne.elim
        (fun h => h (hiso s hs t ht hsa htb he).1)
        (fun h => h (hiso s hs t ht hsa htb he).2))
    · exact map_zero k
  have hmem := hab (c * u)
  have hp : a * (c * u) * b * (↑u⁻¹ : A) ∈ gradedPartIdeal D P :=
    hJ ▸ J.mul_mem_right _ _ hmem
  have hp' := (hzero _).mpr ((memGradedPartIdeal D P _).mp hp (x * y))
  have hexp : a * (c * u) * b * (↑u⁻¹ : A) = ∑ s ∈ S, ∑ t ∈ T, F s t := by
    calc
      _ = (∑ s ∈ S, D.proj s a) * (c * u) * (∑ t ∈ T, D.proj t b) * (↑u⁻¹ : A) :=
        congrArg₂ (fun a b : A => a * (c * u) * b * (↑u⁻¹ : A)) hS.symm hT.symm
      _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro s hs
        rw [Finset.mul_sum, Finset.sum_mul]
  rw [hexp] at hp'
  simp only [map_sum] at hp'
  have hsingle : (∑ s ∈ S, ∑ t ∈ T, k (D.proj (x * y) (F s t))) =
      k (D.proj (x * y) (F x y)) := by
    rw [Finset.sum_eq_single_of_mem x hx, Finset.sum_eq_single_of_mem y hy]
    · intro t ht hty
      exact hterm x t hx ht (Or.inr hty)
    · intro s hs hsx
      exact Finset.sum_eq_zero fun t ht => hterm s t hs ht (Or.inl hsx)
  rw [hsingle, D.proj_homogeneous (hdegree x y), if_pos hgxy] at hp'
  exact (hzero (F x y)).mp hp'

private noncomputable def degreeConjInv (D : UnitGrading Q A) (q : Q) (c : coefficientRing D) :
    coefficientRing D :=
  ⟨(↑(degreeUnit D q)⁻¹ : A) * c * (degreeUnit D q : A), by
    change (↑(degreeUnit D q)⁻¹ : A) * c * (degreeUnit D q : A) ∈ D.component 1
    have hc : (c : A) ∈ D.component 1 := c.property
    simpa only [mul_one, inv_mul_cancel] using
      D.mul_mem (D.mul_mem (unitInvMem D (degreeUnitMem D q)) hc) (degreeUnitMem D q)⟩

private theorem primeTermNonmem (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    (p : TwoSidedIdeal (coefficientRing D)) (hp : IsPrimeTwoSided p)
    (hPp : TwoSidedIdeal.comap (coefficientRing D).subtype P ≤ p)
    {a b : A} (x y g : Q)
    (ha : degreeCoeff D x a ∉ p)
    (hb : degreeConj D x (degreeConj D g (degreeCoeff D y b)) ∉ p) :
    ∃ c : coefficientRing D,
      D.proj x a * ((c : A) * degreeUnit D g) * D.proj y b * (↑(degreeUnit D g)⁻¹ : A)
      ∉ P := by
  classical
  let ca := degreeCoeff D x a
  let cb := degreeCoeff D y b
  let d := degreeConj D x (degreeConj D g cb)
  have he : ∃ r : coefficientRing D, ca * r * d ∉ p := by
    by_contra! hn
    exact (hp.2 ca d hn).elim ha hb
  obtain ⟨r, hr⟩ := he
  refine ⟨degreeConjInv D x r, ?_⟩
  intro h
  let ux := degreeUnit D x
  let uy := degreeUnit D y
  let ug := degreeUnit D g
  let v : Aˣ := ux * ug * uy * ug⁻¹
  have hfactor :
      D.proj x a * ((degreeConjInv D x r : coefficientRing D) * (ug : A)) *
          D.proj y b * (↑ug⁻¹ : A) =
        ((ca * r * d : coefficientRing D) : A) * (v : A) := by
    change D.proj x a * (((degreeConjInv D x r : coefficientRing D) : A) * (ug : A)) *
          D.proj y b * (↑ug⁻¹ : A) = _
    rw [← degreeCoeffMul D x a, ← degreeCoeffMul D y b]
    simp only [degreeConjInv, degreeConj, d, v, Units.val_mul, Subring.coe_mul, mul_assoc,
      ca, cb, ux, uy, ug, Units.mul_inv_cancel_left, Units.inv_mul_cancel_left]
  have hmem : ((ca * r * d : coefficientRing D) : A) * (v : A) ∈ P := hfactor ▸ h
  have hcr : ((ca * r * d : coefficientRing D) : A) ∈ P := by
    simpa only [mul_assoc, Units.mul_inv, mul_one] using P.mul_mem_right _ (↑v⁻¹ : A) hmem
  exact hr (hPp hcr)

private theorem annihilatingPairImpossible (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    [LinearOrder (fc Q)] [MulLeftStrictMono (fc Q)] [MulRightStrictMono (fc Q)]
    (p : TwoSidedIdeal (coefficientRing D)) (hp : IsPrimeTwoSided p)
    (hPp : TwoSidedIdeal.comap (coefficientRing D).subtype P ≤ p)
    (K : Subgroup Q) [K.FiniteIndex]
    (hK : ∀ q ∈ K, ∀ c : coefficientRing D, c ∉ p → degreeConj D q c ∉ p)
    {a b : A} (ha : D.proj 1 a ∉ P) (hb : D.proj 1 b ∉ P)
    (hpa : ∀ q, D.proj q a ∉ P → q ∈ K ∧ degreeCoeff D q a ∉ p)
    (hpb : ∀ q, D.proj q b ∉ P → q ∈ K ∧ degreeCoeff D q b ∉ p)
    (hab : ∀ r : A, a * r * b ∈ gradedPartIdeal D P) : False := by
  classical
  obtain ⟨S, hS⟩ := D.expand a
  obtain ⟨T, hT⟩ := D.expand b
  have hsupport (a : A) (S : Finset Q) (hS : ∑ s ∈ S, D.proj s a = a)
      (q : Q) (hq : D.proj q a ∉ P) : q ∈ S := by
    by_contra hn
    have he : D.proj q a = 0 := by
      conv_lhs => rw [← hS]
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro s hs
      rw [D.proj_homogeneous (D.proj_mem s a)]
      simp only [if_neg (fun h : s = q => hn (h ▸ hs))]
    exact hq (he.symm ▸ P.zero_mem)
  let S' := S.filter fun s => D.proj s a ∉ P
  let T' := T.filter fun t => D.proj t b ∉ P
  obtain ⟨x, hx, hxmax⟩ := maxFcSupport S' (Finset.mem_filter.mpr ⟨hsupport a S hS 1 ha, ha⟩)
  obtain ⟨y, hy, hymax⟩ := maxFcSupport T' (Finset.mem_filter.mpr ⟨hsupport b T hT 1 hb, hb⟩)
  obtain ⟨g, hg, hiso⟩ := isolateSupport K S' T' x y hxmax hymax
  have hx' := Finset.mem_filter.mp hx
  have hy' := Finset.mem_filter.mp hy
  have hxa := hpa x hx'.2
  have hyb := hpb y hy'.2
  obtain ⟨c, hc⟩ := primeTermNonmem D P p hp hPp x y g hxa.2
    (hK x hxa.1 _ (hK g hg _ hyb.2))
  exact hc (isolatedTermMem D P (gradedPartIdeal D P) rfl hab hS hT hx'.1 hy'.1
    (fun s hs t ht hsa htb he =>
      (hiso s (Finset.mem_filter.mpr ⟨hs, hsa⟩) t (Finset.mem_filter.mpr ⟨ht, htb⟩)).mp he)
    ((hiso x hx y hy).mpr ⟨rfl, rfl⟩) c.property)

end Leading

private theorem memComap {R S : Type*} [Ring R] [Ring S]
    {f : R →+* S} {I : TwoSidedIdeal S} {x : R} :
    x ∈ I.comap f ↔ f x ∈ I :=
  TwoSidedIdeal.mem_comap f


section MinimalPrimes

variable {B : Type*} [Ring B]

private def MinimalPrimeOver (I : TwoSidedIdeal B) :=
  {P : TwoSidedIdeal B // Minimal (fun P => IsPrimeTwoSided P ∧ I ≤ P) P}

private theorem minimalPrimeOverFinite [IsNoetherian B B] (I : TwoSidedIdeal B) :
    Finite (MinimalPrimeOver I) := by
  obtain ⟨L, hL, hprod⟩ := finitePrimeList I
  have hmem (p : MinimalPrimeOver I) : p.val ∈ L := by
    obtain ⟨q, hq, hqp⟩ := primeOverContainsListed p.property.1.1 L
      (hprod.trans p.property.1.2)
    exact (le_antisymm hqp (p.property.2 (hL q hq) hqp)) ▸ hq
  let T : Set (TwoSidedIdeal B) := {q | q ∈ L}
  letI : Finite T := (List.finite_toSet L).to_subtype
  exact Finite.of_injective (fun p : MinimalPrimeOver I => (⟨p.val, hmem p⟩ :
    T)) (fun _ _ h =>
      Subtype.ext (congrArg (fun x : T => x.val) h))

private theorem minimalPrimeOverExists [IsNoetherian B B] (I : TwoSidedIdeal B)
    {p : TwoSidedIdeal B} (hp : IsPrimeTwoSided p) (hIp : I ≤ p) :
    ∃ q : MinimalPrimeOver I, q.val ≤ p := by
  obtain ⟨L, hL, hprod⟩ := finitePrimeList I
  let S : Set (TwoSidedIdeal B) := {q | q ∈ L ∧ q ≤ p}
  have hSf : S.Finite := (List.finite_toSet L).subset fun _ h => h.1
  obtain ⟨r, hr, hrp⟩ := primeOverContainsListed hp L (hprod.trans hIp)
  obtain ⟨q, hq, hmin⟩ := hSf.exists_minimal ⟨r, hr, hrp⟩
  refine ⟨⟨q, hL q hq.1, ?_⟩, hq.2⟩
  intro q' hq' hq'q
  obtain ⟨q'', hq'', hq''q'⟩ := primeOverContainsListed hq'.1 L (hprod.trans hq'.2)
  exact (hmin ⟨hq'', (hq''q'.trans hq'q).trans hq.2⟩ (hq''q'.trans hq'q)).trans hq''q'

private def intersectPrimes {I : TwoSidedIdeal B} (S : Set (MinimalPrimeOver I)) :
    TwoSidedIdeal B :=
  ⨅ p : S, p.val.val

private theorem memIntersectPrimes {I : TwoSidedIdeal B} {S : Set (MinimalPrimeOver I)} {c : B} :
    c ∈ intersectPrimes S ↔ ∀ p ∈ S, c ∈ p.val := by
  rw [intersectPrimes, TwoSidedIdeal.mem_iInf]
  exact Subtype.forall

private theorem primeListProductLe {L : List (TwoSidedIdeal B)} {p : TwoSidedIdeal B}
    (hp : p ∈ L) : primeListProduct L ≤ p := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    change twMul q (primeListProduct L) ≤ p
    rcases List.mem_cons.mp hp with h | h
    · subst q
      exact twMulLe.mpr fun x hx y _ => p.mul_mem_right x y hx
    · exact twMulLe.mpr fun x _ y hy => p.mul_mem_left x y (ih h hy)

private theorem intersectPrimesNotLe {I : TwoSidedIdeal B} [Finite (MinimalPrimeOver I)]
    {S : Set (MinimalPrimeOver I)} {p : MinimalPrimeOver I} (hp : p ∉ S) :
    ¬ intersectPrimes S ≤ p.val := by
  classical
  let L := S.toFinite.toFinset.toList.map Subtype.val
  have hL : primeListProduct L ≤ intersectPrimes S := by
    intro c hc
    apply memIntersectPrimes.mpr
    intro q hq
    exact primeListProductLe (List.mem_map.mpr
      ⟨q, by simpa using hq, rfl⟩) hc
  intro h
  obtain ⟨q, hq, hqp⟩ := primeOverContainsListed p.property.1.1 L (hL.trans h)
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  have he : r = p := Subtype.ext (le_antisymm hqp (p.property.2 r.property.1 hqp))
  exact hp (he ▸ ((S.toFinite.mem_toFinset).mp (Finset.mem_toList.mp hr)))

private theorem twMulReplicateLe {C : TwoSidedIdeal B} (L : List (TwoSidedIdeal B))
    (h : ∀ p ∈ L, C ≤ p) :
    primeListProduct (List.replicate L.length C) ≤ primeListProduct L := by
  induction L with
  | nil => exact le_rfl
  | cons p L ih =>
    exact twMulMono (h p List.mem_cons_self) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

end MinimalPrimes

section Invariant

variable {A Q : Type*} [Ring A] [Group Q]

private noncomputable def degreeAut (D : UnitGrading Q A) (q : Q) :
    coefficientRing D ≃+* coefficientRing D where
  toFun := degreeConj D q
  invFun := degreeConjInv D q
  left_inv c := by
    apply Subtype.ext
    change (↑(degreeUnit D q)⁻¹ : A) * ((degreeUnit D q : A) * c *
      (↑(degreeUnit D q)⁻¹ : A)) * (degreeUnit D q : A) = (c : A)
    simp only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  right_inv c := by
    apply Subtype.ext
    change (degreeUnit D q : A) * ((↑(degreeUnit D q)⁻¹ : A) * c *
      (degreeUnit D q : A)) * (↑(degreeUnit D q)⁻¹ : A) = (c : A)
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  map_mul' b c := by
    apply Subtype.ext
    change (degreeUnit D q : A) * ((b : A) * c) * (↑(degreeUnit D q)⁻¹ : A) =
      ((degreeUnit D q : A) * b * (↑(degreeUnit D q)⁻¹ : A)) *
        ((degreeUnit D q : A) * c * (↑(degreeUnit D q)⁻¹ : A))
    simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_add' b c := by
    apply Subtype.ext
    change (degreeUnit D q : A) * ((b : A) + c) * (↑(degreeUnit D q)⁻¹ : A) =
      (degreeUnit D q : A) * b * (↑(degreeUnit D q)⁻¹ : A) +
        (degreeUnit D q : A) * c * (↑(degreeUnit D q)⁻¹ : A)
    rw [mul_add, add_mul]

private def CoeffStable (D : UnitGrading Q A) (I : TwoSidedIdeal (coefficientRing D)) : Prop :=
  ∀ q, I ≤ I.comap (degreeAut D q).toRingHom

private theorem coeffStableTop (D : UnitGrading Q A) : CoeffStable D ⊤ :=
  fun q b _ => TwoSidedIdeal.mem_top _

set_option maxHeartbeats 800000 in
private theorem coeffStableMul (D : UnitGrading Q A) {I J : TwoSidedIdeal (coefficientRing D)}
    (hI : CoeffStable D I) (hJ : CoeffStable D J) : CoeffStable D (twMul I J) := by
  intro q
  refine twMulLe.mpr fun x hx y hy => ?_
  rw [TwoSidedIdeal.mem_comap]
  change (degreeAut D q) (x * y) ∈ twMul I J
  rw [map_mul]
  exact twMulLe.mp (show twMul I J ≤ twMul I J from le_rfl) _ (memComap.mp (hI q hx)) _ (memComap.mp (hJ q hy))

private theorem mulDegreeCoeff (D : UnitGrading Q A) (q : Q) (a : A)
    (b c : coefficientRing D) :
    (b : A) * D.proj q a * (c : A) =
      ((b * degreeCoeff D q a * degreeConj D q c : coefficientRing D) : A) *
        (degreeUnit D q : A) := by
  let u := degreeUnit D q
  rw [← degreeCoeffMul D q a]
  change (b : A) * ((degreeCoeff D q a : A) * (u : A)) * (c : A) =
    ((b : A) * (degreeCoeff D q a : A) * ((u : A) * c * (↑u⁻¹ : A))) * (u : A)
  simp only [mul_assoc, Units.inv_mul, mul_one]

private theorem coefficientInvariantPrime (D : UnitGrading Q A) {P : TwoSidedIdeal A}
    (hP : IsPrimeTwoSided P) {M N : TwoSidedIdeal (coefficientRing D)}
    (hN : CoeffStable D N)
    (hMN : twMul M N ≤ P.comap (coefficientRing D).subtype) :
    M ≤ P.comap (coefficientRing D).subtype ∨ N ≤ P.comap (coefficientRing D).subtype := by
  classical
  by_contra! h
  obtain ⟨b, hb, hbP⟩ := SetLike.not_le_iff_exists.mp h.1
  obtain ⟨c, hc, hcP⟩ := SetLike.not_le_iff_exists.mp h.2
  apply (hP.2 (b : A) (c : A) ?_).elim hbP hcP
  intro a
  obtain ⟨S, hS⟩ := D.expand a
  rw [← hS, Finset.mul_sum, Finset.sum_mul]
  apply P.asIdeal.sum_mem
  intro q hq
  rw [TwoSidedIdeal.mem_asIdeal, mulDegreeCoeff D q a b c]
  apply P.mul_mem_right
  change b * degreeCoeff D q a * degreeConj D q c ∈ P.comap (coefficientRing D).subtype
  apply hMN
  exact twMulLe.mp le_rfl _ (M.mul_mem_right _ _ hb) _ (memComap.mp (hN q hc))

private theorem coefficientIntersectionEq (D : UnitGrading Q A)
    [IsNoetherian (coefficientRing D) (coefficientRing D)] {P : TwoSidedIdeal A}
    (hP : IsPrimeTwoSided P)
    (hstable : CoeffStable D (intersectPrimes
      (I := P.comap (coefficientRing D).subtype) Set.univ)) :
    intersectPrimes (I := P.comap (coefficientRing D).subtype) Set.univ =
      P.comap (coefficientRing D).subtype := by
  let I := P.comap (coefficientRing D).subtype
  let C := intersectPrimes (I := I) Set.univ
  obtain ⟨L, hL, hprod⟩ := finitePrimeList I
  have hCL (p : TwoSidedIdeal (coefficientRing D)) (hp : p ∈ L) : C ≤ p := by
    obtain ⟨q, hq⟩ := minimalPrimeOverExists I (hL p hp).1 (hL p hp).2
    exact fun x hx => hq (memIntersectPrimes.mp hx q (Set.mem_univ q))
  have hpow : primeListProduct (List.replicate L.length C) ≤ I :=
    (twMulReplicateLe L hCL).trans hprod
  have hproper : I ≠ ⊤ := by
    intro he
    have h1 : (1 : coefficientRing D) ∈ I := he.symm ▸ TwoSidedIdeal.mem_top _
    exact hP.1 ((TwoSidedIdeal.one_mem_iff P).mp h1)
  have hcancel (n : ℕ) : primeListProduct (List.replicate n C) ≤ I → C ≤ I := by
    induction n with
    | zero => exact fun h => False.elim (hproper (top_le_iff.mp h))
    | succ n ih =>
      intro h
      change twMul C (primeListProduct (List.replicate n C)) ≤ I at h
      have hstablePow (k : ℕ) : CoeffStable D (primeListProduct (List.replicate k C)) := by
        induction k with
        | zero => exact coeffStableTop D
        | succ k ih => exact coeffStableMul D hstable ih
      exact (coefficientInvariantPrime D hP (hstablePow n) h).elim id ih
  exact le_antisymm (hcancel L.length hpow)
    (fun x hx => memIntersectPrimes.mpr fun p _ => p.property.1.2 hx)

end Invariant

section PrimeAction

variable {A Q : Type*} [Ring A] [Group Q]

private theorem degreeAutPreservesContraction (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    (q : Q) : (P.comap (coefficientRing D).subtype).comap (degreeAut D q).toRingHom =
      P.comap (coefficientRing D).subtype := by
  ext c
  let u := degreeUnit D q
  simp only [TwoSidedIdeal.mem_comap]
  change (u : A) * (c : A) * (↑u⁻¹ : A) ∈ P ↔ (c : A) ∈ P
  constructor
  · intro hc
    simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using
      P.mul_mem_left (↑u⁻¹ : A) _ (P.mul_mem_right _ (u : A) hc)
  · intro hc
    exact P.mul_mem_right _ _ (P.mul_mem_left _ _ hc)

private theorem primeComapEquiv {B : Type*} [Ring B]
    (e : B ≃+* B) {p : TwoSidedIdeal B} (hp : IsPrimeTwoSided p) :
    IsPrimeTwoSided (p.comap e.toRingHom) := by
  refine ⟨?_, ?_⟩
  · intro ht
    apply hp.1
    refine top_le_iff.mp ?_
    intro c _
    obtain ⟨a, rfl⟩ := e.surjective c
    have h : a ∈ p.comap e.toRingHom := ht.symm ▸ TwoSidedIdeal.mem_top _
    exact memComap.mp h
  · intro a b hab
    simp only [TwoSidedIdeal.mem_comap, RingEquiv.coe_toRingHom] at hab ⊢
    exact hp.2 (e a) (e b) fun r => by
      obtain ⟨r, rfl⟩ := e.surjective r
      change e.toRingHom a * e.toRingHom r * e.toRingHom b ∈ p
      simpa only [map_mul] using hab r

private theorem minimalPrimeComap {B : Type*} [Ring B]
    (e : B ≃+* B) {I : TwoSidedIdeal B} (he : I.comap e.toRingHom = I)
    (p : MinimalPrimeOver I) :
    Minimal (fun q => IsPrimeTwoSided q ∧ I ≤ q) (p.val.comap e.toRingHom) := by
  have he' : I.comap e.symm.toRingHom = I := by
    ext c
    rw [TwoSidedIdeal.mem_comap]
    change e.symm c ∈ I ↔ c ∈ I
    have h : ∀ x, e x ∈ I ↔ x ∈ I := fun x => by
      change e.toRingHom x ∈ I ↔ x ∈ I
      rw [← TwoSidedIdeal.mem_comap e.toRingHom, he]
    simpa using (h (e.symm c)).symm
  refine ⟨⟨primeComapEquiv e p.property.1.1, ?_⟩, ?_⟩
  · intro c hc
    have hc' : c ∈ I.comap e.toRingHom := he.symm ▸ hc
    exact memComap.mpr (p.property.1.2 (memComap.mp hc'))
  · intro q hq hqp
    have hqp' : q.comap e.symm.toRingHom ≤ p.val := by
      intro c hc
      have h := memComap.mp (hqp (memComap.mp hc))
      change e (e.symm c) ∈ p.val at h
      simpa only [RingEquiv.apply_symm_apply] using h
    have hiq : I ≤ q.comap e.symm.toRingHom := fun c hc =>
      memComap.mpr (hq.2 (memComap.mp
        (show c ∈ I.comap e.symm.toRingHom from he'.symm ▸ hc)))
    have hh := p.property.2 ⟨primeComapEquiv e.symm hq.1, hiq⟩ hqp'
    intro c hc
    have h := memComap.mp (hh (memComap.mp hc))
    change e.symm (e c) ∈ q at h
    simpa only [RingEquiv.symm_apply_apply] using h

private noncomputable def primeDegree (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    (q : Q) (p : MinimalPrimeOver (P.comap (coefficientRing D).subtype)) :
    MinimalPrimeOver (P.comap (coefficientRing D).subtype) :=
  ⟨p.val.comap (degreeAut D q).toRingHom,
    minimalPrimeComap (degreeAut D q) (degreeAutPreservesContraction D P q) p⟩

private theorem stableAllMinimalPrimes (D : UnitGrading Q A) (P : TwoSidedIdeal A) :
    CoeffStable D (intersectPrimes (I := P.comap (coefficientRing D).subtype) Set.univ) := by
  intro q c hc
  rw [TwoSidedIdeal.mem_comap]
  apply memIntersectPrimes.mpr
  intro p _
  exact memComap.mp (memIntersectPrimes.mp hc (primeDegree D P q p) (Set.mem_univ _))

private theorem sameDegreeConjMem (D : UnitGrading Q A) {q : Q} {u v : Aˣ}
    (hu : (u : A) ∈ D.component q) (hv : (v : A) ∈ D.component q)
    (p : TwoSidedIdeal (coefficientRing D)) {c d : coefficientRing D}
    (he : (d : A) = (u : A) * (c : A) * (↑u⁻¹ : A))
    {d' : coefficientRing D} (he' : (d' : A) = (v : A) * (c : A) * (↑v⁻¹ : A)) :
    d ∈ p ↔ d' ∈ p := by
  have h (u v : Aˣ) (hu : (u : A) ∈ D.component q) (hv : (v : A) ∈ D.component q)
      (d d' : coefficientRing D)
      (he : (d : A) = (u : A) * (c : A) * (↑u⁻¹ : A))
      (he' : (d' : A) = (v : A) * (c : A) * (↑v⁻¹ : A))
      (hd : d ∈ p) : d' ∈ p := by
    let a : coefficientRing D := ⟨(v : A) * (↑u⁻¹ : A), by
      change (v : A) * (↑u⁻¹ : A) ∈ D.component 1
      simpa only [mul_inv_cancel] using D.mul_mem hv (unitInvMem D hu)⟩
    let b : coefficientRing D := ⟨(u : A) * (↑v⁻¹ : A), by
      change (u : A) * (↑v⁻¹ : A) ∈ D.component 1
      simpa only [mul_inv_cancel] using D.mul_mem hu (unitInvMem D hv)⟩
    have hab : a * d * b = d' := by
      apply Subtype.ext
      change (v : A) * (↑u⁻¹ : A) * (d : A) * ((u : A) * (↑v⁻¹ : A)) = (d' : A)
      rw [he, he']
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    exact hab ▸ p.mul_mem_right _ _ (p.mul_mem_left _ _ hd)
  exact ⟨h u v hu hv d d' he he', h v u hv hu d' d he' he⟩

private theorem primeDegreeOne (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    (p : MinimalPrimeOver (P.comap (coefficientRing D).subtype)) : primeDegree D P 1 p = p := by
  apply Subtype.ext
  ext c
  simp only [primeDegree, TwoSidedIdeal.mem_comap]
  exact sameDegreeConjMem D (degreeUnitMem D 1) (show ((1 : Aˣ) : A) ∈ D.component 1 from D.one_mem)
    p.val (c := c) (d := degreeConj D 1 c) rfl (d' := c) (by simp)

private theorem primeDegreeMul (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    (p : MinimalPrimeOver (P.comap (coefficientRing D).subtype)) (q r : Q) :
    primeDegree D P (q * r) p = primeDegree D P r (primeDegree D P q p) := by
  apply Subtype.ext
  ext c
  simp only [primeDegree, TwoSidedIdeal.mem_comap]
  change degreeConj D (q * r) c ∈ p.val ↔ degreeConj D q (degreeConj D r c) ∈ p.val
  refine sameDegreeConjMem D (v := degreeUnit D q * degreeUnit D r)
    (degreeUnitMem D (q * r))
    (D.mul_mem (degreeUnitMem D q) (degreeUnitMem D r)) p.val rfl ?_
  simp only [degreeConj, Units.val_mul, mul_inv_rev, mul_assoc]

private noncomputable def primeMulAction (D : UnitGrading Q A) (P : TwoSidedIdeal A) :
    MulAction Q (MinimalPrimeOver (P.comap (coefficientRing D).subtype)) where
  smul q p := primeDegree D P q⁻¹ p
  one_smul p := by
    change primeDegree D P (1 : Q)⁻¹ p = p
    rw [inv_one, primeDegreeOne]
  mul_smul q r p := by
    change primeDegree D P (q * r)⁻¹ p = primeDegree D P q⁻¹ (primeDegree D P r⁻¹ p)
    rw [mul_inv_rev, primeDegreeMul]

end PrimeAction

section PrimeOrbit

open MulAction

variable {A Q : Type*} [Ring A] [Group Q]

private theorem primeOrbitAll (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    [IsNoetherian (coefficientRing D) (coefficientRing D)] (hP : IsPrimeTwoSided P)
    (p t : MinimalPrimeOver (P.comap (coefficientRing D).subtype)) :
    letI := primeMulAction D P
    t ∈ orbit Q p := by
  letI := primeMulAction D P
  let I := P.comap (coefficientRing D).subtype
  let T := MinimalPrimeOver I
  letI : Finite T := minimalPrimeOverFinite I
  let S : Set T := orbit Q p
  have hS (U : Set T) (hU : ∀ q : Q, ∀ t ∈ U, q • t ∈ U) :
      CoeffStable D (intersectPrimes U) := by
    intro q c hc
    rw [TwoSidedIdeal.mem_comap]
    apply memIntersectPrimes.mpr
    intro t ht
    have he : primeDegree D P q t = q⁻¹ • t := by
      change primeDegree D P q t = primeDegree D P (q⁻¹)⁻¹ t
      rw [inv_inv]
    exact memComap.mp
      (memIntersectPrimes.mp hc (primeDegree D P q t) (he.symm ▸ hU q⁻¹ t ht))
  have hOrbit (q : Q) (t : T) (ht : t ∈ S) : q • t ∈ S := by
    obtain ⟨r, rfl⟩ := mem_orbit_iff.mp ht
    exact ⟨q * r, mul_smul q r p⟩
  have hCompl (q : Q) (t : T) (ht : t ∈ Sᶜ) : q • t ∈ Sᶜ := by
    intro h
    exact ht (by simpa only [inv_smul_smul] using hOrbit q⁻¹ (q • t) h)
  have hprod : twMul (intersectPrimes S) (intersectPrimes Sᶜ) ≤ I := by
    refine le_trans ?_ (coefficientIntersectionEq D hP (stableAllMinimalPrimes D P)).le
    apply twMulLe.mpr
    intro x hx y hy
    apply memIntersectPrimes.mpr
    intro v _
    by_cases hv : v ∈ S
    · exact v.val.mul_mem_right _ _ (memIntersectPrimes.mp hx v hv)
    · exact v.val.mul_mem_left _ _ (memIntersectPrimes.mp hy v hv)
  by_contra ht
  rcases coefficientInvariantPrime D hP (hS Sᶜ hCompl) hprod with h | h
  · exact intersectPrimesNotLe ht (h.trans t.property.1.2)
  · exact intersectPrimesNotLe (p := p) (by
      intro hn
      exact hn (mem_orbit_self p)) (h.trans p.property.1.2)

private theorem stabilizerDegreePreserves (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    (p : MinimalPrimeOver (P.comap (coefficientRing D).subtype)) :
    letI := primeMulAction D P
    ∀ q ∈ stabilizer Q p, ∀ c : coefficientRing D, c ∉ p.val → degreeConj D q c ∉ p.val := by
  letI := primeMulAction D P
  intro q hq c hc hmem
  have he := mem_stabilizer_iff.mp ((stabilizer Q p).inv_mem hq)
  change primeDegree D P (q⁻¹)⁻¹ p = p at he
  rw [inv_inv] at he
  have hm : c ∈ (primeDegree D P q p).val := memComap.mpr hmem
  exact hc (he ▸ hm)

private theorem degreeCoeffMem (D : UnitGrading Q A) (P : TwoSidedIdeal A) (q : Q) (a : A) :
    degreeCoeff D q a ∈ P.comap (coefficientRing D).subtype ↔ D.proj q a ∈ P := by
  constructor
  · intro h
    rw [TwoSidedIdeal.mem_comap] at h
    rw [← degreeCoeffMul D q a]
    exact P.mul_mem_right _ _ h
  · intro h
    exact memComap.mpr (P.mul_mem_right _ _ h)

private theorem shiftToIdentity (D : UnitGrading Q A) (P : TwoSidedIdeal A) {a : A}
    (ha : a ∉ gradedPartIdeal D P) :
    ∃ u : Aˣ, D.proj 1 (a * (u : A)) ∉ P := by
  classical
  obtain ⟨q, hq⟩ := not_forall.mp (fun h => ha ((memGradedPartIdeal D P a).mpr h))
  let u := degreeUnit D q
  refine ⟨u⁻¹, ?_⟩
  rw [← mul_inv_cancel q, projMulRight D (unitInvMem D (degreeUnitMem D q)) q a]
  intro h
  exact hq (by simpa only [u, mul_assoc, Units.inv_mul, mul_one] using
    P.mul_mem_right _ (u : A) h)

end PrimeOrbit

section IsolatePrime

open MulAction

variable {A Q : Type*} [Ring A] [Group Q]

private theorem degreeCoeffSandwich (D : UnitGrading Q A) (q : Q) (a : A)
    (b c : coefficientRing D) :
    degreeCoeff D q ((b : A) * a * (c : A)) =
      b * degreeCoeff D q a * degreeConj D q c := by
  have hb : (b : A) ∈ D.component 1 := b.property
  have hc : (c : A) ∈ D.component 1 := c.property
  have hproj : D.proj q ((b : A) * a * (c : A)) = (b : A) * D.proj q a * (c : A) := by
    rw [← mul_one q, projMulRight D hc, mul_one]
    rw [← one_mul q, projMulLeft D hb]
    simp only [one_mul]
  apply Subtype.ext
  change D.proj q ((b : A) * a * (c : A)) * (↑(degreeUnit D q)⁻¹ : A) = _
  rw [hproj, mulDegreeCoeff D q a b c, mul_assoc, Units.mul_inv, mul_one]

private theorem cutToPrime (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    [IsNoetherian (coefficientRing D) (coefficientRing D)] (hP : IsPrimeTwoSided P)
    (p : MinimalPrimeOver (P.comap (coefficientRing D).subtype)) (a : A)
    (ha : degreeCoeff D 1 a ∉ p.val) :
    letI := primeMulAction D P
    ∃ l r : coefficientRing D, D.proj 1 ((l : A) * a * (r : A)) ∉ P ∧
      ∀ q, D.proj q ((l : A) * a * (r : A)) ∉ P →
        q ∈ stabilizer Q p ∧ degreeCoeff D q ((l : A) * a * (r : A)) ∉ p.val := by
  letI := primeMulAction D P
  let I := P.comap (coefficientRing D).subtype
  let T := MinimalPrimeOver I
  letI : Finite T := minimalPrimeOverFinite I
  let S : Set T := {t | t ≠ p}
  let N := intersectPrimes S
  have hp : IsPrimeTwoSided p.val := p.property.1.1
  obtain ⟨z, hz, hzp⟩ := SetLike.not_le_iff_exists.mp
    (intersectPrimesNotLe (p := p) (S := S) (fun h => h rfl))
  have hE (b : coefficientRing D) (hbn : b ∈ N) (hbp : b ∈ p.val) : b ∈ I := by
    dsimp only [I]
    rw [← coefficientIntersectionEq D hP (stableAllMinimalPrimes D P)]
    apply memIntersectPrimes.mpr
    intro t _
    by_cases ht : t = p
    · simpa only [ht] using hbp
    · exact memIntersectPrimes.mp hbn t ht
  obtain ⟨v, hv⟩ : ∃ v, z * v * degreeCoeff D 1 a ∉ p.val := by
    by_contra! h
    exact (hp.2 _ _ h).elim hzp ha
  obtain ⟨w, hw⟩ : ∃ w, (z * v * degreeCoeff D 1 a) * w * degreeConj D 1 z ∉ p.val := by
    by_contra! h
    apply (hp.2 _ _ h).elim hv
    exact stabilizerDegreePreserves D P p 1 (one_mem _) _ hzp
  let l := z * v
  let r := (degreeAut D 1).symm w * z
  have hl : l ∈ N := N.mul_mem_right _ _ hz
  have hr : r ∈ N := N.mul_mem_left _ _ hz
  refine ⟨l, r, ?_, ?_⟩
  · intro h
    have he := (degreeCoeffMem D P 1 _).mpr h
    rw [degreeCoeffSandwich] at he
    change l * degreeCoeff D 1 a * degreeAut D 1 ((degreeAut D 1).symm w * z) ∈ I at he
    rw [map_mul, RingEquiv.apply_symm_apply] at he
    change l * degreeCoeff D 1 a * (w * degreeConj D 1 z) ∈ I at he
    exact hw (by simpa only [mul_assoc, l] using p.property.1.2 he)
  · intro q hq
    have hn := mt (degreeCoeffMem D P q _).mp hq
    rw [degreeCoeffSandwich] at hn ⊢
    have hN : l * degreeCoeff D q a * degreeConj D q r ∈ N :=
      N.mul_mem_right _ _ (N.mul_mem_right _ _ hl)
    refine ⟨?_, fun hp => hn (hE _ hN hp)⟩
    by_contra hq'
    have hne : primeDegree D P q p ≠ p := by
      intro he
      apply hq'
      apply (stabilizer Q p).inv_mem_iff.mp
      apply mem_stabilizer_iff.mpr
      change primeDegree D P (q⁻¹)⁻¹ p = p
      simpa only [inv_inv] using he
    have hrp : degreeConj D q r ∈ p.val := memComap.mp
      (memIntersectPrimes.mp hr (primeDegree D P q p) hne)
    exact hn (hE _ hN (p.val.mul_mem_left _ _ hrp))

end IsolatePrime

section Witness

open MulAction

variable {A Q : Type*} [Ring A] [Group Q]

private noncomputable def identityProjection (D : UnitGrading Q A) (a : A) :
    coefficientRing D :=
  ⟨D.proj 1 a, D.proj_mem 1 a⟩

private theorem degreeOneCoeffMem (D : UnitGrading Q A)
    (p : TwoSidedIdeal (coefficientRing D)) (a : A) :
    degreeCoeff D 1 a ∈ p ↔ identityProjection D a ∈ p := by
  let u : coefficientRing D := ⟨degreeUnit D 1, degreeUnitMem D 1⟩
  let v : coefficientRing D := ⟨↑(degreeUnit D 1)⁻¹, by
    change (↑(degreeUnit D 1)⁻¹ : A) ∈ D.component 1
    simpa only [inv_one] using unitInvMem D (degreeUnitMem D 1)⟩
  have huv : u * v = 1 := Subtype.ext (Units.mul_inv (degreeUnit D 1))
  have he : degreeCoeff D 1 a * u = identityProjection D a :=
    Subtype.ext (degreeCoeffMul D 1 a)
  rw [← he]
  constructor
  · exact fun h => p.mul_mem_right _ _ h
  · intro h
    simpa only [mul_assoc, huv, mul_one] using p.mul_mem_right _ v h

private theorem identityProjectionConj (D : UnitGrading Q A) (q : Q) (a : A) :
    identityProjection D ((degreeUnit D q : A) * a * (↑(degreeUnit D q)⁻¹ : A)) =
      degreeConj D q (identityProjection D a) := by
  let u := degreeUnit D q
  apply Subtype.ext
  change D.proj 1 ((u : A) * a * (↑u⁻¹ : A)) = (u : A) * D.proj 1 a * (↑u⁻¹ : A)
  have hl := projMulLeft D (degreeUnitMem D q) 1 a
  rw [mul_one] at hl
  have hr := projMulRight D (unitInvMem D (degreeUnitMem D q)) q ((u : A) * a)
  rw [mul_inv_cancel] at hr
  rw [hr, hl]

private theorem annihilatingPairWitness (D : UnitGrading Q A) (P : TwoSidedIdeal A)
    [IsNoetherian (coefficientRing D) (coefficientRing D)] (hP : IsPrimeTwoSided P)
    {a b : A} (ha : a ∉ gradedPartIdeal D P) (hb : b ∉ gradedPartIdeal D P)
    (hab : ∀ r : A, a * r * b ∈ gradedPartIdeal D P) :
    ∃ (p : TwoSidedIdeal (coefficientRing D)),
      IsPrimeTwoSided p ∧ P.comap (coefficientRing D).subtype ≤ p ∧
      ∃ K : Subgroup Q, K.FiniteIndex ∧
        (∀ q ∈ K, ∀ c : coefficientRing D, c ∉ p → degreeConj D q c ∉ p) ∧
        ∃ a' b' : A, D.proj 1 a' ∉ P ∧ D.proj 1 b' ∉ P ∧
          (∀ q, D.proj q a' ∉ P → q ∈ K ∧ degreeCoeff D q a' ∉ p) ∧
          (∀ q, D.proj q b' ∉ P → q ∈ K ∧ degreeCoeff D q b' ∉ p) ∧
          (∀ r : A, a' * r * b' ∈ gradedPartIdeal D P) := by
  classical
  let J := gradedPartIdeal D P
  let I := P.comap (coefficientRing D).subtype
  let T := MinimalPrimeOver I
  letI := primeMulAction D P
  letI : Finite T := minimalPrimeOverFinite I
  have havoid {x : A} (hx : D.proj 1 x ∉ P) :
      ∃ p : T, identityProjection D x ∉ p.val := by
    by_contra! h
    apply hx
    change identityProjection D x ∈ P.comap (coefficientRing D).subtype
    rw [← coefficientIntersectionEq D hP (stableAllMinimalPrimes D P)]
    exact memIntersectPrimes.mpr fun p _ => h p
  obtain ⟨u, hu⟩ := shiftToIdentity D P ha
  obtain ⟨v, hv⟩ := shiftToIdentity D P hb
  let a₁ := a * (u : A)
  let b₁ := b * (v : A)
  obtain ⟨p, hp⟩ := havoid hu
  obtain ⟨t, ht⟩ := havoid hv
  obtain ⟨q, hq⟩ := mem_orbit_iff.mp (primeOrbitAll D P hP t p)
  let w := degreeUnit D q
  let b₂ := (w : A) * b₁ * (↑w⁻¹ : A)
  have hqt : primeDegree D P q p = t := by
    have h : q⁻¹ • p = t := by rw [← hq, inv_smul_smul]
    change primeDegree D P (q⁻¹)⁻¹ p = t at h
    simpa only [inv_inv] using h
  have hb₂ : degreeCoeff D 1 b₂ ∉ p.val := by
    intro hc
    have hmem := (degreeOneCoeffMem D p.val b₂).mp hc
    change identityProjection D ((w : A) * b₁ * (↑w⁻¹ : A)) ∈ p.val at hmem
    rw [identityProjectionConj] at hmem
    have ht' : identityProjection D b₁ ∈ (primeDegree D P q p).val := memComap.mpr hmem
    exact ht (hqt ▸ ht')
  obtain ⟨la, ra, ha', hpa⟩ := cutToPrime D P hP p a₁
    (mt (degreeOneCoeffMem D p.val a₁).mp hp)
  obtain ⟨lb, rb, hb', hpb⟩ := cutToPrime D P hP p b₂ hb₂
  let K := stabilizer Q p
  have hK : K.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr
    (Finite.of_equiv (orbit Q p) (orbitEquivQuotientStabilizer Q p))
  refine ⟨p.val, p.property.1.1, p.property.1.2, K, hK, stabilizerDegreePreserves D P p,
    (la : A) * a₁ * (ra : A), (lb : A) * b₂ * (rb : A), ha', hb', hpa, hpb, ?_⟩
  have hab₁ (r : A) : a₁ * r * b₁ ∈ J := by
    simpa only [a₁, b₁, mul_assoc] using J.mul_mem_right _ (v : A) (hab ((u : A) * r))
  have hab₂ (r : A) : a₁ * r * b₂ ∈ J := by
    simpa only [b₂, mul_assoc] using J.mul_mem_right _ (↑w⁻¹ : A) (hab₁ (r * (w : A)))
  intro r
  simpa only [mul_assoc] using J.mul_mem_left (la : A) _
    (J.mul_mem_right _ (rb : A) (hab₂ ((ra : A) * r * (lb : A))))

end Witness

end Mo125213


theorem OMA.solution : type_of% @OMA.S_mo_125213.main := by
  classical
  intro R G A _ _ _ _ hpoly X P hP
  have hall := Mo125213.virtuallyPolycyclicSubgroupFg hpoly
  obtain ⟨H, hnorm, hfin, hH⟩ := Mo125213.finiteNormalFcTorsion hall
  letI : H.Normal := hnorm
  letI : Finite H := hfin
  refine ⟨H, hfin, Mo125213.controlsOfGradedPrime X H P hP ?_⟩
  let D := Mo125213.coarsen X (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)
  letI : IsNoetherian (Mo125213.coefficientRing D) (Mo125213.coefficientRing D) :=
    Mo125213.coefficientNoetherian X H
  obtain ⟨o, hl, hr⟩ := Mo125213.orderFcQuotient hall hH
  letI := o
  letI := hl
  letI := hr
  refine ⟨?_, ?_⟩
  · intro htop
    have hp := Mo125213.gradedPartIdealLe D P
    change Mo125213.gradedPartIdeal D P = ⊤ at htop
    rw [htop] at hp
    exact hP.1.1 (top_le_iff.mp hp)
  · intro a b hab
    by_contra! hbad
    obtain ⟨p, hp, hPp, K, hfinK, hK, a', b', ha, hb, hpa, hpb, hab'⟩ :=
      Mo125213.annihilatingPairWitness D P hP.1 hbad.1 hbad.2 hab
    letI := hfinK
    exact Mo125213.annihilatingPairImpossible D P p hp hPp K hK ha hb hpa hpb hab'
