import OMAStatements.S_mo_33928
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.LocalAtTarget

/- Crux (carrier_proper_preconnected).
∀ (Y : Set (Bits × ℝ)),
  (∀ K ⊆ Y, IsPreconnected K → K.Subsingleton) →
  ∀ H : Set Carrier, H ⊆ chartOpenᶜ ∪ chart '' Y → IsPreconnected H →
    closure H ≠ univ → H.Subsingleton
-/

open Set Filter TopologicalSpace Topology
open scoped Filter Topology

namespace MO33928

universe u

private def Bridges {C : Type*} [TopologicalSpace C] (F : Set (C × ℝ)) : Prop :=
  ∀ (U : Set C) (a b : ℝ) (A B : Set (C × ℝ)),
    IsOpen U → IsOpen A → IsOpen B → Disjoint A B →
    U ×ˢ Ioo a b \ F ⊆ A ∪ B →
    ∀ c ∈ U, ∀ r ∈ Ioo a b, ∀ s ∈ Ioo a b,
      (c, r) ∈ A → (c, s) ∈ B → False

private theorem barrier_complement_fiber {C : Type*} [TopologicalSpace C]
    [IsCompletelyMetrizableSpace C] (F : ℕ → Set (C × ℝ))
    (hF : ∀ n, IsClosed (F n)) (hbridge : ∀ n, Bridges (F n))
    (Y : Set (C × ℝ)) (hY : Y = (⋃ n, F n)ᶜ)
    (hd : ∀ c, Dense {r : ℝ | (c, r) ∈ Y})
    (A B : Set (C × ℝ)) (hA : IsOpen A) (hB : IsOpen B)
    (hcov : Y ⊆ A ∪ B) (hdis : Y ∩ (A ∩ B) = ∅) :
    ∀ c r s, (c, r) ∈ Y ∩ A → (c, s) ∈ Y ∩ B → False := by
  have hdY : Dense Y := by
    intro x
    have hf : Continuous (fun t : ℝ => (x.1, t)) :=
      continuous_const.prodMk continuous_id
    have hx := mem_closure_image hf.continuousAt (hd x.1 x.2)
    exact closure_mono (image_subset_iff.mpr fun _ ht => ht) hx
  let P := closure (Y ∩ A)
  let Q := closure (Y ∩ B)
  have hpq : P ∪ Q = univ := by
    have hc : (Y ∩ A) ∪ (Y ∩ B) = Y := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hcov]
    change closure (Y ∩ A) ∪ closure (Y ∩ B) = univ
    rw [← closure_union, hc, hdY.closure_eq]
  have hside {E G : Set (C × ℝ)} (hE : IsOpen E) (hEG : Y ∩ (E ∩ G) = ∅) :
      Y ∩ E ⊆ (closure (Y ∩ G))ᶜ := by
    intro x hx hcl
    obtain ⟨z, hzE, hzY, hzG⟩ := mem_closure_iff.mp hcl E hE hx.2
    have : z ∈ Y ∩ (E ∩ G) := ⟨hzY, hzE, hzG⟩
    simp [hEG] at this
  have hab : Y ∩ (B ∩ A) = ∅ := by simpa [inter_comm B A] using hdis
  have hPA : Y ∩ A ⊆ Qᶜ := hside hA hdis
  have hQB : Y ∩ B ⊆ Pᶜ := hside hB hab
  have hsep : Disjoint Qᶜ Pᶜ := by
    rw [Set.disjoint_iff_inter_eq_empty, ← compl_union, union_comm, hpq, compl_univ]
  have hD : P ∩ Q ⊆ ⋃ n, F n := by
    intro x hx
    by_contra hn
    have hy : x ∈ Y := by rwa [hY]
    rcases hcov hy with ha | hb
    · exact hPA ⟨hy, ha⟩ hx.2
    · exact hQB ⟨hy, hb⟩ hx.1
  have hempty : P ∩ Q = ∅ := by
    by_contra hne
    let D := P ∩ Q
    have hclosed : IsClosed D := isClosed_closure.inter isClosed_closure
    let : IsCompletelyMetrizableSpace D := hclosed.isCompletelyMetrizableSpace
    let : Nonempty D := nonempty_subtype.mpr (nonempty_iff_ne_empty.mpr hne)
    let T : ℕ → Set D := fun n => Subtype.val ⁻¹' F n
    have hT : ⋃ n, T n = univ := by
      refine eq_univ_of_forall fun x => ?_
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hD x.property)
      exact mem_iUnion.mpr ⟨n, hn⟩
    obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
      (fun n => (hF n).preimage continuous_subtype_val) hT
    obtain ⟨O, hO, hOE⟩ := isOpen_induced_iff.mp
      (isOpen_interior : IsOpen (interior (T n)))
    have hxO : (x : C × ℝ) ∈ O := by
      change x ∈ Subtype.val ⁻¹' O
      rwa [hOE]
    obtain ⟨U, V, hU, hxc, hV, hxr, huv⟩ :=
      mem_nhds_prod_iff'.mp (hO.mem_nhds hxO)
    obtain ⟨a, b, hxab, habV⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hxr)
    have hcover : U ×ˢ Ioo a b \ F n ⊆ Qᶜ ∪ Pᶜ := by
      intro z hz
      by_contra hz'
      have hzD : z ∈ D := by simpa [D, and_comm] using hz'
      have hzO : z ∈ O := huv ⟨hz.1.1, habV hz.1.2⟩
      have hzI : (⟨z, hzD⟩ : D) ∈ interior (T n) := by
        rw [← hOE]
        exact hzO
      have hzT : (⟨z, hzD⟩ : D) ∈ T n := interior_subset hzI
      exact hz.2 hzT
    obtain ⟨t, ht, htY⟩ := dense_iff_inter_open.mp (hd x.val.1)
      (Ioo a b) isOpen_Ioo ⟨x.val.2, hxab⟩
    have htF : (x.val.1, t) ∉ F n := by
      have hy : (x.val.1, t) ∈ Y := htY
      rw [hY] at hy
      exact fun h => hy (mem_iUnion.mpr ⟨n, h⟩)
    have hno := hbridge n U a b Qᶜ Pᶜ hU isClosed_closure.isOpen_compl
      isClosed_closure.isOpen_compl hsep hcover
    have helim (K J L : Set (C × ℝ)) (hK : IsOpen K)
        (hKL : ∀ c ∈ U, ∀ r ∈ Ioo a b, ∀ s ∈ Ioo a b,
          (c, r) ∈ K → (c, s) ∈ J → False)
        (hsub : Y ∩ L ⊆ J) : (x.val.1, t) ∈ K → x.val ∉ closure (Y ∩ L) := by
      intro htK hxL
      let W := (fun c : C => (c, t)) ⁻¹' K ∩ U
      have hW : IsOpen W := (hK.preimage (continuous_id.prodMk continuous_const)).inter hU
      obtain ⟨z, hzW, hzY, hzL⟩ := mem_closure_iff.mp hxL
        (W ×ˢ Ioo a b) (hW.prod isOpen_Ioo) ⟨⟨htK, hxc⟩, hxab⟩
      exact hKL z.1 hzW.1.2 t ht z.2 hzW.2 hzW.1.1 (hsub ⟨hzY, hzL⟩)
    have hxt : (x.val.1, t) ∈ U ×ˢ Ioo a b \ F n := ⟨⟨hxc, ht⟩, htF⟩
    rcases hcover hxt with htQ | htP
    · exact helim Qᶜ Pᶜ B isClosed_closure.isOpen_compl hno hQB htQ x.property.2
    · exact helim Pᶜ Qᶜ A isClosed_closure.isOpen_compl
        (fun c hc r hr s hs hrP hsQ => hno c hc s hs r hr hsQ hrP)
        hPA htP x.property.1
  intro c r s hr hs
  have hall : (fun t : ℝ => (c, t)) '' univ ⊆ P ∪ Q :=
    hpq ▸ subset_univ _
  have hpre : IsPreconnected ((fun t : ℝ => (c, t)) '' univ) :=
    isPreconnected_univ.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hdj : ((fun t : ℝ => (c, t)) '' univ) ∩ (P ∩ Q) = ∅ := by simp [hempty]
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hpre P Q isClosed_closure
    isClosed_closure hall hdj with hp | hq
  · exact hQB hs (hp (mem_image_of_mem _ (mem_univ s)))
  · exact hPA hr (hq (mem_image_of_mem _ (mem_univ r)))

private theorem dense_real_compl_countable {s : Set ℝ} (hs : s.Countable) : Dense sᶜ := by
  have h : sᶜ = ⋂ x ∈ s, ({x} : Set ℝ)ᶜ := by
    ext x
    simp only [mem_compl_iff, mem_iInter, mem_singleton_iff]
    constructor
    · exact fun hx y hy he => hx (he.symm ▸ hy)
    · exact fun hx hxs => hx x hxs rfl
  rw [h]
  exact dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton) hs
    (fun x _ => dense_compl_singleton x)

private def Approaches {C : Type*} [TopologicalSpace C]
    (F : Set (C × ℝ)) (d : C) (l : ℝ) : Prop :=
  ∃ u : ℕ → C, Tendsto u atTop (𝓝 d) ∧
    ∀ K : Set ℝ, IsClosed K → l ∉ K →
      ∀ᶠ n in atTop, ∀ r ∈ K, (u n, r) ∉ F

private theorem bridges_of_two_limits {C : Type*} [TopologicalSpace C]
    (F : Set (C × ℝ)) (d : ℕ → C) (hd : DenseRange d)
    (hF : ∀ c, {r : ℝ | (c, r) ∈ F}.Countable)
    (hlim : ∀ n, ∃ l h, l ≠ h ∧ Approaches F (d n) l ∧ Approaches F (d n) h) :
    Bridges F := by
  intro U a b A B hU hA hB hdis hcov c hc r hr s hs hrA hsB
  have hsection (q : ℝ) : Continuous (fun x : C => (x, q)) :=
    continuous_id.prodMk continuous_const
  let W := U ∩ ((fun x : C => (x, r)) ⁻¹' A ∩ (fun x : C => (x, s)) ⁻¹' B)
  have hW : IsOpen W := hU.inter ((hA.preimage (hsection r)).inter
    (hB.preimage (hsection s)))
  obtain ⟨_, hz, n, rfl⟩ := dense_iff_inter_open.mp hd W hW ⟨c, hc, hrA, hsB⟩
  let A₀ := (fun t : ℝ => (d n, t)) ⁻¹' A
  let B₀ := (fun t : ℝ => (d n, t)) ⁻¹' B
  have hcover : Ioo a b ⊆ closure A₀ ∪ closure B₀ := by
    rw [← closure_union]
    intro t ht
    refine mem_closure_iff.mpr fun O hO htO => ?_
    obtain ⟨q, ⟨hqO, hqab⟩, hqF⟩ := dense_iff_inter_open.mp
      (dense_real_compl_countable (hF (d n))) (O ∩ Ioo a b)
      (hO.inter isOpen_Ioo) ⟨t, htO, ht⟩
    have hq : (d n, q) ∈ U ×ˢ Ioo a b \ F := ⟨⟨hz.1, hqab⟩, hqF⟩
    have hqAB : q ∈ A₀ ∪ B₀ := hcov hq
    exact ⟨q, hqO, hqAB⟩
  have hcldis : Ioo a b ∩ (closure A₀ ∩ closure B₀) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro t ⟨ht, htA, htB⟩
    obtain ⟨l, h, hne, hl, hh⟩ := hlim n
    have hex : ∃ y, y ≠ t ∧ Approaches F (d n) y := by
      by_cases hlt : l = t
      · exact ⟨h, fun hht => hne (hlt.trans hht.symm), hh⟩
      · exact ⟨l, hlt, hl⟩
    obtain ⟨y, hyt, u, hud, huF⟩ := hex
    have htO : t ∈ Ioo a b \ {y} := ⟨ht, by simpa using hyt.symm⟩
    have hO : IsOpen (Ioo a b \ {y}) := isOpen_Ioo.sdiff isClosed_singleton
    obtain ⟨e, f, _, htf, hef⟩ := exists_Icc_mem_subset_of_mem_nhds (hO.mem_nhds htO)
    have hyef : y ∉ Icc e f := fun hy => (hef hy).2 (mem_singleton _)
    have htI := mem_interior_iff_mem_nhds.mpr htf
    obtain ⟨p, hp, hpA⟩ := mem_closure_iff.mp htA _ isOpen_interior htI
    obtain ⟨q, hq, hqB⟩ := mem_closure_iff.mp htB _ isOpen_interior htI
    have huA : ∀ᶠ k in atTop, (u k, p) ∈ A :=
      hud.eventually ((hA.preimage (hsection p)).mem_nhds hpA)
    have huB : ∀ᶠ k in atTop, (u k, q) ∈ B :=
      hud.eventually ((hB.preimage (hsection q)).mem_nhds hqB)
    obtain ⟨k, hkU, hkA, hkB, hkF⟩ := ((hud.eventually (hU.mem_nhds hz.1)).and
      (huA.and (huB.and (huF (Icc e f) isClosed_Icc hyef)))).exists
    let Vₖ := (fun z : ℝ => (u k, z)) '' Icc e f
    have hpre : IsPreconnected Vₖ :=
      isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
    have hVcov : Vₖ ⊆ A ∪ B := by
      rintro _ ⟨z, hz, rfl⟩
      have hz' : (u k, z) ∈ U ×ˢ Ioo a b \ F := ⟨⟨hkU, (hef hz).1⟩, hkF z hz⟩
      exact hcov hz'
    have hVdis : Vₖ ∩ (A ∩ B) = ∅ := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hdis, inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint.mp hpre A B hA hB hVcov hVdis
      with hVA | hVB
    · exact Set.disjoint_left.mp hdis (hVA ⟨q, interior_subset hq, rfl⟩) hkB
    · exact Set.disjoint_left.mp hdis hkA (hVB ⟨p, interior_subset hp, rfl⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Ioo
    (closure A₀) (closure B₀) isClosed_closure isClosed_closure hcover hcldis with ha | hb
  · have hh : s ∈ Ioo a b ∩ (closure A₀ ∩ closure B₀) :=
      ⟨hs, ha hs, subset_closure hz.2.2⟩
    simp [hcldis] at hh
  · have hh : r ∈ Ioo a b ∩ (closure A₀ ∩ closure B₀) :=
      ⟨hr, subset_closure hz.2.1, hb hr⟩
    simp [hcldis] at hh

private abbrev Bits := ℕ → Bool

private def Mismatch (d : Bits) (k : ℕ) : Set Bits :=
  {c | c k ≠ d k ∧ ∀ j : Fin k, c j = d j}

private theorem isOpen_mismatch (d : Bits) (k : ℕ) : IsOpen (Mismatch d k) := by
  have heq : Mismatch d k =
      {c : Bits | c k ≠ d k} ∩ ⋂ j : Fin k, {c : Bits | c j = d j} := by
    ext c
    simp [Mismatch]
  rw [heq]
  exact (isOpen_ne_fun (continuous_apply k) continuous_const).inter
    (isOpen_iInter_of_finite fun j => by
      change IsOpen ((fun c : Bits => c j) ⁻¹' {b : Bool | b = d j})
      exact (isOpen_discrete _).preimage (continuous_apply (j : ℕ)))

private theorem mismatch_eq {c d : Bits} {i j : ℕ}
    (hi : c ∈ Mismatch d i) (hj : c ∈ Mismatch d j) : i = j := by
  rcases lt_trichotomy i j with hij | heq | hji
  · exact (hi.1 (hj.2 ⟨i, hij⟩)).elim
  · exact heq
  · exact (hj.1 (hi.2 ⟨j, hji⟩)).elim

private theorem exists_mismatch {c d : Bits} (h : c ≠ d) : ∃ k, c ∈ Mismatch d k := by
  classical
  have hex : ∃ k, c k ≠ d k := by
    by_contra hh
    push Not at hh
    exact h (funext hh)
  exact ⟨Nat.find hex, Nat.find_spec hex, fun j => not_not.mp (Nat.find_min hex j.isLt)⟩

private noncomputable def spin (d c : Bits) (b : Bool) : Bool := by
  classical
  exact if h : c ≠ d then (Classical.choose (exists_mismatch h)).bodd else b

private theorem spin_at_center (d : Bits) (b : Bool) : spin d d b = b := by
  simp [spin]

private theorem spin_of_mismatch {c d : Bits} {k : ℕ} (hc : c ∈ Mismatch d k) (b : Bool) :
    spin d c b = k.bodd := by
  have hne : c ≠ d := fun h => hc.1 (congrFun h k)
  simp only [spin, dif_pos hne]
  rw [mismatch_eq (Classical.choose_spec (exists_mismatch hne)) hc]

private def SpinState (d : ℕ → Bits) : Set (Bits × Bits) :=
  {z | (∀ n k, z.1 ∈ Mismatch (d n) k → z.2 n = k.bodd) ∧
    ∀ n m, d n = d m → z.2 n = z.2 m}

private theorem isClosed_spinState (d : ℕ → Bits) : IsClosed (SpinState d) := by
  have heq : SpinState d =
      (⋂ n, ⋂ k, ((Prod.fst : Bits × Bits → Bits) ⁻¹' Mismatch (d n) k)ᶜ ∪
        {z : Bits × Bits | z.2 n = k.bodd}) ∩
      (⋂ n, ⋂ m, {z : Bits × Bits | d n ≠ d m} ∪
        {z : Bits × Bits | z.2 n = z.2 m}) := by
    ext z
    simp only [SpinState, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff,
      mem_preimage]
    simp only [or_iff_not_imp_left, not_not]
  rw [heq]
  refine (isClosed_iInter fun n => isClosed_iInter fun k => ?_).inter
    (isClosed_iInter fun n => isClosed_iInter fun m => ?_)
  · exact ((isOpen_mismatch (d n) k).preimage continuous_fst).isClosed_compl.union
      (isClosed_eq ((continuous_apply n).comp continuous_snd) continuous_const)
  · refine isClosed_const.union ?_
    exact isClosed_eq ((continuous_apply n).comp continuous_snd)
      ((continuous_apply m).comp continuous_snd)

private theorem spin_mem (d : ℕ → Bits) (c : Bits) (b : Bool) :
    (c, fun n => spin (d n) c b) ∈ SpinState d := by
  exact ⟨fun _ _ h => spin_of_mismatch h b, fun n m h => congrArg (fun x => spin x c b) h⟩

private theorem spinState_eq {d : ℕ → Bits} {c s : Bits}
    (hs : (c, s) ∈ SpinState d) : ∃ b : Bool, s = fun n => spin (d n) c b := by
  by_cases hd : ∃ n, d n = c
  · obtain ⟨m, hm⟩ := hd
    refine ⟨s m, funext fun n => ?_⟩
    by_cases hn : d n = c
    · rw [hn, spin_at_center]
      exact hs.2 n m (hn.trans hm.symm)
    · obtain ⟨k, hk⟩ := exists_mismatch (Ne.symm hn)
      exact (hs.1 n k hk).trans (spin_of_mismatch hk (s m)).symm
  · refine ⟨false, funext fun n => ?_⟩
    have hn : c ≠ d n := fun he => hd ⟨n, he.symm⟩
    obtain ⟨k, hk⟩ := exists_mismatch hn
    exact (hs.1 n k hk).trans (spin_of_mismatch hk false).symm

private def flip (c : Bits) (k : ℕ) : Bits :=
  Function.update c k (!c k)

private theorem flip_mismatch (c : Bits) (k : ℕ) : flip c k ∈ Mismatch c k := by
  refine ⟨?_, fun j => Function.update_of_ne j.isLt.ne _ _⟩
  change Function.update c k (!c k) k ≠ c k
  rw [Function.update_self]
  cases c k <;> decide

private theorem tendsto_flip (c : Bits) (b : Bool) :
    Tendsto (fun k => flip c (Nat.bit b k)) atTop (𝓝 c) := by
  apply tendsto_pi_nhds.mpr
  intro i
  refine tendsto_atTop_of_eventually_const (i₀ := i + 1) ?_
  intro k hk
  have hne : i ≠ Nat.bit b k := by rw [Nat.bit_val]; omega
  exact Function.update_of_ne hne _ _

private noncomputable def height (s : Bits) : ℝ :=
  (cantorSetHomeomorphNatToBool.symm s : ℝ)

private theorem continuous_height : Continuous height :=
  continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous

private theorem height_injective : Function.Injective height :=
  Subtype.val_injective.comp cantorSetHomeomorphNatToBool.symm.injective

private noncomputable def Barrier (d : ℕ → Bits) : Set (Bits × ℝ) :=
  (fun z : Bits × Bits => (z.1, height z.2)) '' SpinState d

private theorem mem_barrier {d : ℕ → Bits} {c : Bits} {r : ℝ} :
    (c, r) ∈ Barrier d ↔ ∃ s, (c, s) ∈ SpinState d ∧ height s = r := by
  constructor
  · rintro ⟨⟨c', s⟩, h, heq⟩
    injection heq with hc hr
    exact ⟨s, hc ▸ h, hr⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨(c, s), hs, rfl⟩

private theorem barrier_approaches (d : ℕ → Bits) (n : ℕ) (b : Bool) :
    Approaches (Barrier d) (d n) (height (fun m => spin (d m) (d n) b)) := by
  refine ⟨fun k => flip (d n) (Nat.bit b k), tendsto_flip (d n) b, ?_⟩
  intro K hK hnot
  let T := SpinState d ∩ {z : Bits × Bits | z.2 n = b} ∩
    (fun z : Bits × Bits => height z.2) ⁻¹' K
  have hT : IsClosed T := ((isClosed_spinState d).inter
    (isClosed_eq ((continuous_apply n).comp continuous_snd) continuous_const)).inter
    (hK.preimage (continuous_height.comp continuous_snd))
  have hclosed : IsClosed (Prod.fst '' T) := isClosedMap_fst_of_compactSpace T hT
  have hdnot : d n ∉ Prod.fst '' T := by
    rintro ⟨⟨c, s⟩, ⟨⟨hs, hsn⟩, hsK⟩, hc⟩
    change c = d n at hc
    subst c
    obtain ⟨b', hsb'⟩ := spinState_eq hs
    have hbb : b' = b := by
      change s n = b at hsn
      simpa [hsb', spin_at_center] using hsn
    apply hnot
    change height s ∈ K at hsK
    simpa only [hsb', hbb] using hsK
  filter_upwards [(tendsto_flip (d n) b).eventually
    (hclosed.isOpen_compl.mem_nhds hdnot)] with k hk
  intro r hr hF
  obtain ⟨s, hs, hsr⟩ := mem_barrier.mp hF
  have hsn : s n = b := by
    rw [← Nat.bodd_bit b k]
    exact hs.1 n _ (flip_mismatch _ _)
  have hsK : height s ∈ K := hsr.symm ▸ hr
  exact hk ⟨(_, s), ⟨⟨hs, hsn⟩, hsK⟩, rfl⟩

private theorem exists_barrier :
    ∃ F : Set (Bits × ℝ), IsClosed F ∧ Bridges F ∧
      ∀ c, {r : ℝ | (c, r) ∈ F}.Nonempty ∧ {r : ℝ | (c, r) ∈ F}.Finite := by
  obtain ⟨d, hd⟩ := exists_dense_seq Bits
  have hF : IsClosed (Barrier d) :=
    ((isClosed_spinState d).isCompact.image (continuous_fst.prodMk
      (continuous_height.comp continuous_snd))).isClosed
  have hsections (c : Bits) :
      {r : ℝ | (c, r) ∈ Barrier d}.Nonempty ∧ {r : ℝ | (c, r) ∈ Barrier d}.Finite := by
    refine ⟨⟨_, mem_barrier.mpr ⟨_, spin_mem d c false, rfl⟩⟩, ?_⟩
    refine (finite_range (fun b : Bool => height (fun n => spin (d n) c b))).subset ?_
    intro r hr
    obtain ⟨s, hs, rfl⟩ := mem_barrier.mp hr
    obtain ⟨b, rfl⟩ := spinState_eq hs
    exact mem_range_self b
  refine ⟨Barrier d, hF, bridges_of_two_limits _ d hd (fun c => (hsections c).2.countable) ?_,
    hsections⟩
  intro n
  refine ⟨_, _, ?_, barrier_approaches d n false, barrier_approaches d n true⟩
  intro heq
  have hb := congrFun (height_injective heq) n
  simp [spin_at_center] at hb

private def Widely {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  ∀ H ⊆ S, H.Nontrivial → IsPreconnected H → S ⊆ closure H

private theorem accPt_of_preconnected {X : Type*} [TopologicalSpace X] [T1Space X]
    {H : Set X} (hc : IsPreconnected H) (hn : H.Nontrivial) {p : X}
    (hp : p ∈ closure H) : AccPt p (𝓟 H) := by
  rw [accPt_principal_iff_clusterPt, ← mem_closure_iff_clusterPt]
  by_contra h
  let U := (closure (H \ {p}))ᶜ
  have hU : IsOpen U := isClosed_closure.isOpen_compl
  have hpU : p ∈ U := h
  have hHU : H ∩ U ⊆ {p} := by
    intro x hx
    by_contra hx'
    exact hx.2 (subset_closure ⟨hx.1, hx'⟩)
  obtain ⟨x, hxU, hxH⟩ := mem_closure_iff.mp hp U hU hpU
  have he : x = p := hHU ⟨hxH, hxU⟩
  have hpH : p ∈ H := he ▸ hxH
  obtain ⟨y, hy, hyp⟩ := hn.exists_ne p
  have hcover : H ⊆ U ∪ ({p} : Set X)ᶜ := by
    intro z hz
    by_cases hzp : z = p
    · exact Or.inl (hzp ▸ hpU)
    · exact Or.inr hzp
  have hdis : H ∩ (U ∩ ({p} : Set X)ᶜ) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun z hz => hz.2.2 (hHU ⟨hz.1, hz.2.1⟩)
  rcases isPreconnected_iff_subset_of_disjoint.mp hc U _ hU isOpen_compl_singleton hcover hdis with hL | hR
  · exact hyp (hHU ⟨hy, hL hy⟩)
  · exact hR hpH (mem_singleton p)

private theorem no_property_of_widely {X : Type*} [TopologicalSpace X] [T1Space X]
    {S : Set X} (hn : S.Nontrivial) (hc : IsConnected S) (hg : IsGδ S)
    (hw : Widely S) : ¬ OMA.S_mo_33928.ConnectedInnerLimitingProperty X := by
  intro h
  obtain ⟨H, p, hs, hi, hH, hp, hnp⟩ :=
    h S (hc.2.infinite_of_nontrivial hn) hc hg
  exact hnp (accPt_of_preconnected hH.2 hi.nontrivial (hw H hs.le hi.nontrivial hH.2 hp))

private theorem closedEmbedding_image_gdelta {X Z : Type*} [TopologicalSpace X]
    [MetricSpace Z] {f : X → Z} (he : IsClosedEmbedding f) {S : Set X} (hs : IsGδ S) :
    IsGδ (f '' S) := by
  obtain ⟨U, hU, hS⟩ := hs.eq_iInter_nat
  choose V hV hpre using fun n => he.isEmbedding.isInducing.isOpen_iff.mp (hU n)
  have him : f '' S = range f ∩ ⋂ n, V n := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨mem_range_self x, mem_iInter.mpr fun n => ?_⟩
      change x ∈ f ⁻¹' V n
      rw [hpre n]
      exact mem_iInter.mp (hS ▸ hx) n
    · rintro ⟨⟨x, rfl⟩, hx⟩
      refine ⟨x, ?_, rfl⟩
      rw [hS]
      exact mem_iInter.mpr fun n => (hpre n) ▸ (mem_iInter.mp hx n : x ∈ f ⁻¹' V n)
  rw [him]
  exact he.isClosed_range.isGδ.inter (IsGδ.iInter_of_isOpen hV)

private theorem widely_image {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {f : X → Z} (he : IsEmbedding f) {S : Set X} (hs : Widely S) : Widely (f '' S) := by
  intro H hHS hn hc z hz
  have him : f '' (f ⁻¹' H) = H := image_preimage_eq_of_subset (hHS.trans (image_subset_range _ _))
  have hpre : f ⁻¹' H ⊆ S := by
    intro x hx
    obtain ⟨y, hy, heq⟩ := hHS hx
    exact he.injective heq ▸ hy
  have hn' : (f ⁻¹' H).Nontrivial := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hn
    rw [← him] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    exact ⟨a, ha, b, hb, fun h => hxy (congrArg f h)⟩
  obtain ⟨x, hx, rfl⟩ := hz
  rw [← him] at hc ⊢
  exact mem_closure_image he.continuous.continuousAt
    (hs _ hpre hn' (he.isInducing.isPreconnected_image.mp hc) hx)

private theorem banach_transfer {K : Type} [MetricSpace K] [CompactSpace K]
    {S : Set K} (hn : S.Nontrivial) (hc : IsConnected S) (hg : IsGδ S) (hw : Widely S) :
    ¬ (∀ (M : Type u) [NormedAddCommGroup M] [NormedSpace ℝ M]
      [CompleteSpace M] [TopologicalSpace.SeparableSpace M],
      ¬ FiniteDimensional ℝ M → OMA.S_mo_33928.ConnectedInnerLimitingProperty M) := by
  let D := ULift.{u} (K × Bits)
  let _ : SecondCountableTopology D := Homeomorph.ulift.isEmbedding.secondCountableTopology
  let M := C(D, ℝ)
  let e (x : K) : M := ⟨fun z => dist x z.down.1, by fun_prop⟩
  have he : Isometry e := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    apply le_antisymm
    · exact (ContinuousMap.dist_le dist_nonneg).mpr fun z => by
        change dist (dist x z.down.1) (dist y z.down.1) ≤ dist x y
        rw [Real.dist_eq]
        exact abs_dist_sub_le _ _ _
    · have h := ContinuousMap.dist_apply_le_dist (f := e x) (g := e y)
        (ULift.up (x, fun _ : ℕ => false))
      simpa [e, Real.dist_eq, abs_of_nonneg dist_nonneg, dist_comm y x] using h
  have hclosed : IsClosedEmbedding e := ⟨he.isEmbedding, (isCompact_range he.continuous).isClosed⟩
  obtain ⟨a, _⟩ := hc.1
  let eval : M →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f n => f (ULift.up (a, Pi.single n true))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let v (n : ℕ) : M :=
    ⟨fun z => if z.down.2 n then 1 else 0,
      (continuous_of_discreteTopology (f := fun b : Bool => if b then (1 : ℝ) else 0)).comp
        ((continuous_apply n).comp (continuous_snd.comp continuous_uliftDown))⟩
  have hev : eval ∘ v = fun n => Pi.single n (1 : ℝ) := by
    funext n m
    change (if (Pi.single m true : ℕ → Bool) n = true then (1 : ℝ) else 0) =
      (Pi.single n 1 : ℕ → ℝ) m
    by_cases h : m = n
    · subst m
      simp
    · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (Ne.symm h)]
  have hli : LinearIndependent ℝ v := LinearIndependent.of_comp eval
    (hev.symm ▸ Pi.linearIndependent_single_one ℕ ℝ)
  have hfin : ¬ FiniteDimensional ℝ M := by
    intro hfd
    let _ : Finite ℕ := Cardinal.lt_aleph0_iff_finite.mp hli.lt_aleph0_of_finiteDimensional
    exact _root_.not_finite ℕ
  intro h
  exact no_property_of_widely (hn.image he.injective)
    (hc.image e he.continuous.continuousOn) (closedEmbedding_image_gdelta hclosed hg)
    (widely_image he.isEmbedding hw) (h M hfin)

private def Shift (q : ℝ) (F : Set (Bits × ℝ)) : Set (Bits × ℝ) :=
  (fun x : Bits × ℝ => (x.1, x.2 - q)) ⁻¹' F

private theorem bridges_shift {F : Set (Bits × ℝ)} (hb : Bridges F) (q : ℝ) :
    Bridges (Shift q F) := by
  intro U a b A B hU hA hB hdis hcov c hc r hr s hs hAr hBs
  let g (x : Bits × ℝ) : Bits × ℝ := (x.1, x.2 + q)
  have hg : Continuous g := continuous_fst.prodMk (continuous_snd.add continuous_const)
  have hab {t : ℝ} : t ∈ Ioo (a - q) (b - q) ↔ t + q ∈ Ioo a b := by
    simp only [mem_Ioo]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  refine hb U (a - q) (b - q) (g ⁻¹' A) (g ⁻¹' B) hU (hA.preimage hg)
    (hB.preimage hg) (hdis.preimage g) ?_ c hc (r - q) ?_ (s - q) ?_ ?_ ?_
  · rintro ⟨d, t⟩ ⟨⟨hd, ht⟩, hnot⟩
    have hnot' : (d, t + q) ∉ Shift q F := by simpa [Shift] using hnot
    exact hcov ⟨⟨hd, hab.mp ht⟩, hnot'⟩
  · apply hab.mpr
    simpa using hr
  · apply hab.mpr
    simpa using hs
  · simpa [g] using hAr
  · simpa [g] using hBs

private theorem translated_complement (F : Set (Bits × ℝ)) (hF : IsClosed F) (hb : Bridges F)
    (hf : ∀ c, {r : ℝ | (c, r) ∈ F}.Nonempty ∧ {r : ℝ | (c, r) ∈ F}.Finite) :
    ∃ Y : Set (Bits × ℝ), IsGδ Y ∧ (∀ c, Dense {r : ℝ | (c, r) ∈ Y}) ∧
    (∀ H ⊆ Y, IsPreconnected H → H.Subsingleton) ∧
    (∀ (A B : Set (Bits × ℝ)), IsOpen A → IsOpen B → Y ⊆ A ∪ B →
      Y ∩ (A ∩ B) = ∅ → ∀ c r s, (c, r) ∈ Y ∩ A → (c, s) ∈ Y ∩ B → False) := by
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  let G (n : ℕ) := Shift (q n : ℝ) F
  let Y := (⋃ n, G n)ᶜ
  have hclosed (n : ℕ) : IsClosed (G n) :=
    hF.preimage (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  have hcount (c : Bits) : {r : ℝ | (c, r) ∈ ⋃ n, G n}.Countable := by
    have heq : {r : ℝ | (c, r) ∈ ⋃ n, G n} =
        ⋃ n, (fun t : ℝ => t + (q n : ℝ)) '' {r : ℝ | (c, r) ∈ F} := by
      ext r
      simp only [mem_ofPred_eq, mem_iUnion, mem_image]
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨n, r - (q n : ℝ), hn, sub_add_cancel _ _⟩
      · rintro ⟨n, t, ht, rfl⟩
        exact ⟨n, by simpa [G, Shift] using ht⟩
    rw [heq]
    exact countable_iUnion fun n => (hf c).2.countable.image _
  have hd (c : Bits) : Dense {r : ℝ | (c, r) ∈ Y} := dense_real_compl_countable (hcount c)
  have hdel (c : Bits) : Dense {r : ℝ | (c, r) ∈ ⋃ n, G n} := by
    obtain ⟨t, ht⟩ := (hf c).1
    have hrat : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
    intro r
    have hcont : Continuous (fun x : ℝ => x + t) := continuous_id.add continuous_const
    have hh := mem_closure_image hcont.continuousAt
      (hrat (r - t))
    rw [sub_add_cancel] at hh
    refine closure_mono ?_ hh
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    obtain ⟨n, rfl⟩ := hq v
    exact mem_iUnion.mpr ⟨n, by simpa [G, Shift, add_comm] using ht⟩
  refine ⟨Y, ?_, hd, ?_, barrier_complement_fiber G hclosed
    (fun n => bridges_shift hb _) Y rfl hd⟩
  · simpa only [Y, compl_iUnion] using IsGδ.iInter_of_isOpen fun n => (hclosed n).isOpen_compl
  · intro H hHY hc x hx y hy
    have hbase : x.1 = y.1 := (hc.image Prod.fst continuous_fst.continuousOn).subsingleton
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    apply Prod.ext hbase
    by_contra hne
    have hnr : min x.2 y.2 < max x.2 y.2 := min_lt_max.mpr hne
    obtain ⟨r, hr, hrD⟩ := (hdel x.1).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hnr)
    have ho := (hc.image Prod.snd continuous_snd.continuousOn).ordConnected
    have hmin : min x.2 y.2 ∈ Prod.snd '' H := min_rec' _ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    have hmax : max x.2 y.2 ∈ Prod.snd '' H := max_rec' _ (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    obtain ⟨z, hz, hzr⟩ := ho.out hmin hmax ⟨hr.1.le, hr.2.le⟩
    have hzbase : z.1 = x.1 := (hc.image Prod.fst continuous_fst.continuousOn).subsingleton
      (mem_image_of_mem _ hz) (mem_image_of_mem _ hx)
    have hze : z = (x.1, r) := Prod.ext hzbase hzr
    exact hHY hz (hze.symm ▸ hrD)

private abbrev CircleProduct := ℕ → UnitAddCircle

private def digits (b : Bits) : ℕ → ℕ
  | 0 => 0
  | n + 1 => digits b n + (b n).toNat * 2 ^ n

private theorem digits_bound (b : Bits) (n : ℕ) : digits b n < 2 ^ n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    rw [digits, pow_succ]
    cases b n <;> simp_all <;> omega

private theorem continuous_digits (n : ℕ) : Continuous (fun b : Bits => digits b n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact ih.add (((continuous_of_discreteTopology (f := Bool.toNat)).comp
      (continuous_apply n)).mul continuous_const)

private theorem digits_remainders (k : ℕ) :
    ∃ b : Bits, ∀ n, digits b n = k % 2 ^ n := by
  let b (n : ℕ) := decide (2 ^ n ≤ k % 2 ^ (n + 1))
  refine ⟨b, fun n => ?_⟩
  induction n with
  | zero => simp [digits, Nat.mod_one]
  | succ n ih =>
    let p := 2 ^ n
    let r := k % (2 ^ (n + 1))
    have hr : r < p * 2 := by
      simpa only [r, p, pow_succ] using Nat.mod_lt k (pow_pos (by decide : 0 < 2) (n + 1))
    have hm : r % p = k % p := Nat.mod_mod_of_dvd k ⟨2, by simp [p, pow_succ]⟩
    rw [digits, ih, ← hm]
    change r % p + (decide (p ≤ r)).toNat * p = r
    by_cases h : p ≤ r
    · have hlt : r - p < p := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt]
      simp [h]
    · rw [Nat.mod_eq_of_lt (by omega : r < p)]
      simp [h]

private noncomputable def orbit (t : ℝ) : CircleProduct := fun n =>
  (↑(t / (2 : ℝ) ^ n) : UnitAddCircle)

private noncomputable def trace (b : Bits) (t : ℝ) : CircleProduct :=
  fun n => orbit (t + digits b n) n

private theorem circle_nat (n : ℕ) : (↑(n : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(n : ℤ), by simp⟩

private theorem trace_zero (b : Bits) (t : ℝ) : trace b t 0 = (↑t : UnitAddCircle) := by
  simp [trace, orbit, digits]

private theorem continuous_orbit : Continuous orbit := by
  refine continuous_pi fun n => ?_
  exact (AddCircle.continuous_mk' (p := (1 : ℝ))).comp (continuous_id.div_const _)

private theorem continuous_trace : Continuous (fun z : Bits × ℝ => trace z.1 z.2) := by
  apply continuous_pi
  intro n
  refine (AddCircle.continuous_mk' (p := (1 : ℝ))).comp ((continuous_snd.add ?_).div_const _)
  exact (continuous_of_discreteTopology (f := fun m : ℕ => (m : ℝ))).comp
    ((continuous_digits n).comp continuous_fst)

private theorem orbit_coherent (t : ℝ) (n : ℕ) : 2 • orbit t (n + 1) = orbit t n := by
  change (2 : ℕ) • (↑(t / (2 : ℝ) ^ (n+1)) : UnitAddCircle) = _
  rw [← AddCircle.coe_nsmul]
  congr 1
  simp [pow_succ, nsmul_eq_mul]
  ring

private theorem trace_coherent (b : Bits) (t : ℝ) (n : ℕ) :
    2 • trace b t (n + 1) = trace b t n := by
  rw [trace, orbit_coherent]
  have h : (t + (digits b (n + 1) : ℝ)) / (2 : ℝ)^n =
      (t + (digits b n : ℝ)) / (2 : ℝ)^n + ((b n).toNat : ℝ) := by
    simp only [digits, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  change (↑((t + (digits b (n + 1) : ℝ)) / (2 : ℝ)^n) : UnitAddCircle) = _
  rw [h, AddCircle.coe_add, circle_nat, add_zero]
  rfl

private theorem coherent_lower {x : CircleProduct}
    (h : ∀ n, 2 • x (n+1) = x n) {j n : ℕ} (hjn : j ≤ n) :
    x j = (2 ^ (n-j) : ℕ) • x n := by
  induction n, hjn using Nat.le_induction with
  | base => simp
  | succ n hjn ih =>
    rw [ih, show n + 1 - j = n - j + 1 by omega, pow_succ, mul_comm, mul_nsmul, h]

private theorem trace_mem_ray_closure (b : Bits) {t : ℝ} (ht : 0 ≤ t) :
    trace b t ∈ closure (orbit '' Ici 0) := by
  let seq (n : ℕ) := orbit (t + digits b n)
  have hlim : Tendsto seq atTop (𝓝 (trace b t)) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with n hjn
    change trace b t j = orbit (t + digits b n) j
    rw [coherent_lower (trace_coherent b t) hjn, coherent_lower (orbit_coherent _) hjn]
    rfl
  refine isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  exact subset_closure ⟨_, add_nonneg ht (Nat.cast_nonneg _), rfl⟩

private theorem ray_mem_trace {t : ℝ} (ht : 0 ≤ t) :
    ∃ b : Bits, ∃ s ∈ Icc (0 : ℝ) 1, trace b s = orbit t := by
  let k := ⌊t⌋₊
  let s := t - (k : ℝ)
  have hs : s ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Nat.floor_le ht), by dsimp [s, k]; linarith [Nat.lt_floor_add_one t]⟩
  obtain ⟨b, hb⟩ := digits_remainders k
  refine ⟨b, s, hs, funext fun n => ?_⟩
  have hk : (k : ℝ) = (digits b n : ℝ) + ((k / 2 ^ n : ℕ) : ℝ) * (2 : ℝ)^n := by
    rw [hb]
    exact_mod_cast (Nat.mod_add_div' k (2^n)).symm
  have hr : t / (2 : ℝ)^n = (s + digits b n) / (2 : ℝ)^n + (↑(k / 2^n : ℕ) : ℝ) := by
    have hst : t = s + (k : ℝ) := (sub_add_cancel t (k : ℝ)).symm
    conv_lhs => rw [hst, hk]
    field_simp
    ring
  change (↑((s + digits b n) / (2 : ℝ)^n) : UnitAddCircle) = ↑(t / (2 : ℝ)^n)
  rw [hr, AddCircle.coe_add, circle_nat, add_zero]

private noncomputable def traceBox (z : Bits × Icc (0 : ℝ) 1) : CircleProduct := trace z.1 z.2

private abbrev Carrier := range traceBox

private theorem continuous_traceBox : Continuous traceBox :=
  continuous_trace.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

private theorem compact_carrier : IsCompact Carrier := isCompact_range continuous_traceBox

private instance : CompactSpace Carrier := isCompact_iff_compactSpace.mp compact_carrier

private theorem carrier_eq_closure : Carrier = closure (orbit '' Ici 0) := by
  refine subset_antisymm ?_ (closure_minimal ?_ compact_carrier.isClosed)
  · rintro _ ⟨⟨b, t⟩, rfl⟩
    exact trace_mem_ray_closure b t.2.1
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨b, s, hs, hbs⟩ := ray_mem_trace ht
    exact ⟨(b, ⟨s, hs⟩), hbs⟩

private instance : ConnectedSpace Carrier := by
  rw [← isConnected_iff_connectedSpace, carrier_eq_closure]
  exact (isConnected_Ici.image orbit continuous_orbit.continuousOn).closure

private theorem trace_injective_bits (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
    Function.Injective (fun b : Bits => trace b t) := by
  intro b c hbc
  have hp (n : ℕ) : (t + (digits b n : ℝ)) / (2 : ℝ)^n ∈ Ico (0 : ℝ) 1 := by
    have hd : (digits b n : ℝ) < (2 : ℝ)^n := by exact_mod_cast digits_bound b n
    have hd' : (digits b n : ℝ) + 1 ≤ (2 : ℝ)^n := by
      exact_mod_cast (digits_bound b n : digits b n + 1 ≤ 2^n)
    refine ⟨div_nonneg (add_nonneg ht.1 (Nat.cast_nonneg _)) (by positivity), ?_⟩
    exact (div_lt_one (by positivity)).mpr (by linarith [ht.2])
  have hq (n : ℕ) : (t + (digits c n : ℝ)) / (2 : ℝ)^n ∈ Ico (0 : ℝ) 1 := by
    have hd' : (digits c n : ℝ) + 1 ≤ (2 : ℝ)^n := by
      exact_mod_cast (digits_bound c n : digits c n + 1 ≤ 2^n)
    refine ⟨div_nonneg (add_nonneg ht.1 (Nat.cast_nonneg _)) (by positivity), ?_⟩
    exact (div_lt_one (by positivity)).mpr (by linarith [ht.2])
  have he (n : ℕ) : digits b n = digits c n := by
    have hp' : (t + (digits b n : ℝ)) / (2 : ℝ)^n ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hp n
    have hq' : (t + (digits c n : ℝ)) / (2 : ℝ)^n ∈ Ico (0 : ℝ) (0 + 1) := by simpa using hq n
    have hh := (AddCircle.coe_eq_coe_iff_of_mem_Ico hp' hq').mp (congrFun hbc n)
    have hh' := (div_left_inj' (show (2 : ℝ)^n ≠ 0 by positivity)).mp hh
    exact_mod_cast add_left_cancel hh'
  funext n
  have hn := he (n+1)
  rw [digits, digits, he n, Nat.add_left_cancel_iff] at hn
  have hmul := Nat.eq_of_mul_eq_mul_right (pow_pos (by decide : 0 < 2) n) hn
  exact (show Function.Injective Bool.toNat by decide) hmul

private noncomputable def traceK (z : Bits × Icc (0 : ℝ) 1) : Carrier :=
  ⟨traceBox z, mem_range_self z⟩

private theorem continuous_traceK : Continuous traceK := continuous_traceBox.subtype_mk _

private theorem traceK_surjective : Function.Surjective traceK := by
  rintro ⟨_, z, rfl⟩
  exact ⟨z, rfl⟩

private def chartOpen : Set Carrier := {x | x.val 0 ≠ 0}

private theorem isOpen_chartOpen : IsOpen chartOpen :=
  (isClosed_eq ((continuous_apply 0).comp continuous_subtype_val) continuous_const).isOpen_compl

private theorem mem_chartOpen_iff (z : Bits × Icc (0 : ℝ) 1) :
    traceK z ∈ chartOpen ↔ (z.2.val : ℝ) ∈ Ioo 0 1 := by
  change trace z.1 z.2 0 ≠ 0 ↔ _
  rw [trace_zero]
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne z.2.2.1 ?_, lt_of_le_of_ne z.2.2.2 ?_⟩
    · intro hz
      exact h (hz ▸ AddCircle.coe_zero (1 : ℝ))
    · intro hz
      exact h (hz.symm ▸ AddCircle.coe_period (1 : ℝ))
  · intro h hn
    exact h.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨h.1.le, h.2⟩).mp hn)

private noncomputable def chartRestriction :
    (traceK ⁻¹' chartOpen) ≃ₜ chartOpen := by
  let f := chartOpen.restrictPreimage traceK
  have hinj : Function.Injective f := by
    rintro ⟨⟨b, t⟩, ht⟩ ⟨⟨c, s⟩, hs⟩ he
    have ht' := (mem_chartOpen_iff (b,t)).mp ht
    have hs' := (mem_chartOpen_iff (c,s)).mp hs
    have htrace : trace b t = trace c s := congrArg (fun z : chartOpen => z.val.val) he
    have hzero := congrFun htrace 0
    rw [trace_zero, trace_zero] at hzero
    have ht'' : (t:ℝ) ∈ Ico (0 : ℝ) (0+1) := by simpa using Ioo_subset_Ico_self ht'
    have hs'' : (s:ℝ) ∈ Ico (0 : ℝ) (0+1) := by simpa using Ioo_subset_Ico_self hs'
    have hts := (AddCircle.coe_eq_coe_iff_of_mem_Ico ht'' hs'').mp hzero
    have heq : t = s := Subtype.ext hts
    subst s
    have hbc : b = c := trace_injective_bits t (Ioo_subset_Ico_self ht') htrace
    subst c
    rfl
  have hsurj := traceK_surjective.restrictPreimage chartOpen
  exact (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed
    continuous_traceK.restrictPreimage (continuous_traceK.isClosedMap.restrictPreimage chartOpen)

private noncomputable def openBox :
    (Bits × Ioo (0 : ℝ) 1) ≃ₜ (traceK ⁻¹' chartOpen) where
  toFun z := ⟨(z.1, ⟨z.2, Ioo_subset_Icc_self z.2.2⟩), (mem_chartOpen_iff _).mpr z.2.2⟩
  invFun z := (z.val.1, ⟨z.val.2, (mem_chartOpen_iff z.val).mp z.2⟩)
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  continuous_toFun := (continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _)

private noncomputable def affineInterval : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1 where
  toFun x := ⟨(x.val + 1) / 2, by constructor <;> linarith [x.2.1, x.2.2]⟩
  invFun x := ⟨2 * x.val - 1, by constructor <;> linarith [x.2.1, x.2.2]⟩
  left_inv x := Subtype.ext (by dsimp; ring)
  right_inv x := Subtype.ext (by dsimp; ring)
  continuous_toFun := ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk
    (fun x => by change (x.val + 1) / 2 ∈ Ioo (0 : ℝ) 1; constructor <;> linarith [x.2.1, x.2.2])
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk
    (fun x => by change 2 * x.val - 1 ∈ Ioo (-1 : ℝ) 1; constructor <;> linarith [x.2.1, x.2.2])

private noncomputable def realInterval : ℝ ≃ₜ Ioo (0 : ℝ) 1 :=
  ((orderIsoIooNegOneOne ℝ).toHomeomorph).trans affineInterval

private noncomputable def chartHomeomorph : (Bits × ℝ) ≃ₜ chartOpen :=
  ((Homeomorph.refl Bits).prodCongr realInterval).trans (openBox.trans chartRestriction)

private noncomputable def chart (z : Bits × ℝ) : Carrier := (chartHomeomorph z).val

private theorem chart_openEmbedding : IsOpenEmbedding chart :=
  isOpen_chartOpen.isOpenEmbedding_subtypeVal.comp chartHomeomorph.isOpenEmbedding

private theorem chart_range : range chart = chartOpen := by
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    exact (chartHomeomorph z).2
  · intro h
    obtain ⟨z, hz⟩ := chartHomeomorph.surjective ⟨x, h⟩
    exact ⟨z, congrArg Subtype.val hz⟩

private theorem chart_apply (z : Bits × ℝ) :
    (chart z).val = trace z.1 (realInterval z.2) := rfl

private noncomputable def endpoint (b : Bits) : Carrier :=
  traceK (b, ⟨0, ⟨le_rfl, zero_le_one⟩⟩)

private theorem continuous_endpoint : Continuous endpoint :=
  continuous_traceK.comp (continuous_id.prodMk continuous_const)

private theorem endpoint_mem (b : Bits) : endpoint b ∈ chartOpenᶜ := by
  intro h
  exact (lt_irrefl (0 : ℝ)) ((mem_chartOpen_iff _).mp h).1

private theorem endpoint_mem_fiber_closure (b : Bits) {D : Set ℝ} (hd : Dense D) :
    endpoint b ∈ closure ((fun r : ℝ => chart (b,r)) '' D) := by
  let g (r : ℝ) : Icc (0 : ℝ) 1 := ⟨realInterval r, Ioo_subset_Icc_self (realInterval r).2⟩
  let z : Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hg : Continuous g := (continuous_subtype_val.comp realInterval.continuous).subtype_mk _
  have hI : Ioo (0 : ℝ) 1 ⊆ closure (Subtype.val '' (g '' D)) := by
    intro t ht
    obtain ⟨r, hr⟩ := realInterval.surjective ⟨t, ht⟩
    have hh := mem_closure_image (continuous_subtype_val.comp hg).continuousAt (hd r)
    have he : (g r).val = t := congrArg Subtype.val hr
    simpa only [image_image, Function.comp_apply, he] using hh
  have hz : z ∈ closure (g '' D) := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    apply closure_minimal hI isClosed_closure
    change (0 : ℝ) ∈ closure (Ioo 0 1)
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have hc : Continuous (fun t : Icc (0 : ℝ) 1 => traceK (b,t)) :=
    continuous_traceK.comp (continuous_const.prodMk continuous_id)
  have hh := mem_closure_image hc.continuousAt hz
  rw [image_image] at hh
  exact hh

private theorem assembled_connected (Y : Set (Bits × ℝ))
    (hd : ∀ c, Dense {r : ℝ | (c,r) ∈ Y})
    (hf : ∀ A B : Set (Bits × ℝ), IsOpen A → IsOpen B → Y ⊆ A ∪ B →
      Y ∩ (A ∩ B) = ∅ → ∀ c r s, (c,r) ∈ Y ∩ A → (c,s) ∈ Y ∩ B → False) :
    IsConnected (chartOpenᶜ ∪ chart '' Y) := by
  let S := chartOpenᶜ ∪ chart '' Y
  have hdS : Dense S := by
    intro x
    by_cases hx : x ∈ chartOpen
    · rw [← chart_range] at hx
      obtain ⟨⟨c,r⟩, rfl⟩ := hx
      have hc : Continuous (fun t : ℝ => chart (c,t)) :=
        chart_openEmbedding.continuous.comp (continuous_const.prodMk continuous_id)
      have hh : chart (c,r) ∈ closure ((fun t : ℝ => chart (c,t)) '' {t : ℝ | (c,t) ∈ Y}) :=
        mem_closure_image hc.continuousAt (hd c r)
      exact closure_mono (by rintro _ ⟨s, hs, rfl⟩; exact Or.inr ⟨_, hs, rfl⟩) hh
    · exact subset_closure (Or.inl hx)
  refine ⟨⟨endpoint (fun _ => false), Or.inl (endpoint_mem _)⟩,
    isPreconnected_iff_subset_of_disjoint.mpr ?_⟩
  intro A B hA hB hcov hdis
  change S ⊆ A ∪ B at hcov
  change S ∩ (A ∩ B) = ∅ at hdis
  change S ⊆ A ∨ S ⊆ B
  have hAB : ∀ c r s, (c,r) ∈ Y → chart (c,r) ∈ A →
      (c,s) ∈ Y → chart (c,s) ∈ B → False := by
    intro c r s hr hAr hs hBs
    refine hf (chart ⁻¹' A) (chart ⁻¹' B) (hA.preimage chart_openEmbedding.continuous)
      (hB.preimage chart_openEmbedding.continuous) (fun x hx => hcov (Or.inr ⟨x,hx,rfl⟩))
      ?_ c r s ⟨hr,hAr⟩ ⟨hs,hBs⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hh : chart z ∈ S ∩ (A ∩ B) := ⟨Or.inr ⟨z, hz.1, rfl⟩, hz.2⟩
    rw [hdis] at hh
    exact hh
  have Hend {E : Set Carrier} (hE : IsOpen E) (c : Bits) (hc : endpoint c ∈ E) :
      ∃ r, (c,r) ∈ Y ∧ chart (c,r) ∈ E := by
    obtain ⟨_, hx, ⟨r, hr, rfl⟩⟩ := mem_closure_iff.mp
      (endpoint_mem_fiber_closure c (hd c)) E hE hc
    exact ⟨r,hr,hx⟩
  by_contra hn
  obtain ⟨hNA, hNB⟩ := not_or.mp hn
  obtain ⟨a, ha, haA⟩ := not_subset.mp hNA
  obtain ⟨b, hb, hbB⟩ := not_subset.mp hNB
  have haB : a ∈ B := (hcov ha).resolve_left haA
  have hbA : b ∈ A := (hcov hb).resolve_right hbB
  let P := closure (S ∩ A)
  let Q := closure (S ∩ B)
  have hpq : P ∪ Q = univ := by
    change closure (S ∩ A) ∪ closure (S ∩ B) = univ
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_left.mpr hcov, hdS.closure_eq]
  have hint : (P ∩ Q).Nonempty := by
    by_contra he
    have hnil : P ∩ Q = ∅ := not_nonempty_iff_eq_empty.mp he
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_univ P Q
        isClosed_closure isClosed_closure (by rw [hpq]) (by rwa [univ_inter]) with h | h
    · have hx : a ∈ P ∩ Q := ⟨h (mem_univ _), subset_closure ⟨ha,haB⟩⟩
      rw [hnil] at hx
      exact hx
    · have hx : b ∈ P ∩ Q := ⟨subset_closure ⟨hb,hbA⟩, h (mem_univ _)⟩
      rw [hnil] at hx
      exact hx
  obtain ⟨x, hxP, hxQ⟩ := hint
  have hxS : x ∉ S := by
    intro hx
    rcases hcov hx with hxA | hxB
    · obtain ⟨z, hzA, hzS, hzB⟩ := mem_closure_iff.mp hxQ A hA hxA
      have hh : z ∈ S ∩ (A ∩ B) := ⟨hzS,hzA,hzB⟩
      rw [hdis] at hh
      exact hh
    · obtain ⟨z, hzB, hzS, hzA⟩ := mem_closure_iff.mp hxP B hB hxB
      have hh : z ∈ S ∩ (A ∩ B) := ⟨hzS,hzA,hzB⟩
      rw [hdis] at hh
      exact hh
  have hx : x ∈ range chart := by rw [chart_range]; exact not_not.mp (fun h => hxS (Or.inl h))
  obtain ⟨⟨c,r⟩,rfl⟩ := hx
  have hgo (E G : Set Carrier) (hE : IsOpen E) (he : endpoint c ∈ E)
      (hxG : chart (c,r) ∈ closure (S ∩ G)) :
      ∃ d t s, (d,t) ∈ Y ∧ chart (d,t) ∈ E ∧ (d,s) ∈ Y ∧ chart (d,s) ∈ G := by
    have hO : IsOpen (chart '' ((endpoint ∘ Prod.fst) ⁻¹' E)) :=
      chart_openEmbedding.isOpenMap _ (hE.preimage (continuous_endpoint.comp continuous_fst))
    have hm : chart (c,r) ∈ chart '' ((endpoint ∘ Prod.fst) ⁻¹' E) := ⟨_,he,rfl⟩
    obtain ⟨_, ⟨⟨d,s⟩, hdE, rfl⟩, hzS, hzG⟩ := mem_closure_iff.mp hxG _ hO hm
    have hdY : (d,s) ∈ Y := by
      rcases hzS with hn | ⟨z,hz,hze⟩
      · exact False.elim (hn ((chartHomeomorph (d,s)).2))
      · exact chart_openEmbedding.injective hze ▸ hz
    obtain ⟨t, ht, htE⟩ := Hend hE d hdE
    exact ⟨d,t,s,ht,htE,hdY,hzG⟩
  rcases hcov (Or.inl (endpoint_mem c)) with he | he
  · obtain ⟨d,t,s,ht,htA,hs,hsB⟩ := hgo A B hA he hxQ
    exact hAB d t s ht htA hs hsB
  · obtain ⟨d,t,s,ht,htB,hs,hsA⟩ := hgo B A hB he hxP
    exact hAB d s t hs hsA ht htB

private theorem assembled_gdelta {Y : Set (Bits × ℝ)} (hy : IsGδ Y) :
    IsGδ (chartOpenᶜ ∪ chart '' Y) := by
  obtain ⟨U, ho, he⟩ := hy.eq_iInter_nat
  have him : chart '' Y = ⋂ n, chart '' U n := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact mem_iInter.mpr fun n => ⟨z, mem_iInter.mp (he ▸ hz) n, rfl⟩
    · intro hx
      obtain ⟨z, _, rfl⟩ := mem_iInter.mp hx 0
      refine ⟨z, ?_, rfl⟩
      rw [he]
      apply mem_iInter.mpr
      intro n
      obtain ⟨w, hw, hwz⟩ := mem_iInter.mp hx n
      exact chart_openEmbedding.injective hwz ▸ hw
  rw [him]
  exact isOpen_chartOpen.isClosed_compl.isGδ.union
    (IsGδ.iInter_of_isOpen fun n => chart_openEmbedding.isOpenMap _ (ho n))

private theorem assembled_nontrivial {Y : Set (Bits × ℝ)}
    (hd : ∀ c, Dense {r : ℝ | (c,r) ∈ Y}) : (chartOpenᶜ ∪ chart '' Y).Nontrivial := by
  let c : Bits := fun _ => false
  obtain ⟨r, hr⟩ := (hd c).nonempty
  refine ⟨endpoint c, Or.inl (endpoint_mem c), chart (c,r), Or.inr ⟨_,hr,rfl⟩, ?_⟩
  intro h
  exact endpoint_mem c (h ▸ (chartHomeomorph (c,r)).2)

private theorem carrier_coherent (x : Carrier) (n : ℕ) :
    2 • x.val (n+1) = x.val n := by
  rcases x with ⟨_, ⟨⟨b,t⟩, rfl⟩⟩
  exact trace_coherent b t n

private theorem carrier_missing_coordinate {H : Set Carrier} (hproper : closure H ≠ univ) :
    ∃ n : ℕ, ∃ a : UnitAddCircle, ∀ x ∈ H, x.val n ≠ a := by
  have hx : ∃ x : Carrier, x ∉ closure H := by
    by_contra hn
    apply hproper
    exact eq_univ_of_forall fun x => not_not.mp (fun hx => hn ⟨x,hx⟩)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨O,hO,hpre⟩ := IsInducing.subtypeVal.isOpen_iff.mp
    (isClosed_closure (s := H)).isOpen_compl
  have hxo : x.val ∈ O := by
    change x ∈ Subtype.val ⁻¹' O
    rw [hpre]
    exact hx
  obtain ⟨V, ⟨U, F, _, rfl⟩, hxV, hVO⟩ :=
    (isTopologicalBasis_pi fun _ : ℕ => isTopologicalBasis_opens).exists_subset_of_mem_open hxo hO
  obtain ⟨n, hn⟩ := Finset.bddAbove F
  refine ⟨n, x.val n, fun y hy he => ?_⟩
  have hyV : y.val ∈ (F : Set ℕ).pi U := by
    intro j hj
    have hjn : j ≤ n := hn hj
    have hej : y.val j = x.val j := by
      rw [coherent_lower (carrier_coherent y) hjn, coherent_lower (carrier_coherent x) hjn, he]
    rw [hej]
    exact hxV j hj
  have hyO : y ∈ Subtype.val ⁻¹' O := hVO hyV
  rw [hpre] at hyO
  exact hyO (subset_closure hy)

private theorem orbit_add (t s : ℝ) : orbit (t+s) = orbit t + orbit s := by
  funext n
  change (↑((t+s) / (2 : ℝ)^n) : UnitAddCircle) = ↑(t / (2 : ℝ)^n) + ↑(s / (2 : ℝ)^n)
  rw [add_div, AddCircle.coe_add]

private theorem orbit_at_scaled (n : ℕ) (t : ℝ) :
    orbit ((2 : ℝ)^n * t) n = (↑t : UnitAddCircle) := by
  change (↑((2 : ℝ)^n * t / (2 : ℝ)^n) : UnitAddCircle) = ↑t
  congr 1
  field_simp

private theorem preconnected_fixed_coordinate {P : Set CircleProduct} (hc : IsPreconnected P)
    (n : ℕ) (hcoh : ∀ x ∈ P, ∀ j, 2 • x (j+1) = x j)
    (hn : ∀ x ∈ P, x n = 0) : P.Subsingleton := by
  intro x hx y hy
  funext j
  by_cases hj : j ≤ n
  · rw [coherent_lower (hcoh x hx) hj, coherent_lower (hcoh y hy) hj, hn x hx, hn y hy]
  · have hnj : n ≤ j := by omega
    let E : Set UnitAddCircle := (fun z : CircleProduct => z j) '' P
    have hE : IsPreconnected E := hc.image _ (continuous_apply j).continuousOn
    have ht : E ⊆ {u : UnitAddCircle | (2 ^ (j-n) : ℕ) • u = 0} := by
      rintro _ ⟨z,hz,rfl⟩
      change (2 ^ (j-n) : ℕ) • z j = 0
      rw [← coherent_lower (hcoh z hz) hnj, hn z hz]
    have hfin := (AddCircle.finite_torsion (1 : ℝ) (pow_pos (by decide : 0 < 2) (j-n))).subset ht
    by_contra he
    exact (hE.infinite_of_nontrivial ⟨x j, ⟨x,hx,rfl⟩, y j, ⟨y,hy,rfl⟩, he⟩) hfin

private theorem carrier_proper_preconnected (Y : Set (Bits × ℝ))
    (hy : ∀ H ⊆ Y, IsPreconnected H → H.Subsingleton)
    (H : Set Carrier) (hH : H ⊆ chartOpenᶜ ∪ chart '' Y) (hc : IsPreconnected H)
    (hproper : closure H ≠ univ) : H.Subsingleton := by
  obtain ⟨n, a, ha⟩ := carrier_missing_coordinate hproper
  obtain ⟨b, _, hb⟩ := AddCircle.eq_coe_Ico a
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) b
  let f (z : Carrier) : ℝ := e.symm (z.val n)
  have ht (z : Carrier) (hz : z ∈ H) : z.val n ∈ e.target := by
    change z.val n ≠ (b : UnitAddCircle)
    rw [hb]
    exact ha z hz
  have hf : ContinuousOn f H :=
    e.continuousOn_symm.comp ((continuous_apply n).comp continuous_subtype_val).continuousOn ht
  have hfq (z : Carrier) (hz : z ∈ H) : (↑(f z) : UnitAddCircle) = z.val n :=
    e.right_inv (ht z hz)
  let scale := (2 : ℝ) ^ n
  let v (z : Carrier) := z.val - orbit (scale * f z)
  have hv : ContinuousOn v H := continuous_subtype_val.continuousOn.sub
    (continuous_orbit.continuousOn.comp (continuousOn_const.mul hf) (mapsTo_univ _ _))
  have hvconst : (v '' H).Subsingleton :=
    preconnected_fixed_coordinate (hc.image v hv) n
      (by
        rintro _ ⟨z, hz, rfl⟩ j
        change (2 : ℕ) • (z.val (j+1) - orbit (scale * f z) (j+1)) =
          z.val j - orbit (scale * f z) j
        rw [nsmul_sub, carrier_coherent, orbit_coherent])
      (by
        rintro _ ⟨z, hz, rfl⟩
        change z.val n - orbit ((2 : ℝ)^n * f z) n = 0
        rw [orbit_at_scaled, hfq z hz, sub_self])
  intro x hx y hy'
  by_contra hxy
  let g (t : ℝ) := v x + orbit (scale * t)
  have hg : Continuous g := continuous_const.add (continuous_orbit.comp (continuous_const.mul continuous_id))
  have hgf (z : Carrier) (hz : z ∈ H) : g (f z) = z.val := by
    have he : v x = v z := hvconst ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩
    change v x + orbit (scale * f z) = z.val
    rw [he]
    exact sub_add_cancel _ _
  let L := f '' H
  have hL : IsPreconnected L := hc.image f hf
  have hginj : InjOn g L := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
    rw [hgf z hz, hgf w hw] at he
    exact congrArg f (Subtype.ext he)
  have hrealized : ∀ t ∈ L, ∃ z ∈ H, g t = z.val := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, hgf z hz⟩
  have hfxy : f x ≠ f y := by
    intro he
    apply hxy
    exact Subtype.ext ((hgf x hx).symm.trans ((congrArg g he).trans (hgf y hy')))
  have hinterval : ∃ l r : ℝ, l ∈ L ∧ r ∈ L ∧ l < r := by
    rcases lt_or_gt_of_ne hfxy with h | h
    · exact ⟨f x, f y, ⟨x,hx,rfl⟩, ⟨y,hy',rfl⟩, h⟩
    · exact ⟨f y, f x, ⟨y,hy',rfl⟩, ⟨x,hx,rfl⟩, h⟩
  obtain ⟨l,r,hl,hr,hlr⟩ := hinterval
  have hlrL : Ioo l r ⊆ L := Ioo_subset_Icc_self.trans (hL.Icc_subset hl hr)
  have hnon {p q : ℝ} (hpq : p < q) (hsub : Ioo p q ⊆ L) :
      (g '' Ioo p q).Nontrivial := by
    obtain ⟨s, hps, hsq⟩ := exists_between hpq
    obtain ⟨t, hst, htq⟩ := exists_between hsq
    exact (show (Ioo p q).Nontrivial from
      ⟨s, ⟨hps,hsq⟩, t, ⟨hps.trans hst,htq⟩, hst.ne⟩).image_of_injOn (hginj.mono hsub)
  let U := Ioo l r ∩ {t : ℝ | g t 0 ≠ 0}
  have hU : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun ((continuous_apply 0).comp hg) continuous_const)
  have hUne : U.Nonempty := by
    by_contra he
    apply (hnon hlr hlrL).not_subsingleton
    refine preconnected_fixed_coordinate (isPreconnected_Ioo.image g hg.continuousOn) 0 ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩ j
      obtain ⟨z, _, hz⟩ := hrealized t (hlrL ht)
      rw [hz, carrier_coherent]
    · rintro _ ⟨t, ht, rfl⟩
      by_contra ht0
      exact he ⟨t, ht, ht0⟩
  obtain ⟨p,q,hpq,hpqU⟩ := hU.exists_Ioo_subset hUne
  let ch := Subtype.val ∘ chart
  have hch : IsInducing ch := IsInducing.subtypeVal.comp chart_openEmbedding.isEmbedding.isInducing
  have hchin : Function.Injective ch := Subtype.val_injective.comp chart_openEmbedding.injective
  have hchart : g '' Ioo p q ⊆ ch '' Y := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, htz⟩ := hrealized t (hlrL (hpqU ht).1)
    have hzO : z ∈ chartOpen := by
      change z.val 0 ≠ 0
      rw [← htz]
      exact (hpqU ht).2
    obtain ⟨w, hw, rfl⟩ := (hH hz).resolve_left (fun h => h hzO)
    exact ⟨w, hw, htz.symm⟩
  let K := ch ⁻¹' (g '' Ioo p q)
  have hK : ch '' K = g '' Ioo p q :=
    image_preimage_eq_of_subset (hchart.trans (image_subset_range _ _))
  have hKY : K ⊆ Y := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hchart hz
    exact hchin he ▸ hw
  have hKc : IsPreconnected K := hch.isPreconnected_image.mp
    (hK.symm ▸ isPreconnected_Ioo.image g hg.continuousOn)
  apply (hnon hpq (fun _ ht => hlrL (hpqU ht).1)).not_subsingleton
  rw [← hK]
  exact (hy K hKY hKc).image ch

private theorem counterexample_from_barrier
    (F : Set ((ℕ → Bool) × ℝ)) (hF : IsClosed F) (hb : Bridges F)
    (hf : ∀ c, {r : ℝ | (c, r) ∈ F}.Nonempty ∧ {r : ℝ | (c, r) ∈ F}.Finite) :
    ¬ (type_of% @OMA.S_mo_33928.main) := by
  obtain ⟨Y, hg, hd, htotal, hfiber⟩ := translated_complement F hF hb hf
  have hW : Widely (chartOpenᶜ ∪ chart '' Y) := by
    intro H hH hn hc
    have he : closure H = univ := by
      by_contra hproper
      exact hn.not_subsingleton (carrier_proper_preconnected Y htotal H hH hc hproper)
    rw [he]
    exact subset_univ _
  intro h
  let _ : MetricSpace Carrier := TopologicalSpace.metrizableSpaceMetric Carrier
  exact banach_transfer (assembled_nontrivial hd) (assembled_connected Y hd hfiber)
    (assembled_gdelta hg) hW h.2

end MO33928

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33928.main) := by
  obtain ⟨F, hF, hb, hf⟩ := MO33928.exists_barrier
  exact MO33928.counterexample_from_barrier F hF hb hf
