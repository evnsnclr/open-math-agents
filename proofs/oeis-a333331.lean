import OMAStatements.S_oeis_a333331

/- Crux. For every T : PowerSeries ℚ with constantCoeff T = 0 and
   T = X * (exp ℚ).subst T, and every n k : ℕ, the number of maps
   f : Fin n → Fin n for which every vertex reaches a fixed point
   under some finite iterate and exactly k vertices are fixed, multiplied
   by k.factorial, equals n.factorial * coeff n (T ^ k) in ℚ. -/

open scoped BigOperators
open Finset

namespace OMA.S_oeis_a333331

section Matching

variable {I V : Type*} [Fintype V] [DecidableEq V]

private def degree (s : Finset I) (f : I → Option V) (v : V) : ℕ :=
  (s.filter fun i => f i = some v).card

private noncomputable def neighborhood (s : Finset I) (A : I → Finset V)
    (t : Finset V) : Finset I := by
  classical
  exact s.filter fun i => ∃ v ∈ t, v ∈ A i

private theorem mem_neighborhood {s : Finset I} {A : I → Finset V} {t : Finset V} {i : I} :
    i ∈ neighborhood s A t ↔ i ∈ s ∧ ∃ v ∈ t, v ∈ A i := by
  simp [neighborhood]

private def Feasible (s : Finset I) (A : I → Finset V) (d : V → ℕ) : Prop :=
  ∀ t : Finset V, ∑ v ∈ t, d v ≤ (neighborhood s A t).card

private theorem feasible_degree {s : Finset I} {A : I → Finset V} {f : I → Option V}
    (hf : ∀ i ∈ s, ∀ v, f i = some v → v ∈ A i) :
    Feasible s A (degree s f) := by
  classical
  intro t
  have h := sum_card_fiberwise_eq_card_filter s (t.image Option.some) f
  have hinj : Function.Injective (Option.some : V → Option V) := fun _ _ => Option.some.inj
  rw [sum_image hinj.injOn] at h
  change (∑ v ∈ t, degree s f v) = _ at h
  rw [h]
  apply card_le_card
  intro i hi
  obtain ⟨his, hi⟩ := mem_filter.mp hi
  obtain ⟨v, hvt, hv⟩ := mem_image.mp hi
  exact mem_neighborhood.mpr ⟨his, v, hvt, hf i his v hv.symm⟩

private theorem exists_degree_of_feasible {s : Finset I} {A : I → Finset V} {d : V → ℕ}
    (hd : Feasible s A d) :
    ∃ f : I → Option V, (∀ i ∈ s, ∀ v, f i = some v → v ∈ A i) ∧ degree s f = d := by
  classical
  let neighbors : (Σ v, Fin (d v)) → Finset I := fun z => s.filter fun i => z.1 ∈ A i
  have hall : ∀ U : Finset (Σ v, Fin (d v)), U.card ≤ (U.biUnion neighbors).card := by
    intro U
    let t := U.image Sigma.fst
    let units (v : V) : Finset (Σ v, Fin (d v)) :=
      univ.map ⟨Sigma.mk v, by intro a b h; cases h; rfl⟩
    have hu : U ⊆ t.biUnion units := by
      rintro ⟨v, k⟩ hz
      exact mem_biUnion.mpr ⟨v, mem_image_of_mem _ hz, mem_map.mpr ⟨k, mem_univ _, rfl⟩⟩
    have hn : U.biUnion neighbors = neighborhood s A t := by
      ext i
      simp only [mem_biUnion, mem_neighborhood, neighbors, mem_filter, t, mem_image]
      constructor
      · rintro ⟨z, hz, hi, hzA⟩
        exact ⟨hi, z.1, ⟨z, hz, rfl⟩, hzA⟩
      · rintro ⟨hi, v, ⟨z, hz, rfl⟩, hv⟩
        exact ⟨z, hz, hi, hv⟩
    rw [hn]
    calc
      U.card ≤ (t.biUnion units).card := card_le_card hu
      _ ≤ ∑ v ∈ t, (units v).card := card_biUnion_le
      _ = ∑ v ∈ t, d v := by simp [units]
      _ ≤ _ := hd t
  obtain ⟨g, hg, hgn⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' neighbors).mp hall
  let f (i : I) : Option V := if h : ∃ z, g z = i then some h.choose.1 else none
  have hfg (i : I) (v : V) : f i = some v ↔ ∃ k : Fin (d v), g ⟨v, k⟩ = i := by
    unfold f
    split_ifs with h
    · constructor
      · intro hv
        have hz := h.choose_spec
        generalize h.choose = z at hv hz
        obtain ⟨w, k⟩ := z
        change some w = some v at hv
        obtain rfl := Option.some.inj hv
        exact ⟨k, hz⟩
      · rintro ⟨k, hk⟩
        have he : h.choose = ⟨v, k⟩ := hg (h.choose_spec.trans hk.symm)
        simp [he]
    · simp only [reduceCtorEq, false_iff]
      exact fun ⟨k, hk⟩ => h ⟨⟨v, k⟩, hk⟩
  refine ⟨f, ?_, ?_⟩
  · intro i hi v hv
    obtain ⟨k, rfl⟩ := (hfg i v).mp hv
    exact (mem_filter.mp (hgn ⟨v, k⟩)).2
  · funext v
    have he : s.filter (fun i => f i = some v) =
        (univ : Finset (Fin (d v))).image (fun k => g ⟨v, k⟩) := by
      ext i
      simp only [mem_filter, hfg, mem_image, mem_univ, true_and]
      constructor
      · exact And.right
      · rintro ⟨k, rfl⟩
        exact ⟨(mem_filter.mp (hgn ⟨v, k⟩)).1, ⟨k, rfl⟩⟩
    have hginj : Function.Injective (fun k : Fin (d v) => g ⟨v, k⟩) := by
      intro a b hab
      simpa using hg hab
    simp [degree, he, card_image_of_injective _ hginj]

private noncomputable def scores (s : Finset I) (A : I → Finset V) : Finset (V → ℕ) := by
  classical
  exact ((univ : Finset (V → Fin (s.card + 1))).image
    (fun d v => (d v).val)).filter (Feasible s A)

private theorem mem_scores {s : Finset I} {A : I → Finset V} {d : V → ℕ} :
    d ∈ scores s A ↔ Feasible s A d := by
  classical
  unfold scores
  simp only [mem_filter, mem_image, mem_univ, true_and]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  refine ⟨fun v => ⟨d v, Nat.lt_succ_of_le ?_⟩, rfl⟩
  have hv := h {v}
  rw [sum_singleton] at hv
  exact hv.trans (by unfold neighborhood; exact card_filter_le _ _)

private theorem mem_scores_iff_degree {s : Finset I} {A : I → Finset V} {d : V → ℕ} :
    d ∈ scores s A ↔
      ∃ f : I → Option V, (∀ i ∈ s, ∀ v, f i = some v → v ∈ A i) ∧ degree s f = d := by
  rw [mem_scores]
  exact ⟨exists_degree_of_feasible, fun ⟨f, hf, h⟩ => h ▸ feasible_degree hf⟩


private def unit (v : V) : V → ℕ := fun w => if w = v then 1 else 0

private theorem feasible_mono {s : Finset I} {A : I → Finset V} {d e : V → ℕ}
    (hd : Feasible s A d) (he : ∀ v, e v ≤ d v) : Feasible s A e := by
  intro t
  exact (sum_le_sum fun v _ => he v).trans (hd t)

private theorem degree_insert [DecidableEq I] {s : Finset I} {i : I} (hi : i ∉ s)
    (f : I → Option V) :
    degree (insert i s) f = degree s f + ((f i).elim 0 unit) := by
  funext v
  cases h : f i with
  | none => simp [degree, filter_insert, h]
  | some w =>
    by_cases he : v = w
    · subst v
      simp [degree, filter_insert, h, unit, hi]
    · simp [degree, filter_insert, h, unit, he, Ne.symm he]

private theorem scores_insert [DecidableEq I] (s : Finset I) (A : I → Finset V)
    {i : I} (hi : i ∉ s) :
    scores (insert i s) A =
      scores s A ∪ (A i).biUnion (fun v => (scores s A).image (fun d => d + unit v)) := by
  classical
  ext d
  simp only [mem_union, mem_biUnion, mem_image, mem_scores_iff_degree]
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hfs : ∀ j ∈ s, ∀ v, f j = some v → v ∈ A j :=
      fun j hj => hf j (mem_insert_of_mem hj)
    rw [degree_insert hi f]
    cases hfi : f i with
    | none => exact Or.inl ⟨f, hfs, by simp [hfi]⟩
    | some v => exact Or.inr ⟨v, hf i (mem_insert_self _ _) v hfi, degree s f, ⟨f, hfs, rfl⟩, by simp [hfi]⟩
  · intro hd
    have hold : ∃ f : I → Option V, ∃ z : Option V,
        (∀ j ∈ s, ∀ v, f j = some v → v ∈ A j) ∧
        (∀ v, z = some v → v ∈ A i) ∧ degree s f + z.elim 0 unit = d := by
      rcases hd with ⟨f, hf, rfl⟩ | ⟨v, hv, e, he, rfl⟩
      · exact ⟨f, none, hf, by simp, by simp⟩
      · obtain ⟨f, hf, rfl⟩ := he
        exact ⟨f, some v, hf, by simpa, rfl⟩
    obtain ⟨f, z, hf, hz, hd⟩ := hold
    let g := Function.update f i z
    have hgs : ∀ j ∈ s, g j = f j := by
      intro j hj
      have hji : j ≠ i := by rintro rfl; exact hi hj
      simp [g, hji]
    have hdeg : degree s g = degree s f := by
      funext v
      unfold degree
      congr 1
      exact filter_congr fun j hj => by rw [hgs j hj]
    refine ⟨g, ?_, ?_⟩
    · intro j hj v hv
      rcases mem_insert.mp hj with rfl | hj
      · exact hz v (by simpa [g] using hv)
      · exact hf j hj v (by simpa only [hgs j hj] using hv)
    · simpa [degree_insert hi g, hdeg, g] using hd

private def merged (u v : V) (d : V → ℕ) (w : V) : ℕ :=
  if w = u then 0 else if w = v then d u + d v else d w

private def advance (u v : V) (d : V → ℕ) (w : V) : ℕ :=
  if w = u then d u + 1 else if w = v then d v - 1 else d w

private theorem merged_same {u v : V} (h : u ≠ v) {d e : V → ℕ}
    (he : merged u v d = merged u v e) :
    d u + d v = e u + e v ∧ (∀ w, w ≠ u → w ≠ v → d w = e w) := by
  refine ⟨?_, ?_⟩
  · simpa [merged, Ne.symm h] using congrFun he v
  · intro w hwu hwv
    simpa [merged, hwu, hwv] using congrFun he w

private theorem advance_mem_scores {s : Finset I} {A : I → Finset V} {u v : V}
    (huv : u ≠ v) {d e : V → ℕ} (hd : d ∈ scores s A) (he : e ∈ scores s A)
    (hm : merged u v d = merged u v e) (hlt : d u < e u) :
    advance u v d ∈ scores s A := by
  obtain ⟨hsum, hout⟩ := merged_same huv hm
  have hdv : 0 < d v := by omega
  rw [mem_scores] at hd he ⊢
  intro t
  by_cases hu : u ∈ t
  · by_cases hv : v ∈ t
    · have hue : u ∈ t.erase v := mem_erase.mpr ⟨huv, hu⟩
      have hrest : (∑ w ∈ (t.erase v).erase u, advance u v d w) =
          ∑ w ∈ (t.erase v).erase u, d w := by
        apply sum_congr rfl
        intro w hw
        simp [advance, (mem_erase.mp hw).1, (mem_erase.mp (mem_erase.mp hw).2).1]
      have h :
          (∑ w ∈ t, advance u v d w) = ∑ w ∈ t, d w := by
        calc
          _ = (∑ w ∈ (t.erase v).erase u, advance u v d w) +
              advance u v d u + advance u v d v := by
                rw [sum_erase_add _ _ hue, sum_erase_add _ _ hv]
          _ = (∑ w ∈ (t.erase v).erase u, d w) + d u + d v := by
                rw [hrest]
                simp [advance, Ne.symm huv]
                omega
          _ = _ := by rw [sum_erase_add _ _ hue, sum_erase_add _ _ hv]
      rw [h]
      exact hd t
    · refine (sum_le_sum fun w hw => ?_).trans (he t)
      by_cases hwu : w = u
      · subst w
        simpa [advance] using hlt
      · have hwv : w ≠ v := fun h => hv (h ▸ hw)
        simp [advance, hwu, hwv, hout w hwu hwv]
  · refine (sum_le_sum fun w hw => ?_).trans (hd t)
    have hwu : w ≠ u := fun h => hu (h ▸ hw)
    by_cases hwv : w = v
    · simp [advance, hwu, hwv, huv.symm]
    · simp [advance, hwu, hwv]

private theorem advance_merge {u v : V} (huv : u ≠ v) {d : V → ℕ} (hdv : 0 < d v) :
    merged u v (advance u v d) = merged u v d := by
  funext w
  by_cases hwu : w = u
  · simp [merged, hwu]
  by_cases hwv : w = v
  · simp only [merged, hwu, hwv, if_false, if_true, advance, huv.symm]
    omega
  · simp [merged, advance, hwu, hwv]

private theorem shift_inj (v : V) : Function.Injective (fun d : V → ℕ => d + unit v) :=
  fun _ _ => add_right_cancel

private theorem shift_eq_iff {u v : V} (huv : u ≠ v) (d e : V → ℕ) :
    d + unit u = e + unit v ↔ 0 < d v ∧ e = advance u v d := by
  constructor
  · intro he
    have hh := congrFun he v
    simp [unit, Ne.symm huv] at hh
    refine ⟨by omega, ?_⟩
    funext w
    have hh := congrFun he w
    by_cases hwu : w = u
    · subst w
      simpa [unit, advance, huv] using hh.symm
    · by_cases hwv : w = v
      · subst w
        simp [unit, advance, huv.symm] at hh ⊢
        omega
      · simpa [unit, advance, hwu, hwv] using hh.symm
  · rintro ⟨hdv, rfl⟩
    funext w
    by_cases hwu : w = u
    · simp [unit, advance, hwu, huv]
    · by_cases hwv : w = v
      · simp [unit, advance, hwu, hwv, huv.symm]
        omega
      · simp [unit, advance, hwu, hwv]


private def project (p : V → Option V) (d : V → ℕ) (w : V) : ℕ :=
  ∑ v ∈ univ.filter (fun v => p v = some w), d v

private noncomputable def projectSupport (p : V → Option V) (B : Finset V) : Finset V := by
  classical
  exact univ.filter fun w => ∃ v ∈ B, p v = some w

private theorem mem_projectSupport {p : V → Option V} {B : Finset V} {w : V} :
    w ∈ projectSupport p B ↔ ∃ v ∈ B, p v = some w := by
  classical
  simp [projectSupport]

private theorem degree_project (s : Finset I) (p : V → Option V) (f : I → Option V) :
    degree s (fun i => (f i).bind p) = project p (degree s f) := by
  funext w
  let t := univ.filter (fun v => p v = some w)
  have hinj : Function.Injective (Option.some : V → Option V) := fun _ _ => Option.some.inj
  have hh := sum_card_fiberwise_eq_card_filter s (t.image Option.some) f
  rw [sum_image hinj.injOn] at hh
  change _ = ∑ v ∈ t, degree s f v
  rw [show (∑ v ∈ t, degree s f v) = _ from hh]
  unfold degree
  congr 1
  apply filter_congr
  intro i hi
  cases h : f i <;> simp [h, t]

private theorem scores_project (s : Finset I) (A : I → Finset V) (p : V → Option V) :
    (scores s A).image (project p) = scores s (fun i => projectSupport p (A i)) := by
  classical
  ext d
  constructor
  · intro hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd
    obtain ⟨f, hf, rfl⟩ := mem_scores_iff_degree.mp he
    refine mem_scores_iff_degree.mpr ⟨fun i => (f i).bind p, ?_, degree_project s p f⟩
    intro i hi w hw
    cases h : f i with
    | none => simp [h] at hw
    | some v => exact mem_projectSupport.mpr ⟨v, hf i hi v h, by simpa [h] using hw⟩
  · intro hd
    obtain ⟨g, hg, rfl⟩ := mem_scores_iff_degree.mp hd
    let f (i : I) : Option V :=
      if h : ∃ v ∈ A i, p v = g i ∧ g i ≠ none then some h.choose else none
    have hfg : ∀ i ∈ s, (f i).bind p = g i := by
      intro i hi
      unfold f
      split_ifs with h
      · exact h.choose_spec.2.1
      · cases he : g i with
        | none => rfl
        | some w =>
          obtain ⟨v, hv, hp⟩ := mem_projectSupport.mp (hg i hi w he)
          exact (h ⟨v, hv, by simpa [he] using hp⟩).elim
    have hf : ∀ i ∈ s, ∀ v, f i = some v → v ∈ A i := by
      intro i hi v
      unfold f
      split_ifs with h
      · intro hv
        obtain rfl := Option.some.inj hv
        exact h.choose_spec.1
      · simp
    refine mem_image.mpr ⟨degree s f, mem_scores_iff_degree.mpr ⟨f, hf, rfl⟩, ?_⟩
    rw [← degree_project]
    funext w
    unfold degree
    congr 1
    exact filter_congr fun i hi => by simpa only [hfg i hi]

private def collapse (u v : V) (w : V) : V := if w = u then v else w

private theorem project_collapse {u v : V} (huv : u ≠ v) :
    project (fun w => some (collapse u v w)) = merged u v := by
  funext d w
  simp only [project, Option.some.injEq]
  by_cases hwu : w = u
  · subst w
    have he : univ.filter (fun x => collapse u v x = u) = ∅ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      by_cases hx : x = u <;> simp [collapse, hx, huv.symm]
    simp [he, merged]
  by_cases hwv : w = v
  · subst w
    have he : univ.filter (fun x => collapse u v x = v) = {u, v} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      by_cases hx : x = u <;> simp [collapse, hx]
    simp [he, merged, huv, huv.symm]
  · have he : univ.filter (fun x => collapse u v x = w) = {w} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      by_cases hx : x = u <;> simp [collapse, hx, hwu, Ne.symm hwu, Ne.symm hwv]
    simp [he, merged, hwu, hwv]

private theorem scores_collapse {u v : V} (huv : u ≠ v) (s : Finset I) (A : I → Finset V) :
    (scores s A).image (merged u v) = scores s (fun i => (A i).image (collapse u v)) := by
  classical
  rw [← project_collapse huv, scores_project]
  congr 1
  funext i
  ext w
  simp [mem_projectSupport]

private theorem scores_erase (s : Finset I) (A : I → Finset V) (U : Finset V) :
    (scores s A).filter (fun d => ∀ v ∈ U, d v = 0) =
      scores s (fun i => A i \ U) := by
  classical
  have hn (t : Finset V) :
      neighborhood s (fun i => A i \ U) t = neighborhood s A (t \ U) := by
    ext i
    simp only [mem_neighborhood, mem_sdiff]
    aesop
  ext d
  simp only [mem_filter, mem_scores, Feasible, hn]
  constructor
  · rintro ⟨hd, hzero⟩ t
    have hf : ∑ v ∈ t, d v = ∑ v ∈ t \ U, d v := by
      rw [← sum_filter_add_sum_filter_not t (fun v => v ∈ U)]
      have hz : ∑ v ∈ t.filter (fun v => v ∈ U), d v = 0 :=
        sum_eq_zero fun v hv => hzero v (mem_filter.mp hv).2
      rw [hz, zero_add]
      congr 1
      ext v
      simp
    exact hf.trans_le (hd (t \ U))
  · intro hd
    refine ⟨fun t => (hd t).trans (card_le_card ?_), ?_⟩
    · intro i hi
      obtain ⟨his, v, hvt, hv⟩ := mem_neighborhood.mp hi
      exact mem_neighborhood.mpr ⟨his, v, (mem_sdiff.mp hvt).1, hv⟩
    · intro v hv
      have he : ({v} : Finset V) \ U = ∅ := by
        ext w
        by_cases hw : w = v <;> simp [hw, hv]
      simpa [he, neighborhood] using hd {v}


private theorem mem_shift_of_pos {s : Finset I} {A : I → Finset V} {v : V} {d : V → ℕ}
    (hd : d ∈ scores s A) :
    d ∈ (scores s A).image (fun e => e + unit v) ↔ 0 < d v := by
  classical
  constructor
  · rintro hd
    obtain ⟨e, he, rfl⟩ := mem_image.mp hd
    simp [unit]
  · intro hv
    let e := fun w => d w - unit v w
    have he : e ∈ scores s A := mem_scores.mpr
      (feasible_mono (mem_scores.mp hd) fun w => Nat.sub_le ..)
    refine mem_image.mpr ⟨e, he, ?_⟩
    funext w
    by_cases he : w = v
    · subst w
      change d v - unit v v + unit v v = d v
      simp [unit]
      omega
    · simp [e, unit, he]

private theorem scores_card_insert_single [DecidableEq I] {s : Finset I} {A : I → Finset V}
    {i : I} (hi : i ∉ s) {u : V} (hA : A i = {u}) :
    (scores (insert i s) A).card =
      (scores s A).card + (scores s (fun j => A j \ {u})).card := by
  classical
  let S := scores s A
  let L := S.image (fun d => d + unit u)
  let Z := S.filter (fun d => ∀ v ∈ ({u} : Finset V), d v = 0)
  have hL : L.card = S.card := card_image_of_injective S (shift_inj u)
  have hZ : S \ (S ∩ L) = Z := by
    ext d
    simp only [Z, mem_sdiff, mem_inter, mem_filter]
    by_cases hd : d ∈ S
    · have hs : d ∈ L ↔ 0 < d u := mem_shift_of_pos hd
      simp [hd, hs]
    · simp [hd]
  have hZc := card_sdiff_add_card_eq_card (inter_subset_left : S ∩ L ⊆ S)
  rw [hZ] at hZc
  have hc := card_union_add_card_inter S L
  rw [scores_insert s A hi, hA, singleton_biUnion, ← scores_erase]
  change (S ∪ L).card = S.card + Z.card
  omega

private theorem scores_card_insert_pair [DecidableEq I] {s : Finset I} {A : I → Finset V}
    {i : I} (hi : i ∉ s) {u v : V} (huv : u ≠ v) (hA : A i = {u, v}) :
    (scores (insert i s) A).card = (scores s A).card +
      (scores s (fun j => (A j).image (collapse u v))).card +
      (scores s (fun j => A j \ {u, v})).card := by
  classical
  let S := scores s A
  let L := S.image (fun d => d + unit u)
  let R := S.image (fun d => d + unit v)
  let J := S.filter (fun d => 0 < d v ∧ advance u v d ∈ S)
  let K := S \ J
  let Z := S.filter (fun d => ∀ w ∈ ({u, v} : Finset V), d w = 0)
  have hL : L.card = S.card := card_image_of_injective S (shift_inj u)
  have hR : R.card = S.card := card_image_of_injective S (shift_inj v)
  have hJ : L ∩ R = J.image (fun d => d + unit u) := by
    ext z
    simp only [L, R, J, mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨⟨d, hd, rfl⟩, e, he, h⟩
      obtain ⟨hv, rfl⟩ := (shift_eq_iff huv d e).mp h.symm
      exact ⟨d, ⟨hd, hv, he⟩, rfl⟩
    · rintro ⟨d, ⟨hd, hv, he⟩, rfl⟩
      exact ⟨⟨d, hd, rfl⟩, advance u v d, he, ((shift_eq_iff huv d _).mpr ⟨hv, rfl⟩).symm⟩
  have hJc : (L ∩ R).card = J.card := by rw [hJ, card_image_of_injective _ (shift_inj u)]
  have hKinj : Set.InjOn (merged u v) K := by
    intro d hd e he hm
    obtain ⟨hdS, hdJ⟩ := mem_sdiff.mp hd
    obtain ⟨heS, heJ⟩ := mem_sdiff.mp he
    obtain ⟨hsum, hout⟩ := merged_same huv hm
    have hdu : d u = e u := by
      rcases lt_trichotomy (d u) (e u) with h | h | h
      · exact (hdJ (mem_filter.mpr ⟨hdS, by omega, advance_mem_scores huv hdS heS hm h⟩)).elim
      · exact h
      · exact (heJ (mem_filter.mpr ⟨heS, by omega, advance_mem_scores huv heS hdS hm.symm h⟩)).elim
    funext w
    by_cases hwu : w = u
    · simpa [hwu] using hdu
    by_cases hwv : w = v
    · subst w
      omega
    exact hout w hwu hwv
  have hKimage : K.image (merged u v) = S.image (merged u v) := by
    apply le_antisymm (image_subset_image sdiff_subset)
    intro z hz
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hz
    obtain ⟨e, he, hmax⟩ := exists_max_image
      (S.filter (fun e => merged u v e = merged u v d)) (fun e => e u)
      ⟨d, mem_filter.mpr ⟨hd, rfl⟩⟩
    obtain ⟨heS, hem⟩ := mem_filter.mp he
    have heJ : e ∉ J := by
      intro heJ
      obtain ⟨_, hv, hade⟩ := mem_filter.mp heJ
      have ha := hmax _ (mem_filter.mpr ⟨hade, (advance_merge huv hv).trans hem⟩)
      simp [advance] at ha
    exact mem_image.mpr ⟨e, mem_sdiff.mpr ⟨heS, heJ⟩, hem⟩
  have hKc : (S.image (merged u v)).card = K.card := by
    rw [← hKimage, card_image_of_injOn hKinj]
  have hKJ := card_sdiff_add_card_eq_card (filter_subset (s := S)
    (p := fun d => 0 < d v ∧ advance u v d ∈ S))
  change K.card + J.card = S.card at hKJ
  have hZ : S \ (S ∩ (L ∪ R)) = Z := by
    ext d
    simp only [Z, mem_sdiff, mem_inter, mem_union, mem_filter]
    by_cases hd : d ∈ S
    · have hs : d ∈ L ↔ 0 < d u := mem_shift_of_pos hd
      have ht : d ∈ R ↔ 0 < d v := mem_shift_of_pos hd
      simp [hd, hs, ht, not_or]
    · simp [hd]
  have hZc := card_sdiff_add_card_eq_card (inter_subset_left : S ∩ (L ∪ R) ⊆ S)
  rw [hZ] at hZc
  have hc₁ := card_union_add_card_inter L R
  have hc₂ := card_union_add_card_inter S (L ∪ R)
  rw [scores_insert s A hi, hA, biUnion_insert, singleton_biUnion,
    ← scores_erase, ← scores_collapse huv]
  change (S ∪ (L ∪ R)).card = S.card + (S.image (merged u v)).card + Z.card
  omega


end Matching


section Packing

variable {I V : Type*} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

private def Packed (s : Finset I) (A : I → Finset V) (m : I → ℕ) : Prop :=
  (∀ i ∉ s, m i = 0) ∧ ∀ t ⊆ s, ∑ i ∈ t, m i ≤ (t.biUnion A).card

private noncomputable def packs (s : Finset I) (A : I → Finset V) : Finset (I → ℕ) := by
  classical
  exact ((univ : Finset (I → Fin (Fintype.card V + 1))).image
    (fun m i => (m i).val)).filter (Packed s A)

private theorem mem_packs {s : Finset I} {A : I → Finset V} {m : I → ℕ} :
    m ∈ packs s A ↔ Packed s A m := by
  classical
  unfold packs
  simp only [mem_filter, mem_image, mem_univ, true_and]
  refine ⟨And.right, fun hm => ⟨⟨fun i => ⟨m i, Nat.lt_succ_of_le ?_⟩, rfl⟩, hm⟩⟩
  by_cases hi : i ∈ s
  · have h := hm.2 {i} (singleton_subset_iff.mpr hi)
    simp only [sum_singleton, singleton_biUnion] at h
    exact h.trans (card_le_univ _)
  · simp [hm.1 i hi]

private theorem pack_card_fiber {s : Finset I} {A C : I → Finset V} {i : I}
    (hi : i ∉ s) {k : ℕ} (hk : k ≤ (A i).card)
    (hC : ∀ t ⊆ s, (t.biUnion C).card =
      min (t.biUnion A).card ((t.biUnion A ∪ A i).card - k)) :
    ((packs (insert i s) A).filter (fun m => m i = k)).card = (packs s C).card := by
  classical
  have ham (t : Finset I) : k ≤ (t.biUnion A ∪ A i).card :=
    hk.trans (card_le_card subset_union_right)
  have hstep (d : I → ℕ) (hdi : d i = 0) :
      Packed s C d ↔ Packed (insert i s) A (Function.update d i k) := by
    let e := Function.update d i k
    have he (j : I) (hji : j ≠ i) : e j = d j := by simp [e, hji]
    have hei : e i = k := by simp [e]
    have hsum (t : Finset I) (hti : i ∉ t) :
        (∑ j ∈ t, e j) = ∑ j ∈ t, d j :=
      sum_congr rfl fun j hj => he j (by rintro rfl; exact hti hj)
    have hins (t : Finset I) (hti : i ∉ t) :
        (∑ j ∈ insert i t, e j) = k + ∑ j ∈ t, d j := by
      rw [sum_insert hti, hei, hsum t hti]
    constructor
    · intro hd
      refine ⟨?_, ?_⟩
      · intro j hj
        have hj' := not_or.mp (fun h => hj (mem_insert.mpr h))
        change e j = 0
        rw [he j hj'.1, hd.1 j hj'.2]
      · intro t ht
        change ∑ j ∈ t, e j ≤ _
        by_cases hit : i ∈ t
        · have heta : t.erase i ⊆ s := by
            intro j hj
            exact (mem_insert.mp (ht (erase_subset _ _ hj))).resolve_left (mem_erase.mp hj).1
          have h := hd.2 (t.erase i) heta
          rw [hC _ heta, le_min_iff] at h
          have het : i ∉ t.erase i := notMem_erase _ _
          have ht' := insert_erase hit
          rw [← ht', hins _ het, biUnion_insert, union_comm]
          have hh := ham (t.erase i)
          omega
        · have hts : t ⊆ s := fun j hj =>
            (mem_insert.mp (ht hj)).resolve_left (by rintro rfl; exact hit hj)
          have h := hd.2 t hts
          rw [hC _ hts, le_min_iff] at h
          rw [hsum _ hit]
          exact h.1
    · intro hd
      refine ⟨?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · simpa [hji] using hdi
        · rw [← he j hji]
          exact hd.1 j (by simpa [hji] using hj)
      · intro t ht
        have hit : i ∉ t := fun h => hi (ht h)
        have h₁ := hd.2 t (ht.trans (subset_insert _ _))
        have h₂ := hd.2 (insert i t) (insert_subset_insert _ ht)
        change (∑ j ∈ t, e j) ≤ _ at h₁
        change (∑ j ∈ insert i t, e j) ≤ _ at h₂
        rw [hsum _ hit] at h₁
        rw [hins _ hit, biUnion_insert, union_comm] at h₂
        rw [hC _ ht, le_min_iff]
        exact ⟨h₁, by have hh := ham t; omega⟩
  have hfilter :
      (packs (insert i s) A).filter (fun m => m i = k) =
        (packs s C).image (fun d => Function.update d i k) := by
    ext m
    simp only [mem_filter, mem_image, mem_packs]
    constructor
    · rintro ⟨hm, hmi⟩
      let d := Function.update m i 0
      have hdi : d i = 0 := by simp [d]
      have he : Function.update d i k = m := by
        funext j
        by_cases hji : j = i <;> simp [d, hji, hmi]
      exact ⟨d, (hstep d hdi).mpr (he ▸ hm), he⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨(hstep d (hd.1 i hi)).mp hd, by simp⟩
  rw [hfilter]
  apply card_image_of_injOn
  intro d hd e he h
  funext j
  by_cases hji : j = i
  · rw [hji, (mem_packs.mp hd).1 i hi, (mem_packs.mp he).1 i hi]
  · simpa [hji] using congrFun h j

private theorem pack_card_partition {s : Finset I} {A : I → Finset V} {i : I} :
    (packs (insert i s) A).card =
      ∑ k ∈ range ((A i).card + 1), ((packs (insert i s) A).filter (fun d => d i = k)).card := by
  apply card_eq_sum_card_fiberwise
  intro d hd
  have h := (mem_packs.mp hd).2 {i} (singleton_subset_iff.mpr (mem_insert_self _ _))
  simpa [Nat.lt_succ_iff] using h

private theorem pack_card_zero {s : Finset I} {A : I → Finset V} {i : I} (hi : i ∉ s) :
    ((packs (insert i s) A).filter (fun m => m i = 0)).card = (packs s A).card := by
  apply pack_card_fiber hi (Nat.zero_le _)
  intro t ht
  simp [min_eq_left (card_le_card subset_union_left)]

private theorem biUnion_sdiff_support (t : Finset I) (A : I → Finset V) (B : Finset V) :
    (t.biUnion fun i => A i \ B) = t.biUnion A \ B := by
  ext v
  simp only [mem_biUnion, mem_sdiff]
  aesop

private theorem pack_card_full {s : Finset I} {A : I → Finset V} {i : I} (hi : i ∉ s) :
    ((packs (insert i s) A).filter (fun m => m i = (A i).card)).card =
      (packs s (fun j => A j \ A i)).card := by
  apply pack_card_fiber hi le_rfl
  intro t ht
  rw [biUnion_sdiff_support]
  have h := card_sdiff_add_card (t.biUnion A) (A i)
  have hle : (t.biUnion A \ A i).card ≤ (t.biUnion A).card := card_le_card sdiff_subset
  omega

private theorem collapse_card (B : Finset V) {u v : V} (huv : u ≠ v) :
    (B.image (collapse u v)).card =
      min B.card ((B ∪ {u, v}).card - 1) := by
  classical
  by_cases hu : u ∈ B
  · have himage : B.image (collapse u v) = insert v (B.erase u) := by
      ext w
      simp only [mem_image, mem_insert, mem_erase]
      constructor
      · rintro ⟨x, hxb, rfl⟩
        by_cases hxu : x = u
        · simp [collapse, hxu]
        · simp [collapse, hxu, hxb]
      · rintro (rfl | ⟨hwu, hw⟩)
        · exact ⟨u, hu, by simp [collapse]⟩
        · exact ⟨w, hw, by simp [collapse, hwu]⟩
    have hU : B ∪ {u, v} = insert v B := by
      ext w
      simp only [mem_union, mem_insert, mem_singleton]
      aesop
    rw [himage, hU]
    have hc := card_erase_add_one hu
    by_cases hv : v ∈ B
    · rw [insert_eq_of_mem hv, insert_eq_of_mem (mem_erase.mpr ⟨huv.symm, hv⟩)]
      omega
    · rw [card_insert_of_notMem hv, card_insert_of_notMem (fun h => hv (mem_erase.mp h).2)]
      omega
  · have himage : B.image (collapse u v) = B := by
      ext w
      simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hxu : x ≠ u := by rintro rfl; exact hu hx
        simpa [collapse, hxu] using hx
      · intro hw
        have hwu : w ≠ u := by rintro rfl; exact hu hw
        exact ⟨w, hw, by simp [collapse, hwu]⟩
    have hU : B ∪ {u, v} = insert u (insert v B) := by
      ext w
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    rw [himage, hU, card_insert_of_notMem]
    · have hle : B.card ≤ (insert v B).card := card_le_card (subset_insert _ _)
      omega
    · simp [hu, huv]

private theorem pack_card_pair_middle {s : Finset I} {A : I → Finset V} {i : I}
    (hi : i ∉ s) {u v : V} (huv : u ≠ v) (hA : A i = {u, v}) :
    ((packs (insert i s) A).filter (fun m => m i = 1)).card =
      (packs s (fun j => (A j).image (collapse u v))).card := by
  apply pack_card_fiber hi (by simp [hA, huv])
  intro t ht
  have hh : (t.biUnion fun j => (A j).image (collapse u v)) =
      (t.biUnion A).image (collapse u v) := by
    ext w
    simp only [mem_biUnion, mem_image]
    aesop
  rw [hh, hA, collapse_card _ huv]


private theorem scores_card_eq_packs (s : Finset I) (A : I → Finset V)
    (hA : ∀ i ∈ s, (A i).card ≤ 2) :
    (scores s A).card = (packs s A).card := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have hs : scores (∅ : Finset I) A = {0} := by
      ext d
      simp only [mem_scores, mem_singleton]
      constructor
      · intro hd
        funext v
        simpa [neighborhood] using hd {v}
      · rintro rfl
        intro t
        simp
    have hp : packs (∅ : Finset I) A = {0} := by
      ext d
      simp only [mem_packs, mem_singleton, Packed]
      constructor
      · intro h
        funext i
        exact h.1 i (notMem_empty _)
      · rintro rfl
        simp
    rw [hs, hp, card_singleton, card_singleton]
  | insert i s hi ih =>
    have hcard := hA i (mem_insert_self i s)
    have hrest : ∀ j ∈ s, (A j).card ≤ 2 := fun j hj => hA j (mem_insert_of_mem hj)
    have hd : ∀ B : Finset V, ∀ j ∈ s, (A j \ B).card ≤ 2 :=
      fun B j hj => (card_le_card sdiff_subset).trans (hrest j hj)
    have hc : ∀ u v : V, ∀ j ∈ s, ((A j).image (collapse u v)).card ≤ 2 :=
      fun u v j hj => card_image_le.trans (hrest j hj)
    have hcases : (A i).card = 0 ∨ (A i).card = 1 ∨ (A i).card = 2 := by omega
    have h0 := pack_card_zero (A := A) hi
    have hfull := pack_card_full (A := A) hi
    rw [pack_card_partition]
    rcases hcases with h | h | h
    · have hz := card_eq_zero.mp h
      rw [scores_insert s A hi, h, hz, biUnion_empty, union_empty]
      simpa [sum_range_succ, h0] using ih A hrest
    · obtain ⟨u, hu⟩ := card_eq_one.mp h
      rw [scores_card_insert_single hi hu, h]
      rw [h, hu] at hfull
      simpa [sum_range_succ, h0, hfull, ih A hrest, ih _ (hd {u})]
    · obtain ⟨u, v, huv, hu⟩ := card_eq_two.mp h
      have hmid := pack_card_pair_middle hi huv hu
      rw [scores_card_insert_pair hi huv hu, h]
      rw [h, hu] at hfull
      simpa [sum_range_succ, h0, hmid, hfull, ih A hrest, ih _ (hc u v), ih _ (hd {u, v})]

end Packing



section Geometry

private def pairs (n : ℕ) : Finset (Sym2 (Fin n)) := univ.filter fun e => ¬ e.IsDiag

private theorem mem_pairs {n : ℕ} {e : Sym2 (Fin n)} : e ∈ pairs n ↔ ¬ e.IsDiag := by
  simp [pairs]

private theorem parking_rank {n : ℕ} {f : Fin n → ℕ} :
    IsParking n f ↔
      (∀ i, 1 ≤ f i) ∧ ∃ r : Fin n ≃ Fin n, ∀ i, f i ≤ (r i).val + 1 := by
  classical
  constructor
  · intro hf
    let t (k : Fin n) : Finset (Fin n) := univ.filter fun i => f i ≤ k.val + 1
    have hh : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion t).card := by
      intro s
      by_cases hs : s.Nonempty
      · let k := s.max' hs
        have hk : k ∈ s := max'_mem _ _
        calc
          s.card ≤ (Iic k).card :=
            card_le_card fun j hj => mem_Iic.mpr (le_max' _ _ hj)
          _ = k.val + 1 := Fin.card_Iic k
          _ ≤ (t k).card := hf.2 _ (by omega) k.isLt
          _ ≤ _ := card_le_card fun i hi => mem_biUnion.mpr ⟨k, hk, hi⟩
      · simp [not_nonempty_iff_eq_empty.mp hs]
    obtain ⟨g, hg, hgt⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hh
    let e := Equiv.ofBijective g ⟨hg, Finite.injective_iff_surjective.mp hg⟩
    refine ⟨hf.1, e.symm, fun i => ?_⟩
    have h := (mem_filter.mp (hgt (e.symm i))).2
    change f (e (e.symm i)) ≤ _ at h
    simpa using h
  · rintro ⟨hf, r, hr⟩
    refine ⟨hf, fun j hj hjn => ?_⟩
    let k : Fin n := ⟨j - 1, by omega⟩
    have hk : (Iic k).card = j := by rw [Fin.card_Iic]; change j - 1 + 1 = j; omega
    calc
      j = (Iic k).card := hk.symm
      _ = ((Iic k).image r.symm).card := (card_image_of_injective _ r.symm.injective).symm
      _ ≤ _ := card_le_card ?_
    intro i hi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
    have h := hr (r.symm l)
    rw [Equiv.apply_symm_apply] at h
    have hle := mem_Iic.mp hl
    exact mem_filter.mpr ⟨mem_univ _, by change l.val ≤ j - 1 at hle; omega⟩

private noncomputable def orient {n : ℕ} (r : Fin n ≃ Fin n) (keep : Fin n → Prop) :
    Sym2 (Fin n) → Option (Fin n) := by
  classical
  refine Sym2.lift ⟨fun x y =>
    if r x < r y ∧ keep y then some y else if r y < r x ∧ keep x then some x else none, ?_⟩
  intro x y
  by_cases hxy : r x < r y ∧ keep y
  · have hyx : ¬ (r y < r x ∧ keep x) := fun h => (lt_asymm hxy.1 h.1)
    simp [hxy, hyx]
  · simp [hxy]

private theorem orient_some {n : ℕ} (r : Fin n ≃ Fin n) (keep : Fin n → Prop)
    (x y v : Fin n) :
    orient r keep s(x, y) = some v ↔
      (r x < r y ∧ keep y ∧ y = v) ∨ (r y < r x ∧ keep x ∧ x = v) := by
  classical
  unfold orient
  rw [Sym2.lift_mk]
  by_cases hxy : r x < r y ∧ keep y
  · have hyx : ¬ r y < r x := not_lt_of_gt hxy.1
    simp [hxy.1, hxy.2, hyx]
  · by_cases hyx : r y < r x ∧ keep x
    · simp [hyx.1, hyx.2, not_lt_of_gt hyx.1]
    · change (if r x < r y ∧ keep y then some y else
        if r y < r x ∧ keep x then some x else none) = some v ↔ _
      rw [if_neg hxy, if_neg hyx]
      constructor
      · intro h
        cases h
      · rintro (⟨hlt, hkeep, _⟩ | ⟨hlt, hkeep, _⟩)
        · exact (hxy ⟨hlt, hkeep⟩).elim
        · exact (hyx ⟨hlt, hkeep⟩).elim

private theorem orient_valid {n : ℕ} (r : Fin n ≃ Fin n) (keep : Fin n → Prop)
    (e : Sym2 (Fin n)) {v : Fin n} (h : orient r keep e = some v) :
    v ∈ e.toFinset := by
  induction e using Sym2.ind with
  | h x y =>
    rw [orient_some] at h
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [Sym2.toFinset_mk_eq]

open scoped Classical in
private theorem orient_degree {n : ℕ} (r : Fin n ≃ Fin n) (keep : Fin n → Prop) (v : Fin n) :
    degree (pairs n) (orient r keep) v = (if keep v then (r v).val else 0) := by
  classical
  by_cases hv : keep v
  · have he : (pairs n).filter (fun e => orient r keep e = some v) =
        (Iio (r v)).image (fun k => s(v, r.symm k)) := by
      ext e
      induction e using Sym2.ind with
      | h x y =>
        simp only [mem_filter, mem_pairs, Sym2.mk_isDiag_iff, orient_some, mem_image,
          mem_Iio, Sym2.eq_iff]
        constructor
        · rintro ⟨hne, ⟨hlt, _, rfl⟩ | ⟨hlt, _, rfl⟩⟩
          · exact ⟨r x, hlt, Or.inr ⟨rfl, r.symm_apply_apply x⟩⟩
          · exact ⟨r y, hlt, Or.inl ⟨rfl, r.symm_apply_apply y⟩⟩
        · rintro ⟨k, hk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · have hl : r (r.symm k) < r v := by simpa using hk
            exact ⟨fun h => (ne_of_gt hl) (congrArg r h), Or.inr ⟨hl, hv, rfl⟩⟩
          · have hl : r (r.symm k) < r v := by simpa using hk
            exact ⟨fun h => (ne_of_lt hl) (congrArg r h), Or.inl ⟨hl, hv, rfl⟩⟩
    have hi : Function.Injective (fun k => s(v, r.symm k)) := by
      intro j k hjk
      rcases Sym2.eq_iff.mp hjk with ⟨_, h⟩ | ⟨h₁, h₂⟩
      · exact r.symm.injective h
      · exact r.symm.injective (h₂.trans h₁)
    rw [degree, he, card_image_of_injective _ hi, Fin.card_Iio, if_pos hv]
  · have he : (pairs n).filter (fun e => orient r keep e = some v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have h := (mem_filter.mp he).2
      induction e using Sym2.ind with
      | h x y =>
        rcases (orient_some r keep x y v).mp h with ⟨_, hy, rfl⟩ | ⟨_, hx, rfl⟩
        · exact hv hy
        · exact hv hx
    simp [degree, he, hv]

private theorem parking_feasible {n : ℕ} {f : Fin n → ℕ} (hf : IsParking n f) :
    Feasible (pairs n) Sym2.toFinset (fun v => f v - 1) := by
  obtain ⟨hpos, r, hr⟩ := parking_rank.mp hf
  have h := feasible_degree (s := pairs n) (A := Sym2.toFinset)
    (f := orient r (fun _ => True)) (fun e _ _ h => orient_valid r _ e h)
  apply feasible_mono h
  intro v
  rw [orient_degree, if_pos trivial]
  have h := hr v
  omega



private noncomputable def parkingPoints (n : ℕ) : Set (Fin n → ℝ) :=
  {y | ∃ f, IsParking n f ∧ y = fun i => (f i : ℝ)}

private theorem parkingPoints_finite (n : ℕ) : (parkingPoints n).Finite := by
  let g (p : Fin n → Fin (n + 1)) : Fin n → ℝ := fun i => ((p i).val : ℝ)
  apply (Set.finite_range g).subset
  rintro y ⟨f, hf, rfl⟩
  obtain ⟨_, r, hr⟩ := parking_rank.mp hf
  exact ⟨fun i => ⟨f i, by have h := hr i; have hi := (r i).isLt; omega⟩, rfl⟩

private theorem sorted_weights {n : ℕ} (w : Fin n → ℝ) :
    ∃ r : Fin n ≃ Fin n, ∀ x y, r x < r y → w x ≤ w y := by
  classical
  let k (i : Fin n) : Lex (ℝ × Fin n) := toLex (w i, i)
  have hki : Function.Injective k := fun i j h => congrArg Prod.snd (toLex.injective h)
  let S := univ.image k
  have hc : S.card = n := by simp [S, card_image_of_injective _ hki]
  let f (i : Fin n) : S := ⟨k i, mem_image_of_mem k (mem_univ i)⟩
  have hb : Function.Bijective f := by
    refine ⟨fun i j h => hki (congrArg Subtype.val h), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    exact ⟨i, rfl⟩
  let e := Equiv.ofBijective f hb
  let o := S.orderIsoOfFin hc
  refine ⟨e.trans o.symm.toEquiv, fun x y h => ?_⟩
  have hxy : k x < k y := by
    change e x < e y
    exact o.symm.lt_iff_lt.mp h
  exact (Prod.Lex.toLex_lt_toLex'.mp hxy).1

private theorem orient_optimal {n : ℕ} (w : Fin n → ℝ) (r : Fin n ≃ Fin n)
    (hr : ∀ x y, r x < r y → w x ≤ w y) {e : Sym2 (Fin n)} (he : e ∈ pairs n)
    (z : Option (Fin n)) (hz : ∀ v, z = some v → v ∈ e.toFinset) :
    z.elim 0 w ≤ (orient r (fun v => 0 < w v) e).elim 0 w := by
  classical
  have hxy (x y : Fin n) (h : r x < r y)
      (hz : ∀ v, z = some v → v ∈ s(x, y).toFinset) :
      z.elim 0 w ≤ (orient r (fun v => 0 < w v) s(x, y)).elim 0 w := by
    have hwy := hr x y h
    by_cases hp : 0 < w y
    · have hopt := (orient_some r (fun v => 0 < w v) x y y).mpr (Or.inl ⟨h, hp, rfl⟩)
      rw [hopt]
      cases h : z with
      | none => exact hp.le
      | some v =>
        have hv := hz v h
        simp only [Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hwy
        · exact le_rfl
    · have hn : orient r (fun v => 0 < w v) s(x, y) = none := by
        unfold orient
        simp [h, hp, not_lt_of_gt h]
      rw [hn]
      cases h : z with
      | none => exact le_rfl
      | some v =>
        have hv := hz v h
        simp only [Sym2.toFinset_mk_eq, mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact hwy.trans (le_of_not_gt hp)
        · exact le_of_not_gt hp
  induction e using Sym2.ind with
  | h x y =>
    have hne : r x ≠ r y := fun hh =>
      (mem_pairs.mp he) (Sym2.mk_isDiag_iff.mpr (r.injective hh))
    rcases lt_or_gt_of_ne hne with h | h
    · exact hxy x y h hz
    · rw [Sym2.eq_swap] at hz ⊢
      exact hxy y x h hz

private theorem degree_real {n : ℕ} (f : Sym2 (Fin n) → Option (Fin n)) :
    (fun v => (degree (pairs n) f v : ℝ)) =
      ∑ e ∈ pairs n, (f e).elim 0 (fun v => Pi.single v (1 : ℝ)) := by
  classical
  funext v
  rw [Finset.sum_apply]
  calc
    _ = ∑ e ∈ pairs n, if f e = some v then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp [degree]
    _ = _ := by
      apply sum_congr rfl
      intro e he
      cases h : f e with
      | none => simp [h]
      | some w => simp [h, Pi.single, Function.update_apply, eq_comm]

private theorem feasible_point_mem_hull {n : ℕ} {d : Fin n → ℕ}
    (hd : Feasible (pairs n) Sym2.toFinset d) :
    (fun v => (d v : ℝ) + 1) ∈ convexHull ℝ (parkingPoints n) := by
  classical
  obtain ⟨f, hf, rfl⟩ := exists_degree_of_feasible hd
  by_contra h
  obtain ⟨l, b, hb, hpt⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (parkingPoints n)) ((parkingPoints_finite n).isCompact_convexHull ℝ).isClosed h
  let w (v : Fin n) := l (Pi.single v (1 : ℝ))
  obtain ⟨r, hr⟩ := sorted_weights w
  let g := orient r (fun v => 0 < w v)
  have hpark : IsParking n (fun v => degree (pairs n) g v + 1) := by
    refine parking_rank.mpr ⟨fun v => Nat.succ_pos _, r, fun v => ?_⟩
    change degree (pairs n) (orient r (fun v => 0 < w v)) v + 1 ≤ _
    rw [orient_degree]
    split_ifs <;> omega
  have hg : (fun v => (degree (pairs n) g v : ℝ) + 1) ∈
      convexHull ℝ (parkingPoints n) :=
    subset_convexHull ℝ _ ⟨_, hpark, by funext v; simp⟩
  have hlin (j : Sym2 (Fin n) → Option (Fin n)) :
      l (fun v => (degree (pairs n) j v : ℝ) + 1) =
        l (fun _ => 1) + ∑ e ∈ pairs n, (j e).elim 0 w := by
    change l ((fun v => (degree (pairs n) j v : ℝ)) + (fun _ => 1)) = _
    rw [map_add, degree_real, map_sum, add_comm]
    congr 1
    apply sum_congr rfl
    intro e he
    cases hj : j e <;> simp [hj, w]
  have hle : l (fun v => (degree (pairs n) f v : ℝ) + 1) ≤
      l (fun v => (degree (pairs n) g v : ℝ) + 1) := by
    rw [hlin, hlin]
    exact add_le_add_right (sum_le_sum fun e he => orient_optimal w r hr he _ (hf e he)) _
  exact (not_lt_of_ge hle) ((hb _ hg).trans hpt)

private theorem hull_lower {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ (parkingPoints n)) (v : Fin n) : 1 ≤ x v := by
  let l : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj v
  have hs : parkingPoints n ⊆ l ⁻¹' Set.Ici 1 := by
    rintro x ⟨f, hf, rfl⟩
    change (1 : ℝ) ≤ (f v : ℝ)
    exact_mod_cast hf.1 v
  exact convexHull_min hs ((convex_Ici (𝕜 := ℝ) (1 : ℝ)).linear_preimage l) hx

private theorem hull_upper {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ (parkingPoints n)) (t : Finset (Fin n)) :
    (∑ v ∈ t, x v) ≤ ((neighborhood (pairs n) Sym2.toFinset t).card : ℝ) + (t.card : ℝ) := by
  let K : ℝ := ((neighborhood (pairs n) Sym2.toFinset t).card : ℝ) + (t.card : ℝ)
  let l : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ v ∈ t, LinearMap.proj v
  have hl (x : Fin n → ℝ) : l x = ∑ v ∈ t, x v := by simp [l, LinearMap.sum_apply]
  have hs : parkingPoints n ⊆ l ⁻¹' Set.Iic K := by
    rintro y ⟨f, hf, rfl⟩
    change l (fun v => (f v : ℝ)) ≤ K
    rw [hl]
    have h := parking_feasible hf t
    have hh (v : Fin n) : (f v : ℝ) = ((f v - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_add_cancel (hf.1 v)).symm
    simp_rw [hh]
    rw [sum_add_distrib]
    have hc : (∑ v ∈ t, ((f v - 1 : ℕ) : ℝ)) ≤
        ((neighborhood (pairs n) Sym2.toFinset t).card : ℝ) := by exact_mod_cast h
    simpa [K] using add_le_add_right hc (t.card : ℝ)
  have h := convexHull_min hs ((convex_Iic (𝕜 := ℝ) K).linear_preimage l) hx
  change l x ≤ K at h
  simpa only [hl] using h

private theorem a_eq_scores (n : ℕ) : a n = (scores (pairs n) Sym2.toFinset).card := by
  classical
  let shift (d : Fin n → ℕ) (v : Fin n) : ℤ := (d v : ℤ) + 1
  have hset : {x : Fin n → ℤ | (fun i => (x i : ℝ)) ∈ convexHull ℝ (parkingPoints n)} =
      shift '' (scores (pairs n) Sym2.toFinset : Set (Fin n → ℕ)) := by
    ext x
    constructor
    · intro hx
      let d (v : Fin n) := (x v - 1).toNat
      have hx1 (v : Fin n) : 1 ≤ x v := by exact_mod_cast hull_lower hx v
      have hshift : shift d = x := by
        funext v
        change ((x v - 1).toNat : ℤ) + 1 = x v
        have hv := hx1 v
        rw [Int.toNat_of_nonneg (by omega)]
        omega
      refine ⟨d, mem_scores.mpr ?_, hshift⟩
      intro t
      have h := hull_upper hx t
      have hcast (v : Fin n) : (x v : ℝ) = (d v : ℝ) + 1 := by
        rw [← hshift]
        simp [shift]
      simp_rw [hcast] at h
      rw [sum_add_distrib] at h
      have h' : (∑ v ∈ t, (d v : ℝ)) ≤
          ((neighborhood (pairs n) Sym2.toFinset t).card : ℝ) := by
        simpa using h
      exact_mod_cast h'
    · rintro ⟨d, hd, rfl⟩
      have h := feasible_point_mem_hull (mem_scores.mp hd)
      simpa [shift] using h
  have hi : Function.Injective shift := by
    intro d e h
    funext v
    have hh := congrFun h v
    dsimp [shift] at hh
    omega
  change {x : Fin n → ℤ | (fun i => (x i : ℝ)) ∈ convexHull ℝ (parkingPoints n)}.ncard = _
  rw [hset, Set.ncard_image_of_injective _ hi, Set.ncard_coe_finset]

private theorem a_eq_packs (n : ℕ) : a n = (packs (pairs n) Sym2.toFinset).card := by
  rw [a_eq_scores, scores_card_eq_packs]
  intro e he
  rw [Sym2.card_toFinset_of_not_isDiag _ (mem_pairs.mp he)]

end Geometry



section Components

variable {V : Type*} [Fintype V] [DecidableEq V]

private def inside (s : Finset (Sym2 V)) (t : Finset V) : Finset (Sym2 V) :=
  s.filter fun e => e.toFinset ⊆ t

private theorem mem_inside {s : Finset (Sym2 V)} {t : Finset V} {e : Sym2 V} :
    e ∈ inside s t ↔ e ∈ s ∧ e.toFinset ⊆ t :=
  mem_filter

private theorem inside_mono (s : Finset (Sym2 V)) {t u : Finset V} (h : t ⊆ u) :
    inside s t ⊆ inside s u :=
  fun _ he => mem_inside.mpr ⟨(mem_inside.mp he).1, (mem_inside.mp he).2.trans h⟩

private theorem inside_empty (s : Finset (Sym2 V)) : inside s ∅ = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  exact notMem_empty _ ((mem_inside.mp he).2 (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)))

private theorem packed_iff_inside {s : Finset (Sym2 V)} {m : Sym2 V → ℕ} :
    Packed s Sym2.toFinset m ↔
      (∀ i ∉ s, m i = 0) ∧ ∀ t : Finset V, ∑ e ∈ inside s t, m e ≤ t.card := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro hm t
    have hi : inside s t ⊆ s := fun _ he => (mem_inside.mp he).1
    refine (hm _ hi).trans (card_le_card ?_)
    intro v hv
    obtain ⟨e, he, hv⟩ := mem_biUnion.mp hv
    exact (mem_inside.mp he).2 hv
  · intro hm u hu
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)).trans (hm _)
    intro e he
    exact mem_inside.mpr ⟨hu he, fun v hv => mem_biUnion.mpr ⟨e, he, hv⟩⟩

private abbrev baseGraph (F : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 V))

private noncomputable def componentVertices (F : Finset (Sym2 V))
    (c : (baseGraph F).ConnectedComponent) : Finset V :=
  c.supp.toFinset

private theorem mem_componentVertices {F : Finset (Sym2 V)}
    {c : (baseGraph F).ConnectedComponent} {v : V} :
    v ∈ componentVertices F c ↔ (baseGraph F).connectedComponentMk v = c := by
  simp [componentVertices]

private theorem component_crossing {F : Finset (Sym2 V)}
    {c : (baseGraph F).ConnectedComponent} {t : Finset V}
    (ht : t ⊆ componentVertices F c) {v : V} (hvt : v ∈ t)
    {w : V} (hwc : w ∈ componentVertices F c) (hwt : w ∉ t) :
    ∃ x ∈ t, ∃ y ∈ componentVertices F c, y ∉ t ∧ s(x, y) ∈ F := by
  have hreach : (baseGraph F).Reachable v w :=
    SimpleGraph.ConnectedComponent.exact
      ((mem_componentVertices.mp (ht hvt)).trans (mem_componentVertices.mp hwc).symm)
  rw [SimpleGraph.reachable_eq_reflTransGen] at hreach
  induction hreach with
  | refl => exact (hwt hvt).elim
  | @tail x y hreach hxy ih =>
    by_cases hxt : x ∈ t
    · exact ⟨x, hxt, y, hwc, hwt, hxy.1⟩
    · have hx : x ∈ componentVertices F c := by
        apply mem_componentVertices.mpr
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hxy).trans (mem_componentVertices.mp hwc)
      exact ih hx hxt

private theorem component_budget_mono {F : Finset (Sym2 V)}
    {c : (baseGraph F).ConnectedComponent} {t : Finset V}
    (ht : t ⊆ componentVertices F c) (hne : t.Nonempty) :
    (componentVertices F c).card + (inside F t).card ≤
      t.card + (inside F (componentVertices F c)).card := by
  classical
  let C := componentVertices F c
  change C.card + (inside F t).card ≤ t.card + (inside F C).card
  suffices h : ∀ k : ℕ, ∀ u : Finset V, u ⊆ C → u.Nonempty → (C \ u).card = k →
      C.card + (inside F u).card ≤ u.card + (inside F C).card from
    h _ t ht hne rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu hne hk
    by_cases heq : C = u
    · simp [heq]
    · obtain ⟨w, hwC, hwu⟩ : ∃ w ∈ C, w ∉ u := by
        by_contra! h
        exact heq (Subset.antisymm h hu)
      obtain ⟨v, hv⟩ := hne
      obtain ⟨x, hx, y, hy, hyu, hxy⟩ := component_crossing hu hv hwC hwu
      let z := insert y u
      have hz : z ⊆ C := insert_subset hy hu
      have hcard : z.card = u.card + 1 := card_insert_of_notMem hyu
      have hlt : (C \ z).card < k := by
        rw [← hk]
        apply card_lt_card
        simpa [z, sdiff_insert] using erase_ssubset (s := C \ u) (a := y) (mem_sdiff.mpr ⟨hy, hyu⟩)
      have hup := ih _ hlt z hz (insert_nonempty _ _) rfl
      have hnew : s(x, y) ∈ inside F z := by
        apply mem_inside.mpr
        refine ⟨hxy, ?_⟩
        rw [Sym2.toFinset_mk_eq]
        exact insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self _ _))
      have hold : s(x, y) ∉ inside F u := by
        intro h
        apply hyu
        exact (mem_inside.mp h).2 (by simp [Sym2.toFinset_mk_eq])
      have hg : (inside F u).card < (inside F z).card := by
        apply card_lt_card
        exact Finset.ssubset_iff_subset_ne.mpr ⟨inside_mono F (subset_insert _ _), fun he => hold (he ▸ hnew)⟩
      omega

private theorem component_lower_bound (F : Finset (Sym2 V))
    (c : (baseGraph F).ConnectedComponent) :
    (componentVertices F c).card ≤ (inside F (componentVertices F c)).card + 1 := by
  obtain ⟨v, hv⟩ := c.nonempty_supp
  have h := component_budget_mono (F := F) (t := {v})
    (singleton_subset_iff.mpr (mem_componentVertices.mpr (SimpleGraph.ConnectedComponent.mem_supp_iff _ _ |>.mp hv)))
    (singleton_nonempty _)
  rw [card_singleton] at h
  omega

private noncomputable def edgeComponent (F : Finset (Sym2 V)) (e : Sym2 V) :
    (baseGraph F).ConnectedComponent :=
  (baseGraph F).connectedComponentMk e.out.1

private theorem edge_in_component {F : Finset (Sym2 V)} {e : Sym2 V}
    (he : e ∈ F ∨ e.IsDiag) (c : (baseGraph F).ConnectedComponent) :
    e.toFinset ⊆ componentVertices F c ↔ edgeComponent F e = c := by
  have ho : e.out.1 ∈ e.toFinset := Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)
  refine ⟨fun h => mem_componentVertices.mp (h ho), ?_⟩
  intro h v hv
  apply mem_componentVertices.mpr
  suffices hsame : ∀ x ∈ e.toFinset, ∀ y ∈ e.toFinset,
      (baseGraph F).connectedComponentMk x = (baseGraph F).connectedComponentMk y from
    (hsame _ hv _ ho).trans h
  clear h hv ho
  induction e using Sym2.ind with
  | h x y =>
    have heq : (baseGraph F).connectedComponentMk x = (baseGraph F).connectedComponentMk y := by
      by_cases hxy : x = y
      · rw [hxy]
      · apply SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
        exact ⟨he.resolve_right (fun h => hxy (Sym2.mk_isDiag_iff.mp h)), hxy⟩
    simp only [Sym2.toFinset_mk_eq, mem_insert, mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    · rfl
    · exact heq
    · exact heq.symm
    · rfl

private theorem sum_inside_components {F s : Finset (Sym2 V)}
    (hs : ∀ e ∈ s, e ∈ F ∨ e.IsDiag) (t : Finset V) (m : Sym2 V → ℕ) :
    ∑ e ∈ inside s t, m e =
      ∑ c : (baseGraph F).ConnectedComponent, ∑ e ∈ inside s (t ∩ componentVertices F c), m e := by
  classical
  rw [← sum_fiberwise (inside s t) (edgeComponent F) m]
  apply sum_congr rfl
  intro c _
  congr 1
  ext e
  simp only [mem_inside, mem_filter, subset_inter_iff]
  constructor
  · rintro ⟨⟨he, ht⟩, hc⟩
    exact ⟨he, ht, (edge_in_component (hs e he) c).mpr hc⟩
  · rintro ⟨he, ht, hc⟩
    exact ⟨⟨he, ht⟩, (edge_in_component (hs e he) c).mp hc⟩

private theorem sum_card_components (F : Finset (Sym2 V)) (t : Finset V) :
    (∑ c : (baseGraph F).ConnectedComponent, (t ∩ componentVertices F c).card) = t.card := by
  classical
  trans (∑ c : (baseGraph F).ConnectedComponent,
    (t.filter (fun v => (baseGraph F).connectedComponentMk v = c)).card)
  swap
  · exact (card_eq_sum_card_fiberwise (t := univ) (fun _ _ => mem_univ _)).symm
  apply sum_congr rfl
  intro c _
  congr 1
  ext v
  simp [mem_componentVertices]

private theorem inside_weight_diff {F s : Finset (Sym2 V)} {m : Sym2 V → ℕ}
    (hFs : F ⊆ s) (hm : ∀ e ∈ F, 1 ≤ m e) {t u : Finset V} (htu : t ⊆ u) :
    (∑ e ∈ inside s t, m e) + (inside F u).card ≤
      (∑ e ∈ inside s u, m e) + (inside F t).card := by
  classical
  have hsub : inside F u \ inside F t ⊆ inside s u \ inside s t := by
    intro e he
    obtain ⟨hu, ht⟩ := mem_sdiff.mp he
    obtain ⟨he, heu⟩ := mem_inside.mp hu
    refine mem_sdiff.mpr ⟨mem_inside.mpr ⟨hFs he, heu⟩, ?_⟩
    exact fun h => ht (mem_inside.mpr ⟨he, (mem_inside.mp h).2⟩)
  have hle : (inside F u \ inside F t).card ≤ ∑ e ∈ inside s u \ inside s t, m e := by
    calc
      _ = ∑ _e ∈ inside F u \ inside F t, 1 := by simp
      _ ≤ ∑ e ∈ inside F u \ inside F t, m e :=
        sum_le_sum fun e he => hm e ((mem_inside.mp (mem_sdiff.mp he).1).1)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [card_sdiff_of_subset (inside_mono F htu)] at hle
  have hsum := sum_sdiff (f := m) (inside_mono s htu)
  have hcard := card_le_card (inside_mono F htu)
  omega

private theorem packed_iff_component_budget {F s : Finset (Sym2 V)} {m : Sym2 V → ℕ}
    (hFs : F ⊆ s) (hs : ∀ e ∈ s, e ∈ F ∨ e.IsDiag) (hm : ∀ e ∈ F, 1 ≤ m e) :
    Packed s Sym2.toFinset m ↔ (∀ i ∉ s, m i = 0) ∧
      ∀ c : (baseGraph F).ConnectedComponent,
        (∑ e ∈ inside s (componentVertices F c), m e) ≤ (componentVertices F c).card := by
  rw [packed_iff_inside]
  refine and_congr_right fun _ => ⟨fun h c => h _, fun hc t => ?_⟩
  rw [sum_inside_components hs, ← sum_card_components F t]
  apply sum_le_sum
  intro c _
  let C := componentVertices F c
  by_cases hne : (t ∩ C).Nonempty
  · have hbase := component_budget_mono (F := F) (c := c) (t := t ∩ C) inter_subset_right hne
    have hdiff := inside_weight_diff hFs hm (inter_subset_right : t ∩ C ⊆ C)
    have h := hc c
    change C.card + (inside F (t ∩ C)).card ≤ (t ∩ C).card + (inside F C).card at hbase
    change (∑ e ∈ inside s C, m e) ≤ C.card at h
    change (∑ e ∈ inside s (t ∩ C), m e) ≤ (t ∩ C).card
    omega
  · simp [not_nonempty_iff_eq_empty.mp hne, C, inside_empty]

private theorem packed_extend {s t : Finset (Sym2 V)} {m : Sym2 V → ℕ} (h : s ⊆ t)
    (hm : ∀ e ∉ s, m e = 0) : Packed t Sym2.toFinset m ↔ Packed s Sym2.toFinset m := by
  rw [packed_iff_inside, packed_iff_inside]
  have he (u : Finset V) : ∑ e ∈ inside s u, m e = ∑ e ∈ inside t u, m e := by
    apply sum_subset
    · exact fun _ he => mem_inside.mpr ⟨h (mem_inside.mp he).1, (mem_inside.mp he).2⟩
    · intro e he hn
      exact hm _ fun hs => hn (mem_inside.mpr ⟨hs, (mem_inside.mp he).2⟩)
  simp_rw [he]
  exact and_congr_left fun _ => iff_of_true (fun e ht => hm e fun he => ht (h he)) hm

private def multiplicity (F D : Finset (Sym2 V)) (e : Sym2 V) : ℕ :=
  (if e ∈ F then 1 else 0) + (if e ∈ D then 1 else 0)

private theorem sum_multiplicity (F D : Finset (Sym2 V)) (h : D ⊆ F) (t : Finset V) :
    ∑ e ∈ inside F t, multiplicity F D e = (inside F t).card + (inside D t).card := by
  unfold multiplicity
  rw [sum_add_distrib]
  congr 1
  · rw [sum_congr rfl (g := fun _ => 1) (fun e he => if_pos (mem_inside.mp he).1)]
    simp
  · rw [← sum_filter]
    have he : (inside F t).filter (fun e => e ∈ D) = inside D t := by
      ext e
      simp only [mem_inside, mem_filter]
      exact ⟨fun ⟨⟨_, ht⟩, hd⟩ => ⟨hd, ht⟩, fun ⟨hd, ht⟩ => ⟨⟨h hd, ht⟩, hd⟩⟩
    simp [he]

private theorem multiplicity_packed {F D s : Finset (Sym2 V)} (hF : F ⊆ s) (hD : D ⊆ F) :
    Packed s Sym2.toFinset (multiplicity F D) ↔
      ∀ c : (baseGraph F).ConnectedComponent,
        (inside F (componentVertices F c)).card + (inside D (componentVertices F c)).card ≤
          (componentVertices F c).card := by
  have hz : ∀ e ∉ F, multiplicity F D e = 0 := fun e he => by
    have hd : e ∉ D := fun hd => he (hD hd)
    simp [multiplicity, he, hd]
  rw [packed_extend hF hz, packed_iff_component_budget (Subset.rfl) (fun _ he => Or.inl he)]
  · simp_rw [sum_multiplicity F D hD]
    exact and_iff_right hz
  · intro e he
    simp [multiplicity, he]

private theorem packed_multiplicity_bound {s : Finset (Sym2 V)} {m : Sym2 V → ℕ}
    (hm : Packed s Sym2.toFinset m) (e : Sym2 V) :
    m e ≤ 2 := by
  by_cases he : e ∈ s
  · have h := hm.2 {e} (singleton_subset_iff.mpr he)
    simp only [sum_singleton, singleton_biUnion] at h
    refine h.trans ?_
    induction e using Sym2.ind with
    | h x y =>
      rw [Sym2.toFinset_mk_eq]
      exact (card_insert_le x {y}).trans (by simp)
  · simp [hm.1 _ he]

private theorem exists_multiplicity {s : Finset (Sym2 V)} {m : Sym2 V → ℕ}
    (hm : Packed s Sym2.toFinset m) :
    ∃ F D : Finset (Sym2 V), F ⊆ s ∧ D ⊆ F ∧ m = multiplicity F D := by
  let F := s.filter (fun e => 0 < m e)
  let D := F.filter (fun e => 1 < m e)
  refine ⟨F, D, filter_subset _ _, filter_subset _ _, ?_⟩
  funext e
  by_cases he : e ∈ s
  · have h := packed_multiplicity_bound hm e
    simp [multiplicity, F, D, he]
    split_ifs <;> omega
  · simp [multiplicity, F, D, he, hm.1 _ he]

private def loopEdges (L : Finset V) : Finset (Sym2 V) :=
  L.image Sym2.diag

private theorem mem_loopEdges {L : Finset V} {e : Sym2 V} :
    e ∈ loopEdges L ↔ ∃ v ∈ L, Sym2.diag v = e :=
  mem_image

private theorem inside_loopEdges (L t : Finset V) : inside (loopEdges L) t = loopEdges (L ∩ t) := by
  ext e
  constructor
  · intro he
    obtain ⟨he, ht⟩ := mem_inside.mp he
    obtain ⟨v, hv, rfl⟩ := mem_loopEdges.mp he
    exact mem_loopEdges.mpr ⟨v, mem_inter.mpr ⟨hv, ht (by simp [Sym2.diag, Sym2.toFinset_mk_eq])⟩, rfl⟩
  · intro he
    obtain ⟨v, hv, rfl⟩ := mem_loopEdges.mp he
    exact mem_inside.mpr ⟨mem_loopEdges.mpr ⟨v, (mem_inter.mp hv).1, rfl⟩,
      by simpa [Sym2.diag, Sym2.toFinset_mk_eq] using (mem_inter.mp hv).2⟩

private theorem inside_union (s u : Finset (Sym2 V)) (t : Finset V) :
    inside (s ∪ u) t = inside s t ∪ inside u t := by
  ext e
  simp only [mem_inside, mem_union]
  tauto

private theorem card_inside_union_loops {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬ e.IsDiag)
    (L t : Finset V) :
    (inside (F ∪ loopEdges L) t).card = (inside F t).card + (L ∩ t).card := by
  rw [inside_union, inside_loopEdges, card_union_of_disjoint]
  · simp [loopEdges, card_image_of_injective _ Sym2.diag_injective]
  · rw [disjoint_left]
    intro e he hl
    obtain ⟨v, _, rfl⟩ := mem_loopEdges.mp hl
    exact hF _ (mem_inside.mp he).1 (Sym2.mk_isDiag_iff.mpr rfl)

private def incidence (s : Finset (Sym2 V)) (e : Sym2 V) : ℕ := if e ∈ s then 1 else 0

private theorem incidence_sum {s u : Finset (Sym2 V)} (h : u ⊆ s) :
    ∑ e ∈ u, incidence s e = u.card := by
  unfold incidence
  rw [sum_congr rfl (g := fun _ => 1) (fun e he => if_pos (h he))]
  simp

private theorem incidence_packed {F : Finset (Sym2 V)} (hF : ∀ e ∈ F, ¬e.IsDiag)
    (L : Finset V) :
    Packed (F ∪ loopEdges L) Sym2.toFinset (incidence (F ∪ loopEdges L)) ↔
      ∀ c : (baseGraph F).ConnectedComponent,
        (inside F (componentVertices F c)).card + (L ∩ componentVertices F c).card ≤
          (componentVertices F c).card := by
  let s := F ∪ loopEdges L
  have hs : F ⊆ s := subset_union_left
  change Packed s Sym2.toFinset (incidence s) ↔ _
  rw [packed_iff_component_budget hs]
  · have h (t : Finset V) : ∑ e ∈ inside s t, incidence s e =
        (inside F t).card + (L ∩ t).card := by
      rw [incidence_sum (fun _ he => (mem_inside.mp he).1)]
      exact card_inside_union_loops hF L t
    simp_rw [h]
    simp [incidence]
  · intro e he
    rcases mem_union.mp he with he | he
    · exact Or.inl he
    · obtain ⟨v, _, rfl⟩ := mem_loopEdges.mp he
      exact Or.inr (Sym2.mk_isDiag_iff.mpr rfl)
  · intro e he
    exact le_of_eq (if_pos (hs he)).symm

private theorem incidence_chooses [Nonempty V] (s : Finset (Sym2 V)) :
    Packed s Sym2.toFinset (incidence s) ↔
      ∃ f : Sym2 V → V, (∀ e ∈ s, f e ∈ e) ∧ Set.InjOn f (s : Set (Sym2 V)) := by
  classical
  refine ⟨?_, ?_⟩
  · intro h
    let A : s → Finset V := fun e => e.val.toFinset
    have hall (t : Finset s) : t.card ≤ (t.biUnion A).card := by
      have hsub : t.image Subtype.val ⊆ s := by
        intro e he
        obtain ⟨x, _, rfl⟩ := mem_image.mp he
        exact x.property
      have ht := h.2 _ hsub
      rw [incidence_sum hsub, card_image_of_injective _ Subtype.val_injective] at ht
      have heq : (t.image Subtype.val).biUnion Sym2.toFinset = t.biUnion A := by
        ext v
        simp [A]
      rwa [heq] at ht
    obtain ⟨g, hgi, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hall
    let f (e : Sym2 V) := if he : e ∈ s then g ⟨e, he⟩ else Classical.choice inferInstance
    refine ⟨f, ?_, ?_⟩
    · intro e he
      simpa [f, he, A, Sym2.mem_toFinset] using hg ⟨e, he⟩
    · intro e he e' he' hh
      change e ∈ s at he
      change e' ∈ s at he'
      exact congrArg Subtype.val (hgi (by simpa [f, he, he'] using hh))
  · rintro ⟨f, hf, hi⟩
    refine ⟨fun e he => if_neg he, fun t ht => ?_⟩
    rw [incidence_sum ht, ← card_image_of_injOn (fun _ he _ he' h => hi (ht he) (ht he') h)]
    apply card_le_card
    intro v hv
    obtain ⟨e, he, rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr (hf e (ht he))⟩

private theorem card_union_loops (F : Finset (Sym2 V)) (hF : ∀ e ∈ F, ¬e.IsDiag)
    (L : Finset V) :
    (F ∪ loopEdges L).card =
      ∑ c : (baseGraph F).ConnectedComponent,
        ((inside F (componentVertices F c)).card + (L ∩ componentVertices F c).card) := by
  classical
  let s := F ∪ loopEdges L
  have hs (e) (he : e ∈ s) : e ∈ F ∨ e.IsDiag := by
    rcases mem_union.mp he with he | he
    · exact Or.inl he
    · obtain ⟨v, _, rfl⟩ := mem_loopEdges.mp he
      exact Or.inr (Sym2.diag_isDiag v)
  have h := sum_inside_components hs (univ : Finset V) (incidence s)
  have htop : inside s (univ : Finset V) = s := by ext; simp [mem_inside]
  simp only [htop, univ_inter] at h
  simp_rw [incidence_sum (Subset.rfl : s ⊆ s)] at h
  have hcard (t : Finset V) : (∑ e ∈ inside s t, incidence s e) =
      (inside F t).card + (L ∩ t).card := by
    rw [incidence_sum (fun _ he => (mem_inside.mp he).1)]
    exact card_inside_union_loops hF L t
  simpa only [hcard] using h

private theorem loop_choices_iff [Nonempty V] {F : Finset (Sym2 V)}
    (hF : ∀ e ∈ F, ¬e.IsDiag) (L : Finset V) :
    ((F ∪ loopEdges L).card = Fintype.card V ∧ ∃ f : Sym2 V → V,
      (∀ e ∈ F ∪ loopEdges L, f e ∈ e) ∧ Set.InjOn f (↑(F ∪ loopEdges L) : Set (Sym2 V))) ↔
      ∀ c : (baseGraph F).ConnectedComponent,
        (inside F (componentVertices F c)).card + (L ∩ componentVertices F c).card =
          (componentVertices F c).card := by
  classical
  rw [← incidence_chooses, incidence_packed hF, card_union_loops F hF]
  have h := sum_card_components F univ
  simp only [univ_inter, card_univ] at h
  rw [← h]
  refine ⟨fun ⟨he, hle⟩ c => ?_, fun hc => ⟨?_, fun c => (hc c).le⟩⟩
  · exact (sum_eq_sum_iff_of_le (fun c _ => hle c)).mp he c (mem_univ c)
  · exact sum_congr rfl (fun c _ => hc c)

private noncomputable def splitFinset {α β : Type*} [DecidableEq α] [Fintype β] [DecidableEq β]
    (f : α → β) : Finset α ≃ ∀ b : β, Finset {a // f a = b} := by
  refine
    { toFun := fun s b => s.subtype (fun a => f a = b)
      invFun := fun s => univ.biUnion fun b => (s b).image Subtype.val
      left_inv := ?_
      right_inv := ?_ }
  · intro s
    ext a
    simp only [mem_biUnion, mem_univ, true_and, mem_image, mem_subtype]
    constructor
    · rintro ⟨b, x, hx, rfl⟩
      exact hx
    · exact fun ha => ⟨f a, ⟨a, rfl⟩, ha, rfl⟩
  · intro s
    funext b
    ext x
    simp only [mem_subtype, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨b', y, hy, he⟩
      have h : b' = b := y.property.symm.trans ((congrArg f he).trans x.property)
      subst b'
      rwa [Subtype.ext he] at hy
    · exact fun hx => ⟨b, x, hx, rfl⟩

private noncomputable def splitFinsetBudget {α β : Type*} [DecidableEq α] [Fintype β]
    [DecidableEq β] (f : α → β) (B : β → ℕ → Prop) :
    {s : Finset α // ∀ b, B b (s.filter (fun a => f a = b)).card} ≃
      ∀ b : β, {s : Finset {a // f a = b} // B b s.card} := by
  have h (s : Finset α) (b : β) :
      ((splitFinset f) s b).card = (s.filter (fun a => f a = b)).card := by
    exact card_subtype (fun a : α => f a = b) s
  exact (Equiv.subtypeEquiv (splitFinset f) (fun _ => by simp only [h])).trans
    Equiv.subtypePiEquivPi

private noncomputable def atMostOneEquivOption (α : Type*) [DecidableEq α] :
    Option α ≃ {D : Finset α // D.card ≤ 1} := by
  refine Equiv.ofBijective (fun d => ⟨d.elim ∅ (fun x => {x}), by cases d <;> simp⟩) ⟨?_, ?_⟩
  · intro d e h
    have hh := congrArg Subtype.val h
    cases d <;> cases e <;> simpa using hh
  · rintro ⟨D, hD⟩
    by_cases he : D = ∅
    · subst D
      exact ⟨none, rfl⟩
    · have hcard : D.card = 1 := by
        have hh := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
        omega
      obtain ⟨x, rfl⟩ := card_eq_one.mp hcard
      exact ⟨some x, rfl⟩

private noncomputable def singletonEquiv (α : Type*) [DecidableEq α] :
    α ≃ {D : Finset α // D.card = 1} := by
  refine Equiv.ofBijective (fun x => ⟨{x}, card_singleton _⟩) ⟨?_, ?_⟩
  · intro x y h
    simpa using congrArg Subtype.val h
  · rintro ⟨D, hD⟩
    obtain ⟨x, rfl⟩ := card_eq_one.mp hD
    exact ⟨x, rfl⟩

universe u

private theorem localBudget_card {α β : Type u} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (h : Fintype.card β ≤ Fintype.card α + 1) :
    Nat.card {D : Finset α // Fintype.card α + D.card ≤ Fintype.card β} =
      Nat.card {L : Finset β // Fintype.card α + L.card = Fintype.card β} := by
  rcases lt_trichotomy (Fintype.card α) (Fintype.card β) with hlt | he | hgt
  · have he : Fintype.card β = Fintype.card α + 1 := by omega
    calc
      _ = Nat.card (Option α) :=
        Nat.card_congr ((Equiv.subtypeEquivRight (fun D => by omega)).trans (atMostOneEquivOption α).symm)
      _ = Nat.card β := by simp [Nat.card_eq_fintype_card, he]
      _ = _ := Nat.card_congr ((singletonEquiv β).trans (Equiv.subtypeEquivRight (fun L => by omega)))
  · have hc {γ : Type u} : Nat.card {D : Finset γ // D.card = 0} = 1 := by
      letI : Subsingleton {D : Finset γ // D.card = 0} :=
        ⟨fun x y => Subtype.ext ((card_eq_zero.mp x.property).trans (card_eq_zero.mp y.property).symm)⟩
      haveI : Nonempty {D : Finset γ // D.card = 0} := ⟨⟨∅, card_empty⟩⟩
      exact Nat.card_unique
    calc
      _ = Nat.card {D : Finset α // D.card = 0} :=
        Nat.card_congr (Equiv.subtypeEquivRight (fun D => by omega))
      _ = 1 := hc (γ := α)
      _ = Nat.card {D : Finset β // D.card = 0} := (hc (γ := β)).symm
      _ = _ := Nat.card_congr (Equiv.subtypeEquivRight (fun D => by omega))
  · haveI : IsEmpty {D : Finset α // Fintype.card α + D.card ≤ Fintype.card β} :=
      ⟨fun D => by have := D.property; omega⟩
    haveI : IsEmpty {L : Finset β // Fintype.card α + L.card = Fintype.card β} :=
      ⟨fun L => by have := L.property; omega⟩
    rw [Nat.card_of_isEmpty, Nat.card_of_isEmpty]

private noncomputable def edgeFiberEquiv (F : Finset (Sym2 V))
    (c : (baseGraph F).ConnectedComponent) :
    {e : F // edgeComponent F e.val = c} ≃ (inside F (componentVertices F c) : Type _) where
  toFun e := ⟨e.val.val, mem_inside.mpr
    ⟨e.val.property, (edge_in_component (Or.inl e.val.property) c).mpr e.property⟩⟩
  invFun e := ⟨⟨e.val, (mem_inside.mp e.property).1⟩,
    (edge_in_component (Or.inl (mem_inside.mp e.property).1) c).mp (mem_inside.mp e.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def vertexFiberEquiv (F : Finset (Sym2 V))
    (c : (baseGraph F).ConnectedComponent) :
    {v : V // (baseGraph F).connectedComponentMk v = c} ≃ (componentVertices F c : Type _) where
  toFun v := ⟨v.val, mem_componentVertices.mpr v.property⟩
  invFun v := ⟨v.val, mem_componentVertices.mp v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
private theorem card_inside_edge_filter (F : Finset (Sym2 V))
    (c : (baseGraph F).ConnectedComponent) (D : Finset F) :
    (inside (D.image Subtype.val) (componentVertices F c)).card =
      (D.filter fun (e : F) => edgeComponent F e.val = c).card := by
  classical
  rw [← card_image_of_injective (D.filter (fun e : F => edgeComponent F e.val = c)) Subtype.val_injective]
  apply congrArg Finset.card
  ext e
  simp only [mem_inside, mem_image, mem_filter]
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ht⟩
    exact ⟨a, ⟨ha, (edge_in_component (Or.inl a.property) c).mp ht⟩, rfl⟩
  · rintro ⟨a, ⟨ha, ht⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, (edge_in_component (Or.inl a.property) c).mpr ht⟩

open Classical in
private theorem card_inter_vertex_filter (F : Finset (Sym2 V))
    (c : (baseGraph F).ConnectedComponent) (L : Finset V) :
    (L ∩ componentVertices F c).card = (L.filter fun v => (baseGraph F).connectedComponentMk v = c).card := by
  classical
  apply congrArg Finset.card
  ext v
  simp [mem_componentVertices]

private theorem fixed_base_fiber_card (F : Finset (Sym2 V)) :
    Nat.card {D : Finset F // ∀ c : (baseGraph F).ConnectedComponent,
      (inside F (componentVertices F c)).card + (inside (D.image Subtype.val) (componentVertices F c)).card
        ≤ (componentVertices F c).card} =
    Nat.card {L : Finset V // ∀ c : (baseGraph F).ConnectedComponent,
      (inside F (componentVertices F c)).card + (L ∩ componentVertices F c).card
        = (componentVertices F c).card} := by
  classical
  simp_rw [card_inside_edge_filter, card_inter_vertex_filter]
  rw [Nat.card_congr (splitFinsetBudget (fun e : F => edgeComponent F e.val)
        (fun c k => (inside F (componentVertices F c)).card + k ≤ (componentVertices F c).card)),
      Nat.card_congr (splitFinsetBudget (baseGraph F).connectedComponentMk
        (fun c k => (inside F (componentVertices F c)).card + k = (componentVertices F c).card)),
      Nat.card_pi, Nat.card_pi]
  apply prod_congr rfl
  intro c _
  have hE := Fintype.card_congr (edgeFiberEquiv F c)
  have hV := Fintype.card_congr (vertexFiberEquiv F c)
  simp only [Fintype.card_coe] at hE hV
  rw [← hE, ← hV]
  exact localBudget_card (by rw [hE, hV]; exact component_lower_bound F c)

end Components



section Glue

private abbrev Bases (n : ℕ) := {F : Finset (Sym2 (Fin n)) // F ⊆ pairs n}

private abbrev PackOver {n : ℕ} (F : Finset (Sym2 (Fin n))) :=
  {D : Finset F // ∀ c : (baseGraph F).ConnectedComponent,
    (inside F (componentVertices F c)).card + (inside (D.image Subtype.val) (componentVertices F c)).card
      ≤ (componentVertices F c).card}

private abbrev LoopOver {n : ℕ} (F : Finset (Sym2 (Fin n))) :=
  {L : Finset (Fin n) // ∀ c : (baseGraph F).ConnectedComponent,
    (inside F (componentVertices F c)).card + (L ∩ componentVertices F c).card
      = (componentVertices F c).card}

private theorem image_subtype_subset {α : Type*} [DecidableEq α] {F : Finset α} (D : Finset F) :
    D.image Subtype.val ⊆ F := by
  rintro a ha
  obtain ⟨x, _, rfl⟩ := mem_image.mp ha
  exact x.property

private theorem image_subtype_of_subset {α : Type*} [DecidableEq α] {F D : Finset α}
    (h : D ⊆ F) : (D.subtype (fun e => e ∈ F)).image Subtype.val = D := by
  ext e
  simp only [mem_image, mem_subtype]
  exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun he => ⟨⟨e, h he⟩, he, rfl⟩⟩

private theorem multiplicity_pos_iff {α : Type*} [DecidableEq α] {F D : Finset (Sym2 α)}
    (h : D ⊆ F) (e : Sym2 α) : 0 < multiplicity F D e ↔ e ∈ F := by
  by_cases he : e ∈ F
  · simp [multiplicity, he]
  · have hd : e ∉ D := fun hh => he (h hh)
    simp [multiplicity, he, hd]

private theorem multiplicity_gt_one_iff {α : Type*} [DecidableEq α] {F D : Finset (Sym2 α)}
    (h : D ⊆ F) (e : Sym2 α) : 1 < multiplicity F D e ↔ e ∈ D := by
  by_cases he : e ∈ D
  · simp [multiplicity, he, h he]
  · simp [multiplicity, he]
    split_ifs <;> simp

private noncomputable def packDataEquiv (n : ℕ) :
    (Σ F : Bases n, PackOver F.val) ≃
      {m : Sym2 (Fin n) → ℕ // Packed (pairs n) Sym2.toFinset m} := by
  classical
  refine Equiv.ofBijective (fun p => ⟨multiplicity p.1.val (p.2.val.image Subtype.val),
    (multiplicity_packed p.1.property (image_subtype_subset p.2.val)).mpr p.2.property⟩) ⟨?_, ?_⟩
  · rintro ⟨F, D⟩ ⟨F', D'⟩ hh
    have h := congrArg Subtype.val hh
    change multiplicity F.val (D.val.image Subtype.val) = multiplicity F'.val (D'.val.image Subtype.val) at h
    obtain rfl : F = F' := by
      apply Subtype.ext
      ext e
      rw [← multiplicity_pos_iff (image_subtype_subset D.val),
        ← multiplicity_pos_iff (image_subtype_subset D'.val), congrFun h e]
    have hDD : D.val.image Subtype.val = D'.val.image Subtype.val := by
      ext e
      rw [← multiplicity_gt_one_iff (image_subtype_subset D.val),
        ← multiplicity_gt_one_iff (image_subtype_subset D'.val), congrFun h e]
    have he : D = D' := Subtype.ext (image_injective (f := Subtype.val) Subtype.val_injective hDD)
    rw [he]
  · rintro ⟨m, hm⟩
    obtain ⟨F, D, hF, hD, rfl⟩ := exists_multiplicity hm
    let D' := D.subtype (fun e => e ∈ F)
    have hEq : D'.image Subtype.val = D := image_subtype_of_subset hD
    have hbudget : ∀ c : (baseGraph F).ConnectedComponent,
        (inside F (componentVertices F c)).card +
          (inside (D'.image Subtype.val) (componentVertices F c)).card ≤ (componentVertices F c).card := by
      rw [hEq]
      exact (multiplicity_packed hF hD).mp hm
    refine ⟨⟨⟨F, hF⟩, ⟨D', hbudget⟩⟩, Subtype.ext ?_⟩
    change multiplicity F (D'.image Subtype.val) = multiplicity F D
    rw [hEq]


private theorem loopGraph_normal_form (n : ℕ) (E : Finset (Sym2 (Fin n))) :
    ∃ (F : Bases n) (L : Finset (Fin n)), F.val ∪ loopEdges L = E := by
  classical
  let F := E.filter fun e => ¬e.IsDiag
  let L := (univ : Finset (Fin n)).filter fun v => Sym2.diag v ∈ E
  have hF : F ⊆ pairs n := fun e he => mem_pairs.mpr (mem_filter.mp he).2
  refine ⟨⟨F, hF⟩, L, ?_⟩
  ext e
  constructor
  · intro he
    rcases mem_union.mp he with he | he
    · exact (mem_filter.mp he).1
    · obtain ⟨v, hv, rfl⟩ := mem_loopEdges.mp he
      exact (mem_filter.mp hv).2
  · intro he
    by_cases hd : e.IsDiag
    · induction e using Sym2.ind with
      | h x y =>
        obtain rfl := Sym2.mk_isDiag_iff.mp hd
        exact mem_union_right _ (mem_loopEdges.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨he, hd⟩)

private noncomputable def loopDataEquiv (n : ℕ) [Nonempty (Fin n)] :
    (Σ F : Bases n, LoopOver F.val) ≃
      {E : Finset (Sym2 (Fin n)) // E.card = n ∧ ∃ f : Sym2 (Fin n) → Fin n,
        (∀ e ∈ E, f e ∈ e) ∧ Set.InjOn f (E : Set (Sym2 (Fin n)))} := by
  classical
  have hF (F : Bases n) : ∀ e ∈ F.val, ¬e.IsDiag := fun e he => mem_pairs.mp (F.property he)
  have hl {F : Bases n} {L : Finset (Fin n)} {v : Fin n} :
      Sym2.diag v ∈ F.val ∪ loopEdges L ↔ v ∈ L := by
    simp only [mem_union, mem_loopEdges, Sym2.diag_injective.eq_iff]
    exact ⟨fun h => (h.resolve_left (fun he => hF _ _ he (Sym2.diag_isDiag v))).elim
      (fun _ ⟨hv, hh⟩ => hh ▸ hv), fun hv => Or.inr ⟨v, hv, rfl⟩⟩
  have hf {F : Bases n} {L : Finset (Fin n)} {e : Sym2 (Fin n)} (hd : ¬e.IsDiag) :
      e ∈ F.val ∪ loopEdges L ↔ e ∈ F.val := by
    refine ⟨fun h => (mem_union.mp h).resolve_right ?_, mem_union_left _⟩
    rintro he
    obtain ⟨v, _, rfl⟩ := mem_loopEdges.mp he
    exact hd (Sym2.diag_isDiag v)
  refine Equiv.ofBijective (fun p => ⟨p.1.val ∪ loopEdges p.2.val,
    by simpa only [Fintype.card_fin] using (loop_choices_iff (hF p.1) p.2.val).mpr p.2.property⟩) ⟨?_, ?_⟩
  · rintro ⟨F, L⟩ ⟨F', L'⟩ hh
    have h := congrArg Subtype.val hh
    change F.val ∪ loopEdges L.val = F'.val ∪ loopEdges L'.val at h
    obtain rfl : F = F' := by
      apply Subtype.ext
      ext e
      by_cases he : e.IsDiag
      · exact iff_of_false (fun hm => hF F e hm he) (fun hm => hF F' e hm he)
      · rw [← hf (L := L.val) he, h, hf he]
    have he : L = L' := by
      apply Subtype.ext
      ext v
      rw [← hl (F := F) (L := L.val), h, hl]
    rw [he]
  · rintro ⟨E, hE⟩
    obtain ⟨F, L, rfl⟩ := loopGraph_normal_form n E
    have h := (loop_choices_iff (hF F) L).mp (by simpa only [Fintype.card_fin] using hE)
    exact ⟨⟨F, ⟨L, h⟩⟩, rfl⟩

private theorem a_eq_choosable (n : ℕ) (hn : 1 ≤ n) : a n = choosable n := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [a_eq_packs]
  change _ = Nat.card {E : Finset (Sym2 (Fin n)) // E.card = n ∧ ∃ f : Sym2 (Fin n) → Fin n,
    (∀ e ∈ E, f e ∈ e) ∧ Set.InjOn f (E : Set (Sym2 (Fin n)))}
  have hp : (packs (pairs n) Sym2.toFinset).card =
      Nat.card {m : Sym2 (Fin n) → ℕ // Packed (pairs n) Sym2.toFinset m} := by
    calc
      _ = Nat.card (packs (pairs n) Sym2.toFinset : Type) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ = _ := Nat.card_congr (Equiv.subtypeEquivRight (fun _ => mem_packs))
  rw [hp, ← Nat.card_congr (packDataEquiv n), ← Nat.card_congr (loopDataEquiv n),
    Nat.card_sigma, Nat.card_sigma]
  exact sum_congr rfl (fun F _ => fixed_base_fiber_card F.val)

end Glue



section
open Finset Function

section Orientation
variable {V : Type*}

private def arc (f : V → V) (v : V) : Sym2 V := s(v, f v)

private def NoTwoCycle (f : V → V) : Prop := Injective (arc f)

private theorem noTwoCycle_iff (f : V → V) :
    NoTwoCycle f ↔ ∀ v, f (f v) = v → f v = v := by
  constructor
  · intro hf v hv
    exact (hf (Sym2.eq_iff.mpr (Or.inr ⟨hv.symm, rfl⟩))).symm
  · intro hf x y h
    rcases Sym2.eq_iff.mp h with h | ⟨h, h'⟩
    · exact h.1
    · subst y
      exact (hf x h.symm).symm

variable [Fintype V] [DecidableEq V]

private def arcSet (f : V → V) : Finset (Sym2 V) := univ.image (arc f)

private theorem mem_arcSet {f : V → V} {e : Sym2 V} :
    e ∈ arcSet f ↔ ∃ v, arc f v = e := by simp [arcSet]

private theorem arcSet_choice (f : V → V) (hf : NoTwoCycle f) :
    (arcSet f).card = Fintype.card V ∧
    ∃ c : Sym2 V → V, (∀ e ∈ arcSet f, c e ∈ e) ∧ Set.InjOn c (arcSet f : Set (Sym2 V)) := by
  classical
  refine ⟨by rw [arcSet, card_image_of_injective _ hf, card_univ], ?_⟩
  let c : Sym2 V → V := fun e => if h : e ∈ arcSet f then
    (mem_arcSet.mp h).choose else Classical.choice (by
      induction e using Sym2.ind with
      | h x y => exact ⟨x⟩)
  have hc {e : Sym2 V} (he : e ∈ arcSet f) : arc f (c e) = e := by
    simpa only [c, dif_pos he] using (mem_arcSet.mp he).choose_spec
  refine ⟨c, fun e he => ?_, fun e he d hd h => ?_⟩
  · exact Eq.mp (congrArg (fun q => c e ∈ q) (hc he)) (Sym2.mem_mk_left ..)
  · rw [← hc he, ← hc hd, h]

private theorem arcSet_surjective (S : Finset (Sym2 V)) (hS : S.card = Fintype.card V)
    (h : ∃ c : Sym2 V → V, (∀ e ∈ S, c e ∈ e) ∧ Set.InjOn c (S : Set (Sym2 V))) :
    ∃ f, NoTwoCycle f ∧ arcSet f = S := by
  classical
  obtain ⟨c, hc, hi⟩ := h
  have hbij : Bijective (fun e : S => c e.val) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun e d hd => Subtype.ext (hi e.property d.property hd), by simpa using hS⟩
  let B := (Equiv.ofBijective _ hbij).symm
  have he (v : V) : v ∈ (B v).val := by
    have hcv : c (B v).val = v := Equiv.apply_symm_apply (Equiv.ofBijective _ hbij) v
    have hm : c (B v).val ∈ (B v).val := hc _ (B v).property
    exact Eq.mp (congrArg (fun x => x ∈ (B v).val) hcv) hm
  have hx (v : V) : ∃ w, s(v, w) = (B v).val := by
    have hv := he v
    generalize hB : (B v).val = e at hv ⊢
    induction e using Sym2.ind with
    | h x y =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨y, rfl⟩
      · exact ⟨x, Sym2.eq_swap⟩
  let f := fun v => (hx v).choose
  have hf (v : V) : arc f v = (B v).val := (hx v).choose_spec
  refine ⟨f, fun x y hh => B.injective (Subtype.ext ((hf x).symm.trans (hh.trans (hf y)))), ?_⟩
  ext e
  simp only [mem_arcSet, hf]
  exact ⟨fun ⟨v, hv⟩ => hv ▸ (B v).property,
    fun he => ⟨B.symm ⟨e, he⟩, congrArg Subtype.val (B.apply_symm_apply ⟨e, he⟩)⟩⟩

private theorem arcSet_disagreement {f g : V → V} (hf : NoTwoCycle f)
    (h : arcSet f = arcSet g) {x : V} (hx : g x ≠ f x) :
    g (f x) = x ∧ g (f x) ≠ f (f x) := by
  have hm : arc f x ∈ arcSet g := h ▸ mem_arcSet.mpr ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := mem_arcSet.mp hm
  rcases Sym2.eq_iff.mp hy with ⟨rfl, he⟩ | ⟨rfl, he⟩
  · exact (hx he).elim
  · refine ⟨he, fun hz => hx ?_⟩
    have hx' := (noTwoCycle_iff f).mp hf x (hz.symm.trans he)
    simpa [hx'] using he

private theorem disagreement_periodic {f g : V → V} (hf : NoTwoCycle f)
    (h : arcSet f = arcSet g) {x : V} (hx : g x ≠ f x) :
    x ∈ periodicPts f := by
  let D := {v : V // g v ≠ f v}
  let F : D → D := fun v => ⟨f v.val, (arcSet_disagreement hf h v.property).2⟩
  have hF : Injective F := by
    intro a b hab
    apply Subtype.ext
    have hv := congrArg (fun z : D => g z.val) hab
    change g (f a.val) = g (f b.val) at hv
    rw [(arcSet_disagreement hf h a.property).1, (arcSet_disagreement hf h b.property).1] at hv
    exact hv
  let X : D := ⟨x, hx⟩
  have hh := hF.mem_periodicPts X
  obtain ⟨n, hn, he⟩ := hh
  refine ⟨n, hn, ?_⟩
  have hi (k : ℕ) : (F^[k] X).val = f^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [iterate_succ_apply', F, ih]
  change f^[n] x = x
  rw [← hi]
  exact congrArg Subtype.val he

private theorem eventually_periodic (f : V → V) (x : V) :
    ∃ n, f^[n] x ∈ periodicPts f := by
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (β := V) (f^[·] x)
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm h.symm (by omega)
  refine ⟨i, mk_mem_periodicPts (n := j-i) (by omega) ?_⟩
  change f^[j-i] (f^[i] x) = f^[i] x
  rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, h]

private noncomputable def orbitTag (f : V → V) (x : V) : Finset V := by
  classical
  exact univ.filter fun y => y ∈ periodicPts f ∧ ∃ n, f^[n] x = y

private theorem mem_orbitTag {f : V → V} {x y : V} :
    y ∈ orbitTag f x ↔ y ∈ periodicPts f ∧ ∃ n, f^[n] x = y := by
  classical
  simp [orbitTag]

private theorem orbitTag_nonempty (f : V → V) (x : V) : (orbitTag f x).Nonempty := by
  obtain ⟨n, hn⟩ := eventually_periodic f x
  exact ⟨_, mem_orbitTag.mpr ⟨hn, n, rfl⟩⟩

private theorem orbitTag_apply (f : V → V) (x : V) : orbitTag f (f x) = orbitTag f x := by
  ext y
  simp only [mem_orbitTag, ← iterate_succ_apply]
  refine and_congr_right fun hy => ⟨fun ⟨n, hn⟩ => ⟨n+1, hn⟩, ?_⟩
  rintro ⟨(_ | n), hn⟩
  · change x = y at hn
    subst y
    obtain ⟨m, hm, he⟩ := mem_periodicPts.mp hy
    change f^[m] x = x at he
    exact ⟨m-1, by
      have hm' : (m-1).succ = m := by omega
      rw [hm', he]⟩
  · exact ⟨n, hn⟩

private theorem orbitTag_iterate (f : V → V) (x : V) (n : ℕ) :
    orbitTag f (f^[n] x) = orbitTag f x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [iterate_succ_apply', orbitTag_apply] using ih

private theorem orbitTag_eq_of_same_graph {f g : V → V} (h : arcSet f = arcSet g) :
    ∀ x y, orbitTag f x = orbitTag f y ↔ orbitTag g x = orbitTag g y := by
  have aux {p q : V → V} (h : arcSet p = arcSet q) (x : V) :
      orbitTag p (q x) = orbitTag p x := by
    have hm : arc q x ∈ arcSet p := h.symm ▸ mem_arcSet.mpr ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := mem_arcSet.mp hm
    rcases Sym2.eq_iff.mp hy with ⟨hxy, he⟩ | ⟨hxy, he⟩
    · rw [hxy] at he
      rw [← he, orbitTag_apply]
    · rw [hxy] at he
      exact (orbitTag_apply p (q x)).symm.trans (congrArg (orbitTag p) he)
  have trans_tag {p q : V → V} (h : arcSet p = arcSet q) (x : V) (n : ℕ) :
      orbitTag p (q^[n] x) = orbitTag p x := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [iterate_succ_apply', aux h] using ih
  have preserve {p q : V → V} (h : arcSet p = arcSet q) {x y : V}
      (he : orbitTag q x = orbitTag q y) : orbitTag p x = orbitTag p y := by
    obtain ⟨z, hz⟩ := orbitTag_nonempty q x
    have hz' : z ∈ orbitTag q y := he ▸ hz
    obtain ⟨_, m, hm⟩ := mem_orbitTag.mp hz
    obtain ⟨_, n, hn⟩ := mem_orbitTag.mp hz'
    rw [← trans_tag h x m, ← trans_tag h y n, hm, hn]
  exact fun _ _ => ⟨preserve h.symm, preserve h⟩

private theorem orbitTag_fixed {f : V → V} {v : V} (hv : f v = v) :
    orbitTag f v = {v} := by
  ext y
  have hi (n : ℕ) : f^[n] v = v := IsFixedPt.isPeriodicPt hv n
  have hp : v ∈ periodicPts f := mk_mem_periodicPts Nat.one_pos (hi 1)
  simp only [mem_orbitTag, hi, exists_const, mem_singleton]
  exact ⟨fun h => h.2.symm, fun h => ⟨h ▸ hp, h.symm⟩⟩

private theorem disagreement_of_same_tag {f g : V → V} (hf : NoTwoCycle f)
    (h : arcSet f = arcSet g) {x y : V} (hx : g x ≠ f x) (hy : y ∈ periodicPts f)
    (he : orbitTag f x = orbitTag f y) : g y ≠ f y := by
  have hi (n : ℕ) : g (f^[n] x) ≠ f (f^[n] x) := by
    induction n with
    | zero => exact hx
    | succ n ih => simpa only [iterate_succ_apply'] using (arcSet_disagreement hf h ih).2
  have hy' : y ∈ orbitTag f x := he.symm ▸ mem_orbitTag.mpr ⟨hy, 0, rfl⟩
  obtain ⟨_, n, hn⟩ := mem_orbitTag.mp hy'
  exact hn ▸ hi n

private theorem disagreement_not_fixed {f g : V → V} (hf : NoTwoCycle f)
    (h : arcSet f = arcSet g) {x : V} (hx : g x ≠ f x) : f x ≠ x :=
  fun he => hx (by simpa only [he] using (arcSet_disagreement hf h hx).1)

private theorem orientation_ext {f g h : V → V} (hf : NoTwoCycle f)
    (hg : arcSet f = arcSet g) (hh : arcSet f = arcSet h)
    (hc : ∀ v, g v ≠ f v ↔ h v ≠ f v) : g = h := by
  funext v
  by_cases hv : g v ≠ f v
  · have hp := disagreement_periodic hf hg hv
    obtain ⟨y, hy, he⟩ := (bijOn_periodicPts f).surjOn hp
    have ht : orbitTag f v = orbitTag f y := by rw [← he, orbitTag_apply]
    have hy' := disagreement_of_same_tag hf hg hv hy ht
    rw [← he, (arcSet_disagreement hf hg hy').1, (arcSet_disagreement hf hh ((hc y).mp hy')).1]
  · exact (not_ne_iff.mp hv).trans (not_ne_iff.mp ((hc v).not.mp hv)).symm

private theorem reverse_cycles {f : V → V} (hf : NoTwoCycle f)
    (D : V → Prop) (hp : ∀ x, D x → x ∈ periodicPts f)
    (hD : ∀ x, D x → D (f x)) (hfix : ∀ x, D x → f x ≠ x) :
    ∃ g, NoTwoCycle g ∧ arcSet g = arcSet f ∧ ∀ x, g x ≠ f x ↔ D x := by
  classical
  let F : Subtype D → Subtype D := fun x => ⟨f x.val, hD _ x.property⟩
  have hi : Injective F := fun x y h => Subtype.ext ((bijOn_periodicPts f).injOn
    (hp _ x.property) (hp _ y.property) (congrArg Subtype.val h))
  let p := Equiv.ofBijective F ⟨hi, Finite.injective_iff_surjective.mp hi⟩
  let q : Equiv.Perm V := Equiv.Perm.ofSubtype p
  have hq (x : V) (hx : D x) : q x = f x := Equiv.Perm.ofSubtype_apply_of_mem p hx
  have hq' (x : V) (hx : ¬D x) : q x = x := Equiv.Perm.ofSubtype_apply_of_not_mem p hx
  let g : V → V := fun x => if D x then q.symm x else f x
  have ha (x : V) : arc g (q x) = arc f x := by
    by_cases hx : D x
    · have he : g (q x) = x := by simp [g, hq x hx ▸ hD x hx]
      exact Sym2.eq_iff.mpr (Or.inr ⟨hq x hx, he⟩)
    · simp [hq' x hx, arc, g, hx]
  refine ⟨g, ?_, ?_, ?_⟩
  · have ha' (x : V) : arc g x = arc f (q.symm x) := by simpa using ha (q.symm x)
    intro x y he
    exact q.symm.injective (hf ((ha' x).symm.trans (he.trans (ha' y))))
  · ext e
    simp only [mem_arcSet]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨q.symm x, ?_⟩
      rw [← ha (q.symm x), q.apply_symm_apply, hx]
    · exact fun ⟨x,hx⟩ => ⟨q x, (ha x).trans hx⟩
  · intro x
    by_cases hx : D x
    · simp only [hx, iff_true, g, if_pos]
      intro h
      have hxx : f (f x) = x := by
        rw [← hq _ (hD _ hx), ← h, q.apply_symm_apply]
      exact hfix _ hx ((noTwoCycle_iff f).mp hf _ hxx)
    · simp [g, hx]

private theorem orientation_fixed_iff {f g : V → V} (hf : NoTwoCycle f)
    (hg : NoTwoCycle g) (h : arcSet f = arcSet g) (x : V) :
    f x = x ↔ g x = x := by
  constructor
  · intro he
    have : g x = f x := by
      by_contra hn
      exact disagreement_not_fixed hf h hn he
    exact this.trans he
  · intro he
    have : f x = g x := by
      by_contra hn
      exact disagreement_not_fixed hg h.symm hn he
    exact this.trans he

private def InvariantColors (f : V → V) :=
  {b : V → Bool // ∀ x, b (f x) = b x}

private def LoopColors (f : V → V) :=
  {b : V → Bool // ∀ x, f x ≠ x → b x = false}

private def Orientations (f : V → V) :=
  {g : V → V // NoTwoCycle g ∧ arcSet g = arcSet f}

private theorem invariantColors_iterate {f : V → V} (b : InvariantColors f) (x : V) (n : ℕ) :
    b.val (f^[n] x) = b.val x := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [iterate_succ_apply', b.property] using ih

private theorem invariantColors_of_same_tag {f : V → V} (b : InvariantColors f) {x y : V}
    (he : orbitTag f x = orbitTag f y) : b.val x = b.val y := by
  obtain ⟨z, hz⟩ := orbitTag_nonempty f x
  obtain ⟨_, m, hm⟩ := mem_orbitTag.mp hz
  have hz' : z ∈ orbitTag f y := he ▸ hz
  obtain ⟨_, n, hn⟩ := mem_orbitTag.mp hz'
  rw [← invariantColors_iterate b x m, ← invariantColors_iterate b y n, hm, hn]

private noncomputable def componentColorEquiv (f : V → V) (hf : NoTwoCycle f) :
    InvariantColors f ≃ (Σ g : Orientations f, LoopColors g.val) := by
  classical
  let D (b : InvariantColors f) (x : V) : Prop := x ∈ periodicPts f ∧ f x ≠ x ∧ b.val x = true
  have hD (b : InvariantColors f) : ∀ x, D b x → D b (f x) := by
    rintro x ⟨hx, hne, hb⟩
    obtain ⟨n, hn, he⟩ := mem_periodicPts.mp hx
    refine ⟨mk_mem_periodicPts hn he.apply, ?_, (b.property x).trans hb⟩
    intro hfix
    exact hne ((bijOn_periodicPts f).injOn (mk_mem_periodicPts hn he.apply) hx hfix)
  have ex (b : InvariantColors f) := reverse_cycles hf (D b) (fun _ hx => hx.1) (hD b)
    (fun _ hx => hx.2.1)
  let G (b : InvariantColors f) : Orientations f := 
    ⟨(ex b).choose, (ex b).choose_spec.1, (ex b).choose_spec.2.1⟩
  have hg (b : InvariantColors f) (v : V) : (G b).val v ≠ f v ↔ D b v :=
    (ex b).choose_spec.2.2 v
  let C (b : InvariantColors f) : LoopColors (G b).val :=
    ⟨fun x => if f x = x then b.val x else false, fun x hx =>
      if_neg (mt (orientation_fixed_iff hf (G b).property.1 (G b).property.2.symm x).mp hx)⟩
  refine Equiv.ofBijective (fun b => ⟨G b, C b⟩) ⟨?_, ?_⟩
  · intro b b' he
    have heG : G b = G b' := congrArg Sigma.fst he
    have heC : (C b).val = (C b').val :=
      congrArg (fun q : Σ g : Orientations f, LoopColors g.val => q.2.val) he
    apply Subtype.ext
    funext x
    obtain ⟨n, hn⟩ := eventually_periodic f x
    rw [← invariantColors_iterate b x n, ← invariantColors_iterate b' x n]
    let y := f^[n] x
    change y ∈ periodicPts f at hn
    change b.val y = b'.val y
    by_cases hy : f y = y
    · simpa only [C, if_pos hy] using congrFun heC y
    · have hh : b.val y = true ↔ b'.val y = true := by
        rw [← show D b y ↔ b.val y = true by simp [D, hn, hy]]
        change D b y ↔ b'.val y = true
        rw [← hg, heG, hg]
        simp [D, hn, hy]
      exact Bool.eq_iff_iff.mpr hh
  · rintro ⟨g, c⟩
    have hg' : arcSet f = arcSet g.val := g.property.2.symm
    let P (v : V) : Prop := ∃ y ∈ orbitTag f v, g.val y ≠ f y ∨ (f y = y ∧ c.val y = true)
    let b : InvariantColors f := ⟨fun v => decide (P v), fun v => by simp [P, orbitTag_apply]⟩
    have hbp {v : V} (hv : v ∈ periodicPts f) :
        b.val v = true ↔ g.val v ≠ f v ∨ (f v = v ∧ c.val v = true) := by
      change decide (P v) = true ↔ _
      rw [decide_eq_true_eq]
      constructor
      · rintro ⟨y, hy, h | ⟨hyf, hc⟩⟩
        · exact Or.inl (disagreement_of_same_tag hf hg' h hv (by
            obtain ⟨_, n, rfl⟩ := mem_orbitTag.mp hy
            exact orbitTag_iterate _ _ _))
        · right
          have he : orbitTag f y = orbitTag f v := by
            obtain ⟨_, n, rfl⟩ := mem_orbitTag.mp hy
            exact orbitTag_iterate _ _ _
          have hv' : v ∈ orbitTag f y := he.symm ▸ mem_orbitTag.mpr ⟨hv, 0, rfl⟩
          have hvy : v = y := by simpa [orbitTag_fixed hyf] using hv'
          exact hvy.symm ▸ ⟨hyf, hc⟩
      · exact fun h => ⟨v, mem_orbitTag.mpr ⟨hv, 0, rfl⟩, h⟩
    have hGb : G b = g := by
      apply Subtype.ext
      apply orientation_ext hf (G b).property.2.symm hg'
      intro v
      rw [hg]
      constructor
      · rintro ⟨hv, hn, hb⟩
        exact ((hbp hv).mp hb).resolve_right fun h => hn h.1
      · intro hv
        have hvp := disagreement_periodic hf hg' hv
        exact ⟨hvp, disagreement_not_fixed hf hg' hv, (hbp hvp).mpr (Or.inl hv)⟩
    refine ⟨b, Sigma.ext hGb ?_⟩
    have hCg : (C b).val = c.val := by
      funext v
      by_cases hv : f v = v
      · have hvp := mk_mem_periodicPts Nat.one_pos (show IsPeriodicPt f 1 v from hv)
        have hn : ¬g.val v ≠ f v := fun he => disagreement_not_fixed hf hg' he hv
        have hn' : ¬g.val v ≠ v := by simpa only [hv] using hn
        have he := hbp hvp
        simp only [hn, hn', false_or, hv, true_and] at he
        exact (if_pos hv).trans (Bool.eq_iff_iff.mpr he)
      · exact (if_neg hv).trans (c.property v
          (mt (orientation_fixed_iff hf g.property.1 hg' v).mpr hv)).symm
    have aux (u v : Orientations f) (a : LoopColors u.val) (b : LoopColors v.val)
        (he : u = v) (hh : a.val = b.val) : HEq a b := by
      cases he
      exact heq_of_eq (Subtype.ext hh)
    exact aux _ _ _ _ hGb hCg

private def ChoosableGraph (V : Type*) [Fintype V] :=
  {S : Finset (Sym2 V) // S.card = Fintype.card V ∧
    ∃ c : Sym2 V → V, (∀ e ∈ S, c e ∈ e) ∧ Set.InjOn c (S : Set (Sym2 V))}

private def GraphColors (S : Finset (Sym2 V)) :=
  {b : V → Bool // ∀ x y, s(x,y) ∈ S → b x = b y}

private def OrientableMaps (V : Type*) :=
  {f : V → V // Injective (fun v => (s(v, f v) : Sym2 V))}

private def arcGraph (f : OrientableMaps V) : ChoosableGraph V :=
  ⟨arcSet f.val, arcSet_choice f.val f.property⟩

private theorem graphColors_iff {f : V → V} {b : V → Bool} :
    (∀ x y, s(x,y) ∈ arcSet f → b x = b y) ↔ ∀ x, b (f x) = b x := by
  constructor
  · intro h x
    exact (h x (f x) (mem_arcSet.mpr ⟨x, rfl⟩)).symm
  · intro h x y he
    obtain ⟨v, hv⟩ := mem_arcSet.mp he
    rcases Sym2.eq_iff.mp hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (h v).symm
    · exact h v

private noncomputable def graphColorFiberEquiv (S : ChoosableGraph V) :
    GraphColors S.val ≃
      (Σ g : {g : OrientableMaps V // arcGraph g = S}, LoopColors g.val.val) := by
  classical
  have hf0 := arcSet_surjective S.val S.property.1 S.property.2
  let f := hf0.choose
  have hf : NoTwoCycle f := hf0.choose_spec.1
  have he : arcSet f = S.val := hf0.choose_spec.2
  have e : GraphColors S.val ≃ InvariantColors f :=
    Equiv.subtypeEquivRight fun b => he ▸ graphColors_iff
  let h : Orientations f ≃ {g : OrientableMaps V // arcGraph g = S} :=
    { toFun := fun g =>
        ⟨⟨g.val, g.property.1⟩, Subtype.ext (g.property.2.trans he)⟩
      invFun := fun g =>
        ⟨g.val.val, g.val.property, (congrArg Subtype.val g.property).trans he.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans ((componentColorEquiv f hf).trans (Equiv.sigmaCongr h fun _ => Equiv.refl _))

private noncomputable def graphColorEquiv (V : Type*) [Fintype V] [DecidableEq V] :
    (Σ S : ChoosableGraph V, GraphColors S.val) ≃
      (Σ g : OrientableMaps V, LoopColors g.val) :=
  (Equiv.sigmaCongrRight graphColorFiberEquiv).trans
    ((Equiv.sigmaAssoc _).symm.trans
      (Equiv.sigmaCongr (Equiv.sigmaFiberEquiv arcGraph) fun _ => Equiv.refl _))

private theorem arcSet_subtype_image {p : V → Prop} [DecidablePred p] [Fintype (Subtype p)]
    {f : V → V} (h : ∀ v, p v → p (f v)) :
    (arcSet (fun v : Subtype p => ⟨f v.val, h v.val v.property⟩)).image (Sym2.map Subtype.val) =
      (univ.filter p).image (arc f) := by
  ext e
  simp only [mem_image, mem_arcSet, mem_filter, mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨v,rfl⟩, hv⟩
    exact ⟨v.val, v.property, hv⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨⟨x,hx⟩, rfl⟩, rfl⟩

private theorem injective_arc_subtype {p : V → Prop} {f : V → V} (hf : NoTwoCycle f)
    (h : ∀ v, p v → p (f v)) :
    NoTwoCycle (fun v : Subtype p => ⟨f v.val, h v.val v.property⟩) := by
  intro x y he
  exact Subtype.ext (hf (congrArg (Sym2.map Subtype.val) he))

private noncomputable def graphSplitEquiv (s : Finset V) :
    ChoosableGraph ↥s × ChoosableGraph {v : V // v ∉ s} ≃
      {S : ChoosableGraph V // ∀ x y, s(x,y) ∈ S.val → (x ∈ s ↔ y ∈ s)} := by
  classical
  let L := ↥s
  let R := {v : V // v ∉ s}
  let ℓ : Sym2 L → Sym2 V := Sym2.map Subtype.val
  let r : Sym2 R → Sym2 V := Sym2.map Subtype.val
  have hl : Injective ℓ := Sym2.map.injective Subtype.val_injective
  have hr : Injective r := Sym2.map.injective Subtype.val_injective
  have hd (e : Sym2 L) (d : Sym2 R) : ℓ e ≠ r d := by
    induction e using Sym2.ind with
    | h x y =>
      induction d using Sym2.ind with
      | h u v =>
        intro h
        rcases Sym2.eq_iff.mp h with ⟨h,_⟩ | ⟨h,_⟩
        · exact u.property (h ▸ x.property)
        · exact v.property (h ▸ x.property)
  have hc (A : ChoosableGraph L) (B : ChoosableGraph R) :
      ∃ f : V → V, NoTwoCycle f ∧ arcSet f = A.val.image ℓ ∪ B.val.image r ∧
        ∀ x, f x ∈ s ↔ x ∈ s := by
    obtain ⟨a, ha, hA⟩ := arcSet_surjective A.val A.property.1 A.property.2
    obtain ⟨b, hb, hB⟩ := arcSet_surjective B.val B.property.1 B.property.2
    let f : V → V := fun x => if h : x ∈ s then (a ⟨x,h⟩).val else (b ⟨x,h⟩).val
    have hf (x : V) : f x ∈ s ↔ x ∈ s := by
      by_cases hx : x ∈ s
      · simp [f, hx, (a ⟨x,hx⟩).property]
      · simp [f, hx, (b ⟨x,hx⟩).property]
    have hfa (x : L) : f x.val = (a x).val := dif_pos x.property
    have hfb (x : R) : f x.val = (b x).val := dif_neg x.property
    refine ⟨f, (noTwoCycle_iff f).mpr ?_, ?_, hf⟩
    · intro x hx
      by_cases hxs : x ∈ s
      · let y : L := ⟨x,hxs⟩
        have he : a (a y) = y := Subtype.ext (by rw [← hfa, ← hfa]; exact hx)
        exact (hfa y).trans (congrArg Subtype.val ((noTwoCycle_iff a).mp ha y he))
      · let y : R := ⟨x,hxs⟩
        have he : b (b y) = y := Subtype.ext (by rw [← hfb, ← hfb]; exact hx)
        exact (hfb y).trans (congrArg Subtype.val ((noTwoCycle_iff b).mp hb y he))
    · ext e
      simp only [mem_arcSet, mem_union, mem_image, ← hA, ← hB]
      constructor
      · rintro ⟨x,rfl⟩
        by_cases hx : x ∈ s
        · exact Or.inl ⟨arc a ⟨x,hx⟩, ⟨_,rfl⟩,
            Sym2.eq_iff.mpr (Or.inl ⟨rfl, (hfa ⟨x,hx⟩).symm⟩)⟩
        · exact Or.inr ⟨arc b ⟨x,hx⟩, ⟨_,rfl⟩,
            Sym2.eq_iff.mpr (Or.inl ⟨rfl, (hfb ⟨x,hx⟩).symm⟩)⟩
      · rintro (⟨_, ⟨x,rfl⟩, rfl⟩ | ⟨_, ⟨x,rfl⟩, rfl⟩)
        · exact ⟨x.val, Sym2.eq_iff.mpr (Or.inl ⟨rfl, hfa x⟩)⟩
        · exact ⟨x.val, Sym2.eq_iff.mpr (Or.inl ⟨rfl, hfb x⟩)⟩
  let put (A : ChoosableGraph L) (B : ChoosableGraph R) :
      {S : ChoosableGraph V // ∀ x y, s(x,y) ∈ S.val → (x ∈ s ↔ y ∈ s)} := by
    refine ⟨⟨A.val.image ℓ ∪ B.val.image r, ?_⟩, ?_⟩
    · rw [← (hc A B).choose_spec.2.1]
      exact arcSet_choice _ (hc A B).choose_spec.1
    · let f := (hc A B).choose
      have he := (hc A B).choose_spec.2.1
      have h := (hc A B).choose_spec.2.2
      intro x y hxy
      change _ ∈ A.val.image ℓ ∪ B.val.image r at hxy
      rw [← he] at hxy
      obtain ⟨v,hv⟩ := mem_arcSet.mp hxy
      rcases Sym2.eq_iff.mp hv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact (h v).symm
      · exact h v
  refine Equiv.ofBijective (fun p => put p.1 p.2) ⟨?_, ?_⟩
  · rintro ⟨A,B⟩ ⟨A',B'⟩ he
    have he' := congrArg (fun x => x.val.val) he
    change A.val.image ℓ ∪ B.val.image r = A'.val.image ℓ ∪ B'.val.image r at he'
    have hL (A : Finset (Sym2 L)) (B : Finset (Sym2 R)) (e : Sym2 L) :
        ℓ e ∈ A.image ℓ ∪ B.image r ↔ e ∈ A := by
      simp only [mem_union, mem_image]
      exact ⟨fun h => h.elim (fun ⟨x,hx,he⟩ => (hl he) ▸ hx)
        (fun ⟨x,_,he⟩ => (hd e x he.symm).elim), fun h => Or.inl ⟨e,h,rfl⟩⟩
    have hR (A : Finset (Sym2 L)) (B : Finset (Sym2 R)) (e : Sym2 R) :
        r e ∈ A.image ℓ ∪ B.image r ↔ e ∈ B := by
      simp only [mem_union, mem_image]
      exact ⟨fun h => h.elim (fun ⟨x,_,he⟩ => (hd x e he).elim)
        (fun ⟨x,hx,he⟩ => (hr he) ▸ hx), fun h => Or.inr ⟨e,h,rfl⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> ext e
    · rw [← hL A.val B.val e, he', hL]
    · rw [← hR A.val B.val e, he', hR]
  · rintro ⟨S,hS⟩
    obtain ⟨f,hf,he⟩ := arcSet_surjective S.val S.property.1 S.property.2
    have h (x : V) : x ∈ s ↔ f x ∈ s :=
      hS x (f x) (he ▸ mem_arcSet.mpr ⟨x,rfl⟩)
    let a : L → L := fun x => ⟨f x.val, (h x.val).mp x.property⟩
    let b : R → R := fun x => ⟨f x.val, (h x.val).not.mp x.property⟩
    refine ⟨⟨arcGraph ⟨a, injective_arc_subtype (p := fun x => x ∈ s) hf (fun x => (h x).mp)⟩,
      arcGraph ⟨b, injective_arc_subtype (p := fun x => x ∉ s) hf (fun x => (h x).not.mp)⟩⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (arcSet a).image ℓ ∪ (arcSet b).image r = S.val
    rw [arcSet_subtype_image (p := fun x => x ∈ s) (fun x => (h x).mp),
      arcSet_subtype_image (p := fun x => x ∉ s) (fun x => (h x).not.mp), ← he]
    ext e
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, mem_arcSet]
    exact ⟨fun h => h.elim (fun ⟨x,_,hx⟩ => ⟨x,hx⟩) (fun ⟨x,_,hx⟩ => ⟨x,hx⟩),
      fun ⟨x,hx⟩ => if hs : x ∈ s then Or.inl ⟨x,hs,hx⟩ else Or.inr ⟨x,hs,hx⟩⟩

private noncomputable def graphColorsSubsetEquiv (V : Type*) [Fintype V] [DecidableEq V] :
    (Σ S : ChoosableGraph V, GraphColors S.val) ≃
      (Σ s : Finset V, {S : ChoosableGraph V // ∀ x y, s(x,y) ∈ S.val → (x ∈ s ↔ y ∈ s)}) := by
  classical
  refine ⟨fun ⟨S,b⟩ => ⟨univ.filter (fun x => b.val x = true), ⟨S, fun x y h => by
    simp [b.property x y h]⟩⟩,
    fun ⟨s,S⟩ => ⟨S.val, ⟨fun x => decide (x ∈ s), fun x y h =>
      Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact S.property x y h)⟩⟩,
    ?_, ?_⟩
  · rintro ⟨S,b⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun x => by
      apply Bool.eq_iff_iff.mpr
      simp)))
  · rintro ⟨s,S⟩
    have h : (univ.filter fun x => decide (x ∈ s) = true) = s := by ext x; simp
    refine Sigma.ext h ?_
    have aux (t u : Finset V)
        (A : {S : ChoosableGraph V // ∀ x y, s(x,y) ∈ S.val → (x ∈ t ↔ y ∈ t)})
        (B : {S : ChoosableGraph V // ∀ x y, s(x,y) ∈ S.val → (x ∈ u ↔ y ∈ u)})
        (ht : t = u) (hh : A.val = B.val) : HEq A B := by
      subst u
      exact heq_of_eq (Subtype.ext hh)
    exact aux _ _ _ _ h rfl

end Orientation


end

section
open PowerSeries Finset

private theorem subst_coeff_congr {P Q : PowerSeries ℚ} (hP : constantCoeff P = 0)
    (hQ : constantCoeff Q = 0) (n : ℕ) (h : ∀ k ≤ n, coeff k P = coeff k Q)
    (F : PowerSeries ℚ) : coeff n (F.subst P) = coeff n (F.subst Q) := by
  have hp (m : ℕ) : ∀ k ≤ n, coeff k (P ^ m) = coeff k (Q ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro k hk
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      apply sum_congr rfl
      intro a ha
      have e := mem_antidiagonal.mp ha
      rw [ih _ (by omega), h _ (by omega)]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hP), coeff_subst' (HasSubst.of_constantCoeff_zero hQ)]
  exact finsum_congr fun m => congrArg (coeff m F • ·) (hp m n le_rfl)

private theorem tree_series_unique {P Q : PowerSeries ℚ} (hP : constantCoeff P = 0)
    (hQ : constantCoeff Q = 0)
    (hP' : P = X * (exp ℚ).subst P) (hQ' : Q = X * (exp ℚ).subst Q) : P = Q := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, hP, hQ]
    | succ n =>
      calc
        coeff (n + 1) P = coeff n ((exp ℚ).subst P) := by
          nth_rw 1 [hP']
          exact coeff_succ_X_mul _ _
        _ = coeff n ((exp ℚ).subst Q) :=
          subst_coeff_congr hP hQ n (fun k hk => ih k (by omega)) (exp ℚ)
        _ = coeff (n + 1) Q := by
          nth_rw 2 [hQ']
          exact (coeff_succ_X_mul _ _).symm

private theorem egf_unique {T P Q : PowerSeries ℚ} (hT : constantCoeff T = 0)
    (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1)
    (h : P ^ 2 * (1 - T) = Q ^ 2 * (1 - T)) : P = Q := by
  have hT' : 1 - T ≠ 0 := by
    intro hz
    have hc := congrArg constantCoeff hz
    simp [hT] at hc
  have hp : P ^ 2 = Q ^ 2 := mul_right_cancel₀ hT' h
  have hz : (P - Q) * (P + Q) = 0 := by
    calc
      _ = P ^ 2 - Q ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr hp
  rcases mul_eq_zero.mp hz with hz | hz
  · exact sub_eq_zero.mp hz
  · have hh := congrArg constantCoeff hz
    norm_num [hP, hQ] at hh


end

section
open Function

private def Forest (V : Type*) :=
  {f : V → V // ∀ x, ∃ n, f (f^[n] x) = f^[n] x}

private def Rooted (V : Type*) :=
  Σ r : V, {f : V → V // f r = r ∧ ∀ x, ∃ n, f^[n] x = r}

private theorem eventual_mem_transfer {V : Type*} {f g : V → V} {S : Set V}
    (h : ∀ x ∉ S, g x = f x) {x : V} {n : ℕ} (hn : f^[n] x ∈ S) :
    ∃ k, g^[k] x ∈ S := by
  induction n generalizing x with
  | zero => exact ⟨0, hn⟩
  | succ n ih =>
    by_cases hx : x ∈ S
    · exact ⟨0, hx⟩
    · obtain ⟨k, hk⟩ := ih (x := f x) (by simpa only [iterate_succ_apply] using hn)
      exact ⟨k+1, by simpa only [iterate_succ_apply, h x hx]⟩

private theorem periodic_of_eventually_mem {V : Type*} {f : V → V} {S : Set V}
    (hS : Set.MapsTo f S S) {x : V} (hx : x ∈ periodicPts f)
    {n : ℕ} (hn : f^[n] x ∈ S) : x ∈ S := by
  obtain ⟨m, hm, he⟩ := mem_periodicPts.mp hx
  have hbig : n ≤ m*n := by simpa using Nat.mul_le_mul_right n hm
  have hs := (hS.iterate (m*n-n)) hn
  rw [← iterate_add_apply, Nat.sub_add_cancel hbig, (he.mul_const n).isFixedPt.eq] at hs
  exact hs

private theorem forest_fixed_iff_periodic {V : Type*} (f : Forest V) (x : V) :
    f.val x = x ↔ x ∈ periodicPts f.val := by
  refine ⟨fun hx => mk_mem_periodicPts Nat.one_pos hx, fun hx => ?_⟩
  obtain ⟨n, hn⟩ := f.property x
  exact periodic_of_eventually_mem (S := fixedPoints f.val)
    (fun y hy => by change f.val (f.val y) = f.val y; exact congrArg f.val hy) hx hn

private theorem eventually_periodic_aux {V : Type*} [Finite V] (f : V → V) (x : V) :
    ∃ n, f^[n] x ∈ periodicPts f := by
  obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (β := V) (f^[·] x)
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm h.symm (by omega)
  refine ⟨i, mk_mem_periodicPts (n := j-i) (by omega) ?_⟩
  change f^[j-i] (f^[i] x) = f^[i] x
  rw [← iterate_add_apply, Nat.sub_add_cancel hij.le, h]

private noncomputable def cut {V : Type*} [Finite V] (f : V → V) : Forest V := by
  classical
  let g : V → V := fun x => if x ∈ periodicPts f then x else f x
  refine ⟨g, fun x => ?_⟩
  obtain ⟨n, hn⟩ := eventually_periodic_aux f x
  obtain ⟨k, hk⟩ := eventual_mem_transfer (g := g) (fun z hz => if_neg hz) hn
  exact ⟨k, if_pos hk⟩

private theorem cut_fixed {V : Type*} [Finite V] (f : V → V) (x : V) :
    (cut f).val x = x ↔ x ∈ periodicPts f := by
  classical
  by_cases hx : x ∈ periodicPts f
  · simp [cut, hx]
  · have he : f x ≠ x := fun h => hx (mk_mem_periodicPts Nat.one_pos h)
    simp [cut, hx, he]

private noncomputable def cutPermutation {V : Type*} [Finite V] (f : V → V) :
    Equiv.Perm (fixedPoints (cut f).val) := by
  let e : fixedPoints (cut f).val ≃ periodicPts f :=
    Equiv.subtypeEquivRight (cut_fixed f)
  let p : Equiv.Perm (periodicPts f) := (bijOn_periodicPts f).equiv _
  exact e.trans (p.trans e.symm)

private theorem cutPermutation_apply {V : Type*} [Finite V] (f : V → V)
    (x : fixedPoints (cut f).val) : (cutPermutation f x).val = f x.val := rfl

private noncomputable def graft {V : Type*} (f : Forest V)
    (p : Equiv.Perm (fixedPoints f.val)) (x : V) : V := by
  classical
  exact if h : f.val x = x then (p ⟨x, h⟩).val else f.val x

private theorem graft_fixed {V : Type*} (f : Forest V)
    (p : Equiv.Perm (fixedPoints f.val)) (x : fixedPoints f.val) :
    graft f p x.val = (p x).val := by
  classical
  simp [graft, x.property.eq]

private theorem graft_other {V : Type*} (f : Forest V)
    (p : Equiv.Perm (fixedPoints f.val)) {x : V} (hx : f.val x ≠ x) :
    graft f p x = f.val x := by
  classical
  simp [graft, hx]

private theorem graft_periodic {V : Type*} [Finite V] (f : Forest V)
    (p : Equiv.Perm (fixedPoints f.val)) (x : V) :
    x ∈ periodicPts (graft f p) ↔ f.val x = x := by
  have hm : Set.MapsTo (graft f p) (fixedPoints f.val) (fixedPoints f.val) := by
    intro v hv
    rw [graft_fixed f p ⟨v, hv⟩]
    exact (p ⟨v, hv⟩).property
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := f.property x
    obtain ⟨k, hk⟩ := eventual_mem_transfer (g := graft f p) (S := fixedPoints f.val)
      (fun v hv => graft_other f p hv) hn
    exact periodic_of_eventually_mem hm hx hk
  · intro hx
    obtain ⟨n, hn, hp⟩ := mem_periodicPts.mp (p.injective.mem_periodicPts ⟨x, hx⟩)
    have hs : Semiconj (Subtype.val : fixedPoints f.val → V) p (graft f p) :=
      fun v => (graft_fixed f p v).symm
    exact mk_mem_periodicPts hn (hp.map hs)

private noncomputable def mapForestEquiv (V : Type*) [Finite V] :
    (V → V) ≃ (Σ f : Forest V, Equiv.Perm (fixedPoints f.val)) := by
  classical
  refine ⟨fun f => ⟨cut f, cutPermutation f⟩, fun ⟨f,p⟩ => graft f p, ?_, ?_⟩
  · intro f
    funext x
    change graft (cut f) (cutPermutation f) x = f x
    by_cases hx : x ∈ periodicPts f
    · exact (graft_fixed (cut f) (cutPermutation f) ⟨x, (cut_fixed f x).mpr hx⟩).trans
        (cutPermutation_apply f _)
    · rw [graft_other _ _ (mt (cut_fixed f x).mp hx)]
      simp [cut, hx]
  · rintro ⟨f,p⟩
    have he : cut (graft f p) = f := by
      apply Subtype.ext
      funext x
      by_cases hx : f.val x = x
      · simp [cut, graft_periodic, hx]
      · simp [cut, graft_periodic, hx, graft_other f p hx]
    apply Sigma.ext he
    have hv : ∀ (q : Forest V) (u : Equiv.Perm (fixedPoints q.val)), q = f →
        (∀ x : fixedPoints q.val, (u x).val = graft f p x.val) → HEq u p := by
      intro q u hq h
      subst q
      apply heq_of_eq
      ext x
      exact (h x).trans (graft_fixed f p x)
    exact hv _ _ he (cutPermutation_apply _)

private theorem eventual_fixed_unique {V : Type*} {f : V → V} {v x y : V}
    (hx : IsFixedPt f x) (hy : IsFixedPt f y)
    (rx : ∃ m, f^[m] v = x) (ry : ∃ n, f^[n] v = y) : x = y := by
  obtain ⟨m, hm⟩ := rx
  obtain ⟨n, hn⟩ := ry
  have h₁ : f^[n+m] v = x := by rw [iterate_add_apply, hm]; exact hx.isPeriodicPt n
  have h₂ : f^[m+n] v = y := by rw [iterate_add_apply, hn]; exact hy.isPeriodicPt m
  rw [Nat.add_comm n m] at h₁
  exact h₁.symm.trans h₂

private noncomputable def forestRoot {V : Type*} (f : Forest V) (x : V) : fixedPoints f.val :=
  ⟨f.val^[(f.property x).choose] x, (f.property x).choose_spec⟩

private theorem forestRoot_spec {V : Type*} (f : Forest V) (x : V) :
    ∃ n, f.val^[n] x = (forestRoot f x).val :=
  ⟨(f.property x).choose, rfl⟩

private theorem forestRoot_unique {V : Type*} (f : Forest V) {v : V}
    (r : fixedPoints f.val) (h : ∃ n, f.val^[n] v = r.val) :
    forestRoot f v = r :=
  Subtype.ext (eventual_fixed_unique (forestRoot f v).property r.property (forestRoot_spec f v) h)

private theorem forestRoot_apply {V : Type*} (f : Forest V) (x : V) :
    forestRoot f (f.val x) = forestRoot f x := by
  obtain ⟨n, hn⟩ := forestRoot_spec f (f.val x)
  exact (forestRoot_unique f _ ⟨n+1, by rwa [iterate_succ_apply]⟩).symm

private theorem forestRoot_fixed {V : Type*} (f : Forest V) (x : fixedPoints f.val) :
    forestRoot f x.val = x := forestRoot_unique f x ⟨0, rfl⟩

private noncomputable def forestParts {V I : Type*} (f : Forest V)
    (e : fixedPoints f.val ≃ I) :
    Σ p : V → I, ∀ i, Rooted {v // p v = i} := by
  let p : V → I := fun v => e (forestRoot f v)
  refine ⟨p, fun i => ?_⟩
  let r : {v // p v = i} :=
    ⟨(e.symm i).val, by simp only [p, forestRoot_fixed, e.apply_symm_apply]⟩
  let F : {v // p v = i} → {v // p v = i} := fun v =>
    ⟨f.val v.val, by simpa only [p, forestRoot_apply] using v.property⟩
  refine ⟨r, ⟨F, Subtype.ext (e.symm i).property, fun x => ?_⟩⟩
  have h : forestRoot f x.val = e.symm i := e.injective (x.property.trans (e.apply_symm_apply i).symm)
  obtain ⟨n, hn⟩ := forestRoot_spec f x.val
  have hF (m : ℕ) : (F^[m] x).val = f.val^[m] x.val := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [iterate_succ_apply', F, ih]
  exact ⟨n, Subtype.ext ((hF n).trans (hn.trans (congrArg Subtype.val h)))⟩

private def joinPartsMap {V I : Type*} (p : V → I) (R : ∀ i, Rooted {v // p v = i})
    (x : V) : V :=
  ((R (p x)).2.val ⟨x, rfl⟩).val

private theorem joinPartsMap_on {V I : Type*} (p : V → I) (R : ∀ i, Rooted {v // p v = i})
    (i : I) (x : {v // p v = i}) : joinPartsMap p R x.val = ((R i).2.val x).val := by
  obtain ⟨x, rfl⟩ := x
  rfl

private theorem joinPartsMap_iterate {V I : Type*} (p : V → I)
    (R : ∀ i, Rooted {v // p v = i}) (i : I) (x : {v // p v = i}) (n : ℕ) :
    (joinPartsMap p R)^[n] x.val = ((R i).2.val^[n] x).val := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, joinPartsMap_on]

private theorem joinPartsMap_fixed_iff {V I : Type*} (p : V → I)
    (R : ∀ i, Rooted {v // p v = i}) (i : I) (x : {v // p v = i}) :
    joinPartsMap p R x.val = x.val ↔ x = (R i).1 := by
  rw [joinPartsMap_on, Subtype.val_inj]
  refine ⟨fun h => ?_, fun h => h ▸ (R i).2.property.1⟩
  exact eventual_fixed_unique h (R i).2.property.1 ⟨0, rfl⟩ ((R i).2.property.2 x)

private def joinPartsForest {V I : Type*} (p : V → I) (R : ∀ i, Rooted {v // p v = i}) :
    Forest V := ⟨joinPartsMap p R, fun x => by
      obtain ⟨n, hn⟩ := (R (p x)).2.property.2 ⟨x, rfl⟩
      refine ⟨n, ?_⟩
      rw [show (joinPartsMap p R)^[n] x = _ from joinPartsMap_iterate p R (p x) ⟨x, rfl⟩ n, hn]
      exact (joinPartsMap_fixed_iff p R _ _).mpr rfl⟩

private def joinPartsRoots {V I : Type*} (p : V → I) (R : ∀ i, Rooted {v // p v = i}) :
    fixedPoints (joinPartsForest p R).val ≃ I :=
  ⟨fun x => p x.val,
    fun i => ⟨(R i).1.val, (joinPartsMap_fixed_iff p R i _).mpr rfl⟩,
    fun x => Subtype.ext (congrArg (fun v : {v // p v = p x.val} => v.val)
      ((joinPartsMap_fixed_iff p R (p x.val) ⟨x.val, rfl⟩).mp x.property).symm),
    fun i => (R i).1.property⟩

private noncomputable def forestPartsEquiv (V I : Type*) :
    (Σ f : Forest V, fixedPoints f.val ≃ I) ≃
      (Σ p : V → I, ∀ i, Rooted {v // p v = i}) := by
  refine
    { toFun := fun q => forestParts q.1 q.2
      invFun := fun q => ⟨joinPartsForest q.1 q.2, joinPartsRoots q.1 q.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨f,e⟩
    have h : joinPartsForest (forestParts f e).1 (forestParts f e).2 = f :=
      Subtype.ext (funext fun _ => rfl)
    refine Sigma.ext h ?_
    have aux (g : Forest V) (d : fixedPoints g.val ≃ I) (hg : g = f)
        (hd : ∀ v, d v = e (forestRoot f v.val)) : HEq d e := by
      subst g
      exact heq_of_eq (Equiv.ext fun v => (hd v).trans (congrArg e (forestRoot_fixed f v)))
    exact aux _ _ h (fun _ => rfl)
  · rintro ⟨p,R⟩
    let f := joinPartsForest p R
    let e := joinPartsRoots p R
    have h (v : V) : e (forestRoot f v) = p v := by
      have hfix : f.val (R (p v)).1.val = (R (p v)).1.val :=
        (joinPartsMap_fixed_iff p R (p v) _).mpr rfl
      obtain ⟨n, hn⟩ := (R (p v)).2.property.2 ⟨v,rfl⟩
      rw [forestRoot_unique f ⟨_, hfix⟩ ⟨n,
        (joinPartsMap_iterate p R (p v) ⟨v,rfl⟩ n).trans (congrArg Subtype.val hn)⟩]
      exact (R (p v)).1.property
    refine Sigma.ext (funext h) ?_
    have aux (g : V → I) (S : ∀ i, Rooted {v // g v = i}) (hg : g = p)
        (hs : ∀ i, (S i).1.val = (R i).1.val)
        (hr : ∀ i (x : {v // g v = i}), ((S i).2.val x).val = joinPartsMap p R x.val) :
        HEq S R := by
      subst g
      apply heq_of_eq
      funext i
      have hi : (S i).1 = (R i).1 := Subtype.ext (hs i)
      refine Sigma.ext hi ?_
      have HH : ∀ (r s : {v // p v = i})
          (A : {f : {v // p v = i} → {v // p v = i} // f r = r ∧ ∀ x, ∃ n, f^[n] x = r})
          (B : {f : {v // p v = i} → {v // p v = i} // f s = s ∧ ∀ x, ∃ n, f^[n] x = s}),
          r = s → A.val = B.val → HEq A B := by
        rintro r s A B rfl hAB
        exact heq_of_eq (Subtype.ext hAB)
      exact HH _ _ _ _ hi (funext fun x =>
        Subtype.ext ((hr i x).trans (joinPartsMap_on p R i x)))
    exact aux _ _ (funext h) (fun _ => rfl) (fun _ _ => rfl)

private def RootedAt {V : Type*} (r : V) :=
  {f : V → V // f r = r ∧ ∀ x, ∃ n, f^[n] x = r}

private noncomputable def rootedAtRelabel {V W : Type*} (e : V ≃ W) (r : V) :
    RootedAt r ≃ RootedAt (e r) := by
  let E := Equiv.arrowCongr e e
  have hs (f : V → V) : Semiconj e f (E f) :=
    fun x => by simp [E]
  refine Equiv.subtypeEquiv E fun f => ?_
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨(hs f r).symm.trans (congrArg e hr), fun y => ?_⟩
    obtain ⟨n, hn⟩ := h (e.symm y)
    exact ⟨n, by rw [← e.apply_symm_apply y, ← (hs f).iterate_right n (e.symm y), hn]⟩
  · rintro ⟨hr, h⟩
    refine ⟨e.injective ((hs f r).trans hr), fun x => ?_⟩
    obtain ⟨n, hn⟩ := h (e x)
    exact ⟨n, e.injective (((hs f).iterate_right n x).trans hn)⟩

private noncomputable def rootedRelabel {V W : Type*} (e : V ≃ W) : Rooted V ≃ Rooted W :=
  Equiv.sigmaCongr e (rootedAtRelabel e)

private def removeRootMap {V : Type*} (f : Option V → Option V) (x : V) : V :=
  (f (some x)).getD x

private noncomputable def addRootMap {V : Type*} (f : V → V) : Option V → Option V := by
  classical
  exact fun | none => none | some x => if f x = x then none else some (f x)

private theorem removeRoot_forest {V : Type*} (f : RootedAt (none : Option V)) :
    ∀ x, ∃ n, removeRootMap f.val ((removeRootMap f.val)^[n] x) = (removeRootMap f.val)^[n] x := by
  have h : ∀ (n : ℕ) (x : V), f.val^[n] (some x) = none →
      ∃ m, removeRootMap f.val ((removeRootMap f.val)^[m] x) = (removeRootMap f.val)^[m] x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [iterate_succ_apply] at hx
      cases hfx : f.val (some x) with
      | none =>
        exact ⟨0, by simp [removeRootMap,hfx]⟩
      | some y =>
        obtain ⟨m, hm⟩ := ih y (hfx ▸ hx)
        exact ⟨m+1, by simpa only [iterate_succ_apply, show removeRootMap f.val x = y by simp [removeRootMap,hfx]]⟩
  intro x
  obtain ⟨n,hn⟩ := f.property.2 (some x)
  exact h n x hn

private theorem addRoot_reaches {V : Type*} (f : Forest V) :
    ∀ x, ∃ n, (addRootMap f.val)^[n] x = none := by
  classical
  have h : ∀ (n : ℕ) (x : V), f.val (f.val^[n] x) = f.val^[n] x →
      ∃ m, (addRootMap f.val)^[m] (some x) = none := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact ⟨1, by change addRootMap f.val (some x) = none; simp [addRootMap, show f.val x = x from by simpa using hx]⟩
    | succ n ih =>
      intro x hx
      by_cases he : f.val x = x
      · exact ⟨1, by change addRootMap f.val (some x) = none; simp [addRootMap, he]⟩
      · obtain ⟨m, hm⟩ := ih (f.val x) (by simpa only [iterate_succ_apply] using hx)
        exact ⟨m+1, by simpa only [iterate_succ_apply, addRootMap, if_neg he]⟩
  rintro (_ | x)
  · exact ⟨0,rfl⟩
  · obtain ⟨n,hn⟩ := f.property x
    exact h n x hn

private noncomputable def rootForestEquiv (V : Type*) :
    RootedAt (none : Option V) ≃ Forest V := by
  classical
  refine ⟨fun f => ⟨removeRootMap f.val, removeRoot_forest f⟩,
    fun f => ⟨addRootMap f.val, rfl, addRoot_reaches f⟩, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    funext x
    cases x with
    | none => exact f.property.1.symm
    | some x =>
      change addRootMap (removeRootMap f.val) (some x) = f.val (some x)
      cases hx : f.val (some x) with
      | none => simp [addRootMap, removeRootMap,hx]
      | some y =>
        have hne : y ≠ x := by
          rintro rfl
          obtain ⟨n, hn⟩ := f.property.2 (some y)
          have he : IsPeriodicPt f.val n (some y) := IsFixedPt.isPeriodicPt hx n
          exact Option.some_ne_none _ (he.symm.trans hn)
        simp [addRootMap, removeRootMap,hx,hne]
  · intro f
    apply Subtype.ext
    funext x
    change removeRootMap (addRootMap f.val) x = f.val x
    by_cases hx : f.val x = x <;> simp [removeRootMap, addRootMap, hx]

private noncomputable def rootedCount (n : ℕ) : ℕ := Nat.card (Rooted (Fin n))

private noncomputable def forestCount (n : ℕ) : ℕ := Nat.card (Forest (Fin n))

private theorem rootedCount_zero : rootedCount 0 = 0 := by
  letI : IsEmpty (Rooted (Fin 0)) := ⟨fun f => f.1.elim0⟩
  exact Nat.card_of_isEmpty

private theorem rootedCount_succ (n : ℕ) : rootedCount (n+1) = (n+1) * forestCount n := by
  classical
  unfold rootedCount Rooted
  change Nat.card (Σ r : Fin (n+1), RootedAt r) = _
  letI (r : Fin (n+1)) : Finite (RootedAt r) := by unfold RootedAt; infer_instance
  rw [Nat.card_sigma]
  have h (r : Fin (n+1)) : Nat.card (RootedAt r) = forestCount n :=
    Nat.card_congr ((rootedAtRelabel (finSuccEquiv' r) r).trans
      ((by rw [finSuccEquiv'_at] : RootedAt ((finSuccEquiv' r) r) ≃ RootedAt (none : Option (Fin n))).trans
        (rootForestEquiv (Fin n))))
  simp [h]


end

section
open Finset PowerSeries

private noncomputable def egf (a : ℕ → ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / n.factorial

private theorem coeff_egf (a : ℕ → ℕ) (n : ℕ) :
    coeff n (egf a) = (a n : ℚ) / n.factorial := coeff_mk _ _

private theorem egf_product (a b : ℕ → ℕ) :
    egf (fun n => ∑ s : Finset (Fin n), a s.card * b (n - s.card)) = egf a * egf b := by
  classical
  ext n
  rw [coeff_egf, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (egf a) * coeff j (egf b))]
  have hs := sum_fiberwise_of_maps_to (s := (univ : Finset (Finset (Fin n))))
    (t := range (n+1)) (g := Finset.card)
    (fun s _ => mem_range.mpr (by simpa using Nat.lt_succ_of_le (card_le_univ s)))
    (fun s => a s.card * b (n - s.card))
  rw [← hs, Nat.cast_sum, sum_div]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using mem_range.mp hk
  have hfilter : ((univ : Finset (Finset (Fin n))).filter fun s => s.card = k) =
      (univ : Finset (Fin n)).powersetCard k := by
    ext s
    simp
  simp only [coeff_egf]
  rw [hfilter, sum_congr rfl (g := fun _ => a k * b (n-k)) (fun s hs => by
    rw [(mem_powersetCard.mp hs).2])]
  rw [sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_mul]
  have h : (n.choose k : ℚ) * k.factorial * (n-k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
  have hn (i : ℕ) : (i.factorial : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination a k * b (n-k) * h

private theorem natCard_finset_compl {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V) :
    Nat.card {v : V // v ∉ s} = Fintype.card V - s.card := by
  classical
  let e : {v : V // v ∉ s} ≃ ↥sᶜ := Equiv.subtypeEquivRight fun x => mem_compl.symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, card_compl]

private noncomputable def putAssign {V I : Type*} (s : Finset V)
    (p : {v : V // v ∉ s} → I) (v : V) : Option I := by
  classical
  exact if h : v ∈ s then none else some (p ⟨v,h⟩)

private theorem putAssign_none {V I : Type*} (s : Finset V)
    (p : {v : V // v ∉ s} → I) (v : V) :
    putAssign s p v = none ↔ v ∈ s := by
  classical
  by_cases hv : v ∈ s <;> simp [putAssign, hv]

private noncomputable def putAssign_some {V I : Type*} (s : Finset V)
    (p : {v : V // v ∉ s} → I) (i : I) :
    {v // putAssign s p v = some i} ≃ {v : {v : V // v ∉ s} // p v = i} := by
  classical
  refine Equiv.ofBijective (fun v => ?_) ⟨?_, ?_⟩
  · have hv : v.val ∉ s := fun h => by simpa [putAssign, h] using v.property
    exact ⟨⟨v.val, hv⟩, by simpa [putAssign, hv] using v.property⟩
  · intro a b he
    exact Subtype.ext (congrArg (fun x => x.val.val) he)
  · intro v
    refine ⟨⟨v.val.val, ?_⟩, rfl⟩
    simp [putAssign, v.val.property, v.property]

private noncomputable def optionAssignEquiv (V I : Type*) [Fintype V] :
    (Σ s : Finset V, {v : V // v ∉ s} → I) ≃ (V → Option I) := by
  classical
  refine Equiv.ofBijective (fun q => putAssign q.1 q.2) ⟨?_, ?_⟩
  · rintro ⟨s,p⟩ ⟨t,q⟩ h
    change putAssign s p = putAssign t q at h
    have ht : s = t := by
      ext v
      rw [← putAssign_none s p, ← putAssign_none t q, congrFun h v]
    subst t
    apply congrArg (Sigma.mk s)
    funext v
    have hh := congrFun h v.val
    simpa only [putAssign, dif_neg v.property, Option.some.injEq] using hh
  · intro h
    let s := univ.filter (fun v => h v = none)
    have hs (v : V) : v ∈ s ↔ h v = none := by simp [s]
    let q : {v : V // v ∉ s} → I := fun v => (h v.val).get
      (Option.isSome_iff_ne_none.mpr (mt (hs v.val).mpr v.property))
    refine ⟨⟨s,q⟩, funext fun v => ?_⟩
    change putAssign s q v = h v
    by_cases hv : v ∈ s
    · rw [(hs v).mp hv, (putAssign_none s q v).mpr hv]
    · simp [putAssign, hv, q]

private def Assign (a : ℕ → ℕ) (V I : Type*) :=
  Σ p : V → I, ∀ i, Fin (a (Nat.card {v // p v = i}))

private noncomputable def assignIndexEquiv (a : ℕ → ℕ) {V I J : Type*} (e : I ≃ J) :
    Assign a V I ≃ Assign a V J := by
  let h : (V → I) ≃ (V → J) := Equiv.arrowCongr (Equiv.refl V) e
  refine Equiv.sigmaCongr h fun p => Equiv.piCongr e fun i => finCongr ?_
  congr 1
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun x => e.injective.eq_iff.symm

private noncomputable def assignVertexEquiv (a : ℕ → ℕ) {V W I : Type*} (e : V ≃ W) :
    Assign a V I ≃ Assign a W I := by
  let h : (V → I) ≃ (W → I) := Equiv.arrowCongr e (Equiv.refl I)
  refine Equiv.sigmaCongr h fun p => Equiv.piCongrRight fun i => finCongr ?_
  congr 1
  exact Nat.card_congr (Equiv.subtypeEquiv e (fun x => by simp [h]))

private noncomputable def assignSuccEquiv (a : ℕ → ℕ) (V : Type*) [Fintype V] (k : ℕ) :
    Assign a V (Fin (k+1)) ≃
    (Σ s : Finset V, Fin (a s.card) × Assign a {v : V // v ∉ s} (Fin k)) := by
  classical
  refine (assignIndexEquiv a (finSuccEquiv k)).trans ?_
  refine (Equiv.sigmaCongrLeft (optionAssignEquiv V (Fin k))).symm.trans ?_
  change (Σ q : Σ s : Finset V, {v : V // v ∉ s} → Fin k,
    ∀ i : Option (Fin k), Fin (a (Nat.card {v // putAssign q.1 q.2 v = i}))) ≃ _
  refine (Equiv.sigmaAssoc (fun s p => ∀ i : Option (Fin k),
    Fin (a (Nat.card {v // putAssign s p v = i})))).trans (Equiv.sigmaCongrRight fun s => ?_)
  let D (p : {v : V // v ∉ s} → Fin k) := ∀ i : Fin k, Fin (a (Nat.card {v // p v = i}))
  have e (p : {v : V // v ∉ s} → Fin k) :
      (∀ i : Option (Fin k), Fin (a (Nat.card {v // putAssign s p v = i}))) ≃
        Fin (a s.card) × D p := by
    refine Equiv.piOptionEquivProd.trans (Equiv.prodCongr (finCongr ?_) (Equiv.piCongrRight fun i => finCongr ?_))
    · congr 1
      rw [Nat.card_congr (Equiv.subtypeEquivRight (putAssign_none s p)), Nat.card_eq_fintype_card,
        Fintype.card_coe]
    · congr 1
      exact Nat.card_congr (putAssign_some s p i)
  exact (Equiv.sigmaCongrRight e).trans
    ⟨fun q => ⟨q.2.1, ⟨q.1,q.2.2⟩⟩, fun q => ⟨q.2.1, q.1,q.2.2⟩,
      by rintro ⟨p,x,d⟩; rfl, by rintro ⟨x,p,d⟩; rfl⟩

private noncomputable def assignCount (a : ℕ → ℕ) (k n : ℕ) : ℕ :=
  Nat.card (Assign a (Fin n) (Fin k))

private theorem assignCount_succ (a : ℕ → ℕ) (k n : ℕ) :
    assignCount a (k+1) n = ∑ s : Finset (Fin n), a s.card * assignCount a k (n - s.card) := by
  classical
  letI (s : Finset (Fin n)) : Finite (Fin (a s.card) × Assign a {v // v ∉ s} (Fin k)) := by
    unfold Assign
    infer_instance
  unfold assignCount
  rw [Nat.card_congr (assignSuccEquiv a (Fin n) k), Nat.card_sigma]
  apply sum_congr rfl
  intro s hs
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Fin (a s.card)), Fintype.card_fin]
  congr 1
  exact Nat.card_congr (assignVertexEquiv a
    ((Finite.equivFin _).trans (finCongr (by simpa only [Fintype.card_fin] using natCard_finset_compl s))))

private theorem assignCount_zero (a : ℕ → ℕ) (n : ℕ) :
    assignCount a 0 n = if n = 0 then 1 else 0 := by
  unfold assignCount Assign
  rw [Nat.card_sigma]
  cases n with
  | zero =>
    letI : Unique (Fin 0 → Fin 0) := ⟨⟨Fin.elim0⟩, fun f => funext (fun v => Fin.elim0 v)⟩
    simp [Nat.card_pi]
  | succ n =>
    letI : IsEmpty (Fin (n+1) → Fin 0) := ⟨fun f => Fin.elim0 (f 0)⟩
    simp

private theorem egf_assign (a : ℕ → ℕ) (k : ℕ) :
    egf (assignCount a k) = egf a ^ k := by
  induction k with
  | zero =>
    ext n
    rw [coeff_egf, assignCount_zero, pow_zero]
    cases n <;> simp
  | succ k ih =>
    rw [show assignCount a (k+1) = _ from funext (assignCount_succ a k),
      egf_product, ih, pow_succ']


end
section ForestSeries

open Finset Function PowerSeries

local instance {V : Type*} [Finite V] : Finite (Forest V) := by
  unfold Forest
  infer_instance

local instance {V : Type*} [Finite V] : Finite (Rooted V) := by
  unfold Rooted
  infer_instance

private def ForestWith (V : Type*) (k : ℕ) :=
  {f : Forest V // Nat.card (fixedPoints f.val) = k}

local instance {V : Type*} [Finite V] {k : ℕ} : Finite (ForestWith V k) := by
  unfold ForestWith
  infer_instance

private noncomputable def finEquivOfCard {V : Type*} [Finite V] {k : ℕ}
    (h : Nat.card V = k) : V ≃ Fin k := by
  letI := Fintype.ofFinite V
  exact (Finite.equivFin V).trans (finCongr (by simpa [Nat.card_eq_fintype_card] using h))

private theorem forestWith_card (n k : ℕ) :
    Nat.card (ForestWith (Fin n) k) * k.factorial = assignCount rootedCount k n := by
  classical
  let V := Fin n
  letI := Fintype.ofFinite (ForestWith V k)
  let e₁ : (Σ f : ForestWith V k, fixedPoints f.val.val ≃ Fin k) ≃
      (Σ f : Forest V, fixedPoints f.val ≃ Fin k) :=
    ⟨fun q => ⟨q.1.val, q.2⟩,
      fun q => ⟨⟨q.1, (Nat.card_congr q.2).trans (by simp)⟩, q.2⟩,
      by rintro ⟨⟨f,h⟩,e⟩; rfl, by rintro ⟨f,e⟩; rfl⟩
  let e₂ := forestPartsEquiv V (Fin k)
  let e₃ : (Σ p : V → Fin k, ∀ i, Rooted {v // p v = i}) ≃ Assign rootedCount V (Fin k) :=
    Equiv.sigmaCongrRight fun p => Equiv.piCongrRight fun i =>
      (rootedRelabel (finEquivOfCard rfl)).trans (finEquivOfCard rfl)
  have hc (f : ForestWith V k) : Nat.card (fixedPoints f.val.val ≃ Fin k) = k.factorial := by
    rw [Nat.card_congr (Equiv.equivCongr (finEquivOfCard f.property) (Equiv.refl (Fin k))),
      Nat.card_perm]
    simp
  have h := Nat.card_congr (e₁.trans (e₂.trans e₃))
  rw [Nat.card_sigma, sum_congr rfl (fun f _ => hc f), sum_const, nsmul_eq_mul,
    card_univ, ← Nat.card_eq_fintype_card] at h
  exact h

private theorem egf_one : egf (fun _ => 1) = exp ℚ := by
  ext n
  simp [coeff_egf, coeff_exp]

private theorem tree_const : constantCoeff (egf rootedCount) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf, rootedCount_zero]
  simp

private def DecoratedForest (B : Type → Type) (V : Type) :=
  Σ f : Forest V, B (fixedPoints f.val)

private theorem decoratedForest_card (B : Type → Type)
    (hB : ∀ {α β : Type}, α ≃ β → B α ≃ B β)
    (hFin : ∀ (α : Type) [Finite α], Finite (B α)) (n : ℕ) :
    Nat.card (DecoratedForest B (Fin n)) =
      ∑ k ∈ range (n+1), Nat.card (ForestWith (Fin n) k) * Nat.card (B (Fin k)) := by
  classical
  let rootCount (f : Forest (Fin n)) : Fin (n+1) :=
    ⟨Nat.card (fixedPoints f.val), Nat.lt_succ_of_le (by
      calc
        _ ≤ Nat.card (Fin n) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = n := by simp)⟩
  let e (k : Fin (n+1)) : {f // rootCount f = k} ≃ ForestWith (Fin n) k :=
    Equiv.subtypeEquivRight fun f => ⟨congrArg Fin.val, fun h => Fin.ext (show (rootCount f).val = k.val from h)⟩
  let er : (Σ k : Fin (n+1), ForestWith (Fin n) k) ≃ Forest (Fin n) :=
    (Equiv.sigmaCongrRight fun k => (e k).symm).trans (Equiv.sigmaFiberEquiv rootCount)
  letI (k : Fin (n+1)) : Finite (ForestWith (Fin n) k × B (Fin k)) :=
    letI := hFin (Fin k)
    inferInstance
  let lift (k : Fin (n+1)) : (ForestWith (Fin n) k × B (Fin k)) ≃
      (Σ f : ForestWith (Fin n) k, B (fixedPoints f.val.val)) :=
    ⟨fun q => ⟨q.1, (hB (finEquivOfCard q.1.property)).symm q.2⟩,
      fun q => ⟨q.1, hB (finEquivOfCard q.1.property) q.2⟩,
      by rintro ⟨f,b⟩; simp, by rintro ⟨f,b⟩; simp⟩
  let ef : (Σ k : Fin (n+1), ForestWith (Fin n) k × B (Fin k)) ≃ DecoratedForest B (Fin n) :=
    (Equiv.sigmaCongrRight lift).trans
      ((Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongr er fun _ => Equiv.refl _))
  rw [← Nat.card_congr ef, Nat.card_sigma]
  simp only [Nat.card_prod]
  exact Fin.sum_univ_eq_sum_range (fun k => Nat.card (ForestWith (Fin n) k) * Nat.card (B (Fin k))) (n+1)

private theorem egf_decoration (B : Type → Type)
    (hB : ∀ {α β : Type}, α ≃ β → B α ≃ B β)
    (hFin : ∀ (α : Type) [Finite α], Finite (B α)) :
    egf (fun n => Nat.card (DecoratedForest B (Fin n))) =
      (egf fun k => Nat.card (B (Fin k))).subst (egf rootedCount) := by
  ext n
  rw [coeff_egf, decoratedForest_card B hB hFin, Nat.cast_sum, sum_div,
    coeff_subst' (HasSubst.of_constantCoeff_zero tree_const)]
  rw [finsum_eq_sum_of_support_subset (s := range (n+1))]
  · apply sum_congr rfl
    intro k hk
    rw [← egf_assign, coeff_egf, coeff_egf, ← forestWith_card, Nat.cast_mul, Nat.cast_mul]
    simp only [smul_eq_mul]
    have h : (k.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    <;> ring
  · intro k hk
    by_contra hkn
    have hn : n < k := by simpa using hkn
    have hz : coeff n (egf rootedCount ^ k) = 0 :=
      coeff_of_lt_order _ ((WithTop.coe_lt_coe.mpr hn).trans_le
        (le_order_pow_of_constantCoeff_eq_zero k tree_const))
    exact hk (by simp [hz])

private theorem tree_series_eq :
    egf rootedCount = X * (exp ℚ).subst (egf rootedCount) := by
  have h := egf_decoration (fun _ => Unit) (fun _ => Equiv.refl _) (fun _ => inferInstance)
  have hf (n : ℕ) : Nat.card (DecoratedForest (fun _ => Unit) (Fin n)) = forestCount n :=
    Nat.card_congr (Equiv.sigmaUnique (Forest (Fin n)) (fun _ => Unit))
  simp only [hf, Nat.card_unique, egf_one] at h
  rw [← h]
  ext n
  cases n with
  | zero =>
    simp [coeff_zero_eq_constantCoeff_apply, tree_const]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_egf, coeff_egf, rootedCount_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_mul]
    have hn : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp

end ForestSeries

section ColoredGraphCount

open Finset Function PowerSeries

private theorem arcSet_relabel {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) (f : V → V) :
    (arcSet f).image (Sym2.map e) = arcSet (e ∘ f ∘ e.symm) := by
  ext d
  simp only [mem_image, mem_arcSet]
  constructor
  · rintro ⟨_, ⟨v,rfl⟩, h⟩
    exact ⟨e v, by simpa [arc] using h⟩
  · rintro ⟨w,rfl⟩
    exact ⟨arc f (e.symm w), ⟨_,rfl⟩, by simp [arc]⟩

private theorem noTwoCycle_relabel {V W : Type*} (e : V ≃ W) (f : V → V) :
    NoTwoCycle f ↔ NoTwoCycle (e ∘ f ∘ e.symm) := by
  rw [noTwoCycle_iff, noTwoCycle_iff]
  constructor
  · intro h w hw
    have he : f (f (e.symm w)) = e.symm w := by
      simpa only [comp_apply, Equiv.symm_apply_apply] using congrArg e.symm hw
    change e (f (e.symm w)) = w
    rw [h _ he, Equiv.apply_symm_apply]
  · intro h v hv
    have he : (e ∘ f ∘ e.symm) ((e ∘ f ∘ e.symm) (e v)) = e v := by
      simp [hv]
    exact e.injective (by simpa using h (e v) he)

private noncomputable def graphRelabel {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) : ChoosableGraph V ≃ ChoosableGraph W := by
  classical
  let E : Sym2 V ≃ Sym2 W :=
    ⟨Sym2.map e, Sym2.map e.symm, by intro x; induction x using Sym2.ind with | h a b => simp,
      by intro x; induction x using Sym2.ind with | h a b => simp⟩
  have hi (S : Finset (Sym2 V)) : E.finsetCongr S = S.image (Sym2.map e) := by
    exact Finset.map_eq_image _ _
  have hj (S : Finset (Sym2 W)) : E.finsetCongr.symm S = S.image (Sym2.map e.symm) := by
    exact Finset.map_eq_image _ _
  have aux {U Z : Type} [Fintype U] [Fintype Z] [DecidableEq U] [DecidableEq Z]
      (E : U ≃ Z) (S : ChoosableGraph U) :
      ∃ Q : ChoosableGraph Z, Q.val = S.val.image (Sym2.map E) := by
    obtain ⟨f,hf,hS⟩ := arcSet_surjective S.val S.property.1 S.property.2
    refine ⟨⟨_, arcSet_choice _ ((noTwoCycle_relabel E f).mp hf)⟩, ?_⟩
    rw [← hS, arcSet_relabel]
  refine Equiv.subtypeEquiv E.finsetCongr fun S => ?_
  constructor
  · intro h
    obtain ⟨Q,hQ⟩ := aux e (⟨S,h⟩ : ChoosableGraph V)
    rw [hi, ← hQ]
    exact Q.property
  · intro h
    obtain ⟨Q,hQ⟩ := aux e.symm (⟨E.finsetCongr S,h⟩ : ChoosableGraph W)
    rw [← hj, Equiv.symm_apply_apply] at hQ
    rw [← hQ]
    exact Q.property

private theorem choosable_card (n : ℕ) : choosable n = Nat.card (ChoosableGraph (Fin n)) := by
  rw [choosable, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp [Fintype.card_fin])

private noncomputable def coloredMapCount (n : ℕ) :=
  Nat.card (Σ f : OrientableMaps (Fin n), LoopColors f.val)

private theorem coloredGraph_card (n : ℕ) :
    coloredMapCount n = ∑ s : Finset (Fin n), choosable s.card * choosable (n-s.card) := by
  classical
  let e := (graphColorEquiv (Fin n)).symm.trans
    ((graphColorsSubsetEquiv (Fin n)).trans
      (Equiv.sigmaCongrRight fun s => (graphSplitEquiv s).symm))
  letI (s : Finset (Fin n)) : Finite (ChoosableGraph ↥s × ChoosableGraph {v : Fin n // v ∉ s}) := by
    unfold ChoosableGraph
    infer_instance
  rw [coloredMapCount, Nat.card_congr e, Nat.card_sigma]
  apply sum_congr rfl
  intro s hs
  rw [Nat.card_prod, choosable_card, choosable_card]
  congr 1
  · exact Nat.card_congr (graphRelabel (finEquivOfCard (by simp)))
  · exact Nat.card_congr (graphRelabel (finEquivOfCard (by simpa using natCard_finset_compl s)))

private theorem coloredGraph_egf :
    egf coloredMapCount = egf choosable ^ 2 := by
  rw [show coloredMapCount = _ from funext coloredGraph_card, egf_product, pow_two]

end ColoredGraphCount

section GraftColors

open Function PowerSeries

private theorem graft_noTwoCycle {V : Type*} [Finite V] (f : Forest V)
    (p : Equiv.Perm (fixedPoints f.val)) : NoTwoCycle (graft f p) ↔ NoTwoCycle p := by
  rw [noTwoCycle_iff, noTwoCycle_iff]
  constructor
  · intro h r hr
    apply Subtype.ext
    have he : graft f p (graft f p r.val) = r.val := by
      rw [graft_fixed f p r, graft_fixed f p (p r), hr]
    exact (graft_fixed f p r).symm.trans (h _ he)
  · intro h v hv
    have hp : v ∈ periodicPts (graft f p) := mk_mem_periodicPts (n := 2) (by decide) hv
    let r : fixedPoints f.val := ⟨v, (graft_periodic f p v).mp hp⟩
    have hr : p (p r) = r := Subtype.ext (by
      change (p (p r)).val = v
      rw [← graft_fixed f p (p r), ← graft_fixed f p r]
      exact hv)
    rw [graft_fixed f p r, h r hr]

private noncomputable def graftColorsEquiv {V : Type*} [Finite V] (f : Forest V)
    (p : Equiv.Perm (fixedPoints f.val)) : LoopColors (graft f p) ≃ LoopColors p := by
  classical
  refine ⟨fun b => ⟨fun r => b.val r.val, fun r hr => b.property _ ?_⟩,
    fun b => ⟨fun v => if h : f.val v = v then b.val ⟨v,h⟩ else false, fun v hv => ?_⟩, ?_, ?_⟩
  · simpa only [graft_fixed] using fun h => hr (Subtype.ext h)
  · dsimp only
    split
    · rename_i h
      exact b.property ⟨v,h⟩ (fun he => hv ((graft_fixed f p ⟨v,h⟩).trans (congrArg Subtype.val he)))
    · rfl
  · intro b
    apply Subtype.ext
    funext v
    change (if h : f.val v = v then b.val v else false) = b.val v
    split
    · rfl
    · rename_i h
      exact (b.property v (fun hv => h ((graft_periodic f p v).mp (mk_mem_periodicPts Nat.one_pos hv)))).symm
  · intro b
    apply Subtype.ext
    funext r
    change (if h : f.val r.val = r.val then b.val ⟨r.val,h⟩ else false) = b.val r
    rw [dif_pos r.property.eq]

private def ColoredPerm (V : Type*) :=
  Σ p : {p : Equiv.Perm V // NoTwoCycle p}, LoopColors p.val

private noncomputable def coloredMapForest (V : Type) [Finite V] :
    (Σ f : OrientableMaps V, LoopColors f.val) ≃ DecoratedForest ColoredPerm V := by
  let e : OrientableMaps V ≃
      {q : Σ f : Forest V, Equiv.Perm (fixedPoints f.val) // NoTwoCycle q.2} :=
    (Equiv.subtypeEquiv (mapForestEquiv V).symm (fun q => (graft_noTwoCycle q.1 q.2).symm)).symm
  refine (Equiv.sigmaCongr e.symm (fun q => (graftColorsEquiv q.val.1 q.val.2).symm)).symm.trans ?_
  exact
    ⟨fun ⟨⟨⟨f,p⟩,h⟩,b⟩ => ⟨f,⟨p,h⟩,b⟩,
     fun ⟨f,⟨p,h⟩,b⟩ => ⟨⟨⟨f,p⟩,h⟩,b⟩,
     by rintro ⟨⟨⟨f,p⟩,h⟩,b⟩; rfl, by rintro ⟨f,⟨p,h⟩,b⟩; rfl⟩

private noncomputable def loopColorsRelabel {V W : Type*} (e : V ≃ W) (f : V → V) :
    LoopColors f ≃ LoopColors (e ∘ f ∘ e.symm) :=
  Equiv.subtypeEquiv (Equiv.arrowCongr e (Equiv.refl Bool)) (fun b => by
    simp only [Equiv.arrowCongr_apply, Equiv.refl_apply, Function.comp_apply]
    constructor
    · intro h w hw
      apply h
      intro hv
      exact hw (by simp [hv])
    · intro h v hv
      simpa only [Equiv.symm_apply_apply] using h (e v) (by simpa using hv))

private noncomputable def coloredPermRelabel {V W : Type*} (e : V ≃ W) :
    ColoredPerm V ≃ ColoredPerm W :=
  Equiv.sigmaCongr (Equiv.subtypeEquiv (Equiv.equivCongr e e) (fun p => noTwoCycle_relabel e p))
    (fun p => loopColorsRelabel e p.val)

private noncomputable def coloredPermCount (n : ℕ) :=
  Nat.card (ColoredPerm (Fin n))

private theorem coloredMap_series :
    egf coloredMapCount = (egf coloredPermCount).subst (egf rootedCount) := by
  have hfin (α : Type) [Finite α] : Finite (ColoredPerm α) := by
    letI (p : {p : Equiv.Perm α // NoTwoCycle p}) : Finite (LoopColors p.val) := by
      unfold LoopColors
      infer_instance
    unfold ColoredPerm
    infer_instance
  rw [show coloredMapCount = (fun n => Nat.card (DecoratedForest ColoredPerm (Fin n))) from
    funext (fun n => Nat.card_congr (coloredMapForest (Fin n))), egf_decoration _ coloredPermRelabel hfin]
  rfl

end GraftColors

section PermutationParts

open Finset Function PowerSeries

private noncomputable def mergePerm {V : Type*} (p : V → Prop)
    (g : Equiv.Perm {v // p v}) (h : Equiv.Perm {v // ¬ p v}) : Equiv.Perm V := by
  classical
  exact (Equiv.sumCompl p).permCongr (Equiv.sumCongr g h)

private theorem mergePerm_pos {V : Type*} (p : V → Prop)
    (g : Equiv.Perm {v // p v}) (h : Equiv.Perm {v // ¬ p v}) (x : {v // p v}) :
    mergePerm p g h x.val = (g x).val := by
  classical
  simp [mergePerm, Equiv.permCongr_apply]

private theorem mergePerm_neg {V : Type*} (p : V → Prop)
    (g : Equiv.Perm {v // p v}) (h : Equiv.Perm {v // ¬ p v}) (x : {v // ¬p v}) :
    mergePerm p g h x.val = (h x).val := by
  classical
  simp [mergePerm, Equiv.permCongr_apply]

private noncomputable def splitPerm {V : Type*} (p : V → Prop) :
    (Equiv.Perm {v // p v} × Equiv.Perm {v // ¬p v}) ≃
      {g : Equiv.Perm V // ∀ v, p v ↔ p (g v)} := by
  classical
  refine ⟨fun ⟨g,h⟩ => ⟨mergePerm p g h, fun v => ?_⟩,
    fun g => ⟨Equiv.subtypeEquiv g.val g.property, Equiv.subtypeEquiv g.val (fun v => (g.property v).not)⟩,
    ?_, ?_⟩
  · by_cases hv : p v
    · rw [mergePerm_pos p g h ⟨v,hv⟩]
      exact iff_of_true hv (g ⟨v,hv⟩).property
    · rw [mergePerm_neg p g h ⟨v,hv⟩]
      exact iff_of_false hv (h ⟨v,hv⟩).property
  · rintro ⟨g,h⟩
    apply Prod.ext <;> apply Equiv.ext <;> intro v <;> apply Subtype.ext
    · exact mergePerm_pos p g h v
    · exact mergePerm_neg p g h v
  · intro g
    apply Subtype.ext
    apply Equiv.ext
    intro v
    by_cases hv : p v
    · exact mergePerm_pos p _ _ ⟨v,hv⟩
    · exact mergePerm_neg p _ _ ⟨v,hv⟩

private def MatchingPerm (V : Type*) :=
  {g : Equiv.Perm V // ∀ v, g (g v) = v ∧ g v ≠ v}

private def AdmissiblePerm (V : Type*) :=
  {g : Equiv.Perm V // NoTwoCycle g}

private theorem perm_two_invariant {V : Type*} (g : Equiv.Perm V) (v : V) :
    (g (g v) = v ∧ g v ≠ v) ↔ (g (g (g v)) = g v ∧ g (g v) ≠ g v) :=
  and_congr (g.injective.eq_iff).symm (not_congr g.injective.eq_iff).symm

private noncomputable def permWithTranspositions (V : Type*) [Fintype V] :
    (Σ s : Finset V, MatchingPerm ↥s × AdmissiblePerm {v : V // v ∉ s}) ≃ Equiv.Perm V := by
  classical
  let put (q : Σ s : Finset V, MatchingPerm ↥s × AdmissiblePerm {v : V // v ∉ s}) :=
    mergePerm (fun v => v ∈ q.1) q.2.1.val q.2.2.val
  have hs (q) (v : V) : v ∈ q.1 ↔ put q (put q v) = v ∧ put q v ≠ v := by
    rcases q with ⟨s,a,b⟩
    by_cases hv : v ∈ s
    · let x : ↥s := ⟨v,hv⟩
      have h₁ : put ⟨s,a,b⟩ v = (a.val x).val := mergePerm_pos _ _ _ x
      have h₂ : put ⟨s,a,b⟩ (a.val x).val = (a.val (a.val x)).val := mergePerm_pos _ _ _ (a.val x)
      rw [h₁,h₂]
      refine iff_of_true hv ⟨congrArg Subtype.val (a.property x).1, fun h => ?_⟩
      exact (a.property x).2 (Subtype.ext h)
    · let x : {v // v ∉ s} := ⟨v,hv⟩
      have h₁ : put ⟨s,a,b⟩ v = (b.val x).val := mergePerm_neg _ _ _ x
      have h₂ : put ⟨s,a,b⟩ (b.val x).val = (b.val (b.val x)).val := mergePerm_neg _ _ _ (b.val x)
      rw [h₁,h₂]
      refine iff_of_false hv (fun ⟨h,g⟩ => g ?_)
      exact congrArg Subtype.val ((noTwoCycle_iff _).mp b.property x (Subtype.ext h))
  refine Equiv.ofBijective put ⟨?_, ?_⟩
  · rintro ⟨s,a,b⟩ ⟨t,c,d⟩ he
    have hst : s = t := by
      ext v
      rw [hs ⟨s,a,b⟩, hs ⟨t,c,d⟩, he]
    subst t
    apply congrArg (Sigma.mk s)
    have hp : (a.val,b.val) = (c.val,d.val) :=
      (splitPerm (fun x => x ∈ s)).injective (Subtype.ext he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
  · intro g
    let s := univ.filter fun v => g (g v) = v ∧ g v ≠ v
    have h (v : V) : v ∈ s ↔ g (g v) = v ∧ g v ≠ v := by simp [s]
    let G : {g : Equiv.Perm V // ∀ v, v ∈ s ↔ g v ∈ s} :=
      ⟨g, fun v => (h v).trans ((perm_two_invariant g v).trans (h (g v)).symm)⟩
    let a : Equiv.Perm ↥s := Equiv.subtypeEquiv g G.property
    let b : Equiv.Perm {v // v ∉ s} := Equiv.subtypeEquiv g (fun v => (G.property v).not)
    have ha (x : ↥s) : a (a x) = x ∧ a x ≠ x := by
      have hx := (h x.val).mp x.property
      exact ⟨Subtype.ext hx.1, fun he => hx.2 (congrArg Subtype.val he)⟩
    have hb : NoTwoCycle b := (noTwoCycle_iff _).mpr (by
      intro x hx
      apply Subtype.ext
      by_contra hn
      exact x.property ((h x.val).mpr ⟨congrArg Subtype.val hx, hn⟩))
    exact ⟨⟨s,⟨a,ha⟩,⟨b,hb⟩⟩, congrArg Subtype.val ((splitPerm (fun v => v ∈ s)).apply_symm_apply G)⟩

private noncomputable def matchingRelabel {V W : Type*} (e : V ≃ W) :
    MatchingPerm V ≃ MatchingPerm W :=
  Equiv.subtypeEquiv (e.permCongr) (fun g => by
    simp only [Equiv.permCongr_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact ⟨fun h w => ⟨(congrArg e (h (e.symm w)).1).trans (e.apply_symm_apply w),
      fun hn => (h (e.symm w)).2 (e.injective (hn.trans (e.apply_symm_apply w).symm))⟩,
      fun h v => by simpa using h (e v)⟩)

private noncomputable def admissibleRelabel {V W : Type*} (e : V ≃ W) :
    AdmissiblePerm V ≃ AdmissiblePerm W :=
  Equiv.subtypeEquiv (e.permCongr) (fun p => noTwoCycle_relabel e p)

private noncomputable def matchingCount (n : ℕ) := Nat.card (MatchingPerm (Fin n))
private noncomputable def admissibleCount (n : ℕ) := Nat.card (AdmissiblePerm (Fin n))

private theorem permCount_product :
    egf Nat.factorial = egf matchingCount * egf admissibleCount := by
  rw [← egf_product]
  congr 1
  funext n
  classical
  letI (s : Finset (Fin n)) : Finite (MatchingPerm ↥s × AdmissiblePerm {v : Fin n // v ∉ s}) := by
    unfold MatchingPerm AdmissiblePerm
    infer_instance
  rw [← show Nat.card (Equiv.Perm (Fin n)) = n.factorial by rw [Nat.card_perm]; simp,
    ← Nat.card_congr (permWithTranspositions (Fin n)), Nat.card_sigma]
  apply sum_congr rfl
  intro s _
  rw [Nat.card_prod]
  congr 1
  · exact Nat.card_congr (matchingRelabel (finEquivOfCard (by simp)))
  · exact Nat.card_congr (admissibleRelabel (finEquivOfCard (by simpa using natCard_finset_compl s)))

end PermutationParts

section ColoredPermutations

open Finset Function PowerSeries

set_option maxHeartbeats 1000000 in
private noncomputable def coloredPermSubset (V : Type*) [Fintype V] :
    (Σ s : Finset V, AdmissiblePerm {v : V // v ∉ s}) ≃ ColoredPerm V := by
  classical
  let put (q : Σ s : Finset V, AdmissiblePerm {v : V // v ∉ s}) : ColoredPerm V := by
    let g := mergePerm (fun v => v ∈ q.1) (Equiv.refl _) q.2.val
    have hp (x : V) (hx : x ∈ q.1) : g x = x := mergePerm_pos _ _ _ ⟨x,hx⟩
    have hn (x : {v : V // v ∉ q.1}) : g x.val = (q.2.val x).val := mergePerm_neg _ _ _ x
    have hg : NoTwoCycle g := (noTwoCycle_iff _).mpr (by
      intro x he
      by_cases hx : x ∈ q.1
      · exact hp x hx
      · let v : {v : V // v ∉ q.1} := ⟨x,hx⟩
        have hv : q.2.val (q.2.val v) = v := Subtype.ext (by
          change (q.2.val (q.2.val v)).val = x
          rw [← hn, ← hn]
          exact he)
        exact (hn v).trans (congrArg Subtype.val ((noTwoCycle_iff _).mp q.2.property v hv)))
    exact ⟨⟨g,hg⟩, ⟨fun x => decide (x ∈ q.1), fun x hx => by
      simpa using fun h => hx (hp x h)⟩⟩
  have hcolor (q) (v : V) : (put q).2.val v = true ↔ v ∈ q.1 := by simp [put]
  refine Equiv.ofBijective put ⟨?_, ?_⟩
  · rintro ⟨s,a⟩ ⟨t,b⟩ he
    have hst : s = t := by
      ext v
      rw [← hcolor ⟨s,a⟩, ← hcolor ⟨t,b⟩, he]
    subst t
    apply congrArg (Sigma.mk s)
    apply Subtype.ext
    have hg := congrArg (fun p : ColoredPerm V => p.1.val) he
    have hp : (Equiv.refl ↥s, a.val) = (Equiv.refl ↥s, b.val) :=
      (splitPerm (fun x => x ∈ s)).injective (Subtype.ext hg)
    exact congrArg Prod.snd hp
  · rintro ⟨⟨g,hg⟩,b⟩
    let s := univ.filter (fun v => b.val v = true)
    have hs (v : V) : v ∈ s ↔ b.val v = true := by simp [s]
    have h (v : V) (hv : v ∈ s) : g v = v := by
      by_contra he
      exact Bool.false_ne_true ((b.property v he).symm.trans ((hs v).mp hv))
    have ht (v : V) : v ∈ s ↔ g v ∈ s :=
      ⟨fun hv => by simpa only [h v hv] using hv, fun hv => by
        have he : g v = v := g.injective (h (g v) hv)
        simpa only [he] using hv⟩
    let p : Equiv.Perm {v // v ∉ s} := Equiv.subtypeEquiv g (fun v => (ht v).not)
    have hp : NoTwoCycle p := (noTwoCycle_iff _).mpr (fun x hx =>
      Subtype.ext ((noTwoCycle_iff _).mp hg x.val (congrArg Subtype.val hx)))
    let q : Σ s : Finset V, AdmissiblePerm {v : V // v ∉ s} := ⟨s,p,hp⟩
    have he : (put q).1.val = g := by
      apply Equiv.ext
      intro v
      by_cases hv : v ∈ s
      · exact (mergePerm_pos _ _ _ ⟨v,hv⟩).trans (h v hv).symm
      · exact mergePerm_neg _ _ _ ⟨v,hv⟩
    refine ⟨q, Sigma.ext (Subtype.ext he) ?_⟩
    have aux (a c : AdmissiblePerm V) (b₁ : LoopColors a.val) (b₂ : LoopColors c.val)
        (ha : a = c) (hb : b₁.val = b₂.val) : HEq b₁ b₂ := by
      subst c
      exact heq_of_eq (Subtype.ext hb)
    exact aux _ _ _ _ (Subtype.ext he) (funext fun v =>
      Bool.eq_iff_iff.mpr ((hcolor q v).trans (hs v)))

private theorem coloredPerm_product :
    egf coloredPermCount = exp ℚ * egf admissibleCount := by
  rw [← egf_one, ← egf_product]
  congr 1
  funext n
  classical
  letI (s : Finset (Fin n)) : Finite (AdmissiblePerm {v : Fin n // v ∉ s}) := by
    unfold AdmissiblePerm
    infer_instance
  rw [coloredPermCount, ← Nat.card_congr (coloredPermSubset (Fin n)), Nat.card_sigma]
  apply sum_congr rfl
  intro s _
  rw [one_mul]
  exact Nat.card_congr (admissibleRelabel (finEquivOfCard (by simpa using natCard_finset_compl s)))

end ColoredPermutations

section MatchingEnumeration

open Finset Function PowerSeries

private def addMatchingPairMap {V : Type*} (m : V → V) : Option (Option V) → Option (Option V)
  | none => some none
  | some none => none
  | some (some x) => some (some (m x))

private noncomputable def addMatchingPair (V : Type*) :
    MatchingPerm V ≃ {g : MatchingPerm (Option (Option V)) // g.val none = some none} := by
  classical
  let put (m : MatchingPerm V) : {g : MatchingPerm (Option (Option V)) // g.val none = some none} := by
    let f := addMatchingPairMap m.val
    have hi : Involutive f := by
      rintro (_ | _ | x)
      · rfl
      · rfl
      · change some (some (m.val (m.val x))) = some (some x)
        rw [(m.property x).1]
    have hn : ∀ x, f x ≠ x := by
      rintro (_ | _ | x)
      · simp [f, addMatchingPairMap]
      · simp [f, addMatchingPairMap]
      · simpa [f, addMatchingPairMap] using (m.property x).2
    exact ⟨⟨hi.toPerm f, fun x => ⟨hi x, hn x⟩⟩, rfl⟩
  refine Equiv.ofBijective put ⟨?_, ?_⟩
  · intro m m' he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have h := congrArg (fun q : {g : MatchingPerm (Option (Option V)) // g.val none = some none} =>
      q.val.val (some (some x))) he
    exact Option.some.inj (Option.some.inj h)
  · rintro ⟨g,hg⟩
    have hs : g.val (some none) = none := hg ▸ (g.property none).1
    have hp (x : V) : ∃ y, g.val (some (some x)) = some (some y) := by
      cases he : g.val (some (some x)) with
      | none => exact False.elim (by simpa using g.val.injective (he.trans hs.symm))
      | some y =>
        cases y with
        | none => exact False.elim (by simpa using g.val.injective (he.trans hg.symm))
        | some y => exact ⟨y,rfl⟩
    let m (x : V) := (hp x).choose
    have hm (x : V) : g.val (some (some x)) = some (some (m x)) := (hp x).choose_spec
    have hi : Involutive m := by
      intro x
      have he := (g.property (some (some x))).1
      rw [hm x, hm (m x)] at he
      exact Option.some.inj (Option.some.inj he)
    have hn (x : V) : m x ≠ x := fun h => (g.property _).2 ((hm x).trans (congrArg (some ∘ some) h))
    refine ⟨⟨hi.toPerm m, fun x => ⟨hi x, hn x⟩⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    apply Equiv.ext
    rintro (_ | _ | x)
    · exact hg.symm
    · exact hs.symm
    · exact (hm x).symm

private noncomputable def matchingPartner (V : Type*) :
    MatchingPerm (Option (Option V)) ≃ Option V × MatchingPerm V := by
  classical
  let partner (g : MatchingPerm (Option (Option V))) : Option V :=
    (g.val none).get (Option.isSome_iff_ne_none.mpr (g.property none).2)
  have hp (g) : some (partner g) = g.val none := by simp [partner]
  let e (x : Option V) :
      {g : MatchingPerm (Option (Option V)) // partner g = x} ≃
        {g : MatchingPerm (Option (Option V)) // g.val none = some none} := by
    have he (g) : partner g = x ↔ g.val none = some x := by
      rw [← hp g, Option.some.injEq]
    let E : Option (Option V) ≃ Option (Option V) := (Equiv.swap x none).optionCongr
    refine (Equiv.subtypeEquivRight he).trans (Equiv.subtypeEquiv (matchingRelabel E) fun g => ?_)
    change g.val none = some x ↔ E (g.val (E.symm none)) = some none
    have ha : E (some x) = some none := by simp [E]
    have hb : E.symm none = none := rfl
    rw [hb, ← ha, E.injective.eq_iff]
  exact (Equiv.sigmaFiberEquiv partner).symm.trans
    ((Equiv.sigmaCongrRight fun x => (e x).trans (addMatchingPair V).symm).trans (Equiv.sigmaEquivProd _ _))

private theorem matchingCount_succ_succ (n : ℕ) : matchingCount (n+2) = (n+1) * matchingCount n := by
  let e := (finSuccEquiv (n+1)).trans ((finSuccEquiv n).optionCongr)
  rw [matchingCount, Nat.card_congr ((matchingRelabel e).trans (matchingPartner (Fin n))), Nat.card_prod]
  simp [matchingCount]

private theorem matchingCount_zero : matchingCount 0 = 1 := by
  letI : Subsingleton (MatchingPerm (Fin 0)) := by unfold MatchingPerm; infer_instance
  letI : Nonempty (MatchingPerm (Fin 0)) := ⟨⟨Equiv.refl _, fun x => x.elim0⟩⟩
  exact Nat.card_unique

private theorem matchingCount_one : matchingCount 1 = 0 := by
  letI : IsEmpty (MatchingPerm (Fin 1)) := ⟨fun m => (m.property 0).2 (Subsingleton.elim _ _)⟩
  exact Nat.card_of_isEmpty

end MatchingEnumeration

section SolveSeries

open Finset PowerSeries

private theorem const_subst_zero {P F : PowerSeries ℚ} (h : constantCoeff P = 0) :
    constantCoeff (F.subst P) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero h),
    finsum_eq_single _ 0]
  · simp [coeff_zero_eq_constantCoeff_apply]
  · intro k hk
    simp [coeff_zero_eq_constantCoeff_apply, h, zero_pow hk]

private theorem linear_ode_unique {F G H : PowerSeries ℚ}
    (hF : derivative ℚ F = F * H) (hG : derivative ℚ G = G * H)
    (h₀ : constantCoeff F = constantCoeff G) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa only [coeff_zero_eq_constantCoeff_apply] using h₀
    | succ n =>
      have ha : coeff n (F * H) = coeff n (G * H) := by
        rw [coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro k hk
        have h := mem_antidiagonal.mp hk
        rw [ih k.1 (by omega)]
      rw [← hF, ← hG, coeff_derivative, coeff_derivative] at ha
      exact mul_right_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0) ha

private noncomputable def halfSquare : PowerSeries ℚ := C (1/2) * X^2

private theorem const_halfSquare : constantCoeff halfSquare = 0 := by simp [halfSquare]

private theorem derivative_halfSquare : derivative ℚ halfSquare = X := by
  rw [halfSquare, Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul,
    derivative_pow, derivative_X, mul_one, pow_one]
  have h : (2 : PowerSeries ℚ) * C (1/2 : ℚ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]
    norm_num
  linear_combination X * h

private theorem matching_ode : derivative ℚ (egf matchingCount) = egf matchingCount * X := by
  ext n
  cases n with
  | zero =>
    rw [coeff_derivative, coeff_egf, matchingCount_one, coeff_zero_mul_X]
    simp
  | succ n =>
    rw [coeff_derivative, coeff_succ_mul_X, coeff_egf, coeff_egf,
      matchingCount_succ_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    <;> ring

private theorem matching_series : egf matchingCount = (exp ℚ).subst halfSquare := by
  apply linear_ode_unique matching_ode
  · rw [derivative_subst (HasSubst.of_constantCoeff_zero const_halfSquare),
      derivative_exp, derivative_halfSquare]
  · rw [const_subst_zero const_halfSquare, constantCoeff_exp, ← coeff_zero_eq_constantCoeff_apply,
      coeff_egf, matchingCount_zero]
    norm_num

private theorem matching_mul_exp :
    egf matchingCount * (exp ℚ).subst (X - halfSquare) = exp ℚ := by
  have hz : constantCoeff (X - halfSquare) = 0 := by simp [const_halfSquare]
  have hd : derivative ℚ ((exp ℚ).subst (X - halfSquare)) =
      (exp ℚ).subst (X - halfSquare) * (1 - X) := by
    rw [derivative_subst (HasSubst.of_constantCoeff_zero hz), derivative_exp,
      map_sub, derivative_X, derivative_halfSquare]
  apply linear_ode_unique (H := 1)
  · rw [Derivation.leibniz, matching_ode, hd]
    simp only [smul_eq_mul, mul_one]
    ring
  · rw [derivative_exp, mul_one]
  · rw [map_mul, matching_series, const_subst_zero const_halfSquare,
      const_subst_zero hz, constantCoeff_exp, mul_one]

private theorem geometric_mul :
    egf Nat.factorial * (1 - X) = 1 := by
  have h (n : ℕ) : coeff n (egf Nat.factorial) = 1 := by
    rw [coeff_egf, div_self (by positivity)]
  rw [mul_sub, mul_one]
  ext n
  cases n with
  | zero => rw [map_sub, h, coeff_zero_mul_X]; simp
  | succ n => rw [map_sub, h, coeff_succ_mul_X, h]; simp

private theorem coloredPerm_equation :
    egf coloredPermCount * (1 - (X : PowerSeries ℚ)) = (exp ℚ).subst (X - halfSquare) := by
  calc
    _ = (exp ℚ).subst (X - halfSquare) * (egf Nat.factorial * (1 - X)) := by
      rw [coloredPerm_product, permCount_product]
      nth_rw 1 [← matching_mul_exp]
      ring
    _ = _ := by rw [geometric_mul, mul_one]

private theorem subst_color {T : PowerSeries ℚ}
    (hc : constantCoeff T = 0) (ht : T = X * (exp ℚ).subst T) :
    (egf coloredPermCount).subst T = egf choosable ^ 2 := by
  have h := tree_series_unique tree_const hc tree_series_eq ht
  rw [← h, ← coloredMap_series, coloredGraph_egf]

private theorem subst_half_arg (T : PowerSeries ℚ) (h : HasSubst T) :
    (X - halfSquare).subst T = T - C (1/2 : ℚ) * T^2 := by
  rw [subst_sub h, halfSquare, subst_mul h, subst_pow h, subst_X h, subst_C, ← C_apply]

private theorem subst_color_prod (T : PowerSeries ℚ) (h : HasSubst T) :
    (egf coloredPermCount * (1 - X)).subst T = (egf coloredPermCount).subst T * (1 - T) := by
  have hOne : (1 : PowerSeries ℚ).subst T = 1 :=
    (congrFun (coe_substAlgHom (R := ℚ) h) 1).symm.trans (map_one (substAlgHom h))
  rw [subst_mul h, subst_sub h, hOne, subst_X h]

private theorem comp_exp (T : PowerSeries ℚ) (h : HasSubst T) :
    PowerSeries.subst T ((exp ℚ).subst (X - halfSquare)) = (exp ℚ).subst ((X - halfSquare).subst T) :=
  subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (by simp [const_halfSquare])) h (exp ℚ)

private theorem subst_congr_perm (T : PowerSeries ℚ) :
    (egf coloredPermCount * (1 - X)).subst T = PowerSeries.subst T ((exp ℚ).subst (X - halfSquare)) :=
  congrArg (fun f : PowerSeries ℚ => f.subst T) coloredPerm_equation

set_option maxHeartbeats 500000 in
private theorem choosable_series (T : PowerSeries ℚ) (hT : constantCoeff T = 0)
    (hTree : T = X * (exp ℚ).subst T) :
    egf choosable ^ 2 * (1 - T) = (exp ℚ).subst (T - C (1/2 : ℚ) * T^2) := by
  have h := HasSubst.of_constantCoeff_zero' hT
  rw [← subst_color hT hTree, ← subst_color_prod T h, subst_congr_perm T, comp_exp T h, subst_half_arg T h]


private theorem choosable_at_zero : choosable 0 = 1 := by
  rw [choosable_card]
  letI : IsEmpty (Sym2 (Fin 0)) := ⟨fun e => by
    induction e using Sym2.ind with | h x y => exact x.elim0⟩
  letI : Subsingleton (ChoosableGraph (Fin 0)) := by unfold ChoosableGraph; infer_instance
  letI : Nonempty (ChoosableGraph (Fin 0)) :=
    ⟨arcGraph ⟨id, (noTwoCycle_iff id).mpr (fun _ _ => rfl)⟩⟩
  exact Nat.card_unique

private theorem choosable_egf_eq (T E : PowerSeries ℚ) (hT : constantCoeff T = 0)
    (hTree : T = X * (exp ℚ).subst T) (hE : constantCoeff E = 1)
    (hEq : E^2 * (1 - T) = (exp ℚ).subst (T - C (1/2 : ℚ) * T^2)) :
    E = egf choosable := by
  have hc : constantCoeff (egf choosable) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_egf, choosable_at_zero]
    norm_num
  exact egf_unique hT hE hc (hEq.trans (choosable_series T hT hTree).symm)

end SolveSeries

end OMA.S_oeis_a333331

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a333331.main := by
  refine ⟨OMA.S_oeis_a333331.a_eq_choosable, ?_⟩
  intro T E hT hTree hE hEq n hn
  rw [OMA.S_oeis_a333331.a_eq_choosable n hn,
    OMA.S_oeis_a333331.choosable_egf_eq T E hT hTree hE hEq,
    OMA.S_oeis_a333331.coeff_egf]
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp
