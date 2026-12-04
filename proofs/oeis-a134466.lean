import OMAStatements.S_oeis_a134466

/-
Crux.
For every r L : ℕ with 2 ^ r ≤ L and L ≤ 2 ^ (r + 1), there exists w : List Bool
with w.length = L + r and w.take (r + 1) = List.replicate (r + 1) false such that

* For every u : List Bool with u.length = r, there is an i : ℕ such that
  i + r ≤ w.length and (w.drop i).take r = u.
* For every i j : ℕ with i + (r + 1) ≤ w.length and j + (r + 1) ≤ w.length,
  if (w.drop i).take (r + 1) = (w.drop j).take (r + 1), then i = j.

The construction uses binary de Bruijn graphs. A word of length r + 1 is a
directed edge from its length-r prefix to its length-r suffix.
-/

namespace A134466
open OMA.S_oeis_a134466

/-- A path records its endpoints and the ordered list of directed edges. -/
private inductive Path {V E : Type} (src dst : E → V) : V → List E → V → Prop
  | nil (v) : Path src dst v [] v
  | cons (e) {l v} : Path src dst (dst e) l v → Path src dst (src e) (e :: l) v

private theorem Path.append {V E : Type} {src dst : E → V}
    {u v w : V} {p q : List E}
    (hp : Path src dst u p v) (hq : Path src dst v q w) :
    Path src dst u (p ++ q) w := by
  induction hp with
  | nil => exact hq
  | cons e _ ih => exact .cons e (ih hq)

private theorem Path.split {V E : Type} {src dst : E → V}
    {u w : V} {p q : List E} (h : Path src dst u (p ++ q) w) :
    ∃ v, Path src dst u p v ∧ Path src dst v q w := by
  induction p generalizing u with
  | nil => exact ⟨u, .nil u, h⟩
  | cons e p ih =>
    cases h with
    | cons _ h =>
      obtain ⟨v, hv, hq⟩ := ih h
      exact ⟨v, .cons e hv, hq⟩

private theorem Path.rotate {V E : Type} {src dst : E → V}
    {v : V} {p q : List E} {e : E} (h : Path src dst v (p ++ e :: q) v) :
    Path src dst (dst e) (q ++ p) (src e) := by
  obtain ⟨w, hp, hq⟩ := h.split
  cases hq with
  | cons _ hq => exact hq.append hp

private theorem Path.tail {V E : Type} {src dst : E → V}
    {u v : V} {e : E} {l : List E} (h : Path src dst u (e :: l) v) :
    Path src dst (dst e) l v := by
  cases h with
  | cons _ h => exact h

private theorem Path.start {V E : Type} {src dst : E → V}
    {u v : V} {e : E} {l : List E} (h : Path src dst u (e :: l) v) :
    u = src e := by
  cases h
  rfl

private theorem Path.degree {V E : Type} [DecidableEq V] {src dst : E → V}
    {u v : V} {l : List E} (h : Path src dst u l v) (w : V) :
    (l.map src).count w + (if v = w then 1 else 0) =
      (l.map dst).count w + (if u = w then 1 else 0) := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    simp only [List.map_cons, List.count_cons, beq_iff_eq]
    omega

private def Degree {V E : Type} [DecidableEq V] (f : E → V) (s : Finset E) (v : V) : ℕ :=
  (s.filter fun e => f e = v).card

private theorem degree_list {V E : Type} [DecidableEq V] [DecidableEq E]
    (f : E → V) {l : List E} (hl : l.Nodup) (v : V) :
    Degree f l.toFinset v = (l.map f).count v := by
  induction l with
  | nil => simp [Degree]
  | cons e l ih =>
    rw [List.nodup_cons] at hl
    simp only [Degree, List.toFinset_cons, Finset.filter_insert, List.map_cons, List.count_cons,
      beq_iff_eq]
    have he : e ∉ l.toFinset.filter (fun x => f x = v) := by simpa using not_and.mpr (fun h => False.elim (hl.1 h))
    have hcount := ih hl.2
    unfold Degree at hcount
    by_cases hv : f e = v
    · simp [hv, Finset.card_insert_of_notMem he, hcount, Nat.add_comm]
    · simp [hv, hcount]

private theorem degree_sdiff {V E : Type} [DecidableEq V] [DecidableEq E]
    (f : E → V) {s t : Finset E} (hst : t ⊆ s) (v : V) :
    Degree f (s \ t) v + Degree f t v = Degree f s v := by
  unfold Degree
  have heq : (s \ t).filter (fun e => f e = v) =
      s.filter (fun e => f e = v) \ t.filter (fun e => f e = v) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hst)]
  exact Nat.sub_add_cancel (Finset.card_le_card (Finset.filter_subset_filter _ hst))


private theorem circuit_through {V E : Type} [DecidableEq V] [DecidableEq E]
    {src dst : E → V} {s : Finset E}
    (balance : ∀ v, Degree src s v = Degree dst s v) {e : E} (he : e ∈ s) :
    ∃ l : List E, (e :: l).Nodup ∧ (e :: l).toFinset ⊆ s ∧
      Path src dst (src e) (e :: l) (src e) := by
  let P (n : ℕ) := ∃ (l : List E) (v : V), (e :: l).length = n ∧
    (e :: l).Nodup ∧ (e :: l).toFinset ⊆ s ∧ Path src dst (src e) (e :: l) v
  classical
  have ex : P 1 := ⟨[], dst e, rfl, by simp, by simpa, .cons e (.nil _)⟩
  obtain ⟨l, v, hlen, hn, hs, hp⟩ : P (Nat.findGreatest P s.card) :=
    Nat.findGreatest_spec (Finset.card_pos.mpr ⟨e, he⟩) ex
  by_cases hv : v = src e
  · exact ⟨l, hn, hs, hv ▸ hp⟩
  have hh := hp.degree v
  have h1 := degree_sdiff src hs v
  have h2 := degree_sdiff dst hs v
  rw [degree_list src hn] at h1
  rw [degree_list dst hn] at h2
  have hpos : 0 < Degree src (s \ (e :: l).toFinset) v := by
    have hb := balance v
    have hne : src e ≠ v := Ne.symm hv
    have hdegree : ((e :: l).map src).count v + 1 = ((e :: l).map dst).count v := by
      simpa only [if_pos (Eq.refl v), if_neg hne, add_zero, if_true] using hh
    omega
  obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset] at hf
  have hn' : ((e :: l) ++ [f]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hn, by simp, fun a ha b hb h => by
      have hbf : b = f := by simpa using hb
      subst b
      subst a
      exact hf.1.2 ha⟩
  have hs' : ((e :: l) ++ [f]).toFinset ⊆ s := by
    intro x hx
    rw [List.mem_toFinset, List.mem_append] at hx
    rcases hx with hx | hx
    · exact hs (List.mem_toFinset.mpr hx)
    · simpa using (show x ∈ s from (List.mem_singleton.mp hx) ▸ hf.1.1)
  have hp' : Path src dst (src e) ((e :: l) ++ [f]) (dst f) :=
    hp.append (hf.2 ▸ Path.cons f (Path.nil _))
  have hb : ((e :: l) ++ [f]).length ≤ s.card := by
    rw [← List.toFinset_card_of_nodup hn']
    exact Finset.card_le_card hs'
  have hh' := Nat.le_findGreatest (P := P) hb ⟨l ++ [f], dst f, rfl, hn', hs', hp'⟩
  have hlen' : ((e :: l) ++ [f]).length = (e :: l).length + 1 := by simp
  omega

private theorem degree_pos {V E : Type} [DecidableEq V]
    (f : E → V) (s : Finset E) (v : V) :
    0 < Degree f s v ↔ ∃ e ∈ s, f e = v := by
  simp [Degree, Finset.card_pos, Finset.Nonempty]

private theorem degree_insert {V E : Type} [DecidableEq V] [DecidableEq E]
    (f : E → V) {s : Finset E} {e : E} (he : e ∉ s) (v : V) :
    Degree f (insert e s) v = Degree f s v + if f e = v then 1 else 0 := by
  have hn : e ∉ s.filter (fun x => f x = v) := fun h => he (Finset.mem_filter.mp h).1
  by_cases hv : f e = v <;> simp [Degree, Finset.filter_insert, hv, hn, Nat.add_comm]

private theorem Path.balanced {V E : Type} [DecidableEq V] [DecidableEq E]
    {src dst : E → V} {v : V} {l : List E}
    (h : Path src dst v l v) (hn : l.Nodup) (w : V) :
    Degree src l.toFinset w = Degree dst l.toFinset w := by
  rw [degree_list _ hn, degree_list _ hn]
  exact Nat.add_right_cancel (h.degree w)

-- Maximize the circuit over edge sets with the prescribed degrees. Splice in any
-- residual circuit that touches it. If the circuits are disjoint, swap the
-- destinations of two edges to join them while preserving both degrees.
private theorem spanning_circuit {V E : Type} [DecidableEq V] [DecidableEq E]
    (src dst : E → V) (s : Finset E) (hne : s.Nonempty)
    (balance : ∀ v, Degree src s v = Degree dst s v)
    (cover : ∀ v, 0 < Degree src s v)
    (cross : ∀ P : V → Prop, (∃ v, P v) → (∃ v, ¬P v) →
      ∃ c : E, P (src c) ∧ ¬P (dst c))
    (rect : ∀ a b c : E, src c = src a → dst c = dst b →
      ∃ d : E, src d = src b ∧ dst d = dst a) :
    ∃ (l : List E) (v : V), l.length = s.card ∧ l.Nodup ∧ Path src dst v l v ∧
      ∀ w, ∃ e ∈ l, src e = w := by
  classical
  let Good (t : Finset E) : Prop := t.card = s.card ∧
    (∀ v, Degree src t v = Degree src s v) ∧ (∀ v, Degree dst t v = Degree dst s v)
  let P (n : ℕ) := ∃ (t : Finset E) (p : List E) (v : V),
    Good t ∧ p.length = n ∧ p.Nodup ∧ p.toFinset ⊆ t ∧ Path src dst v p v
  obtain ⟨e, he⟩ := hne
  obtain ⟨l, hn, hs, hp⟩ := circuit_through balance he
  have hex : P (e :: l).length := ⟨s, e :: l, src e, ⟨rfl, fun _ => rfl, fun _ => rfl⟩,
    rfl, hn, hs, hp⟩
  have hbound : (e :: l).length ≤ s.card := by
    rw [← List.toFinset_card_of_nodup hn]
    exact Finset.card_le_card hs
  obtain ⟨t, p, v, ht, hlen, hpN, hpT, hp⟩ := Nat.findGreatest_spec hbound hex
  have hmax {t' : Finset E} {q : List E} {w : V}
      (ht' : Good t') (hqn : q.Nodup) (hqt : q.toFinset ⊆ t')
      (hq : Path src dst w q w) : q.length ≤ p.length := by
    rw [hlen]
    apply Nat.le_findGreatest (P := P) _ ⟨t', q, w, ht', rfl, hqn, hqt, hq⟩
    rw [← List.toFinset_card_of_nodup hqn, ← ht'.1]
    exact Finset.card_le_card hqt
  let rem := t \ p.toFinset
  have hrem (x : E) : x ∈ rem ↔ x ∈ t ∧ x ∉ p := by
    simp [rem]
  have hbal (w : V) : Degree src rem w = Degree dst rem w := by
    have h1 := degree_sdiff src hpT w
    have h2 := degree_sdiff dst hpT w
    have h3 := hp.balanced hpN w
    have h4 := balance w
    rw [ht.2.1] at h1
    rw [ht.2.2] at h2
    change Degree src rem w + _ = _ at h1
    change Degree dst rem w + _ = _ at h2
    omega
  let Vis (w : V) := ∃ a ∈ p, src a = w
  have hdVis {a : E} (ha : a ∈ p) : Vis (dst a) := by
    have hd : 0 < Degree src p.toFinset (dst a) := by
      rw [hp.balanced hpN]
      exact (degree_pos dst p.toFinset _).mpr ⟨a, List.mem_toFinset.mpr ha, rfl⟩
    simpa [Vis] using (degree_pos src p.toFinset _).mp hd
  have hsep {b : E} (hb : b ∈ rem) : ¬Vis (src b) := by
    rintro ⟨a, ha, hh⟩
    obtain ⟨p1, p2, hpEq⟩ := List.mem_iff_append.mp ha
    have hpR : Path src dst (src a) (a :: (p2 ++ p1)) (src a) :=
      .cons a ((hpEq ▸ hp).rotate)
    obtain ⟨q, hqn, hqs, hqp⟩ := circuit_through hbal hb
    have hpn : (a :: (p2 ++ p1)).Nodup := by
      have h := hpN
      rw [hpEq] at h
      exact (List.perm_append_comm (l₁ := p1) (l₂ := a :: p2)).nodup_iff.mp h
    have hmem {x : E} : x ∈ a :: (p2 ++ p1) ↔ x ∈ p := by rw [hpEq]; simp; tauto
    have hm : ((a :: (p2 ++ p1)) ++ (b :: q)).Nodup := by
      rw [List.nodup_append]
      exact ⟨hpn, hqn, fun x hx y hy hxy =>
        (hrem y).mp (hqs (List.mem_toFinset.mpr hy)) |>.2 (hxy ▸ hmem.mp hx)⟩
    have hsub : ((a :: (p2 ++ p1)) ++ (b :: q)).toFinset ⊆ t := by
      intro x hx
      rcases List.mem_append.mp (List.mem_toFinset.mp hx) with hx | hx
      · exact hpT (List.mem_toFinset.mpr (hmem.mp hx))
      · exact ((hrem x).mp (hqs (List.mem_toFinset.mpr hx))).1
    have hhmax := hmax ht hm hsub (hpR.append (hh.symm ▸ hqp))
    simp [hpEq] at hhmax
    omega
  have hsep' {b : E} (hb : b ∈ rem) : ¬Vis (dst b) := by
    intro h
    have hpos := (degree_pos dst rem (dst b)).mpr ⟨b, hb, rfl⟩
    rw [← hbal] at hpos
    obtain ⟨c, hc, heq⟩ := (degree_pos src rem _).mp hpos
    exact hsep hc (heq ▸ h)
  have empty : rem = ∅ := by
    by_contra hr
    obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.mpr hr
    have hPn : ∃ w, Vis w := by
      have h1 := Nat.le_findGreatest (P := P) hbound hex
      cases eq : p with
      | nil => simp [eq] at hlen; simp at h1; omega
      | cons a q => exact ⟨src a, a, by simp [eq], rfl⟩
    obtain ⟨c, hc1, hc2⟩ := cross Vis hPn ⟨src b₀, hsep hb₀⟩
    obtain ⟨a, ha, haEq⟩ := hc1
    have hbpos : 0 < Degree dst t (dst c) := by rw [ht.2.2, ← balance]; exact cover _
    obtain ⟨b, hb, hbEq⟩ := (degree_pos dst t _).mp hbpos
    have hbR : b ∈ rem := (hrem b).mpr ⟨hb, fun h => hc2 (hbEq ▸ hdVis h)⟩
    obtain ⟨d, hd1, hd2⟩ := rect a b c haEq.symm hbEq.symm
    have haT := hpT (List.mem_toFinset.mpr ha)
    have hab : a ≠ b := fun h => ((hrem b).mp hbR).2 (h ▸ ha)
    have hnc : c ∉ t := by
      intro hc
      by_cases hcp : c ∈ p
      · exact hc2 (hdVis hcp)
      · exact hsep ((hrem c).mpr ⟨hc, hcp⟩) ⟨a, ha, haEq⟩
    have hnd : d ∉ t := by
      intro hd
      by_cases hdp : d ∈ p
      · exact hsep hbR (hd1 ▸ (show Vis (src d) from ⟨d, hdp, rfl⟩))
      · exact hsep' ((hrem d).mpr ⟨hd, hdp⟩) (hd2.symm ▸ hdVis ha)
    have hcd : c ≠ d := fun h => hsep hbR (((congrArg src h).trans hd1) ▸ (show Vis (src c) from ⟨a, ha, haEq⟩))
    let rest := t.erase a |>.erase b
    have hmRest (x : E) : x ∈ rest ↔ x ∈ t ∧ x ≠ a ∧ x ≠ b := by simp [rest]; tauto
    have hra : a ∉ rest := fun h => ((hmRest a).mp h).2.1 rfl
    have hrb : b ∉ rest := fun h => ((hmRest b).mp h).2.2 rfl
    have hrc : c ∉ rest := fun h => hnc ((hmRest c).mp h).1
    have hrd : d ∉ rest := fun h => hnd ((hmRest d).mp h).1
    have htEq : insert a (insert b rest) = t := by
      ext x
      simp only [Finset.mem_insert, hmRest]
      constructor
      · rintro (rfl | rfl | hx)
        exacts [haT, hb, hx.1]
      · intro hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        by_cases hxb : x = b
        · exact Or.inr (Or.inl hxb)
        exact Or.inr (Or.inr ⟨hx, hxa, hxb⟩)
    let t' := insert c (insert d rest)
    have habR : a ∉ insert b rest := by simpa [hab] using hra
    have hcdR : c ∉ insert d rest := by simpa [hcd] using hrc
    have htGood : Good t' := by
      refine ⟨?_, ?_, ?_⟩
      · rw [← ht.1, ← htEq]
        simp [t', Finset.card_insert_of_notMem, hcdR, habR, hrb, hrd]
      · intro x
        rw [← ht.2.1, ← htEq]
        simp only [t', degree_insert _ hcdR, degree_insert _ hrd, degree_insert _ habR,
          degree_insert _ hrb, hd1, ← haEq]
      · intro x
        rw [← ht.2.2, ← htEq]
        simp only [t', degree_insert _ hcdR, degree_insert _ hrd, degree_insert _ habR,
          degree_insert _ hrb, hd2, ← hbEq]
        omega
    obtain ⟨p1, p2, hpEq⟩ := List.mem_iff_append.mp ha
    have hpR : Path src dst (dst a) (p2 ++ p1) (src a) := (hpEq ▸ hp).rotate
    obtain ⟨q, hqn, hqs, hqp⟩ := circuit_through hbal hbR
    have hqR : Path src dst (dst b) q (src b) := hqp.tail
    have hnew : Path src dst (src c) (c :: (q ++ d :: (p2 ++ p1))) (src c) := by
      apply Path.cons
      rw [← hbEq]
      apply hqR.append
      rw [← hd1, ← haEq]
      exact .cons d (hd2.symm ▸ hpR)
    have hpn : (a :: (p2 ++ p1)).Nodup := by
      have h := hpN
      rw [hpEq] at h
      exact (List.perm_append_comm (l₁ := p1) (l₂ := a :: p2)).nodup_iff.mp h
    have hmem {x : E} : x ∈ a :: (p2 ++ p1) ↔ x ∈ p := by rw [hpEq]; simp; tauto
    have hqT {x : E} (hx : x ∈ b :: q) : x ∈ t ∧ x ∉ p :=
      (hrem x).mp (hqs (List.mem_toFinset.mpr hx))
    have hpT' {x : E} (hx : x ∈ p2 ++ p1) : x ∈ rest := by
      have hxP : x ∈ p := hmem.mp (List.mem_cons_of_mem _ hx)
      refine (hmRest x).mpr ⟨hpT (List.mem_toFinset.mpr hxP), ?_, ?_⟩
      · intro h
        exact (List.nodup_cons.mp hpn).1 (h ▸ hx)
      · intro h
        exact ((hrem b).mp hbR).2 (h ▸ hxP)
    have hqT' {x : E} (hx : x ∈ q) : x ∈ rest := by
      have h := hqT (List.mem_cons_of_mem b hx)
      refine (hmRest x).mpr ⟨h.1, ?_, ?_⟩
      · intro he
        exact h.2 (he.symm ▸ ha)
      · intro he
        exact (List.nodup_cons.mp hqn).1 (he ▸ hx)
    have hnewT : (c :: (q ++ d :: (p2 ++ p1))).toFinset ⊆ t' := by
      intro x hx
      have hx' := List.mem_toFinset.mp hx
      simp only [List.mem_cons, List.mem_append] at hx'
      rcases hx' with rfl | hx' | rfl | hx'
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hqT' hx'))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hpT' (List.mem_append.mpr hx')))
    have hnewN : (c :: (q ++ d :: (p2 ++ p1))).Nodup := by
      rw [List.nodup_cons, List.nodup_append, List.nodup_cons]
      refine ⟨?_, (List.nodup_cons.mp hqn).2, ⟨?_, (List.nodup_cons.mp hpn).2⟩, ?_⟩
      · simp only [List.mem_append, List.mem_cons, not_or]
        refine ⟨fun h => hrc (hqT' h), hcd, ?_, ?_⟩
        · exact fun h => hrc (hpT' (List.mem_append_left _ h))
        · exact fun h => hrc (hpT' (List.mem_append_right _ h))
      · exact fun h => hrd (hpT' h)
      · intro x hx y hy hxy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hrd (hxy ▸ hqT' hx)
        · exact (hqT (List.mem_cons_of_mem b hx)).2 (hxy.symm ▸ hmem.mp (List.mem_cons_of_mem a hy))
    have hlt := hmax htGood hnewN hnewT hnew
    simp [hpEq] at hlt
    omega
  have hEq : p.toFinset = t := by
    apply Finset.Subset.antisymm hpT
    intro x hx
    by_contra h
    have hm := Finset.mem_sdiff.mpr ⟨hx, h⟩
    change x ∈ rem at hm
    simp [empty] at hm
  refine ⟨p, v, ?_, hpN, hp, ?_⟩
  · rw [← List.toFinset_card_of_nodup hpN, hEq, ht.1]
  · intro w
    have hd : 0 < Degree src p.toFinset w := by rw [hEq, ht.2.1]; exact cover w
    simpa using (degree_pos src p.toFinset w).mp hd

private abbrev Bits (r : ℕ) := Fin r → Bool

private def dbSrc {r : ℕ} (e : Bits (r + 1)) : Bits r := Fin.init e
private def dbDst {r : ℕ} (e : Bits (r + 1)) : Bits r := Fin.tail e

private theorem bits_card (r : ℕ) : Fintype.card (Bits r) = 2 ^ r := by
  simp [Bits, Fintype.card_fun]

private theorem dbSrc_snoc {r : ℕ} (v : Bits r) (b : Bool) :
    dbSrc (Fin.snoc v b : Bits (r + 1)) = v := Fin.init_snoc _ _

private theorem dbDst_cons {r : ℕ} (v : Bits r) (b : Bool) :
    dbDst (Fin.cons b v : Bits (r + 1)) = v := Fin.tail_cons _ _

private theorem db_join {r : ℕ} {x y : Bits (r + 1)} (h : dbDst x = dbSrc y) :
    ∃ e : Bits (r + 2), dbSrc e = x ∧ dbDst e = y := by
  refine ⟨Fin.snoc x (y (Fin.last r)), dbSrc_snoc _ _, ?_⟩
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change (Fin.snoc x (y (Fin.last r)) : Bits (r + 2)) (Fin.last (r + 1)) = y (Fin.last r)
    exact Fin.snoc_last _ _
  · have eq : (Fin.castSucc j).succ = Fin.castSucc j.succ := Fin.ext rfl
    simpa only [dbDst, dbSrc, Fin.tail, Fin.init, eq, Fin.snoc_castSucc] using congrFun h j

private theorem db_rect (r : ℕ) (a b c : Bits (r + 1))
    (hca : dbSrc c = dbSrc a) (hcb : dbDst c = dbDst b) :
    ∃ d : Bits (r + 1), dbSrc d = dbSrc b ∧ dbDst d = dbDst a := by
  cases r with
  | zero =>
    exact ⟨a, Subsingleton.elim _ _, rfl⟩
  | succ r =>
    have hc (e : Bits (r + 2)) : dbDst (dbSrc e) = dbSrc (dbDst e) :=
      Fin.tail_init_eq_init_tail e
    apply db_join
    rw [hc, ← hcb, ← hc, hca, hc]

private theorem db_cross (r : ℕ) (P : Bits r → Prop) (hP : ∃ v, P v) (hQ : ∃ v, ¬P v) :
    ∃ c : Bits (r + 1), P (dbSrc c) ∧ ¬P (dbDst c) := by
  classical
  by_contra h
  have step (e : Bits (r + 1)) : P (dbSrc e) → P (dbDst e) := by
    by_contra! hc
    exact h ⟨e, hc⟩
  obtain ⟨u, hu⟩ := hP
  obtain ⟨v, hv⟩ := hQ
  let stream (i : ℕ) : Bool :=
    if h : i < r then u ⟨i, h⟩ else if h' : i - r < r then v ⟨i - r, h'⟩ else false
  let window (i : ℕ) : Bits r := fun j => stream (i + j.val)
  have h0 : window 0 = u := by
    funext j
    simp [window, stream, j.isLt]
  have hr : window r = v := by
    funext j
    have hlt : ¬r + j.val < r := by omega
    simp [window, stream, hlt, j.isLt]
  have all (i : ℕ) : P (window i) := by
    induction i with
    | zero => rwa [h0]
    | succ i ih =>
      let edge : Bits (r + 1) := fun j => stream (i + j.val)
      have eq1 : dbSrc edge = window i := rfl
      have eq2 : dbDst edge = window (i + 1) := by
        funext j
        change stream (i + (j.val + 1)) = stream (i + 1 + j.val)
        rw [show i + (j.val + 1) = i + 1 + j.val by omega]
      exact eq2 ▸ step edge (eq1.symm ▸ ih)
  exact hv (hr ▸ all r)

private theorem db_degree_src (r : ℕ) (v : Bits r) :
    Degree dbSrc (Finset.univ : Finset (Bits (r + 1))) v = 2 := by
  classical
  have he : (Finset.univ : Finset (Bits (r + 1))).filter (fun e => dbSrc e = v) =
      {Fin.snoc v false, Fin.snoc v true} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h' := Fin.snoc_init_self e
      change Fin.snoc (dbSrc e) (e (Fin.last r)) = e at h'
      rw [h] at h'
      cases hv : e (Fin.last r) <;> simp [hv] at h' <;> tauto
    · rintro (rfl | rfl) <;> exact dbSrc_snoc _ _
  have hn : (Fin.snoc v false : Bits (r + 1)) ≠ Fin.snoc v true := by
    intro h
    have := congrFun h (Fin.last r)
    simpa using this
  unfold Degree
  simp [he, hn]

private theorem db_degree_dst (r : ℕ) (v : Bits r) :
    Degree dbDst (Finset.univ : Finset (Bits (r + 1))) v = 2 := by
  classical
  have he : (Finset.univ : Finset (Bits (r + 1))).filter (fun e => dbDst e = v) =
      {Fin.cons false v, Fin.cons true v} := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h' := Fin.cons_self_tail e
      change Fin.cons (e 0) (dbDst e) = e at h'
      rw [h] at h'
      cases hv : e 0 <;> simp [hv] at h' <;> tauto
    · rintro (rfl | rfl) <;> exact dbDst_cons _ _
  have hn : (Fin.cons false v : Bits (r + 1)) ≠ Fin.cons true v := by
    intro h
    have := congrFun h 0
    simpa using this
  unfold Degree
  simp [he, hn]

private theorem Path.finish {V E : Type} {src dst : E → V} {u v : V}
    (h : Path src dst u [] v) : u = v := by
  cases h
  rfl

private theorem path_lift {r : ℕ} {u : Bits r} {l : List (Bits (r + 1))} {f : Bits (r + 1)}
    (h : Path dbSrc dbDst u l (dbSrc f)) :
    ∃ p, Path dbSrc dbDst (l.headD f) p f ∧ p.map dbSrc = l := by
  induction l generalizing u with
  | nil => exact ⟨[], .nil f, rfl⟩
  | cons e l ih =>
    have ht := h.tail
    have he : dbDst e = dbSrc (l.headD f) := by
      cases l with
      | nil => exact ht.finish
      | cons e' l => exact ht.start
    obtain ⟨g, hg1, hg2⟩ := db_join he
    obtain ⟨p, hp, hpm⟩ := ih ht
    refine ⟨g :: p, ?_, by simp [hg1, hpm]⟩
    rw [List.headD_cons, ← hg1]
    exact Path.cons g (hg2.symm ▸ hp)

private def fiberEquiv {V E : Type} [DecidableEq V] (f : E → V) (t : Finset E) (v : V) :
    {x : t // f x.val = v} ≃ ↥(t.filter (fun e => f e = v)) where
  toFun x := ⟨x.val.val, Finset.mem_filter.mpr ⟨x.val.property, x.property⟩⟩
  invFun x := ⟨⟨x.val, (Finset.mem_filter.mp x.property).1⟩, (Finset.mem_filter.mp x.property).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- Lift to the next graph. The complement of s is balanced, so its incoming
-- and outgoing edges can be matched at each vertex. Each matched pair removes
-- one edge of the next graph, leaving equal positive degrees at every vertex.
private theorem db_balanced_extension {r : ℕ} (s : Finset (Bits (r + 1)))
    (hs : ∀ v, Degree dbSrc s v = Degree dbDst s v) :
    ∃ t : Finset (Bits (r + 2)), t.card = 2 ^ (r + 1) + s.card ∧
      (∀ v, Degree dbSrc t v = Degree dbDst t v) ∧ ∀ v, 0 < Degree dbSrc t v := by
  classical
  let T : Finset (Bits (r + 1)) := Finset.univ \ s
  have hT (v : Bits r) : Degree dbDst T v = Degree dbSrc T v := by
    have h1 := degree_sdiff dbSrc (Finset.subset_univ s) v
    have h2 := degree_sdiff dbDst (Finset.subset_univ s) v
    rw [db_degree_src] at h1
    rw [db_degree_dst] at h2
    have hv := hs v
    change Degree dbSrc T v + _ = _ at h1
    change Degree dbDst T v + _ = _ at h2
    omega
  let mid (v : Bits r) : {x : T // dbDst x.val = v} ≃ {x : T // dbSrc x.val = v} :=
    (fiberEquiv dbDst T v).trans ((Finset.equivOfCardEq (hT v)).trans (fiberEquiv dbSrc T v).symm)
  let mate : T ≃ T :=
    (Equiv.sigmaFiberEquiv (fun x : T => dbDst x.val)).symm.trans
      ((Equiv.sigmaCongrRight mid).trans (Equiv.sigmaFiberEquiv (fun x : T => dbSrc x.val)))
  have hm (x : T) : dbSrc (mate x).val = dbDst x.val := (mid _ ⟨x, rfl⟩).property
  choose pick hsrc hdst using (fun x : T => db_join (hm x).symm)
  have hi : Function.Injective pick := by
    intro x y h
    exact Subtype.ext ((hsrc x).symm.trans ((congrArg dbSrc h).trans (hsrc y)))
  let removed : Finset (Bits (r + 2)) := Finset.univ.image pick
  have hcard : removed.card = T.card := by simp [removed, Finset.card_image_of_injective _ hi]
  have hD (f : Bits (r + 2) → Bits (r + 1)) (g : T ≃ T) (he : ∀ x, f (pick x) = (g x).val)
      (v : Bits (r + 1)) : Degree f removed v = if v ∈ T then 1 else 0 := by
    unfold Degree
    by_cases hv : v ∈ T
    · let x := g.symm ⟨v, hv⟩
      have hx : f (pick x) = v := by rw [he]; simp [x]
      have eq : removed.filter (fun e => f e = v) = {pick x} := by
        ext e
        simp only [Finset.mem_filter, removed, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨y, rfl⟩, hy⟩
          apply congrArg pick
          apply g.injective
          apply Subtype.ext
          exact (he y).symm.trans (hy.trans (hx.symm.trans (he x)))
        · rintro rfl
          exact ⟨⟨x, rfl⟩, hx⟩
      simp [eq, hv]
    · have eq : removed.filter (fun e => f e = v) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e h
        obtain ⟨⟨x, _, rfl⟩, hx⟩ := Finset.mem_filter.mp h |>.imp_left Finset.mem_image.mp
        exact hv ((he x).symm.trans hx ▸ (g x).property)
      simp [eq, hv]
  let t := Finset.univ \ removed
  have hr (v : Bits (r + 1)) : Degree dbSrc t v + (if v ∈ T then 1 else 0) = 2 := by
    have h := degree_sdiff dbSrc (Finset.subset_univ removed) v
    rw [hD dbSrc (Equiv.refl _) hsrc, db_degree_src] at h
    exact h
  have hd (v : Bits (r + 1)) : Degree dbDst t v + (if v ∈ T then 1 else 0) = 2 := by
    have h := degree_sdiff dbDst (Finset.subset_univ removed) v
    rw [hD dbDst mate hdst, db_degree_dst] at h
    exact h
  refine ⟨t, ?_, fun v => Nat.add_right_cancel ((hr v).trans (hd v).symm), ?_⟩
  · have h1 : T.card = 2 ^ (r + 1) - s.card := by
      simp [T, Finset.card_sdiff_of_subset, bits_card]
    have h2 : t.card = 2 ^ (r + 2) - removed.card := by
      simp [t, Finset.card_sdiff_of_subset, bits_card]
    have h3 : s.card ≤ 2 ^ (r + 1) := by
      simpa [bits_card] using Finset.card_le_univ s
    rw [h2, hcard, h1, pow_succ]
    omega
  · intro v
    have h := hr v
    split at h <;> omega

-- Short circuits lift through the overlap of consecutive edges. Longer
-- circuits use a balanced extension and the degree-preserving splice.
private theorem db_circuit (r n : ℕ) (hn : 0 < n) (hmax : n ≤ 2 ^ (r + 1)) :
    ∃ (l : List (Bits (r + 1))) (v : Bits r),
      l.length = n ∧ l.Nodup ∧ Path dbSrc dbDst v l v ∧
        (2 ^ r ≤ n → ∀ w, ∃ e ∈ l, dbSrc e = w) := by
  classical
  induction r generalizing n with
  | zero =>
    let v : Bits 0 := fun _ => false
    let f : Bits 1 := fun _ => false
    let t : Bits 1 := fun _ => true
    have hf : dbSrc f = v := Subsingleton.elim _ _
    have hf' : dbDst f = v := Subsingleton.elim _ _
    have ht : dbSrc t = v := Subsingleton.elim _ _
    have ht' : dbDst t = v := Subsingleton.elim _ _
    have hne : f ≠ t := fun e => Bool.false_ne_true (congrFun e 0)
    simp only [Nat.zero_add, pow_one] at hmax
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · refine ⟨[f], v, rfl, by simp, ?_, fun _ w => ⟨f, by simp, Subsingleton.elim _ _⟩⟩
      exact hf ▸ Path.cons f (.nil _)
    · refine ⟨[f, t], v, rfl, by simp [hne], ?_, fun _ w => ⟨f, by simp, Subsingleton.elim _ _⟩⟩
      have hpt : Path dbSrc dbDst v [t] v := by
        simpa only [ht, ht'] using Path.cons (src := @dbSrc 0) t (Path.nil (dbDst t))
      rw [← hf]
      exact Path.cons f (by rwa [hf, hf'])
  | succ r ih =>
    by_cases hsmall : n ≤ 2 ^ (r + 1)
    · obtain ⟨l, v, hlen, hl, hp, _⟩ := ih n hn hsmall
      cases l with
      | nil => simp at hlen; omega
      | cons e l =>
        have hv := hp.start
        subst v
        obtain ⟨p, hp', hpm⟩ := path_lift (f := e) hp
        have plen : p.length = n := by simpa [hlen] using congrArg List.length hpm
        have hpN : p.Nodup := List.Nodup.of_map dbSrc (hpm.symm ▸ hl)
        refine ⟨p, e, plen, hpN, hp', ?_⟩
        intro hcov w
        have hall : ((e :: l).toFinset : Finset (Bits (r + 1))) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [List.toFinset_card_of_nodup hl, hlen, bits_card]
          omega
        have hw : w ∈ e :: l := by
          apply List.mem_toFinset.mp
          rw [hall]
          exact Finset.mem_univ _
        exact List.mem_map.mp (hpm.symm ▸ hw)
    · let m := n - 2 ^ (r + 1)
      have hm0 : 0 < m := by omega
      have hm1 : m ≤ 2 ^ (r + 1) := by rw [pow_succ] at hmax; omega
      obtain ⟨l, v, hlen, hl, hp, _⟩ := ih m hm0 hm1
      obtain ⟨t, ht, htbal, htcov⟩ := db_balanced_extension l.toFinset (hp.balanced hl)
      have htN : t.card = n := by
        rw [List.toFinset_card_of_nodup hl, hlen] at ht
        omega
      have htne : t.Nonempty := Finset.card_pos.mp (htN.symm ▸ hn)
      obtain ⟨p, w, hpn, hP, hpath, hcov⟩ :=
        spanning_circuit dbSrc dbDst t htne htbal htcov (db_cross _) (db_rect _)
      exact ⟨p, w, hpn.trans htN, hP, hpath, fun _ => hcov⟩

private def slice (w : List Bool) (k i : ℕ) : List Bool := (w.drop i).take k

private def allFactors (r : ℕ) (w : List Bool) : Prop :=
  ∀ u : List Bool, u.length = r → ∃ i : ℕ, i + r ≤ w.length ∧ slice w r i = u

private def distinctFactors (r : ℕ) (w : List Bool) : Prop :=
  ∀ i j : ℕ, i + r ≤ w.length → j + r ≤ w.length → slice w r i = slice w r j → i = j

private def zeros (r : ℕ) (w : List Bool) : Prop := w.take r = List.replicate r false

private def pathWord {r : ℕ} (l : List (Bits (r + 1))) (v : Bits r) : List Bool :=
  l.map (fun e => e 0) ++ List.ofFn v

private theorem pathWord_length {r : ℕ} (l : List (Bits (r + 1))) (v : Bits r) :
    (pathWord l v).length = l.length + r := by simp [pathWord]

private theorem pathWord_edge {r : ℕ} {l : List (Bits (r + 1))} {u v : Bits r}
    (h : Path dbSrc dbDst u l v) :
    (pathWord l v).take r = List.ofFn u ∧
      ∀ i (hi : i < l.length), slice (pathWord l v) (r + 1) i = List.ofFn l[i] := by
  induction h with
  | nil u => simp [pathWord]
  | @cons e l' v' h ih =>
    have he : (pathWord (e :: l') v').take (r + 1) = List.ofFn e := by
      rw [List.ofFn_succ]
      exact congrArg (List.cons (e 0)) ih.1
    refine ⟨?_, ?_⟩
    · have ht : (pathWord (e :: l') v').take r =
          ((pathWord (e :: l') v').take (r + 1)).take r := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [ht, he, List.ofFn_succ']
      simp [dbSrc, Fin.init] <;> rfl
    · intro i hi
      cases i with
      | zero => exact he
      | succ i => exact ih.2 i (by simpa using hi)

private theorem pathWord_vertices {r : ℕ} {l : List (Bits (r + 1))} {u v : Bits r}
    (h : Path dbSrc dbDst u l v) {x : Bits r} :
    x = v ∨ (∃ e ∈ l, dbSrc e = x) →
    ∃ i ≤ l.length, slice (pathWord l v) r i = List.ofFn x := by
  intro hx
  induction h with
  | nil u =>
    rcases hx with rfl | ⟨e, he, _⟩
    · exact ⟨0, by simp, by simp [slice, pathWord]⟩
    · simp at he
  | cons e h ih =>
    rcases hx with rfl | ⟨a, ha, haEq⟩
    · obtain ⟨i, hi, heq⟩ := ih (Or.inl rfl)
      exact ⟨i + 1, by simpa using hi, heq⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨0, Nat.zero_le _, haEq ▸ (pathWord_edge (Path.cons a h)).1⟩
      · obtain ⟨i, hi, heq⟩ := ih (Or.inr ⟨a, ha, haEq⟩)
        exact ⟨i + 1, by simpa using hi, heq⟩

private theorem Path.rotate_to {V E : Type} [DecidableEq E] {src dst : E → V}
    {v : V} {l : List E} (hp : Path src dst v l v) (hn : l.Nodup) {e : E} (he : e ∈ l) :
    ∃ q, (e :: q).Perm l ∧ (e :: q).Nodup ∧ Path src dst (src e) (e :: q) (src e) := by
  obtain ⟨p, q, h⟩ := List.mem_iff_append.mp he
  refine ⟨q ++ p, ?_, ?_, .cons e (h ▸ hp).rotate⟩
  · rw [h]
    exact List.perm_append_comm (l₁ := e :: q) (l₂ := p)
  · rw [h] at hn
    exact List.perm_append_comm.nodup_iff.mp hn

-- Put the zero loop first. If it was absent, insert it first and omit the
-- last edge. Its source remains the endpoint and still occurs in the word.
private theorem zero_trail (r L : ℕ) (hL : 2 ^ r ≤ L) (hU : L ≤ 2 ^ (r + 1)) :
    ∃ (q : List (Bits (r + 1))) (v : Bits r),
      ((fun _ => false) :: q).length = L ∧ ((fun _ => false) :: q).Nodup ∧
        Path dbSrc dbDst (fun _ => false) ((fun _ => false) :: q) v ∧
        ∀ w, w = v ∨ ∃ e ∈ ((fun _ => false) :: q), dbSrc e = w := by
  classical
  let z : Bits (r + 1) := fun _ => false
  have hz : dbSrc z = dbDst z := rfl
  have hpos : 0 < 2 ^ r := by positivity
  obtain ⟨l, u, hlen, hn, hp, hall⟩ := db_circuit r L (hpos.trans_le hL) hU
  by_cases h : z ∈ l
  · obtain ⟨q, hperm, hnd, hpath⟩ := hp.rotate_to hn h
    refine ⟨q, dbSrc z, hperm.length_eq.trans hlen, hnd, hpath, fun w => Or.inr ?_⟩
    obtain ⟨e, he, heq⟩ := hall hL w
    exact ⟨e, hperm.mem_iff.mpr he, heq⟩
  · obtain ⟨e, he, es⟩ := hall hL (dbSrc z)
    obtain ⟨q, hperm, hnd, hpath⟩ := hp.rotate_to hn he
    let p := (e :: q).dropLast
    let f := (e :: q).getLast (by simp)
    have hpf : p ++ [f] = e :: q := List.dropLast_append_getLast (by simp)
    obtain ⟨v, hp', hf⟩ := Path.split (hpf.symm ▸ hpath)
    have hf' := hf.start
    have hpn : p.Nodup := (List.nodup_append.mp (hpf.symm ▸ hnd)).1
    have hzz : z ∉ p := by
      intro hzp
      exact h (hperm.mem_iff.mp (hpf ▸ List.mem_append_left _ hzp))
    have heqlen := hperm.length_eq.trans hlen
    have hpp := congrArg List.length hpf
    refine ⟨p, v, ?_, List.nodup_cons.mpr ⟨hzz, hpn⟩, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at hpp heqlen ⊢
      omega
    · exact .cons z (hz ▸ (es ▸ hp'))
    · intro w
      obtain ⟨a, ha, haEq⟩ := hall hL w
      have ha' := hperm.mem_iff.mpr ha
      rw [← hpf, List.mem_append, List.mem_singleton] at ha'
      rcases ha' with ha' | rfl
      · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha', haEq⟩
      · exact Or.inl (haEq.symm.trans hf'.symm)

private theorem optimal_word_exists (r L : ℕ) (hL : 2 ^ r ≤ L) (hU : L ≤ 2 ^ (r + 1)) :
    ∃ w : List Bool, w.length = L + r ∧ zeros (r + 1) w ∧
      allFactors r w ∧ distinctFactors (r + 1) w := by
  obtain ⟨q, v, hlen, hn, hp, hcov⟩ := zero_trail r L hL hU
  let l : List (Bits (r + 1)) := (fun _ => false) :: q
  let w := pathWord l v
  have hw : w.length = L + r := by rw [pathWord_length, hlen]
  have hzero : w.take (r + 1) = List.replicate (r + 1) false := by
    have h := (pathWord_edge hp).2 0 (by simp)
    change w.take (r + 1) = List.ofFn (fun _ : Fin (r + 1) => false) at h
    simpa only [List.ofFn_const] using h
  refine ⟨w, hw, hzero, ?_, ?_⟩
  · intro u hu
    let x : Bits r := fun i => u[i.val]'(hu.symm ▸ i.isLt)
    have hx : List.ofFn x = u := by
      apply List.ext_getElem
      · simpa using hu.symm
      · intro i h1 h2
        simp [x]
    obtain ⟨i, hi, heq⟩ := pathWord_vertices hp (hcov x)
    exact ⟨i, by rw [hw]; omega, heq.trans hx⟩
  · intro i j hi hj hij
    have hil : i < l.length := by rw [hlen]; omega
    have hjl : j < l.length := by rw [hlen]; omega
    have h1 := (pathWord_edge hp).2 i hil
    have h2 := (pathWord_edge hp).2 j hjl
    rw [h1, h2, List.ofFn_inj] at hij
    exact hn.getElem_inj_iff.mp hij

private def factors (w : List Bool) (k : ℕ) : Finset (List Bool) :=
  (Finset.range (w.length + 1 - k)).image (slice w k)

private def words (k : ℕ) : Finset (List Bool) :=
  (Finset.univ : Finset (Bits k)).image List.ofFn

private theorem mem_words {k : ℕ} {u : List Bool} : u ∈ words k ↔ u.length = k := by
  simp only [words, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩
    simp
  · intro hu
    let f : Bits k := fun i => u[i.val]'(hu.symm ▸ i.isLt)
    refine ⟨f, List.ext_getElem (by simpa using hu.symm) ?_⟩
    intro i hi hj
    simp [f]

private theorem words_card (k : ℕ) : (words k).card = 2 ^ k := by
  rw [words, Finset.card_image_of_injective _ List.ofFn_injective, Finset.card_univ, bits_card]

private theorem mem_factors {w u : List Bool} {k : ℕ} :
    u ∈ factors w k ↔ ∃ i : ℕ, i + k ≤ w.length ∧ slice w k i = u := by
  simp only [factors, Finset.mem_image, Finset.mem_range]
  exact exists_congr fun i => and_congr_left' (by omega)

private theorem slice_len {w : List Bool} {i k : ℕ} (hi : i + k ≤ w.length) :
    (slice w k i).length = k := by
  simp [slice, Nat.min_eq_left (show k ≤ w.length - i by omega)]

private theorem factors_subset (w : List Bool) (k : ℕ) : factors w k ⊆ words k := by
  intro u hu
  obtain ⟨i, hi, rfl⟩ := mem_factors.mp hu
  exact mem_words.mpr (slice_len hi)

private theorem all_iff_card (w : List Bool) (k : ℕ) :
    allFactors k w ↔ (factors w k).card = 2 ^ k := by
  rw [← words_card k]
  constructor
  · intro h
    have he : factors w k = words k := Finset.Subset.antisymm (factors_subset w k)
      (fun u hu => mem_factors.mpr (h u (mem_words.mp hu)))
    rw [he]
  · intro h u hu
    have he := Finset.eq_of_subset_of_card_le (factors_subset w k) h.ge
    exact mem_factors.mp (he.symm ▸ mem_words.mpr hu)

private theorem distinct_iff_card {w : List Bool} {k : ℕ} :
    distinctFactors k w ↔ (factors w k).card = w.length + 1 - k := by
  have h := Finset.card_image_iff (s := Finset.range (w.length + 1 - k)) (f := slice w k)
  rw [Finset.card_range] at h
  rw [factors, h]
  simp only [Set.InjOn, Finset.mem_coe, Finset.mem_range, distinctFactors]
  exact ⟨fun h i hi j hj => h i j (by omega) (by omega),
    fun h i j hi hj => h (by omega : i < _) (by omega : j < _)⟩

private theorem take_slice (w : List Bool) (i : ℕ) {k l : ℕ} (h : k ≤ l) :
    (slice w l i).take k = slice w k i := by
  simp [slice, List.take_take, Nat.min_eq_left h]

private theorem all_mono {w : List Bool} {k r : ℕ} (h : k ≤ r) (hw : allFactors r w) :
    allFactors k w := by
  intro u hu
  obtain ⟨i, hi, heq⟩ := hw (u ++ List.replicate (r - k) false) (by simp [hu]; omega)
  have hh := congrArg (List.take k) heq
  rw [take_slice _ _ h, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at hh
  exact ⟨i, by omega, hh⟩

private theorem distinct_mono {w : List Bool} {r k : ℕ} (h : r ≤ k) (hw : distinctFactors r w) :
    distinctFactors k w := by
  intro i j hi hj hij
  exact hw i j (by omega) (by omega) (by simpa only [take_slice _ _ h] using congrArg (List.take r) hij)

private theorem blocks_eq_sum (w : List Bool) :
    nblocks w = ∑ k ∈ Finset.range (w.length + 1), (factors w k).card := by
  have eq (k : ℕ) : (blocks w).filter (fun u => u.length = k) = factors w k := by
    ext u
    rw [Finset.mem_filter, mem_factors]
    constructor
    · rintro ⟨hu, huk⟩
      simp only [blocks, Finset.mem_image, Finset.mem_filter, Prod.exists] at hu
      obtain ⟨i, j, ⟨hm, hij⟩, heq⟩ := hu
      have ⟨hi, hj⟩ := Finset.mem_product.mp hm
      simp only [Finset.mem_range] at hi hj
      change i ≤ j at hij
      have hle : i + (j - i) ≤ w.length := by omega
      have hl := slice_len hle
      change slice w (j-i) i = u at heq
      rw [heq, huk] at hl
      exact ⟨i, by omega, hl ▸ heq⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨?_, slice_len hi⟩
      simp only [blocks, Finset.mem_image, Finset.mem_filter, Prod.exists]
      exact ⟨i, i + k, ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by change i ≤ i + k; omega⟩, by simp [slice]⟩
  unfold nblocks
  rw [Finset.card_eq_sum_card_fiberwise (f := List.length) (t := Finset.range (w.length + 1))]
  · simp only [eq]
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_range]
    have hu' : u ∈ blocks w := hu
    simp only [blocks, Finset.mem_image, Finset.mem_filter, Prod.exists] at hu'
    obtain ⟨i, j, ⟨hm, hij⟩, rfl⟩ := hu'
    have ⟨hi, hj⟩ := Finset.mem_product.mp hm
    simp only [Finset.mem_range] at hi hj
    change i ≤ j at hij
    simp only [List.length_take, List.length_drop]
    omega

private def optimal (w : List Bool) : Prop :=
  ∀ u : List Bool, u.length = w.length → nblocks u ≤ nblocks w

private def phase (r n : ℕ) : Prop := 2 ^ r + r ≤ n ∧ n ≤ 2 ^ (r + 1) + r

private theorem phase_word {r n : ℕ} (h : phase r n) :
    ∃ w : List Bool, w.length = n ∧ zeros (r + 1) w ∧ allFactors r w ∧
      distinctFactors (r + 1) w := by
  obtain ⟨hlo, hhi⟩ := h
  have hr : r ≤ n := by omega
  have hlo' : 2 ^ r ≤ n - r := by omega
  have hhi' : n - r ≤ 2 ^ (r + 1) := by omega
  obtain ⟨w, hlen, hw⟩ := optimal_word_exists r (n - r) hlo' hhi'
  exact ⟨w, hlen.trans (Nat.sub_add_cancel hr), hw⟩

private def bound (r n k : ℕ) : ℕ := if k ≤ r then 2 ^ k else n + 1 - k

private theorem factor_bound (r k : ℕ) (w : List Bool) :
    (factors w k).card ≤ bound r w.length k := by
  unfold bound
  split
  · rw [← words_card]
    exact Finset.card_le_card (factors_subset w k)
  · exact Finset.card_image_le.trans_eq (Finset.card_range (w.length + 1 - k))

private theorem factor_bound_attained {r : ℕ} {w : List Bool}
    (ha : allFactors r w) (hd : distinctFactors (r + 1) w) (k : ℕ) :
    (factors w k).card = bound r w.length k := by
  unfold bound
  split
  · exact (all_iff_card _ _).mp (all_mono ‹k ≤ r› ha)
  · exact distinct_iff_card.mp (distinct_mono (by omega) hd)

-- The crux gives a word attaining the cardinality bound at every length.
-- Every maximizer must attain each bound, since its score is their sum.
private theorem optimal_iff {r : ℕ} {w : List Bool} (h : phase r w.length) :
    optimal w ↔ allFactors r w ∧ distinctFactors (r + 1) w := by
  constructor
  · intro hw
    obtain ⟨u, hu, _, ha, hd⟩ := phase_word h
    have hs := hw u hu
    rw [blocks_eq_sum, blocks_eq_sum, hu] at hs
    simp only [factor_bound_attained ha hd, hu] at hs
    have heq (k : ℕ) (hk : k ≤ w.length) : (factors w k).card = bound r w.length k := by
      by_contra hne
      have hlt := lt_of_le_of_ne (factor_bound r k w) hne
      have hsum := Finset.sum_lt_sum (s := Finset.range (w.length + 1)) (fun i _ => factor_bound r i w)
        ⟨k, Finset.mem_range.mpr (by omega), hlt⟩
      exact (not_lt_of_ge hs) hsum
    have hr : r + 1 ≤ w.length := by
      have hlo := h.1
      have hp : 0 < 2 ^ r := by positivity
      omega
    constructor
    · exact (all_iff_card _ _).mpr (by simpa [bound] using heq r (by omega))
    · exact distinct_iff_card.mpr (by simpa [bound] using heq (r + 1) hr)
  · rintro ⟨ha, hd⟩ u hu
    rw [blocks_eq_sum, blocks_eq_sum, hu]
    simp only [factor_bound_attained ha hd]
    exact Finset.sum_le_sum fun i _ => hu ▸ factor_bound r i u

private theorem word_length (n m : ℕ) : (word n m).length = n := by simp [word]

private theorem word_succ (n m : ℕ) :
    word (n + 1) m = ((m / 2 ^ n) % 2 == 1) :: word n m := by
  unfold word
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  change ((m / 2 ^ (n + 1 - 1 - (i + 1))) % 2 == 1) = _
  rw [show n + 1 - 1 - (i + 1) = n - 1 - i by omega]

private theorem word_add_pow (n m : ℕ) : word n (m + 2 ^ n) = word n m := by
  unfold word
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  let p := n - 1 - i
  let q := n - p - 1
  have hn : n = (q + 1) + p := by omega
  have hp : 0 < 2 ^ p := by positivity
  have hpow : 2 ^ n = 2 ^ (q + 1) * 2 ^ p := by
    rw [← pow_add, ← hn]
  change (((m + 2 ^ n) / 2 ^ p) % 2 == 1) = ((m / 2 ^ p) % 2 == 1)
  rw [hpow, Nat.mul_comm (2 ^ (q + 1)), Nat.add_mul_div_left _ _ hp]
  simp [pow_succ, Nat.add_mod]

private theorem word_cons_zero {n m : ℕ} (h : m < 2 ^ n) :
    word (n + 1) m = false :: word n m := by
  simp [word_succ, Nat.div_eq_of_lt h]

private theorem word_coding (w : List Bool) : ∃ m < 2 ^ w.length, word w.length m = w := by
  induction w with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons b w ih =>
    obtain ⟨m, hm, hw⟩ := ih
    cases b with
    | false =>
      refine ⟨m, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]; omega
      · rw [List.length_cons, word_cons_zero hm, hw]
    | true =>
      refine ⟨m + 2 ^ w.length, ?_, ?_⟩
      · simp only [List.length_cons, pow_succ]; omega
      · have hp : 0 < 2 ^ w.length := by positivity
        have hdiv : (m + 2 ^ w.length) / 2 ^ w.length = 1 := by
          conv_lhs => rw [← Nat.one_mul (2 ^ w.length)]
          simp [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hm]
        rw [List.length_cons, word_succ, word_add_pow, hw, hdiv]
        rfl

private theorem word_zeros_iff {n m k : ℕ} (hk : k ≤ n) (hm : m < 2 ^ n) :
    zeros k (word n m) ↔ m < 2 ^ (n - k) := by
  induction k generalizing n with
  | zero => simp [zeros, hm]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have hk' : k ≤ n := by omega
      simp only [zeros, word_succ n, List.take_succ_cons, List.replicate_succ, List.cons.injEq]
      change (((m / 2 ^ n) % 2 == 1) = false ∧ zeros k (word n m)) ↔ m < 2 ^ (n + 1 - (k + 1))
      rw [show n + 1 - (k + 1) = n - k by omega]
      have hPow : 2 ^ (n - k) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
      by_cases h : m < 2 ^ n
      · simp [Nat.div_eq_of_lt h, ih hk' h]
      · have hp : 0 < 2 ^ n := by positivity
        have hl := (Nat.le_div_iff_mul_le hp).mpr (show 1 * 2 ^ n ≤ m by omega)
        have hu := (Nat.div_lt_iff_lt_mul hp).mpr (show m < 2 * 2 ^ n by rw [pow_succ] at hm; omega)
        have he : m / 2 ^ n = 1 := by omega
        have hf : ¬ m < 2 ^ (n - k) := by omega
        simp [he, hf]

private theorem score_pos (w : List Bool) : 0 < nblocks w := by
  apply Finset.card_pos.mpr
  use []
  apply Finset.mem_image.mpr
  refine ⟨(0, 0), ?_, rfl⟩
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, le_rfl⟩

private theorem fold_scan_spec (n : ℕ) (l : List ℕ) (acc : ℕ × ℕ)
    (ha : acc.1 = nblocks (word n acc.2)) (hord : l.Pairwise (· ≤ ·))
    (hacc : ∀ m ∈ l, acc.2 ≤ m) :
    let out := l.foldl (scan n) acc
    out.1 = nblocks (word n out.2) ∧ (out.2 = acc.2 ∨ out.2 ∈ l) ∧
      ∀ m ∈ acc.2 :: l, nblocks (word n m) ≤ out.1 ∧
        (nblocks (word n m) = out.1 → out.2 ≤ m) := by
  induction l generalizing acc with
  | nil => simp [ha]
  | cons m l ih =>
    let s := nblocks (word n m)
    let next := scan n acc m
    have hs : next.1 = nblocks (word n next.2) := by
      unfold next scan
      split <;> simp [ha]
    have hnm : next.2 = acc.2 ∨ next.2 = m := by
      unfold next scan
      split <;> simp
    have hn : ∀ j ∈ l, next.2 ≤ j := by
      intro j hj
      rcases hnm with h | h
      · rw [h]; exact hacc j (List.mem_cons_of_mem _ hj)
      · rw [h]; exact (List.pairwise_cons.mp hord).1 _ hj
    obtain ⟨hval, hwhere, hopt⟩ := ih next hs (List.pairwise_cons.mp hord).2 hn
    have hnext : ∀ j ∈ [acc.2, m], nblocks (word n j) ≤ next.1 ∧
        (nblocks (word n j) = next.1 → next.2 ≤ j) := by
      intro j hj
      have hm := hacc m (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      by_cases hlt : acc.1 < nblocks (word n m)
      · have heq : next = (nblocks (word n m), m) := by
          simp only [next, scan, if_pos hlt]
        rw [heq]
        rcases hj with hj | hj
        · subst j
          exact ⟨ha.ge.trans (le_of_lt hlt), fun he => False.elim (hlt.ne (ha.trans he))⟩
        · subst j
          exact ⟨le_rfl, fun _ => le_rfl⟩
      · have heq : next = acc := by
          simp only [next, scan, if_neg hlt]
        rw [heq]
        rcases hj with hj | hj
        · subst j
          exact ⟨ha.ge, fun _ => le_rfl⟩
        · subst j
          exact ⟨Nat.le_of_not_gt hlt, fun _ => hm⟩
    dsimp only [List.foldl_cons]
    change (l.foldl (scan n) next).1 = _ ∧ _ ∧ _
    refine ⟨hval, ?_, ?_⟩
    · rcases hwhere with h | h
      · rcases hnm with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (List.mem_cons.mpr (Or.inl (h.trans h')))
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with hj | hj | hj
      all_goals try exact hopt j (List.mem_cons_of_mem _ hj)
      all_goals
        have h0 := hnext j (by simp [hj])
        have h1 := hopt next.2 (by simp)
        rw [← hs] at h1
        refine ⟨h0.1.trans h1.1, fun he => ?_⟩
        have he' : nblocks (word n j) = (l.foldl (scan n) next).1 := he
        exact (h1.2 (Nat.le_antisymm h1.1 (he'.ge.trans h0.1))).trans
          (h0.2 (Nat.le_antisymm h0.1 (h1.1.trans he'.ge)))

private theorem scan_result (n : ℕ) :
    a n < 2 ^ n ∧ ∀ m < 2 ^ n, nblocks (word n m) ≤ nblocks (word n (a n)) ∧
      (nblocks (word n m) = nblocks (word n (a n)) → a n ≤ m) := by
  have hp : 0 < 2 ^ n := by positivity
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hp)
  let l := (List.range k).map Nat.succ
  have hr : List.range (2 ^ n) = 0 :: l := by rw [hk, List.range_succ_eq_map]
  have ho : (0 :: l).Pairwise (· ≤ ·) := by
    rw [← hr]
    exact List.pairwise_le_range
  let init := (nblocks (word n 0), 0)
  have hinit : scan n (0, 0) 0 = init := by simp [scan, init, score_pos]
  have hspec := fold_scan_spec n l init rfl (List.pairwise_cons.mp ho).2 (fun m _ => Nat.zero_le m)
  have hout : a n = (l.foldl (scan n) init).2 := by rw [a, hr, List.foldl_cons, hinit]
  obtain ⟨hv, hmem, hopt⟩ := hspec
  rw [hout]
  refine ⟨?_, fun m hm => ?_⟩
  · apply List.mem_range.mp
    rw [hr]
    simpa only [List.mem_cons] using hmem
  · rw [← hv]
    exact hopt m (hr ▸ List.mem_range.mpr hm)

private theorem chosen_optimal (n : ℕ) : optimal (word n (a n)) := by
  intro w hw
  rw [word_length] at hw
  obtain ⟨m, hm, he⟩ := word_coding w
  rw [hw] at hm he
  rw [← he]
  exact ((scan_result n).2 m hm).1

private theorem phase_lower (r : ℕ) : 2 ^ r + r ≤ 2 ^ (r + 1) + r := by
  rw [pow_succ]
  omega

private theorem phase_exists (n : ℕ) (hn : 0 < n) : ∃ r, phase r n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst n
      exact ⟨0, by norm_num [phase]⟩
    obtain ⟨r, hlo, hhi⟩ := ih (by omega)
    by_cases h : n + 1 ≤ 2 ^ (r + 1) + r
    · exact ⟨r, by omega, h⟩
    · have he : n + 1 = 2 ^ (r + 1) + (r + 1) := by omega
      exact ⟨r + 1, he.ge, he.le.trans (phase_lower (r + 1))⟩

private theorem zeros_mono {w : List Bool} {j k : ℕ} (h : j ≤ k) (hz : zeros k w) :
    zeros j w := by
  have hh := congrArg (List.take j) hz
  simp only [zeros, List.take_take, List.take_replicate, Nat.min_eq_left h] at hh ⊢
  exact hh

private theorem zeros_cons {w : List Bool} {b : Bool} {k : ℕ} :
    zeros (k + 1) (b :: w) ↔ b = false ∧ zeros k w := by
  simp only [zeros, List.take_succ_cons, List.replicate_succ, List.cons.injEq]

private theorem no_extra_zero {r : ℕ} {w : List Bool} (hLen : r + 2 ≤ w.length)
    (hd : distinctFactors (r + 1) w) : ¬zeros (r + 2) w := by
  intro hz
  cases w with
  | nil => simp at hLen
  | cons b w =>
    have hz' := (zeros_cons.mp hz).2
    have hz0 := zeros_mono (Nat.le_succ (r + 1)) hz
    have he : slice (b :: w) (r + 1) 0 = slice (b :: w) (r + 1) 1 := hz0.trans hz'.symm
    have h := hd 0 1 (by omega) (by omega) he
    omega

private theorem chosen_le (n m : ℕ) (hm : m < 2 ^ n) (h : optimal (word n m)) : a n ≤ m := by
  have hh := (scan_result n).2 m hm
  have he := h (word n (a n)) (by simp [word_length])
  exact hh.2 (Nat.le_antisymm hh.1 he)

private theorem optimal_chosen_iff {r n : ℕ} (h : phase r n) :
    allFactors r (word n (a n)) ∧ distinctFactors (r + 1) (word n (a n)) :=
  (optimal_iff (by simpa [word_length] using h)).mp (chosen_optimal n)

private theorem chosen_zeros {r n : ℕ} (h : phase r n) : zeros (r + 1) (word n (a n)) := by
  obtain ⟨w, hlen, hz, ha, hd⟩ := phase_word h
  obtain ⟨m, hm, he⟩ := word_coding w
  rw [hlen] at hm he
  have hw : optimal w := (optimal_iff (by simpa [hlen] using h)).mpr ⟨ha, hd⟩
  have hle := chosen_le n m hm (he.symm ▸ hw)
  have hr : r + 1 ≤ n := by
    have hlow := h.1
    have hp : 0 < 2 ^ r := by positivity
    omega
  have hh := (word_zeros_iff hr hm).mp (he.symm ▸ hz)
  exact (word_zeros_iff hr (scan_result n).1).mpr (hle.trans_lt hh)

private theorem prepend_boundary {r : ℕ} {w : List Bool}
    (hLen : w.length = 2 ^ (r + 1) + r) (hd : distinctFactors (r + 1) w) :
    allFactors (r + 1) (false :: w) ∧ distinctFactors (r + 2) (false :: w) := by
  have hall : allFactors (r + 1) w := by
    apply (all_iff_card _ _).mpr
    rw [distinct_iff_card.mp hd, hLen, Nat.add_assoc, Nat.add_sub_cancel]
  constructor
  · intro u hu
    obtain ⟨i, hi, he⟩ := hall u hu
    exact ⟨i + 1, by simp only [List.length_cons]; omega, he⟩
  · intro i j hi hj he
    have dropSlice (i : ℕ) : (slice (false :: w) (r + 2) i).drop 1 = slice w (r + 1) i := by
      simp [slice, List.drop_take, List.drop_drop, Nat.add_comm]
    simp only [List.length_cons] at hi hj
    apply hd i j (by omega) (by omega)
    simpa only [dropSlice] using congrArg (List.drop 1) he

private theorem drop_boundary {r : ℕ} {w : List Bool}
    (hLen : w.length = 2 ^ (r + 1) + r)
    (ha : allFactors (r + 1) (false :: w)) (hz : zeros (r + 2) (false :: w)) :
    allFactors r w ∧ distinctFactors (r + 1) w := by
  have hall : allFactors (r + 1) w := by
    intro u hu
    obtain ⟨i, hi, he⟩ := ha u hu
    simp only [List.length_cons] at hi
    cases i with
    | zero =>
      have h0 := zeros_mono (Nat.le_succ (r + 1)) hz
      have h1 := (zeros_cons.mp hz).2
      have hp : 0 < 2 ^ r := by positivity
      exact ⟨0, by omega, h1.trans (h0.symm.trans he)⟩
    | succ i => exact ⟨i, by omega, he⟩
  refine ⟨all_mono (Nat.le_succ r) hall, distinct_iff_card.mpr ?_⟩
  rw [(all_iff_card _ _).mp hall, hLen, Nat.add_assoc, Nat.add_sub_cancel]

-- At the boundary, prepending zero and deleting the leading zero
-- preserve optimality in the two directions. Compare the least encodings.
private theorem equality_at_boundary (r : ℕ) :
    a ((2 ^ (r + 1) + r) + 1) = a (2 ^ (r + 1) + r) := by
  let n := 2 ^ (r + 1) + r
  change a (n + 1) = a n
  have hpow : 0 < 2 ^ (r + 1) := by positivity
  have hOld : phase r n := ⟨phase_lower r, le_rfl⟩
  have hNew : phase (r + 1) (n + 1) := by
    have he : n + 1 = 2 ^ (r + 1) + (r + 1) := by simp [n, Nat.add_assoc]
    exact ⟨he.ge, he.le.trans (phase_lower (r + 1))⟩
  have hwOld : word (n + 1) (a n) = false :: word n (a n) := word_cons_zero (scan_result n).1
  have wOld := (optimal_chosen_iff hOld).2
  have hzNew := chosen_zeros hNew
  have hz1 : zeros 1 (word (n + 1) (a (n + 1))) := zeros_mono (by omega) hzNew
  have hbound : a (n + 1) < 2 ^ n := by
    have hh := (word_zeros_iff (by omega : 1 ≤ n + 1) (scan_result (n + 1)).1).mp hz1
    simpa using hh
  have hwNew := word_cons_zero hbound
  have hpNew := (optimal_chosen_iff hNew).1
  rw [hwNew] at hpNew hzNew
  apply Nat.le_antisymm
  · apply chosen_le _ _ ((scan_result n).1.trans_le _)
    · rw [hwOld]
      apply (optimal_iff (by simpa [word_length] using hNew)).mpr
      exact prepend_boundary (by simp [word_length, n]) wOld
    · rw [pow_succ]
      omega
  · apply chosen_le _ _ hbound
    apply (optimal_iff (by simpa [word_length] using hOld)).mpr
    exact drop_boundary (by simp [word_length, n]) hpNew hzNew

-- An unchanged encoding would prepend one more zero and repeat the
-- all-zero factor of length r + 1.
private theorem no_equality_in_phase {r n : ℕ} (hn : 1 ≤ n)
    (hOld : phase r n) (hNew : phase r (n + 1)) :
    a (n + 1) ≠ a n := by
  intro he
  have hz := chosen_zeros hOld
  have hz' : zeros (r + 2) (word (n + 1) (a (n + 1))) := by
    rw [he, word_cons_zero (scan_result n).1]
    exact zeros_cons.mpr ⟨rfl, hz⟩
  have hlen : r + 2 ≤ (word (n + 1) (a (n + 1))).length := by
    rw [word_length]
    have hlo := hOld.1
    have hp : 0 < 2 ^ r := by positivity
    omega
  exact no_extra_zero hlen (optimal_chosen_iff hNew).2 hz'

theorem main_proof : ∀ n : ℕ, 2 ≤ n → (a n = a (n - 1) ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k + k) := by
  intro n hn
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  constructor
  · intro he
    obtain ⟨r, hlo, hhi⟩ := phase_exists j (by omega)
    by_cases h : j + 1 ≤ 2 ^ (r + 1) + r
    · exact False.elim (no_equality_in_phase (by omega) ⟨hlo, hhi⟩ ⟨by omega, h⟩ he)
    · exact ⟨r + 1, by omega, by omega⟩
  · rintro ⟨k, hk, he⟩
    let r := k - 1
    have hk' : k = r + 1 := by omega
    rw [hk'] at he
    have he' : j = 2 ^ (r + 1) + r := by omega
    rw [he']
    exact equality_at_boundary r

end A134466

theorem OMA.solution : type_of% @OMA.S_oeis_a134466.main := A134466.main_proof
