import OMAStatements.S_oeis_a333603

/-
Crux: For every incoming state s, vertical mask v, outgoing mask h, natural k,
and suffix c : Config (k + 1), let f be the component labeling obtained by
merging the pairs in s and the selected vertical edges of v. Then
connected s (Fin.cons (v, h) c) holds if and only if every row r has
some row t with h t = true and f r = f t, and
connected (frontier f h) c holds. Here frontier f h contains exactly
the pairs (r,t) with r ≤ t, h r = h t = true, and f r = f t.
-/

namespace A333603
open OMA.S_oeis_a333603
open scoped BigOperators

private def Factors (f : Row → Row) (p : Row → Bool) : Prop :=
  ∀ r t, f r = f t → p r = p t

private def merge (f : Row → Row) (u v : Row) (r : Row) : Row :=
  if f r = f v then f u else f r

private theorem merge_factors (f : Row → Row) (p : Row → Bool) (u v : Row) :
    Factors (merge f u v) p ↔ Factors f p ∧ p u = p v := by
  constructor
  · intro H
    refine ⟨?_, H u v ?_⟩
    · intro r t e
      apply H r t
      simp [merge, e]
    · simp only [merge]
      split <;> simp_all
  · rintro ⟨H, uv⟩ r t eq
    by_cases er : f r = f v <;> by_cases et : f t = f v
    · exact H r t (er.trans et.symm)
    · simp [merge, er, et] at eq
      calc
        p r = p v := H r v er
        _ = p u := uv.symm
        _ = p t := H u t eq
    · simp [merge, er, et] at eq
      calc
        p r = p u := H r u eq
        _ = p v := uv
        _ = p t := H v t et.symm
    · exact H r t (by simpa [merge, er, et] using eq)

private def collapse (es : State) (f : Row → Row) : Row → Row :=
  es.foldl (fun g (r,t) => merge g r t) f

private theorem collapse_factors (es : State) (f : Row → Row) (p : Row → Bool) :
    Factors (collapse es f) p ↔ Factors f p ∧ ∀ e ∈ es, p e.1 = p e.2 := by
  induction es generalizing f with
  | nil => simp [collapse]
  | cons e es ih =>
    obtain ⟨r,t⟩ := e
    change Factors (collapse es (merge f r t)) p ↔
      Factors f p ∧ ∀ e ∈ (r,t) :: es, p e.1 = p e.2
    rw [ih, merge_factors]
    simp only [List.forall_mem_cons]
    tauto

private def verticalPairs (v : Vertical) : State :=
  (List.finRange 6).filterMap fun i =>
    if v.val.testBit i.val then some (i.castSucc, i.succ) else none

private theorem mem_verticalPairs (v : Vertical) (r t : Row) :
    (r,t) ∈ verticalPairs v ↔ r.val + 1 = t.val ∧ v.val.testBit r.val = true := by
  simp only [verticalPairs, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, hi⟩
    split at hi
    · rename_i hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl,rfl⟩ := hi
      exact ⟨rfl, hb⟩
    · contradiction
  · rintro ⟨h, hb⟩
    have hr : r.val < 6 := by omega
    refine ⟨⟨r.val, hr⟩, ?_⟩
    rw [if_pos hb]
    congr 1
    exact Prod.ext (Fin.ext rfl) (Fin.ext h)

private theorem respects_pairs (s : State) (p : Row → Bool) :
    respects (pairEdge s) p ↔ ∀ e ∈ s, p e.1 = p e.2 := by
  constructor
  · intro H e he
    exact H e.1 e.2 (Or.inl he)
  · intro H r t e
    exact e.elim (H (r,t)) (fun he => (H (t,r) he).symm)

private def readLabels (xs : List Row) (r : Row) : Row := xs[r.val]?.getD 0

private def mergeList (xs : List Row) (u v : Row) : List Row :=
  if u = v then xs else
    xs.map fun x => if x = readLabels xs v then readLabels xs u else x

private theorem mergeList_length (xs : List Row) (u v : Row) :
    (mergeList xs u v).length = xs.length := by
  simp only [mergeList]
  split <;> simp

private theorem read_mergeList (xs : List Row) (sz : xs.length = 7) (u v : Row) :
    readLabels (mergeList xs u v) = merge (readLabels xs) u v := by
  funext r
  by_cases eq : u = v
  · subst v
    simp [mergeList, merge]
  · have hr : r.val < xs.length := sz.symm ▸ r.isLt
    simp only [mergeList, if_neg eq, readLabels, merge, List.getElem?_map,
      List.getElem?_eq_getElem hr, Option.map_some, Option.getD_some]
    split <;> simp_all

private def collapseList (es : State) (xs : List Row) : List Row :=
  es.foldl (fun g (r,t) => mergeList g r t) xs

private theorem read_collapseList (es : State) (xs : List Row) (sz : xs.length = 7) :
    readLabels (collapseList es xs) = collapse es (readLabels xs) := by
  induction es generalizing xs with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨r,t⟩ := e
    change readLabels (collapseList es (mergeList xs r t)) =
      collapse es (merge (readLabels xs) r t)
    rw [ih _ ((mergeList_length _ _ _).trans sz), read_mergeList xs sz]

private def labels (s : State) (v : Vertical) : Row → Row :=
  readLabels (collapseList (s ++ verticalPairs v) (List.finRange 7))

private theorem labels_eq (s : State) (v : Vertical) :
    labels s v = collapse (s ++ verticalPairs v) id := by
  rw [labels, read_collapseList _ _ List.length_finRange]
  congr 1
  funext r
  have hr : r.val < (List.finRange 7).length := by simpa using r.isLt
  simp [readLabels, List.getElem?_eq_getElem hr]

private theorem labels_factors (s : State) (v : Vertical) (p : Row → Bool) :
    Factors (labels s v) p ↔ respects (pairEdge s) p ∧ respects (verticalEdge v) p := by
  rw [labels_eq, collapse_factors, respects_pairs]
  have hi : Factors id p := fun r t e => congrArg p e
  simp only [hi, true_and, List.forall_mem_append]
  apply and_congr_right
  intro _
  constructor
  · intro H r t e
    exact e.elim (fun h => H (r,t) ((mem_verticalPairs v r t).2 h))
      (fun h => (H (t,r) ((mem_verticalPairs v t r).2 h)).symm)
  · intro H e he
    exact H e.1 e.2 (Or.inl ((mem_verticalPairs v e.1 e.2).1 he))

private def frontier (f : Row → Row) (h : Horizontal) : State :=
  (List.finRange 7).flatMap fun r => (List.finRange 7).filterMap fun t =>
    if r ≤ t ∧ h r = true ∧ h t = true ∧ f r = f t then some (r,t) else none

private theorem mem_frontier (f : Row → Row) (h : Horizontal) (r t : Row) :
    (r,t) ∈ frontier f h ↔ r ≤ t ∧ h r = true ∧ h t = true ∧ f r = f t := by
  simp only [frontier, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨a,b,e⟩
    split at e
    · rename_i H
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact H
    · contradiction
  · intro H
    exact ⟨r,t,if_pos H⟩

private theorem pairEdge_frontier (f : Row → Row) (h : Horizontal) (r t : Row) :
    pairEdge (frontier f h) r t ↔ h r = true ∧ h t = true ∧ f r = f t := by
  unfold pairEdge
  rw [mem_frontier, mem_frontier]
  constructor
  · rintro (⟨_, hr, ht, e⟩ | ⟨_, ht, hr, e⟩)
    · exact ⟨hr,ht,e⟩
    · exact ⟨hr,ht,e.symm⟩
  · rintro ⟨hr,ht,e⟩
    exact (le_total r t).elim (fun l => Or.inl ⟨l,hr,ht,e⟩)
      (fun l => Or.inr ⟨l,ht,hr,e.symm⟩)

private theorem active_frontier (f : Row → Row) (h : Horizontal) :
    active (frontier f h) = h := by
  funext r
  apply Bool.eq_iff_iff.mpr
  simp only [active, List.any_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨x,y⟩, hm, e⟩
    have H := (mem_frontier f h x y).1 hm
    rcases e with rfl | rfl
    · exact H.2.1
    · exact H.2.2.1
  · intro hr
    exact ⟨(r,r), (mem_frontier f h r r).2 ⟨le_rfl,hr,hr,rfl⟩, Or.inl rfl⟩

private def Covered (f : Row → Row) (h : Horizontal) : Prop :=
  ∀ r, ∃ t, h t = true ∧ f r = f t

private theorem successor_colors {k : ℕ} (x : Column) (c : Config (k + 1))
    (b : Row → Bool) (p : Paint (k + 1)) :
    gridColors (k + 2) (Fin.cons x c) (Fin.cons b p) ↔
      respects (verticalEdge x.1) b ∧ joins x.2 b (p 0) ∧ gridColors (k + 1) c p := by
  rw [gridColors]
  simp only [Fin.cons_zero, Fin.cons_succ]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  constructor
  · intro H
    exact H 0 rfl
  · intro H j hj
    have e : j = 0 := Fin.ext hj
    simpa [e] using H

private theorem constant_cons {k : ℕ} {b : Row → Bool} {p : Paint (k + 1)}
    (H : constantPaint p) (hb : ∀ r, b r = p 0 0) :
    constantPaint (Fin.cons b p) := by
  have h : ∀ (i : Fin (k + 2)) (r : Row), (Fin.cons b p : Paint (k + 2)) i r = p 0 0 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hb
    · simpa using (fun r => H j 0 r 0)
  intro i j r t
  exact (h i r).trans (h j t).symm

private theorem constant_gridColors (n : ℕ) (c : Config n) (b : Bool) :
    gridColors n c (fun _ _ => b) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, ih _⟩

private theorem connected_step (s : State) (v : Vertical) (h : Horizontal) (k : ℕ)
    (c : Config (k + 1)) :
    connected s (Fin.cons (v,h) c) ↔
      Covered (labels s v) h ∧ connected (frontier (labels s v) h) c := by
  constructor
  · intro H
    classical
    have cov : Covered (labels s v) h := by
      intro r
      by_contra bad
      let b : Row → Bool := fun t => decide (labels s v r = labels s v t)
      let p : Paint (k + 1) := fun _ _ => false
      have fac : Factors (labels s v) b := by
        intro i j e
        simp [b, e]
      obtain ⟨hp,hv⟩ := (labels_factors s v b).1 fac
      have hj : joins h b (p 0) := by
        intro t ht
        exact decide_eq_false (fun e => bad ⟨t,ht,e⟩)
      have hc := H (Fin.cons b p) (by simpa using hp)
        ((successor_colors (v,h) c b p).2 ⟨hv,hj,constant_gridColors _ _ _⟩)
      have hf := hc 0 (0 : Fin (k + 1)).succ r 0
      simpa [b,p] using hf
    refine ⟨cov, ?_⟩
    intro p hp hgrid
    let pick : Row → Row := fun r => Classical.choose (cov r)
    have pick_spec (r : Row) : h (pick r) = true ∧ labels s v r = labels s v (pick r) :=
      Classical.choose_spec (cov r)
    let b : Row → Bool := fun r => p 0 (pick r)
    have fac : Factors (labels s v) b := by
      intro i j e
      exact hp _ _ ((pairEdge_frontier _ _ _ _).2
        ⟨(pick_spec i).1, (pick_spec j).1, (pick_spec i).2.symm.trans (e.trans (pick_spec j).2)⟩)
    have hj : joins h b (p 0) := by
      intro r hr
      exact hp _ _ ((pairEdge_frontier _ _ _ _).2
        ⟨(pick_spec r).1, hr, (pick_spec r).2.symm⟩)
    obtain ⟨hs,hv⟩ := (labels_factors s v b).1 fac
    have hc := H (Fin.cons b p) (by simpa using hs)
      ((successor_colors (v,h) c b p).2 ⟨hv,hj,hgrid⟩)
    intro i j r t
    simpa using hc i.succ j.succ r t
  · rintro ⟨cov,H⟩ p hs hgrid
    let b := p 0
    let q := fun i : Fin (k + 1) => p i.succ
    have ep : Fin.cons b q = p := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [b,q]
    rw [← ep] at hgrid ⊢
    obtain ⟨hv,hj,hq⟩ := (successor_colors (v,h) c b q).1 hgrid
    have fac := (labels_factors s v b).2 ⟨hs,hv⟩
    have Hr : respects (pairEdge (frontier (labels s v) h)) (q 0) := by
      intro r t e
      obtain ⟨hr,ht,eq⟩ := (pairEdge_frontier _ _ _ _).1 e
      exact (hj r hr).symm.trans ((fac r t eq).trans (hj t ht))
    have hc := H q Hr hq
    apply constant_cons hc
    intro r
    obtain ⟨t,ht,eq⟩ := cov r
    exact (fac r t eq).trans ((hj t ht).trans (hc 0 0 t 0))

private def fastDegree (v : Vertical) (r : Row) : ℕ :=
  (if r.val = 0 then 0 else (v.val.testBit (r.val - 1)).toNat) +
    (v.val.testBit r.val).toNat

private theorem fastDegree_eq : ∀ (v : Vertical) (r : Row),
    (Finset.univ.filter (verticalEdge v r)).card = fastDegree v r := by
  decide

private def need (s : State) (v : Vertical) (r : Row) : ℕ :=
  (active s r).toNat + fastDegree v r

private def outgoing (s : State) (v : Vertical) : Horizontal :=
  fun r => decide (need s v r = 1)

private def LocalOK (s : State) (v : Vertical) : Prop :=
  ∀ r, need s v r = 1 ∨ need s v r = 2

private instance (s : State) (v : Vertical) : Decidable (LocalOK s v) := by
  unfold LocalOK
  infer_instance

private instance (f : Row → Row) (h : Horizontal) : Decidable (Covered f h) := by
  unfold Covered
  infer_instance

private theorem local_iff (s : State) (v : Vertical) (h : Horizontal) :
    localDegree (active s) v h ↔ LocalOK s v ∧ h = outgoing s v := by
  unfold localDegree maskBit
  simp only [fastDegree_eq]
  change (∀ r, need s v r + (h r).toNat = 2) ↔ _
  constructor
  · intro H
    refine ⟨fun r => ?_, funext fun r => ?_⟩
    · have hr := H r
      cases hb : h r <;> simp [hb] at hr <;> omega
    · have hr := H r
      unfold outgoing
      cases hb : h r <;> simp [hb] at hr ⊢ <;> omega
  · rintro ⟨H,rfl⟩ r
    rcases H r with e | e <;> simp [outgoing,e]

private def Good (s : State) (v : Vertical) : Prop :=
  LocalOK s v ∧ Covered (labels s v) (outgoing s v)

private instance (s : State) (v : Vertical) : Decidable (Good s v) := by
  unfold Good
  infer_instance

private def nextState (s : State) (v : Vertical) : Option State :=
  if Good s v then some (frontier (labels s v) (outgoing s v)) else none

private noncomputable def ACount (s : State) (k : ℕ) : ℕ := Nat.card (completions s k)

private theorem completion_step (s : State) (k : ℕ) (v : Vertical) (h : Horizontal)
    (c : Config (k + 1)) :
    (degrees (k + 2) (active s) (Fin.cons (v,h) c) ∧ connected s (Fin.cons (v,h) c)) ↔
    h = outgoing s v ∧ Good s v ∧
      degrees (k + 1) (active (frontier (labels s v) (outgoing s v))) c ∧
      connected (frontier (labels s v) (outgoing s v)) c := by
  simp only [degrees, Fin.cons_zero, Fin.cons_succ, maskBit, connected_step, local_iff, active_frontier]
  constructor
  · rintro ⟨⟨⟨hl,rfl⟩,hd⟩,hc,hn⟩
    exact ⟨rfl,⟨hl,hc⟩,hd,hn⟩
  · rintro ⟨rfl,⟨hl,hc⟩,hd,hn⟩
    exact ⟨⟨⟨hl,rfl⟩,hd⟩,hc,hn⟩

private abbrev Rest (s : State) (k : ℕ) (v : Vertical) :=
  {c : Config (k + 1) // Good s v ∧
    degrees (k + 1) (active (frontier (labels s v) (outgoing s v))) c ∧
    connected (frontier (labels s v) (outgoing s v)) c}

private def columnEquiv (s : State) (k : ℕ) :
    completions s (k + 1) ≃ (Σ v : Vertical, Rest s k v) where
  toFun p := by
    let c := fun i : Fin (k + 1) => p.val i.succ
    have ec : Fin.cons ((p.val 0).1,(p.val 0).2) c = p.val := Fin.cons_self_tail p.val
    exact ⟨(p.val 0).1, c, ((completion_step s k _ _ c).1 (ec.symm ▸ p.property)).2⟩
  invFun p := ⟨Fin.cons (p.1,outgoing s p.1) p.2.val,
    (completion_step s k p.1 (outgoing s p.1) p.2.val).2 ⟨rfl,p.2.property⟩⟩
  left_inv p := by
    obtain ⟨c,H⟩ := p
    have ec : Fin.cons ((c 0).1,(c 0).2) (fun i => c i.succ) = c := Fin.cons_self_tail c
    have hp := (completion_step s k (c 0).1 (c 0).2 (fun i => c i.succ)).1 (ec.symm ▸ H)
    apply Subtype.ext
    change Fin.cons ((c 0).1,outgoing s (c 0).1) (fun i => c i.succ) = c
    rw [← hp.1]
    exact Fin.cons_self_tail c
  right_inv p := by
    obtain ⟨v,c,h⟩ := p
    rfl

private theorem count_step_finset (s : State) (k : ℕ) :
    ACount s (k + 1) =
      ∑ v : Vertical, ((nextState s v).map fun q => ACount q k).getD 0 := by
  classical
  unfold ACount
  rw [Nat.card_congr (columnEquiv s k), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro v _
  by_cases H : Good s v
  · simp only [nextState, if_pos H, Option.map_some, Option.getD_some]
    exact Nat.card_congr
      { toFun := fun c => ⟨c.val, c.property.2⟩
        invFun := fun c => ⟨c.val, H, c.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · simp only [nextState, if_neg H, Option.map_none, Option.getD_none]
    letI : IsEmpty (Rest s k v) := ⟨fun c => H c.property.1⟩
    exact Nat.card_of_isEmpty

private def Terminal (s : State) (v : Vertical) : Prop :=
  (∀ r, need s v r = 2) ∧ ∀ r, labels s v r = labels s v 0

private instance (s : State) (v : Vertical) : Decidable (Terminal s v) := by
  unfold Terminal
  infer_instance

private theorem completion_last (s : State) (v : Vertical) (h : Horizontal) (c : Config 1)
    (e : c 0 = (v,h)) :
    (degrees 1 (active s) c ∧ connected s c) ↔
      Terminal s v ∧ h = fun _ => false := by
  have hd : degrees 1 (active s) c ↔ (∀ r, need s v r = 2) ∧ h = fun _ => false := by
    simp only [degrees, e, localDegree, maskBit, fastDegree_eq]
    change ((∀ r, need s v r + (h r).toNat = 2) ∧ (∀ r, h r = false)) ↔ _
    constructor
    · rintro ⟨H,hh⟩
      exact ⟨fun r => by simpa [hh r] using H r, funext hh⟩
    · rintro ⟨H,rfl⟩
      exact ⟨fun r => by simpa using H r, fun _ => rfl⟩
  have hc : connected s c ↔ ∀ r, labels s v r = labels s v 0 := by
    constructor
    · intro H r
      let b : Row → Bool := fun i => decide (labels s v i = labels s v 0)
      have fac : Factors (labels s v) b := by
        intro i j eq
        simp [b,eq]
      obtain ⟨hp,hv⟩ := (labels_factors s v b).1 fac
      have eq := H (fun _ => b) hp (by
        simp only [gridColors, e]
        exact ⟨hv, fun j => Fin.elim0 j, trivial⟩) 0 0 r 0
      simpa [b] using eq
    · intro H p hp hc i j r t
      obtain ⟨hv,_,_⟩ := hc
      rw [e] at hv
      have fac := (labels_factors s v (p 0)).2 ⟨hp,hv⟩
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      rw [hi,hj]
      exact fac r t ((H r).trans (H t).symm)
  rw [hd,hc,Terminal]
  tauto

private def lastEquiv (s : State) : completions s 0 ≃ {v : Vertical // Terminal s v} where
  toFun c := ⟨(c.val 0).1, ((completion_last _ _ _ _ rfl).1 c.property).1⟩
  invFun v := ⟨fun _ => (v.val, fun _ => false),
    (completion_last _ _ _ _ rfl).2 ⟨v.property,rfl⟩⟩
  left_inv c := by
    apply Subtype.ext
    funext i
    have hi : i = 0 := Fin.eq_zero i
    rw [hi]
    have h := ((completion_last _ _ _ _ rfl).1 c.property).2
    exact Prod.ext rfl h.symm
  right_inv _ := rfl

private def terminalCount (s : State) : ℕ :=
  (Finset.univ.filter (Terminal s)).card

private theorem count_last (s : State) : ACount s 0 = terminalCount s := by
  unfold ACount terminalCount
  rw [Nat.card_congr (lastEquiv s), Nat.card_eq_fintype_card, Fintype.card_subtype]


private def transfers (s : State) : List State :=
  (List.finRange 64).filterMap (nextState s)

private theorem sum_filterMap_nat {α β : Type} (xs : List α) (f : α → Option β) (g : β → ℕ) :
    ((xs.filterMap f).map g).sum = (xs.map fun x => ((f x).map g).getD 0).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : f a <;> simp [h, ih]

private theorem count_step (s : State) (k : ℕ) :
    ACount s (k + 1) = ((transfers s).map fun q => ACount q k).sum := by
  rw [count_step_finset, transfers, sum_filterMap_nat, Fin.univ_def]
  rfl

private abbrev Index := Fin 113
private abbrev Vec := Index → ℤ

-- Reachable frontier states in order of discovery, starting at state zero.
private def states : Array State := #[
  [(0,0), (0,6), (6,6)],
  [(1,1), (1,6), (2,2), (2,3), (3,3), (4,4), (4,5), (5,5), (6,6)],
  [(0,0), (0,6), (1,1), (1,3), (3,3), (4,4), (4,5), (5,5), (6,6)],
  [(3,3), (3,6), (4,4), (4,5), (5,5), (6,6)],
  [(0,0), (0,6), (1,1), (1,2), (2,2), (3,3), (3,5), (5,5), (6,6)],
  [(2,2), (2,6), (3,3), (3,5), (5,5), (6,6)],
  [(1,1), (1,6), (2,2), (2,5), (5,5), (6,6)],
  [(0,0), (0,6), (1,1), (1,5), (5,5), (6,6)],
  [(5,5), (5,6), (6,6)],
  [(0,0), (0,5), (1,1), (1,2), (2,2), (3,3), (3,4), (4,4), (5,5)],
  [(2,2), (2,5), (3,3), (3,4), (4,4), (5,5)],
  [(1,1), (1,5), (2,2), (2,4), (4,4), (5,5)],
  [(0,0), (0,5), (1,1), (1,4), (4,4), (5,5)],
  [(4,4), (4,5), (5,5)],
  [(1,1), (1,4), (2,2), (2,3), (3,3), (4,4)],
  [(0,0), (0,4), (1,1), (1,3), (3,3), (4,4)],
  [(3,3), (3,4), (4,4)],
  [(0,0), (0,3), (1,1), (1,2), (2,2), (3,3)],
  [(2,2), (2,3), (3,3)],
  [(1,1), (1,2), (2,2)],
  [(0,0), (0,1), (1,1)],
  [(0,0), (0,6), (2,2), (2,3), (3,3), (4,4), (4,5), (5,5), (6,6)],
  [(0,0), (0,6), (2,2), (2,5), (5,5), (6,6)],
  [(0,0), (0,4), (2,2), (2,3), (3,3), (4,4)],
  [(0,0), (0,2), (2,2)],
  [(0,0), (0,6), (1,1), (1,2), (2,2), (4,4), (4,5), (5,5), (6,6)],
  [(2,2), (2,6), (4,4), (4,5), (5,5), (6,6)],
  [(0,0), (0,4), (1,1), (1,2), (2,2), (4,4)],
  [(2,2), (2,4), (4,4)],
  [(0,0), (0,2), (2,2), (3,3), (3,6), (4,4), (4,5), (5,5), (6,6)],
  [(0,0), (0,1), (1,1), (2,2), (2,6), (4,4), (4,5), (5,5), (6,6)],
  [(0,0), (0,6), (4,4), (4,5), (5,5), (6,6)],
  [(0,0), (0,2), (2,2), (5,5), (5,6), (6,6)],
  [(0,0), (0,2), (2,2), (3,3), (3,4), (4,4)],
  [(0,0), (0,1), (1,1), (2,2), (2,4), (4,4)],
  [(0,0), (0,4), (4,4)],
  [(0,0), (0,6), (1,1), (1,2), (2,2), (3,3), (3,4), (4,4), (6,6)],
  [(2,2), (2,6), (3,3), (3,4), (4,4), (6,6)],
  [(0,0), (0,6), (1,1), (1,4), (4,4), (6,6)],
  [(4,4), (4,6), (6,6)],
  [(0,0), (0,1), (1,1), (2,2), (2,6), (3,3), (3,4), (4,4), (6,6)],
  [(0,0), (0,6), (3,3), (3,4), (4,4), (6,6)],
  [(0,0), (0,1), (1,1), (4,4), (4,6), (6,6)],
  [(0,0), (0,6), (2,2), (2,5), (3,3), (3,4), (4,4), (5,5), (6,6)],
  [(0,0), (0,6), (2,2), (2,3), (3,3), (6,6)],
  [(0,0), (0,6), (1,1), (1,5), (2,2), (2,4), (4,4), (5,5), (6,6)],
  [(2,2), (2,4), (4,4), (5,5), (5,6), (6,6)],
  [(0,0), (0,6), (1,1), (1,4), (2,2), (2,3), (3,3), (4,4), (6,6)],
  [(2,2), (2,3), (3,3), (4,4), (4,6), (6,6)],
  [(0,0), (0,6), (1,1), (1,2), (2,2), (6,6)],
  [(2,2), (2,6), (6,6)],
  [(0,0), (0,2), (2,2), (3,3), (3,4), (4,4), (5,5), (5,6), (6,6)],
  [(0,0), (0,1), (1,1), (2,2), (2,4), (4,4), (5,5), (5,6), (6,6)],
  [(0,0), (0,4), (4,4), (5,5), (5,6), (6,6)],
  [(0,0), (0,1), (1,1), (2,2), (2,3), (3,3), (4,4), (4,6), (6,6)],
  [(0,0), (0,3), (3,3), (4,4), (4,6), (6,6)],
  [(0,0), (0,2), (2,2), (3,3), (3,6), (6,6)],
  [(0,0), (0,1), (1,1), (2,2), (2,6), (6,6)],
  [(0,0), (0,4), (2,2), (2,3), (3,3), (4,4), (5,5), (5,6), (6,6)],
  [(0,0), (0,4), (1,1), (1,2), (2,2), (4,4), (5,5), (5,6), (6,6)],
  [(0,0), (0,3), (1,1), (1,2), (2,2), (3,3), (4,4), (4,6), (6,6)],
  [(1,1), (1,6), (2,2), (2,5), (3,3), (3,4), (4,4), (5,5), (6,6)],
  [(0,0), (0,6), (1,1), (1,5), (3,3), (3,4), (4,4), (5,5), (6,6)],
  [(3,3), (3,4), (4,4), (5,5), (5,6), (6,6)],
  [(1,1), (1,6), (4,4), (4,5), (5,5), (6,6)],
  [(1,1), (1,6), (3,3), (3,4), (4,4), (6,6)],
  [(1,1), (1,6), (2,2), (2,3), (3,3), (6,6)],
  [(0,0), (0,6), (1,1), (1,3), (3,3), (6,6)],
  [(3,3), (3,6), (6,6)],
  [(1,1), (1,2), (2,2), (3,3), (3,4), (4,4)],
  [(0,0), (0,1), (1,1), (3,3), (3,4), (4,4)],
  [(1,1), (1,4), (4,4)],
  [(1,1), (1,4), (2,2), (2,3), (3,3), (4,4), (5,5), (5,6), (6,6)],
  [(0,0), (0,4), (1,1), (1,3), (3,3), (4,4), (5,5), (5,6), (6,6)],
  [(1,1), (1,2), (2,2), (5,5), (5,6), (6,6)],
  [(0,0), (0,1), (1,1), (5,5), (5,6), (6,6)],
  [(1,1), (1,2), (2,2), (3,3), (3,4), (4,4), (5,5), (5,6), (6,6)],
  [(0,0), (0,1), (1,1), (3,3), (3,4), (4,4), (5,5), (5,6), (6,6)],
  [(1,1), (1,4), (4,4), (5,5), (5,6), (6,6)],
  [(1,1), (1,3), (3,3), (4,4), (4,6), (6,6)],
  [(1,1), (1,2), (2,2), (3,3), (3,6), (6,6)],
  [(0,0), (0,1), (1,1), (3,3), (3,6), (6,6)],
  [(1,1), (1,6), (6,6)],
  [(0,0), (0,1), (1,1), (3,3), (3,6), (4,4), (4,5), (5,5), (6,6)],
  [(0,0), (0,1), (1,1), (2,2), (2,6), (3,3), (3,5), (5,5), (6,6)],
  [(0,0), (0,6), (3,3), (3,5), (5,5), (6,6)],
  [(0,0), (0,1), (1,1), (2,2), (2,3), (3,3)],
  [(0,0), (0,3), (3,3)],
  [(0,0), (0,3), (1,1), (1,2), (2,2), (3,3), (5,5), (5,6), (6,6)],
  [(2,2), (2,3), (3,3), (5,5), (5,6), (6,6)],
  [(0,0), (0,1), (1,1), (2,2), (2,3), (3,3), (5,5), (5,6), (6,6)],
  [(0,0), (0,3), (3,3), (5,5), (5,6), (6,6)],
  [(1,1), (1,2), (2,2), (3,3), (3,6), (4,4), (4,5), (5,5), (6,6)],
  [(0,0), (0,1), (1,1), (2,2), (2,5), (3,3), (3,4), (4,4), (5,5)],
  [(0,0), (0,5), (3,3), (3,4), (4,4), (5,5)],
  [(0,0), (0,1), (1,1), (4,4), (4,5), (5,5)],
  [(0,0), (0,6), (1,1), (1,5), (2,2), (2,3), (3,3), (5,5), (6,6)],
  [(0,0), (0,5), (1,1), (1,4), (2,2), (2,3), (3,3), (4,4), (5,5)],
  [(2,2), (2,3), (3,3), (4,4), (4,5), (5,5)],
  [(0,0), (0,5), (2,2), (2,3), (3,3), (5,5)],
  [(0,0), (0,5), (1,1), (1,2), (2,2), (5,5)],
  [(2,2), (2,5), (5,5)],
  [(0,0), (0,1), (1,1), (2,2), (2,3), (3,3), (4,4), (4,5), (5,5)],
  [(0,0), (0,3), (3,3), (4,4), (4,5), (5,5)],
  [(0,0), (0,2), (2,2), (3,3), (3,5), (5,5)],
  [(0,0), (0,1), (1,1), (2,2), (2,5), (5,5)],
  [(0,0), (0,5), (5,5)],
  [(0,0), (0,3), (1,1), (1,2), (2,2), (3,3), (4,4), (4,5), (5,5)],
  [(1,1), (1,2), (2,2), (4,4), (4,5), (5,5)],
  [(0,0), (0,5), (2,2), (2,4), (4,4), (5,5)],
  [(0,0), (0,2), (2,2), (4,4), (4,5), (5,5)],
  [(1,1), (1,6), (2,2), (2,4), (4,4), (6,6)],
  [(1,1), (1,2), (2,2), (4,4), (4,6), (6,6)]
]

-- Each admissible vertical mask contributes one entry, so destinations may repeat.
private def exits : Array (List Index) := #[
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20],
  [21, 22, 23, 24],
  [21, 25, 26, 22, 23, 27, 28, 24],
  [29, 30, 31, 32, 33, 34, 35],
  [25, 26, 36, 37, 38, 39, 27, 28],
  [30, 31, 40, 41, 42, 34, 35],
  [43, 31, 41, 44, 33, 35],
  [43, 45, 46, 31, 47, 48, 41, 44, 49, 50, 33, 34, 35],
  [51, 52, 53, 54, 55, 56, 57, 0],
  [36, 37, 38, 39],
  [40, 41, 42],
  [41, 44],
  [47, 48, 41, 44, 49, 50],
  [54, 55, 56, 57, 0],
  [58, 32, 44],
  [58, 59, 46, 32, 44, 49, 50],
  [51, 52, 53, 56, 57, 0],
  [59, 46, 60, 48, 42, 49, 50],
  [52, 53, 54, 55, 57, 0],
  [51, 53, 55, 56, 0],
  [51, 52, 53, 54, 55, 56, 57, 0],
  [1, 2, 3, 6, 7, 8, 14, 15, 16, 19, 20],
  [61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71],
  [72, 73, 63, 74, 75, 66, 67, 68],
  [76, 77, 78, 79, 80, 81, 82],
  [2, 3, 4, 5, 7, 8, 15, 16, 17, 18, 20],
  [83, 84, 85, 75, 70, 86, 87],
  [73, 63, 88, 89, 75, 67, 68],
  [77, 90, 91, 81],
  [92, 83, 64, 74, 75, 69, 70, 71],
  [83, 84, 85, 75, 70, 86, 87],
  [1, 2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 18, 19, 20],
  [76, 77, 78, 79, 80, 81, 82],
  [76, 77, 78, 80, 81, 82],
  [77, 90, 91, 81],
  [72, 73, 63, 88, 89, 74, 75, 66, 67, 68],
  [4, 5, 7, 8, 9, 10, 12, 13, 17, 18, 20],
  [84, 85, 75, 93, 94, 95, 86, 87],
  [96, 89, 85, 97, 98, 94, 99, 100, 101, 86, 87],
  [90, 91, 102, 103, 104, 105, 106],
  [84, 85, 75, 93, 94, 95, 86, 87],
  [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 17, 18, 19, 20],
  [90, 91, 102, 103, 104, 105, 106],
  [61, 62, 63, 64, 66, 67, 68, 69, 70, 71],
  [1, 2, 3, 6, 7, 8, 11, 12, 13, 14, 15, 16, 19, 20],
  [62, 63, 96, 89, 85, 67, 68, 70, 86, 87],
  [77, 90, 91, 81],
  [96, 89, 85, 97, 98, 94, 100, 101, 86, 87],
  [90, 91, 102, 103, 105, 106],
  [2, 3, 4, 5, 7, 8, 9, 10, 12, 13, 15, 16, 17, 18, 20],
  [83, 84, 85, 75, 93, 94, 95, 70, 86, 87],
  [76, 77, 78, 80, 81, 82],
  [77, 90, 91, 81],
  [72, 73, 63, 88, 89, 74, 75, 66, 67, 68],
  [90, 91, 102, 103, 105, 106],
  [88, 89, 74, 75, 107, 98, 108, 95, 100, 101],
  [92, 83, 64, 74, 75, 108, 95, 69, 70, 71],
  [83, 84, 85, 75, 93, 94, 95, 70, 86, 87],
  [72, 73, 63, 74, 75, 66, 67, 68],
  [73, 63, 88, 89, 75, 67, 68],
  [88, 89, 75, 107, 98, 95, 100, 101],
  [43, 31, 44, 33, 35],
  [43, 45, 46, 31, 44, 49, 50, 33, 34, 35],
  [51, 52, 53, 56, 57, 0],
  [21, 22, 23, 24],
  [22, 109, 24],
  [21, 22, 109, 23, 24],
  [21, 25, 26, 22, 109, 23, 27, 28, 24],
  [29, 30, 31, 32, 110, 33, 34, 35],
  [51, 53, 56, 0],
  [51, 52, 53, 56, 57, 0],
  [58, 32, 44],
  [58, 32, 44],
  [58, 59, 46, 32, 44, 49, 50],
  [51, 53, 55, 56, 0],
  [51, 52, 53, 54, 55, 56, 57, 0],
  [51, 53, 56, 0],
  [51, 52, 53, 56, 57, 0],
  [58, 32, 44],
  [32, 110],
  [29, 31, 32, 110, 33, 35],
  [29, 30, 31, 32, 110, 33, 34, 35],
  [21, 22, 109, 23, 24],
  [29, 30, 31, 32, 33, 34, 35],
  [30, 31, 40, 41, 42, 34, 35],
  [25, 26, 36, 37, 111, 38, 39, 27, 28],
  [52, 53, 54, 55, 57, 0],
  [59, 46, 60, 48, 112, 42, 49, 50],
  [59, 46, 60, 48, 42, 49, 50],
  [52, 53, 54, 55, 57, 0],
  [52, 53, 54, 55, 57, 0],
  [59, 46, 60, 48, 112, 42, 49, 50],
  [29, 31, 32, 33, 35],
  [40, 41, 42],
  [36, 37, 111, 38, 39],
  [54, 55, 56, 57, 0],
  [45, 46, 31, 47, 48, 41, 49, 50, 34, 35],
  [47, 48, 41, 49, 50],
  [54, 55, 57, 0],
  [111, 38, 39],
  [36, 37, 38, 39],
  [40, 41, 42],
  [54, 55, 57, 0],
  [60, 48, 112, 42, 49, 50],
  [112, 42],
  [40, 41, 42],
  [36, 37, 111, 38, 39],
  [60, 48, 42, 49, 50],
  [55, 56, 0],
  [65, 66, 67, 68],
  [79, 80, 81, 82],
  [85, 94, 99, 87],
  [91, 103, 104, 106]
]

private def terminal : Array ℕ := #[
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0,
  0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]

private def stateAt (i : Index) : State := states[i.val]?.getD []
private def exitsAt (i : Index) : List Index := exits[i.val]?.getD []
private def terminalAt (i : Index) : ℕ := terminal[i.val]?.getD 0

private theorem state_zero : stateAt 0 = initialPairs := by decide

private def StateCheck (i : Index) : Prop :=
  transfers (stateAt i) = (exitsAt i).map stateAt ∧
    terminalCount (stateAt i) = terminalAt i

private instance (i : Index) : Decidable (StateCheck i) := by
  unfold StateCheck
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem state_check (i : Index) : StateCheck i := by
  fin_cases i <;> decide +kernel

private def step : Vec →ₗ[ℤ] Vec where
  toFun f i := ((exitsAt i).map f).sum
  map_add' f g := by
    funext i
    exact List.sum_map_add
  map_smul' a f := by
    funext i
    change ((exitsAt i).map fun j => a * f j).sum = a * ((exitsAt i).map f).sum
    exact List.sum_map_mul_left (exitsAt i) f a

private def model : ℕ → Vec
  | 0 => fun i => terminalAt i
  | n + 1 => step (model n)

private theorem count_model (k : ℕ) (i : Index) : (ACount (stateAt i) k : ℤ) = model k i := by
  induction k generalizing i with
  | zero =>
    rw [count_last, (state_check i).2]
    rfl
  | succ k ih =>
    rw [count_step, (state_check i).1]
    change (((((exitsAt i).map stateAt).map fun s => ACount s k).sum : ℕ) : ℤ) =
      ((exitsAt i).map (model k)).sum
    simp only [Nat.cast_list_sum, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j _
    exact ih j

private def evenModel (n : ℕ) : Vec := model (2*n)
private def twoStep : Vec →ₗ[ℤ] Vec := step.comp step

private theorem even_succ (n : ℕ) : evenModel (n + 1) = twoStep (evenModel n) := by
  unfold evenModel twoStep
  rw [show 2*(n+1) = (2*n+1)+1 by omega]
  rfl

private def combination (n : ℕ) : Vec :=
  (lagTerms.map fun (c,j) => c • evenModel (n + (17-j))).sum

private theorem combination_apply (n : ℕ) (i : Index) :
    combination n i = (lagTerms.map fun (c,j) => c * evenModel (n + (17-j)) i).sum := by
  let eval : Vec →+ ℤ := { toFun := fun f => f i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change eval (combination n) = _
  rw [combination, map_list_sum, List.map_map]
  rfl

private theorem combination_succ (n : ℕ) : combination (n + 1) = twoStep (combination n) := by
  rw [combination, combination, map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  obtain ⟨c,j⟩ := p
  simp only [Function.comp_apply, LinearMap.map_smul]
  rw [show n+1+(17-j) = (n+(17-j))+1 by omega, even_succ]

-- Recording intermediate vectors lets the kernel validate each application of step once.
private def snapshots : Array (Array ℤ) := #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 1, 2, 1, 2, 2, 3, 4, 1, 1, 1, 2, 3, 1, 1, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 1, 1, 0, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 0, 1, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 2, 1, 0, 1, 1, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0],
  #[32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 14, 10, 6, 18, 9, 9, 4, 8, 9, 24, 6, 6, 4, 12, 18, 10, 14, 6, 10, 24, 6, 14, 24, 16, 4, 14, 6, 24, 12, 6, 4, 12, 6, 10, 10, 12, 10, 9, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 3, 4, 3],
  #[0, 48, 88, 69, 88, 89, 104, 184, 92, 48, 40, 48, 104, 70, 40, 89, 76, 69, 76, 70, 92, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 80, 140, 76, 48, 24, 52, 92, 72, 60, 76, 40, 40, 89, 70, 92, 60, 76, 40, 9, 59, 72, 52, 69, 89, 92, 76, 72, 69, 76, 76, 72, 56, 40, 52, 70, 140, 80, 60, 24, 48, 40, 60, 59, 9, 40, 52, 56, 52, 0, 0, 0, 0],
  #[1584, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 952, 760, 583, 368, 1012, 566, 566, 296, 511, 566, 1274, 368, 359, 296, 728, 952, 583, 760, 368, 583, 1174, 368, 736, 1174, 912, 296, 736, 359, 1274, 728, 359, 296, 728, 359, 633, 633, 728, 583, 566, 511, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 240, 192, 240, 192],
  #[0, 2663, 5103, 4102, 5103, 4989, 5445, 10046, 5320, 2663, 2125, 2348, 5445, 3937, 2125, 4989, 4328, 4102, 4328, 3937, 5320, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4271, 7777, 4328, 2663, 1368, 2903, 5343, 4294, 3304, 4328, 2125, 2125, 4989, 3937, 5320, 3304, 4328, 2125, 560, 3432, 4294, 2903, 4102, 4989, 5343, 4328, 4294, 4102, 4328, 4328, 4294, 3240, 2125, 2903, 3937, 7777, 4271, 3304, 1368, 2663, 2125, 3304, 3432, 560, 2125, 2903, 3240, 2850, 0, 0, 0, 0],
  #[88418, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 53378, 42704, 33239, 20946, 57730, 32704, 32704, 17244, 29019, 32704, 71900, 20946, 20386, 17244, 41669, 53378, 33239, 42704, 20946, 33239, 65108, 20946, 41336, 65108, 52140, 17244, 41336, 20386, 71900, 41669, 20386, 17244, 41669, 20386, 35806, 35806, 41669, 33239, 32704, 29019, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13908, 11189, 13908, 11189],
  #[0, 150267, 290649, 233868, 290649, 282810, 305507, 567426, 301384, 150267, 119293, 130216, 305507, 222085, 119293, 282810, 245192, 233868, 245192, 222085, 301384, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 240399, 440596, 245192, 150267, 77558, 164175, 304557, 245057, 186279, 245192, 119293, 119293, 282810, 222085, 301384, 186279, 245192, 119293, 32135, 195109, 245057, 164175, 233868, 282810, 304557, 245192, 245057, 233868, 245192, 245192, 245057, 183920, 119293, 164175, 222085, 440596, 240399, 186279, 77558, 150267, 119293, 186279, 195109, 32135, 119293, 164175, 183920, 160030, 0, 0, 0, 0],
  #[4999752, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3019865, 2418565, 1884553, 1187240, 3275232, 1858060, 1858060, 980498, 1642288, 1858060, 4072384, 1187240, 1155105, 980498, 2363613, 3019865, 1884553, 2418565, 1187240, 1884553, 3677673, 1187240, 2341007, 3677673, 2961188, 980498, 2341007, 1155105, 4072384, 2363613, 1155105, 980498, 2363613, 1155105, 2024403, 2024403, 2363613, 1884553, 1858060, 1642288, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 791347, 636476, 791347, 636476],
  #[0, 8510223, 16482073, 13259188, 16482073, 16024021, 17287455, 32141748, 17066492, 8510223, 6749466, 7355346, 17287455, 12567276, 6749466, 16024021, 13886984, 13259188, 13886984, 12567276, 17066492, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13609782, 24967963, 13886984, 8510223, 4397152, 9301570, 17273420, 13895664, 10542873, 13886984, 6749466, 6749466, 16024021, 12567276, 17066492, 10542873, 13886984, 6749466, 1823716, 11057106, 13895664, 9301570, 13259188, 16024021, 17273420, 13886984, 13895664, 13259188, 13886984, 13886984, 13895664, 10420630, 6749466, 9301570, 12567276, 24967963, 13609782, 10542873, 4397152, 8510223, 6749466, 10542873, 11057106, 1823716, 6749466, 9301570, 10420630, 9048558, 0, 0, 0, 0],
  #[283163450, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 171041418, 137022081, 106764893, 67257379, 185579264, 105292753, 105292753, 55565296, 93003132, 105292753, 230693684, 67257379, 65433663, 55565296, 133911065, 171041418, 106764893, 137022081, 67257379, 106764893, 208251495, 67257379, 132624929, 208251495, 167822030, 55565296, 132624929, 65433663, 230693684, 133911065, 65433663, 55565296, 133911065, 65433663, 114618966, 114618966, 133911065, 106764893, 105292753, 93003132, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 44867806, 36078056, 44867806, 36078056],
  #[0, 482085771, 933815837, 751156972, 933815837, 907736565, 979166331, 1820782294, 966656134, 482085771, 382273767, 416502990, 979166331, 711746110, 382273767, 907736565, 786603505, 751156972, 786603505, 711746110, 966656134, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 770914836, 1414472207, 786603505, 482085771, 249147266, 526953577, 978683643, 787235028, 597127144, 786603505, 382273767, 382273767, 907736565, 711746110, 966656134, 597127144, 786603505, 382273767, 103335435, 626376979, 787235028, 526953577, 751156972, 907736565, 978683643, 786603505, 787235028, 751156972, 786603505, 786603505, 787235028, 590298923, 382273767, 526953577, 711746110, 1414472207, 770914836, 597127144, 249147266, 482085771, 382273767, 597127144, 626376979, 103335435, 382273767, 526953577, 590298923, 512401382, 0, 0, 0, 0],
  #[16039767268, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9688679420, 7762100249, 6047888329, 3809905435, 10512720320, 5964675352, 5964675352, 3147677066, 5267948326, 5964675352, 13067992299, 3809905435, 3706570000, 3147677066, 7585648806, 9688679420, 6047888329, 7762100249, 3809905435, 6047888329, 11796094851, 3809905435, 7512952983, 11796094851, 9507195776, 3147677066, 7512952983, 3706570000, 13067992299, 7585648806, 3706570000, 3147677066, 7585648806, 3706570000, 6492095818, 6492095818, 7585648806, 6047888329, 5964675352, 5267948326, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2542019514, 2043901019, 2542019514, 2043901019],
  #[0, 27308573433, 52898321523, 42550417284, 52898321523, 51419882138, 55465353790, 103141067786, 54756073582, 27308573433, 21653888615, 23592189702, 55465353790, 40316177710, 21653888615, 51419882138, 44557407764, 42550417284, 44557407764, 40316177710, 54756073582, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43669258939, 80125449952, 44557407764, 27308573433, 14114025198, 29850592947, 55440341037, 44594318303, 33824081892, 44557407764, 21653888615, 21653888615, 51419882138, 40316177710, 54756073582, 33824081892, 44557407764, 21653888615, 5853806454, 35481965885, 44594318303, 29850592947, 42550417284, 51419882138, 55440341037, 44557407764, 44594318303, 42550417284, 44557407764, 44557407764, 44594318303, 33438064866, 21653888615, 29850592947, 40316177710, 80125449952, 43669258939, 33824081892, 14114025198, 27308573433, 21653888615, 33824081892, 35481965885, 5853806454, 21653888615, 29850592947, 33438064866, 29023958904, 0, 0, 0, 0],
  #[908585449166, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 548823237207, 439695345844, 342588682096, 215816061860, 595505272368, 337875847872, 337875847872, 178303452134, 298404685146, 337875847872, 740249265916, 215816061860, 209962255406, 178303452134, 429696507144, 548823237207, 342588682096, 439695345844, 215816061860, 342588682096, 668196958409, 215816061860, 425581320646, 668196958409, 538549849640, 178303452134, 425581320646, 209962255406, 740249265916, 429696507144, 209962255406, 178303452134, 429696507144, 209962255406, 367744821760, 367744821760, 429696507144, 342588682096, 337875847872, 298404685146, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 143999277485, 115780683589, 143999277485, 115780683589],
  #[0, 1546923327007, 2996483747253, 2410308075478, 2996483747253, 2912726775431, 3141883265930, 5842529368950, 3101696069920, 1546923327007, 1226601702365, 1336393916818, 3141883265930, 2283733855236, 1226601702365, 2912726775431, 2523988992754, 2410308075478, 2523988992754, 2283733855236, 3101696069920, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2473686307521, 4538788834489, 2523988992754, 1546923327007, 799510685189, 1690922604492, 3140483024738, 2526088759067, 1915989033476, 2523988992754, 1226601702365, 1226601702365, 2912726775431, 2283733855236, 3101696069920, 1915989033476, 2523988992754, 1226601702365, 331596745449, 2009909459061, 2526088759067, 1690922604492, 2410308075478, 2912726775431, 3140483024738, 2523988992754, 2526088759067, 2410308075478, 2523988992754, 2523988992754, 2526088759067, 1894128775472, 1226601702365, 1690922604492, 2283733855236, 4538788834489, 2473686307521, 1915989033476, 799510685189, 1546923327007, 1226601702365, 1915989033476, 2009909459061, 331596745449, 1226601702365, 1690922604492, 1894128775472, 1644075092686, 0, 0, 0, 0],
  #[51467614908516, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31088571250244, 24906972263852, 19406241784003, 12225097296664, 33732936690622, 19139280690142, 19139280690142, 10100155503642, 16903369831708, 19139280690142, 41932078841160, 12225097296664, 11893500551215, 10100155503642, 24340538852235, 31088571250244, 19406241784003, 24906972263852, 12225097296664, 19406241784003, 37850582288228, 12225097296664, 24107461578663, 37850582288228, 30506677207604, 10100155503642, 24107461578663, 11893500551215, 41932078841160, 24340538852235, 11893500551215, 10100155503642, 24340538852235, 11893500551215, 20831178779630, 20831178779630, 24340538852235, 19406241784003, 19139280690142, 16903369831708, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8157005073486, 6558517568069, 8157005073486, 6558517568069],
  #[0, 87626882594763, 169738536169311, 136534021566766, 169738536169311, 164993975256074, 177974744399729, 330955312437890, 175698206778318, 87626882594763, 69481921368895, 75701164576456, 177974744399729, 129364011871226, 69481921368895, 164993975256074, 142973527447473, 136534021566766, 142973527447473, 129364011871226, 175698206778318, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 140124162111501, 257103768019784, 142973527447473, 87626882594763, 45289074634002, 95783887668249, 177895541242797, 143092539134835, 108532833091596, 142973527447473, 69481921368895, 69481921368895, 164993975256074, 129364011871226, 175698206778318, 108532833091596, 142973527447473, 69481921368895, 18783614864733, 113853102941051, 143092539134835, 95783887668249, 136534021566766, 164993975256074, 177895541242797, 142973527447473, 143092539134835, 136534021566766, 142973527447473, 142973527447473, 143092539134835, 107294585372982, 69481921368895, 95783887668249, 129364011871226, 257103768019784, 140124162111501, 108532833091596, 45289074634002, 87626882594763, 69481921368895, 108532833091596, 113853102941051, 18783614864733, 69481921368895, 95783887668249, 107294585372982, 93129972467776, 0, 0, 0, 0],
  #[2915428131919456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1761039346668763, 1410877664761368, 1099283610767867, 692501426516832, 1910831846873774, 1084161338873736, 1084161338873736, 572132133164616, 957505990092019, 1084161338873736, 2375279407108387, 692501426516832, 673717811652099, 572132133164616, 1378791159782106, 1761039346668763, 1099283610767867, 1410877664761368, 692501426516832, 1099283610767867, 2144079267516174, 692501426516832, 1365588590127366, 2144079267516174, 1728077806584724, 572132133164616, 1365588590127366, 673717811652099, 2375279407108387, 1378791159782106, 673717811652099, 572132133164616, 1378791159782106, 673717811652099, 1179999974431021, 1179999974431021, 1378791159782106, 1099283610767867, 1084161338873736, 957505990092019, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 462061042679883, 371513144608868, 462061042679883, 371513144608868],
  #[0, 4963702048714830, 9614988706500692, 7734089267189795, 9614988706500692, 9346228343729718, 10081535503702306, 18747254545286220, 9952578156814524, 4963702048714830, 3935864304800873, 4288158535032348, 10081535503702306, 7327937052215703, 3935864304800873, 9346228343729718, 8098860370731404, 7734089267189795, 8098860370731404, 7327937052215703, 9952578156814524, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7937456236186132, 14563868875990581, 8098860370731404, 4963702048714830, 2565440133958083, 5425763091394713, 10077049749180575, 8105602411798663, 6147937077784682, 8098860370731404, 3935864304800873, 3935864304800873, 9346228343729718, 7327937052215703, 9952578156814524, 6147937077784682, 8098860370731404, 3935864304800873, 1064014571125700, 6449308939760311, 8105602411798663, 5425763091394713, 7734089267189795, 9346228343729718, 10077049749180575, 8098860370731404, 8105602411798663, 7734089267189795, 8098860370731404, 8098860370731404, 8105602411798663, 6077795795151443, 3935864304800873, 5425763091394713, 7327937052215703, 14563868875990581, 7937456236186132, 6147937077784682, 2565440133958083, 4963702048714830, 3935864304800873, 6147937077784682, 6449308939760311, 1064014571125700, 3935864304800873, 5425763091394713, 6077795795151443, 5275428080781498, 0, 0, 0, 0],
  #[165146980589118258, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 99755616456500589, 79920404671271940, 62269883480666173, 39227350767396346, 108240744235218486, 61413268670176083, 61413268670176083, 32408925565060134, 54238764073403254, 61413268670176083, 134549783144652198, 39227350767396346, 38163336196270646, 32408925565060134, 78102833118587372, 99755616456500589, 62269883480666173, 79920404671271940, 39227350767396346, 62269883480666173, 121453247547450946, 39227350767396346, 77354964537313857, 121453247547450946, 97888483556865254, 32408925565060134, 77354964537313857, 38163336196270646, 134549783144652198, 78102833118587372, 38163336196270646, 32408925565060134, 78102833118587372, 38163336196270646, 66842129206400455, 66842129206400455, 78102833118587372, 62269883480666173, 61413268670176083, 54238764073403254, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26173855386332034, 21044689014079387, 26173855386332034, 21044689014079387],
  #[0, 281173255375835048, 544649462516465834, 438104261535546033, 544649462516465834, 529425292293989252, 571077412091725965, 1061954663775535560, 563772503196695338, 281173255375835048, 222950481795513465, 242906495094901892, 571077412091725965, 415097408316777186, 222950481795513465, 529425292293989252, 458767037794024237, 438104261535546033, 458767037794024237, 415097408316777186, 563772503196695338, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 449624164544275019, 824983115494500111, 458767037794024237, 281173255375835048, 145321610825000320, 307347110762167082, 570823317902797868, 459148950549625420, 348255279110376731, 458767037794024237, 222950481795513465, 222950481795513465, 529425292293989252, 415097408316777186, 563772503196695338, 348255279110376731, 458767037794024237, 222950481795513465, 60272039781475733, 365326756314389203, 459148950549625420, 307347110762167082, 438104261535546033, 529425292293989252, 570823317902797868, 458767037794024237, 459148950549625420, 438104261535546033, 458767037794024237, 458767037794024237, 459148950549625420, 344282067300309816, 222950481795513465, 307347110762167082, 415097408316777186, 824983115494500111, 449624164544275019, 348255279110376731, 145321610825000320, 281173255375835048, 222950481795513465, 348255279110376731, 365326756314389203, 60272039781475733, 222950481795513465, 307347110762167082, 344282067300309816, 298831239001919168, 0, 0, 0, 0],
  #[9354895388703582168, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5650744281888803256, 4527161361948139538, 3527332102611589848, 2222067656107571871, 6131391778448976948, 3478808401066702385, 3478808401066702385, 1835831976687299314, 3072402294425077854, 3478808401066702385, 7621690336028828612, 2222067656107571871, 2161795616326096138, 1835831976687299314, 4424203401941160118, 5650744281888803256, 3527332102611589848, 4527161361948139538, 2222067656107571871, 3527332102611589848, 6879825597392208299, 2222067656107571871, 4381839751123139218, 6879825597392208299, 5544978919069943746, 1835831976687299314, 4381839751123139218, 2161795616326096138, 7621690336028828612, 4424203401941160118, 2161795616326096138, 1835831976687299314, 4424203401941160118, 2161795616326096138, 3786330941743774208, 3786330941743774208, 4424203401941160118, 3527332102611589848, 3478808401066702385, 3072402294425077854, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1482640990039590690, 1192094857407657438, 1482640990039590690, 1192094857407657438],
  #[0, 15927305402556104513, 30852145959825785545, 24816799682582736292, 30852145959825785545, 29989759471835360447, 32349180300203640684, 60155352278067407144, 31935387285412942410, 15927305402556104513, 12629225356111370018, 13759651194784416598, 32349180300203640684, 23513556290458386840, 12629225356111370018, 29989759471835360447, 25987260727343072064, 24816799682582736292, 25987260727343072064, 23513556290458386840, 31935387285412942410, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25469354702811432385, 46731891313225963489, 25987260727343072064, 15927305402556104513, 8231870008095302099, 17409946392595695203, 32334786949865376235, 26008894539990393730, 19727225348714612632, 25987260727343072064, 12629225356111370018, 12629225356111370018, 29989759471835360447, 23513556290458386840, 31935387285412942410, 19727225348714612632, 25987260727343072064, 12629225356111370018, 3414162513515229309, 20694254162236392031, 26008894539990393730, 17409946392595695203, 24816799682582736292, 29989759471835360447, 32334786949865376235, 25987260727343072064, 26008894539990393730, 24816799682582736292, 25987260727343072064, 25987260727343072064, 26008894539990393730, 19502159304828734593, 12629225356111370018, 17409946392595695203, 23513556290458386840, 46731891313225963489, 25469354702811432385, 19727225348714612632, 8231870008095302099, 15927305402556104513, 12629225356111370018, 19727225348714612632, 20694254162236392031, 3414162513515229309, 12629225356111370018, 17409946392595695203, 19502159304828734593, 16927557272191130584, 0, 0, 0, 0],
  #[529916244425510621368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 320091360039809748367, 256445021468652394432, 199808817013612596947, 125870969040506764987, 347318058532067200660, 197060149384372953242, 197060149384372953242, 103992310534666931588, 174038919398007959362, 197060149384372953242, 431737325881396702715, 125870969040506764987, 122456806526991535678, 103992310534666931588, 250612877423538405303, 320091360039809748367, 199808817013612596947, 256445021468652394432, 125870969040506764987, 199808817013612596947, 389713747825256192489, 125870969040506764987, 248213151460557092333, 389713747825256192489, 314100188515535755164, 103992310534666931588, 248213151460557092333, 122456806526991535678, 431737325881396702715, 250612877423538405303, 122456806526991535678, 103992310534666931588, 250612877423538405303, 122456806526991535678, 214480032960657476786, 214480032960657476786, 250612877423538405303, 199808817013612596947, 197060149384372953242, 174038919398007959362, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 83985497890546767267, 67527257608337710273, 83985497890546767267, 67527257608337710273],
  #[0, 902216167562581504733, 1747646835398061543465, 1405769358189481252875, 1747646835398061543465, 1698796197103350547271, 1832447656942996121007, 3407552627820349475376, 1809007988782552388490, 902216167562581504733, 715393533879375554423, 779427495650512384978, 1832447656942996121007, 1331945994297355515921, 715393533879375554423, 1698796197103350547271, 1472071149294903376026, 1405769358189481252875, 1472071149294903376026, 1331945994297355515921, 1809007988782552388490, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1442733909117739928518, 2647168922007544654876, 1472071149294903376026, 902216167562581504733, 466301488399705926686, 986201665453128272000, 1831632333288608310732, 1473296615797818963148, 1117465961336698039135, 1472071149294903376026, 715393533879375554423, 715393533879375554423, 1698796197103350547271, 1331945994297355515921, 1809007988782552388490, 1117465961336698039135, 1472071149294903376026, 715393533879375554423, 193398226648844475260, 1172244155878779078318, 1473296615797818963148, 986201665453128272000, 1405769358189481252875, 1698796197103350547271, 1831632333288608310732, 1472071149294903376026, 1473296615797818963148, 1405769358189481252875, 1472071149294903376026, 1472071149294903376026, 1473296615797818963148, 1104716898270441368045, 715393533879375554423, 986201665453128272000, 1331945994297355515921, 2647168922007544654876, 1442733909117739928518, 1117465961336698039135, 466301488399705926686, 902216167562581504733, 715393533879375554423, 1117465961336698039135, 1172244155878779078318, 193398226648844475260, 715393533879375554423, 986201665453128272000, 1104716898270441368045, 958876310346825574940, 0, 0, 0, 0],
  #[30017569886372177468776, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18131855498053559668077, 14526552895433007906303, 11318345477897092928011, 7130071308289547758310, 19674135685357047691630, 11162644791751618214568, 11162644791751618214568, 5890735530185444678348, 9858587051613388999648, 11162644791751618214568, 24456139038039356387714, 7130071308289547758310, 6936673081640703283050, 5890735530185444678348, 14196185985381477556912, 18131855498053559668077, 11318345477897092928011, 14526552895433007906303, 7130071308289547758310, 11318345477897092928011, 22075676644944423689983, 7130071308289547758310, 14060251407033301979617, 22075676644944423689983, 17792480339367557361616, 5890735530185444678348, 14060251407033301979617, 6936673081640703283050, 24456139038039356387714, 14196185985381477556912, 6936673081640703283050, 5890735530185444678348, 14196185985381477556912, 6936673081640703283050, 12149409356257570090509, 12149409356257570090509, 14196185985381477556912, 11318345477897092928011, 11162644791751618214568, 9858587051613388999648, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4757432102939261472566, 3825140663778570788726, 4757432102939261472566, 3825140663778570788726],
  #[0, 51106825179673208260701, 98996985978718937059815, 79631036786901536878550, 98996985978718937059815, 96229798776488961213846, 103800602801983686587259, 193023803713816972512864, 102472842263117124008066, 51106825179673208260701, 40524093431131064376304, 44151353289888847379966, 103800602801983686587259, 75449247665909498489756, 40524093431131064376304, 96229798776488961213846, 83386759825218850634507, 79631036786901536878550, 83386759825218850634507, 75449247665909498489756, 102472842263117124008066, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 81724926157039262897276, 149951202580198543560214, 83386759825218850634507, 51106825179673208260701, 26414056306661817137179, 55864257282612469733267, 103754418081658198532381, 83456177450680107667276, 63299838309651928399247, 83386759825218850634507, 40524093431131064376304, 40524093431131064376304, 96229798776488961213846, 75449247665909498489756, 102472842263117124008066, 63299838309651928399247, 83386759825218850634507, 40524093431131064376304, 10955211972068118547036, 66402797128743044774360, 83456177450680107667276, 55864257282612469733267, 79631036786901536878550, 96229798776488961213846, 103754418081658198532381, 83386759825218850634507, 83456177450680107667276, 79631036786901536878550, 83386759825218850634507, 83386759825218850634507, 83456177450680107667276, 62577656464964473985634, 40524093431131064376304, 55864257282612469733267, 75449247665909498489756, 149951202580198543560214, 81724926157039262897276, 63299838309651928399247, 26414056306661817137179, 51106825179673208260701, 40524093431131064376304, 63299838309651928399247, 66402797128743044774360, 10955211972068118547036, 40524093431131064376304, 55864257282612469733267, 62577656464964473985634, 54316388598887317649794, 0, 0, 0, 0],
  #[1700371542421991554910438, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1027094838686076964029734, 822869314429744301832859, 641137594776816274655403, 403889135400105584131997, 1114458650974707792102432, 632317793009283629569133, 632317793009283629569133, 333685874551797916603566, 558448299926567685032765, 632317793009283629569133, 1385339420053405249816452, 403889135400105584131997, 392933923428037465584961, 333685874551797916603566, 804155391388936662168460, 1027094838686076964029734, 641137594776816274655403, 822869314429744301832859, 403889135400105584131997, 641137594776816274655403, 1250496042443858996486715, 403889135400105584131997, 796455258123082484695680, 1250496042443858996486715, 1007870635525949102057770, 333685874551797916603566, 796455258123082484695680, 392933923428037465584961, 1385339420053405249816452, 804155391388936662168460, 392933923428037465584961, 333685874551797916603566, 804155391388936662168460, 392933923428037465584961, 688213936191364501172315, 688213936191364501172315, 804155391388936662168460, 641137594776816274655403, 632317793009283629569133, 558448299926567685032765, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 269488909121612593070103, 216678443834103740721939, 269488909121612593070103, 216678443834103740721939],
  #[0, 2894990883292743124649993, 5607770994837816092494257, 4510769837758134192907334, 5607770994837816092494257, 5451021251624204313431726, 5879876077881179855238983, 10934002455504186652769438, 5804663918990466729365476, 2894990883292743124649993, 2295522772620780855274115, 2500992084887717992973430, 5879876077881179855238983, 4273888729621694685008489, 2295522772620780855274115, 5451021251624204313431726, 4723516059371064762608200, 4510769837758134192907334, 4723516059371064762608200, 4273888729621694685008489, 5804663918990466729365476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4629380035437320858752268, 8494117231509207706002082, 4723516059371064762608200, 2894990883292743124649993, 1496247358951462479034959, 3164479792414355717720096, 5877259903959428685564360, 4727448281592237933629273, 3585674793430330183836174, 4723516059371064762608200, 2295522772620780855274115, 2295522772620780855274115, 5451021251624204313431726, 4273888729621694685008489, 5804663918990466729365476, 3585674793430330183836174, 4723516059371064762608200, 2295522772620780855274115, 620567579234209324853936, 3761444614031156387456574, 4727448281592237933629273, 3164479792414355717720096, 4510769837758134192907334, 5451021251624204313431726, 5877259903959428685564360, 4723516059371064762608200, 4727448281592237933629273, 4510769837758134192907334, 4723516059371064762608200, 4723516059371064762608200, 4727448281592237933629273, 3544766170197052646734635, 2295522772620780855274115, 3164479792414355717720096, 4273888729621694685008489, 8494117231509207706002082, 4629380035437320858752268, 3585674793430330183836174, 1496247358951462479034959, 2894990883292743124649993, 2295522772620780855274115, 3585674793430330183836174, 3761444614031156387456574, 620567579234209324853936, 2295522772620780855274115, 3164479792414355717720096, 3544766170197052646734635, 3076799414804720557255068, 0, 0, 0, 0],
  #[96319035592388073867700014, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 58180686900492737993113487, 46612153171949997069679720, 36317800710194233682601735, 22878653892694135165378368, 63129486580667558834383424, 35818195312666601380114569, 35818195312666601380114569, 18901928681926605392474946, 31633793165282267180384416, 35818195312666601380114569, 78473765044083957354555004, 22878653892694135165378368, 22258086313459925840524432, 18901928681926605392474946, 45552086607323432638117269, 58180686900492737993113487, 36317800710194233682601735, 46612153171949997069679720, 22878653892694135165378368, 36317800710194233682601735, 70835443792883330526334389, 22878653892694135165378368, 45115905812998534590644761, 70835443792883330526334389, 57091715071606007700824230, 18901928681926605392474946, 45115905812998534590644761, 22258086313459925840524432, 78473765044083957354555004, 45552086607323432638117269, 22258086313459925840524432, 18901928681926605392474946, 45552086607323432638117269, 22258086313459925840524432, 38984481309708682422647973, 38984481309708682422647973, 45552086607323432638117269, 36317800710194233682601735, 35818195312666601380114569, 31633793165282267180384416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15265435336917484815948688, 12273940267271959363659879, 15265435336917484815948688, 12273940267271959363659879],
  #[0, 163989294675331103910773310, 317657100563258470897860818, 255516509017436924951549004, 317657100563258470897860818, 308777874041772296139576280, 333070731363632511476510244, 619366147576957580386125832, 328810272735298761062754308, 163989294675331103910773310, 130031898395771699374314492, 141670887585766661052668778, 333070731363632511476510244, 242098171132588797191637661, 130031898395771699374314492, 308777874041772296139576280, 267567705112130152799581903, 255516509017436924951549004, 267567705112130152799581903, 242098171132588797191637661, 328810272735298761062754308, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 262235287570749180950175855, 481156711657615789428622250, 267567705112130152799581903, 163989294675331103910773310, 84756242401561617051006776, 179254730012248588726721998, 332922535900175955713809506, 267790449284708884315208883, 203113689822880114768989688, 267567705112130152799581903, 130031898395771699374314492, 130031898395771699374314492, 308777874041772296139576280, 242098171132588797191637661, 328810272735298761062754308, 203113689822880114768989688, 267567705112130152799581903, 130031898395771699374314492, 35152594159966094529038247, 213070325290115677542619368, 267790449284708884315208883, 179254730012248588726721998, 255516509017436924951549004, 308777874041772296139576280, 332922535900175955713809506, 267567705112130152799581903, 267790449284708884315208883, 255516509017436924951549004, 267567705112130152799581903, 267567705112130152799581903, 267790449284708884315208883, 200796385022843718178959489, 130031898395771699374314492, 179254730012248588726721998, 242098171132588797191637661, 481156711657615789428622250, 262235287570749180950175855, 203113689822880114768989688, 84756242401561617051006776, 163989294675331103910773310, 130031898395771699374314492, 203113689822880114768989688, 213070325290115677542619368, 35152594159966094529038247, 130031898395771699374314492, 179254730012248588726721998, 200796385022843718178959489, 174287998211805438712995960, 0, 0, 0, 0],
  #[5456076149237165677047910650, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3295695977349477059253438160, 2640386249945303239838786564, 2057253636614695135323605031, 1295981392077821212056474579, 3576025070516750792088770458, 2028953051203653127782061787, 2028953051203653127782061787, 1070716308793678074229581572, 1791923925914281272238559855, 2028953051203653127782061787, 4445215166084074904042006165, 1295981392077821212056474579, 1260828797917855117527436332, 1070716308793678074229581572, 2580337850744262213074735938, 3295695977349477059253438160, 2057253636614695135323605031, 2640386249945303239838786564, 1295981392077821212056474579, 2057253636614695135323605031, 4012535767431465028974254843, 1295981392077821212056474579, 2555630007543741622787779788, 4012535767431465028974254843, 3234010214133521870113608890, 1070716308793678074229581572, 2555630007543741622787779788, 1260828797917855117527436332, 4445215166084074904042006165, 2580337850744262213074735938, 1260828797917855117527436332, 1070716308793678074229581572, 2580337850744262213074735938, 1260828797917855117527436332, 2208310095258675508143193476, 2208310095258675508143193476, 2580337850744262213074735938, 2057253636614695135323605031, 2028953051203653127782061787, 1791923925914281272238559855, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 864723957598695045806747163, 695268098747039245113588496, 864723957598695045806747163, 695268098747039245113588496],
  #[0, 9289317255987296646472304334, 17993964737705031768354779938, 14473956492735625920950856228, 17993964737705031768354779938, 17490993172949649695482719915, 18867083357152863915380467909, 35084538011163675791385198166, 18625745945872429428768223714, 9289317255987296646472304334, 7365770796123981376354334453, 8025071534862930057948509686, 18867083357152863915380467909, 13713862988416634023936469872, 7365770796123981376354334453, 17490993172949649695482719915, 15156607052695898803097593906, 14473956492735625920950856228, 15156607052695898803097593906, 13713862988416634023936469872, 18625745945872429428768223714, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14854547589721398886406213066, 27255543438270614022095727203, 15156607052695898803097593906, 9289317255987296646472304334, 4801091599621819497702008306, 10154041213585991692279051497, 18858688695303726814161527101, 15169224591482665166064444724, 11505552893157958515793276396, 15156607052695898803097593906, 7365770796123981376354334453, 7365770796123981376354334453, 17490993172949649695482719915, 13713862988416634023936469872, 18625745945872429428768223714, 11505552893157958515793276396, 15156607052695898803097593906, 7365770796123981376354334453, 1991249490824860457170063075, 12069555231485333964052801365, 15169224591482665166064444724, 10154041213585991692279051497, 14473956492735625920950856228, 17490993172949649695482719915, 18858688695303726814161527101, 15156607052695898803097593906, 15169224591482665166064444724, 14473956492735625920950856228, 15156607052695898803097593906, 15156607052695898803097593906, 15169224591482665166064444724, 11374287132738294718939212869, 7365770796123981376354334453, 10154041213585991692279051497, 13713862988416634023936469872, 27255543438270614022095727203, 14854547589721398886406213066, 11505552893157958515793276396, 4801091599621819497702008306, 9289317255987296646472304334, 7365770796123981376354334453, 11505552893157958515793276396, 12069555231485333964052801365, 1991249490824860457170063075, 7365770796123981376354334453, 10154041213585991692279051497, 11374287132738294718939212869, 9872696339754516693334297602, 0, 0, 0, 0],
  #[309064213145305429006929208390, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 186687585756675516798951172149, 149566992178647250223524074892, 116534934456430977000144365182, 73412001269356689974811565416, 202567072815080947024693545568, 114931823003735894631622959494, 114931823003735894631622959494, 60651663288357127938324077260, 101505100557728119434312271772, 114931823003735894631622959494, 251803107212761722986837122136, 73412001269356689974811565416, 71420751778531829517641502341, 60651663288357127938324077260, 146165498001862501724192815316, 186687585756675516798951172149, 116534934456430977000144365182, 149566992178647250223524074892, 73412001269356689974811565416, 116534934456430977000144365182, 227293603637107944796216619616, 73412001269356689974811565416, 144765900579025430725822066586, 227293603637107944796216619616, 183193341660897607217033773680, 60651663288357127938324077260, 144765900579025430725822066586, 71420751778531829517641502341, 251803107212761722986837122136, 146165498001862501724192815316, 71420751778531829517641502341, 60651663288357127938324077260, 146165498001862501724192815316, 71420751778531829517641502341, 125091659885899270151583039246, 125091659885899270151583039246, 146165498001862501724192815316, 116534934456430977000144365182, 114931823003735894631622959494, 101505100557728119434312271772, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48983046099994203170207031628, 39384070527378851279566360661, 48983046099994203170207031628, 39384070527378851279566360661],
  #[0, 526201513661110433997431177639, 1019283895772020298223694719455, 819889945112333886207742313735, 1019283895772020298223694719455, 990792630869612859052149524420, 1068742464846397374546926745611, 1987394390656190722595102180190, 1055071695766249759732087999456, 526201513661110433997431177639, 417240539362895611771172550214, 454587207274215889592433239232, 1068742464846397374546926745611, 776833782697498300551929604539, 417240539362895611771172550214, 990792630869612859052149524420, 858559284101818660062863457869, 819889945112333886207742313735, 858559284101818660062863457869, 776833782697498300551929604539, 1055071695766249759732087999456, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 841448861209289429750710125995, 1543914134661525517555421991647, 858559284101818660062863457869, 526201513661110433997431177639, 271962039547998143368542671936, 575184559761104637167638209267, 1068266941872014501393901751083, 859274015639712737487308674396, 651742122811599030400346565293, 858559284101818660062863457869, 417240539362895611771172550214, 417240539362895611771172550214, 990792630869612859052149524420, 776833782697498300551929604539, 1055071695766249759732087999456, 651742122811599030400346565293, 858559284101818660062863457869, 417240539362895611771172550214, 112796071796735541254377926077, 683690529347619714917361637642, 859274015639712737487308674396, 575184559761104637167638209267, 819889945112333886207742313735, 990792630869612859052149524420, 1068266941872014501393901751083, 858559284101818660062863457869, 859274015639712737487308674396, 819889945112333886207742313735, 858559284101818660062863457869, 858559284101818660062863457869, 859274015639712737487308674396, 644306458820240863637795276981, 417240539362895611771172550214, 575184559761104637167638209267, 776833782697498300551929604539, 1543914134661525517555421991647, 841448861209289429750710125995, 651742122811599030400346565293, 271962039547998143368542671936, 526201513661110433997431177639, 417240539362895611771172550214, 651742122811599030400346565293, 683690529347619714917361637642, 112796071796735541254377926077, 417240539362895611771172550214, 575184559761104637167638209267, 644306458820240863637795276981, 559247532917103969310095286882, 0, 0, 0, 0],
  #[17507213102310280980479531605298, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10575081838612377666473188272584, 8472353296730887363018200633208, 6601223450070907067219051771244, 4158487122821485933061069020758, 11474589293900261649152178210060, 6510413797463561063998917178828, 6510413797463561063998917178828, 3435666599483062795100344264530, 5749845342333746546361368945726, 6510413797463561063998917178828, 14263607594468163370019638288063, 4158487122821485933061069020758, 4045691051024750391806691094681, 3435666599483062795100344264530, 8279672679285059613489657542848, 10575081838612377666473188272584, 6601223450070907067219051771244, 8472353296730887363018200633208, 4158487122821485933061069020758, 6601223450070907067219051771244, 12875245293430489231164477861966, 4158487122821485933061069020758, 8200391257182889219649657961272, 12875245293430489231164477861966, 10377147320753780153124718665728, 3435666599483062795100344264530, 8200391257182889219649657961272, 4045691051024750391806691094681, 14263607594468163370019638288063, 8279672679285059613489657542848, 4045691051024750391806691094681, 3435666599483062795100344264530, 8279672679285059613489657542848, 4045691051024750391806691094681, 7085926657948348816223393837147, 7085926657948348816223393837147, 8279672679285059613489657542848, 6601223450070907067219051771244, 6510413797463561063998917178828, 5749845342333746546361368945726, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2774687556820830019417391306682, 2230945176545172630826686447382, 2774687556820830019417391306682, 2230945176545172630826686447382]
]

private def traceAt (n : ℕ) (i : Index) : ℤ :=
  (snapshots[n]?.getD #[])[i.val]?.getD 0

set_option maxRecDepth 4096 in
private theorem trace_initial : ∀ i : Index, traceAt 0 i = model 0 i := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem trace_step (n : Fin 36) :
    ∀ i : Index, traceAt (n.val + 1) i = step (traceAt n.val) i := by
  fin_cases n <;> decide +kernel

private theorem trace_correct (n : ℕ) (h : n ≤ 36) : traceAt n = model n := by
  induction n with
  | zero => exact funext trace_initial
  | succ k ih =>
    rw [model, ← ih (by omega)]
    exact funext (trace_step ⟨k, by omega⟩)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem trace_recurrence : ∀ i : Index, traceAt 36 i =
    (lagTerms.map fun (c,j) => c * traceAt (2 * (17-j)) i).sum := by
  decide +kernel

private theorem model_base : evenModel 18 = combination 0 := by
  funext i
  rw [combination_apply]
  change model 36 i = (lagTerms.map fun (c,j) => c * model (2*(0+(17-j))) i).sum
  rw [← trace_correct 36 (by decide), trace_recurrence]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  obtain ⟨c,j⟩ := p
  change c * traceAt (2 * (17-j)) i = c * model (2 * (0 + (17-j))) i
  rw [Nat.zero_add, trace_correct _ (by omega)]

private theorem model_recurrence (n : ℕ) : evenModel (n + 18) = combination n := by
  induction n with
  | zero => exact model_base
  | succ n ih =>
    rw [show n+1+18 = (n+18)+1 by omega, even_succ, combination_succ, ih]

private theorem initial_model (n : ℕ) : (a n : ℤ) = evenModel n 0 := by
  rw [evenModel, ← count_model, state_zero]
  rfl

end A333603

open OMA.S_oeis_a333603 A333603 in
theorem OMA.solution : type_of% @OMA.S_oeis_a333603.main := by
  intro n
  simp only [initial_model]
  rw [← combination_apply]
  exact congrFun (model_recurrence n) 0
