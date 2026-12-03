import OMAStatements.S_oeis_a378944

/- Crux. For every type α with a Fintype instance, every t u : α → α,
   and every s : α, suppose that
     (∀ x : α, t (t x) = x ∧ u (u x) = x ∧ t x ≠ x),
     u s = s, and
     (∀ x y : α, Relation.ReflTransGen (fun a b : α => t a = b ∨ u a = b) x y).
   Define w : ℕ → α by w 0 = s and
   w (i+1) = (if i % 2 = 0 then t else u) (w i) for every i : ℕ.
   Then (fun i : Fin (Fintype.card α) => w i.val) is bijective and
   u (w (Fintype.card α - 1)) = w (Fintype.card α - 1). -/

namespace OMA.Folding

open OMA.S_oeis_a378944

private def step {α : Type*} (t u : α → α) (i : ℕ) : α → α :=
  if i % 2 = 0 then t else u

private def walk {α : Type*} (t u : α → α) (s : α) : ℕ → α
  | 0 => s
  | i + 1 => step t u i (walk t u s i)

private theorem step_congr {α : Type*} (t u : α → α) {i j : ℕ}
    (h : i % 2 = j % 2) : step t u i = step t u j := by
  simp only [step, h]

private theorem walk_prev {α : Type*} {t u : α → α} {s : α}
    (ht : Function.Involutive t) (hu : Function.Involutive u) (i : ℕ) :
    step t u i (walk t u s (i+1)) = walk t u s i := by
  rw [walk]
  by_cases hi : i % 2 = 0 <;> simp [step, hi, ht _, hu _]

private theorem alternatingWalk {α : Type*} [Fintype α] (t u : α → α) (s : α)
    (ht : Function.Involutive t) (hu : Function.Involutive u)
    (htf : ∀ x, t x ≠ x) (hus : u s = s)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => t a = b ∨ u a = b) x y) :
    Function.Bijective (fun i : Fin (Fintype.card α) => walk t u s i) ∧
      u (walk t u s (Fintype.card α - 1)) = walk t u s (Fintype.card α - 1) := by
  classical
  let w := walk t u s
  let repeats (r : ℕ) := ∃ j ≤ r, w (r+1) = w j
  have hex : ∃ r, repeats r := by
    obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite w
    rcases lt_or_gt_of_ne hab with h | h
    · refine ⟨b-1, a, by omega, ?_⟩
      rw [show b-1+1 = b by omega, he]
    · refine ⟨a-1, b, by omega, ?_⟩
      rwa [show a-1+1 = a by omega]
  -- Before the first repeated vertex, each visited vertex has a unique index.
  let r := Nat.find hex
  have hsep (a b : ℕ) (hab : a < b) (hb : b ≤ r) : w b ≠ w a := by
    intro h
    apply Nat.find_min hex (m := b-1) (by change b-1 < r; omega)
    exact ⟨a, by omega, by rwa [show b-1+1 = b by omega]⟩
  obtain ⟨j, hj, he⟩ : repeats r := Nat.find_spec hex
  have hrj : w r = step t u r (w j) :=
    (walk_prev ht hu r).symm.trans (congrArg (step t u r) he)
  have hjr : j = r := by
    by_contra hn
    have hjlt : j < r := lt_of_le_of_ne hj hn
    by_cases hp : j % 2 = r % 2
    · rw [← step_congr t u hp] at hrj
      change w r = w (j+1) at hrj
      exact hsep (j+1) r (by omega) le_rfl hrj
    · by_cases hz : j = 0
      · subst j
        have hr : r % 2 ≠ 0 := by omega
        exact hsep 0 r hjlt le_rfl (by simpa [step, hr, w, walk, hus] using hrj)
      · have hprev : (j-1) % 2 = r % 2 := by omega
        have hwj : w j = w (j-1+1) := by rw [show j-1+1 = j by omega]
        rw [← step_congr t u hprev, hwj, walk_prev ht hu] at hrj
        exact hsep (j-1) r (by omega) le_rfl hrj
  -- The only possible repeat is the lower matching fixing the last vertex.
  have hrOdd : r % 2 ≠ 0 := by
    intro h
    exact htf (w r) (by simpa [hjr, step, h] using hrj.symm)
  have hlast : u (w r) = w r := by simpa [hjr, step, hrOdd] using hrj.symm
  have htclosed (j : ℕ) (hj : j ≤ r) : ∃ i ≤ r, w i = t (w j) := by
    by_cases hp : j % 2 = 0
    · refine ⟨j+1, by omega, ?_⟩
      change step t u j (w j) = _
      simp [step, hp]
    · have hprev : (j-1) % 2 = 0 := by omega
      refine ⟨j-1, by omega, ?_⟩
      have h := (walk_prev (s := s) ht hu (j-1)).symm
      change w (j-1) = step t u (j-1) (w (j-1+1)) at h
      simpa only [step, hprev, if_true, show j-1+1 = j by omega] using h
  have huclosed (j : ℕ) (hj : j ≤ r) : ∃ i ≤ r, w i = u (w j) := by
    by_cases hp : j % 2 = 0
    · by_cases hz : j = 0
      · subst j
        exact ⟨0, Nat.zero_le _, hus.symm⟩
      · have hprev : (j-1) % 2 ≠ 0 := by omega
        refine ⟨j-1, by omega, ?_⟩
        have h := (walk_prev (s := s) ht hu (j-1)).symm
        change w (j-1) = step t u (j-1) (w (j-1+1)) at h
        simpa only [step, hprev, if_false, show j-1+1 = j by omega] using h
    · by_cases heq : j = r
      · exact ⟨r, le_rfl, by simpa only [heq] using hlast.symm⟩
      · refine ⟨j+1, by omega, ?_⟩
        change step t u j (w j) = _
        simp [step, hp]
  -- Both matchings preserve the visited set, so connectedness makes it exhaustive.
  have hsurj (a : α) : ∃ i ≤ r, w i = a := by
    induction hc s a with
    | refl => exact ⟨0, Nat.zero_le _, rfl⟩
    | tail _ edge ih =>
      obtain ⟨i, hi, rfl⟩ := ih
      rcases edge with edge | edge
      · rw [← edge]
        exact htclosed i hi
      · rw [← edge]
        exact huclosed i hi
  have hbij : Function.Bijective (fun i : Fin (r+1) => w i) := by
    constructor
    · intro a b hab
      apply Fin.ext
      by_contra h
      rcases lt_or_gt_of_ne h with hl | hl
      · exact hsep a b hl (by have := b.isLt; omega) hab.symm
      · exact hsep b a hl (by have := a.isLt; omega) hab
    · intro a
      obtain ⟨i, hi, heq⟩ := hsurj a
      exact ⟨⟨i, by omega⟩, heq⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective _ hbij)
  rw [Fintype.card_fin] at hcard
  rw [← hcard]
  exact ⟨hbij, by simpa only [Nat.add_sub_cancel] using hlast⟩


private def pos {d : ℕ} (p : Equiv.Perm (Fin d)) (i : ℕ) : ℕ :=
  if hi : i < d then (p ⟨i, hi⟩).val else 0

private theorem pos_apply {d : ℕ} (p : Equiv.Perm (Fin d)) (i : Fin d) :
    pos p i = (p i).val := by simp [pos, i.isLt]

private theorem pos_injective {d : ℕ} (p : Equiv.Perm (Fin d))
    {i j : ℕ} (hi : i < d) (hj : j < d) (h : pos p i = pos p j) : i = j := by
  simp only [pos, dif_pos hi, dif_pos hj] at h
  exact congrArg Fin.val (p.injective (Fin.ext h))

private def lineOK (d : ℕ) (v : ℕ → ℕ) : Prop :=
  ∀ i j : ℕ, i+1 < d → j+1 < d → i % 2 = j % 2 →
    ¬ Crosses (v i) (v (i+1)) (v j) (v (j+1))

private theorem cross_flip_left (a b c d : ℕ) :
    Crosses b a c d ↔ Crosses a b c d := by
  simp only [Crosses, Between]
  omega

private theorem cross_flip_right (a b c d : ℕ) :
    Crosses a b d c ↔ Crosses a b c d := by
  simp only [Crosses]
  tauto

private theorem cross_comm (a b c d : ℕ) :
    Crosses a b c d ↔ Crosses c d a b := by
  simp only [Crosses, Between]
  omega

private theorem cross_diag_left (a c d : ℕ) : ¬ Crosses a a c d := by
  simp only [Crosses, Between]
  omega

private theorem cross_diag_right (a b c : ℕ) : ¬ Crosses a b c c := by
  simp only [Crosses]
  tauto

private theorem between_flip (z a b : ℕ) : Between z b a ↔ Between z a b := by
  simp only [Between, or_comm]

-- The two alternating matchings in stamp-label order.
private def mateNat (d r i : ℕ) : ℕ :=
  if i % 2 = r then if i+1 < d then i+1 else i else if i = 0 then i else i-1

private theorem mateNat_lt {d r i : ℕ} (hi : i < d) : mateNat d r i < d := by
  unfold mateNat
  split_ifs <;> omega

private theorem mateNat_inv {d r i : ℕ} (hr : r < 2) (hi : i < d) :
    mateNat d r (mateNat d r i) = i := by
  by_cases hp : i % 2 = r
  · by_cases hd : i+1 < d
    · have hp' : (i+1) % 2 ≠ r := by omega
      simp [mateNat, hp, hd, hp']
    · simp [mateNat, hp, hd]
  · by_cases h0 : i = 0
    · simp only [mateNat, if_neg hp, if_pos h0]
    · have hp' : (i-1) % 2 = r := by omega
      have hsub : i-1+1 = i := by omega
      simp [mateNat, hp, h0, hp', hsub, hi]

private def mate {d : ℕ} (r : ℕ) (hr : r < 2) : Equiv.Perm (Fin d) where
  toFun i := ⟨mateNat d r i, mateNat_lt i.isLt⟩
  invFun i := ⟨mateNat d r i, mateNat_lt i.isLt⟩
  left_inv i := Fin.ext (mateNat_inv hr i.isLt)
  right_inv i := Fin.ext (mateNat_inv hr i.isLt)

private theorem mate_involutive {d r : ℕ} (hr : r < 2) :
    Function.Involutive (mate (d := d) r hr) :=
  fun i => Fin.ext (mateNat_inv hr i.isLt)

private theorem mate_next {d r i : ℕ} (hr : r < 2) (hi : i+1 < d) (hp : i%2 = r) :
    mate r hr (⟨i, by omega⟩ : Fin d) = ⟨i+1, hi⟩ := by
  apply Fin.ext
  simp [mate, mateNat, hp, hi]

private theorem mate_zero_free {m : ℕ} (i : Fin (2*m)) :
    mate 0 (by decide) i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  change mateNat (2*m) 0 i = i.val at hv
  have hi := i.isLt
  unfold mateNat at hv
  split_ifs at hv <;> omega

private theorem mate_one_fixed {m : ℕ} (i : Fin (2*m)) :
    mate 1 (by decide) i = i ↔ i.val = 0 ∨ i.val = 2*m-1 := by
  rw [← Fin.val_inj]
  change mateNat (2*m) 1 i = i.val ↔ _
  have hi := i.isLt
  unfold mateNat
  split_ifs <;> omega

private def matching {d : ℕ} (p : Equiv.Perm (Fin d)) (r : ℕ) (hr : r < 2) :
    Equiv.Perm (Fin d) :=
  p.symm.trans ((mate r hr).trans p)

private theorem matching_apply {d r : ℕ} (p : Equiv.Perm (Fin d))
    (hr : r < 2) (i : Fin d) :
    matching p r hr (p i) = p (mate r hr i) := by
  simp [matching]

private theorem matching_involutive {d r : ℕ} (p : Equiv.Perm (Fin d)) (hr : r < 2) :
    Function.Involutive (matching p r hr) := by
  intro x
  obtain ⟨i, rfl⟩ := p.surjective x
  rw [matching_apply, matching_apply, mate_involutive hr]

private theorem matching_next {d r i : ℕ} (p : Equiv.Perm (Fin d)) (hr : r < 2)
    (hi : i+1 < d) (hp : i%2 = r) :
    matching p r hr (p ⟨i, by omega⟩) = p ⟨i+1, hi⟩ := by
  rw [matching_apply, mate_next hr hi hp]

private theorem matching_arc {d r : ℕ} (p : Equiv.Perm (Fin d)) (hr : r < 2)
    (x : Fin d) :
    let y := matching p r hr x
    x = y ∨ ∃ i, i+1 < d ∧ i%2 = r ∧
      ((x.val = pos p i ∧ y.val = pos p (i+1)) ∨
       (y.val = pos p i ∧ x.val = pos p (i+1))) := by
  dsimp only
  obtain ⟨j, rfl⟩ := p.surjective x
  rw [matching_apply]
  have hj := j.isLt
  by_cases hp : j.val % 2 = r
  · by_cases hd : j.val+1 < d
    · rw [show j = ⟨j.val, hj⟩ from Fin.ext rfl, mate_next hr hd hp]
      exact Or.inr ⟨j, hd, hp, Or.inl ⟨(pos_apply p j).symm, (pos_apply p ⟨j.val+1, hd⟩).symm⟩⟩
    · left
      congr 1
      apply Fin.ext
      simp [mate, mateNat, hp, hd]
  · by_cases h0 : j.val = 0
    · left
      congr 1
      apply Fin.ext
      change j.val = mateNat d r j
      simp only [mateNat, if_neg hp, if_pos h0]
    · have hprev : (j.val-1) % 2 = r := by omega
      have heq : j.val-1+1 = j.val := by omega
      have hm : mate r hr j = (⟨j.val-1, by omega⟩ : Fin d) := by
        apply Fin.ext
        simp [mate, mateNat, hp, h0]
      rw [hm]
      exact Or.inr ⟨j.val-1, by omega, hprev, Or.inr
        ⟨(pos_apply p ⟨j.val-1, by omega⟩).symm, heq ▸ (pos_apply p j).symm⟩⟩

private theorem matching_nc {d r : ℕ} (p : Equiv.Perm (Fin d)) (hr : r < 2)
    (h : lineOK d (pos p)) (x y : Fin d) :
    ¬ Crosses x.val (matching p r hr x).val y.val (matching p r hr y).val := by
  rcases matching_arc p hr x with hx | ⟨i, hi, hip, hx | hx⟩
  · rw [← hx]
    exact cross_diag_left _ _ _
  all_goals
    rcases matching_arc p hr y with hy | ⟨j, hj, hjp, hy | hy⟩
    · rw [← hy]
      exact cross_diag_right _ _ _
    · rw [hx.1, hx.2, hy.1, hy.2]
      try rw [cross_flip_left (pos p i) (pos p (i+1))]
      exact h i j hi hj (hip.trans hjp.symm)
    · rw [hx.1, hx.2, hy.1, hy.2]
      rw [cross_flip_right _ _ (pos p j) (pos p (j+1))]
      try rw [cross_flip_left (pos p i) (pos p (i+1))]
      exact h i j hi hj (hip.trans hjp.symm)

private theorem lineOK_of_matching_nc {d : ℕ} (p : Equiv.Perm (Fin d))
    (h : ∀ r (hr : r < 2) (x y : Fin d),
      ¬ Crosses x.val (matching p r hr x).val y.val (matching p r hr y).val) :
    lineOK d (pos p) := by
  intro i j hi hj hp
  have hr : i%2 < 2 := Nat.mod_lt _ (by decide)
  have hi' : i < d := by omega
  have hj' : j < d := by omega
  have hh := h (i%2) hr (p ⟨i, hi'⟩) (p ⟨j, hj'⟩)
  rw [matching_next p hr hi rfl, matching_next p hr hj hp.symm] at hh
  simpa only [pos, dif_pos hi', dif_pos hj', dif_pos hi, dif_pos hj] using hh

-- Label the open meander starting at its nearer exposed endpoint.
private def firstFin (d : ℕ) (hd : 0 < d) : Fin d := ⟨0, hd⟩

private def lastFin (d : ℕ) (hd : 0 < d) : Fin d := ⟨d-1, by omega⟩

private def smallOK {m : ℕ} (p : Equiv.Perm (Fin (2*m))) : Prop :=
  lineOK (2*m) (pos p) ∧ pos p 0 < pos p (2*m-1) ∧
  ∀ i : ℕ, i+1 < 2*m → i%2 = 1 →
    ¬ Between (pos p 0) (pos p i) (pos p (i+1)) ∧
    ¬ Between (pos p (2*m-1)) (pos p i) (pos p (i+1))

private def pairOK {m : ℕ} (a : Equiv.Perm (Fin (2*m)) × Equiv.Perm (Fin (2*m))) : Prop :=
    NoncrossingInvolution a.1 ∧ NoncrossingInvolution a.2 ∧
      (∀ i, a.1 i ≠ i) ∧
      Set.ncard {i | a.2 i = i} = 2 ∧
      (∀ i j, a.2 i = i → ¬ Between i.val j.val (a.2 j).val) ∧
      ∀ i j, Relation.ReflTransGen (fun x y => a.1 x = y ∨ a.2 x = y) i j

private def matchPair {d : ℕ} (p : Equiv.Perm (Fin d)) :
    Equiv.Perm (Fin d) × Equiv.Perm (Fin d) :=
  (matching p 0 (by decide), matching p 1 (by decide))

private theorem matching_fixed {m : ℕ} (p : Equiv.Perm (Fin (2*m))) (hd : 0 < 2*m)
    (x : Fin (2*m)) :
    matching p 1 (by decide) x = x ↔
      x = p (firstFin _ hd) ∨ x = p (lastFin _ hd) := by
  obtain ⟨i, rfl⟩ := p.surjective x
  rw [matching_apply, p.injective.eq_iff, mate_one_fixed,
    p.injective.eq_iff, p.injective.eq_iff, ← Fin.val_inj, ← Fin.val_inj]
  rfl

private theorem matching_connected {d : ℕ} (p : Equiv.Perm (Fin d)) (hd : 0 < d) :
    ∀ x y, Relation.ReflTransGen (fun a b => (matchPair p).1 a = b ∨ (matchPair p).2 a = b) x y := by
  let R := fun a b => (matchPair p).1 a = b ∨ (matchPair p).2 a = b
  have hinv {x y} (h : R x y) : R y x := by
    rcases h with (h | h)
    · exact Or.inl ((congrArg (matching p 0 (by decide)) h).symm.trans
        (matching_involutive p (by decide : 0 < 2) x))
    · exact Or.inr ((congrArg (matching p 1 (by decide)) h).symm.trans
        (matching_involutive p (by decide : 1 < 2) x))
  have hrev {x y} (h : Relation.ReflTransGen R x y) : Relation.ReflTransGen R y x := by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head (hinv h) ih
  have hwalk (i : ℕ) (hi : i < d) :
      Relation.ReflTransGen R (p (firstFin d hd)) (p ⟨i, hi⟩) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      refine (ih (by omega)).tail ?_
      rcases Nat.mod_two_eq_zero_or_one i with hp | hp
      · exact Or.inl (matching_next p (by decide) hi hp)
      · exact Or.inr (matching_next p (by decide) hi hp)
  intro x y
  obtain ⟨i, rfl⟩ := p.surjective x
  obtain ⟨j, rfl⟩ := p.surjective y
  exact (hrev (hwalk i i.isLt)).trans (hwalk j j.isLt)

private theorem pairOK_of_smallOK {m : ℕ} (p : Equiv.Perm (Fin (2*m)))
    (h : smallOK p) : pairOK (matchPair p) := by
  have hd : 0 < 2*m := by
    by_contra hn
    have hm : m = 0 := by omega
    subst m
    exact (lt_irrefl 0) (by simpa [smallOK, pos] using h.2.1)
  refine ⟨⟨matching_involutive p (by decide), matching_nc p (by decide) h.1⟩,
    ⟨matching_involutive p (by decide), matching_nc p (by decide) h.1⟩, ?_, ?_, ?_,
    matching_connected p hd⟩
  · intro x
    obtain ⟨i, rfl⟩ := p.surjective x
    intro hx
    exact mate_zero_free i (p.injective ((matching_apply p (by decide) i).symm.trans hx))
  · apply Set.ncard_eq_two.mpr
    refine ⟨p (firstFin _ hd), p (lastFin _ hd), ?_, ?_⟩
    · intro heq
      have hv := congrArg Fin.val (p.injective heq)
      change 0 = 2*m-1 at hv
      omega
    · ext x
      exact matching_fixed p hd x
  · intro x y hx
    have he (e : Fin (2*m)) (he : e = firstFin _ hd ∨ e = lastFin _ hd) :
        ¬ Between (p e).val y.val (matching p 1 (by decide) y).val := by
      rcases matching_arc p (by decide : 1 < 2) y with hy | ⟨i, hi, hp, hy | hy⟩
      · rw [← hy]
        simp only [Between]
        omega
      · rw [hy.1, hy.2, ← pos_apply]
        rcases he with rfl | rfl
        · exact (h.2.2 i hi hp).1
        · exact (h.2.2 i hi hp).2
      · rw [hy.1, hy.2, between_flip, ← pos_apply]
        rcases he with rfl | rfl
        · exact (h.2.2 i hi hp).1
        · exact (h.2.2 i hi hp).2
    rcases (matching_fixed p hd x).mp hx with rfl | rfl
    · exact he _ (Or.inl rfl)
    · exact he _ (Or.inr rfl)

private theorem matching_eq_of_steps {d r : ℕ} (p : Equiv.Perm (Fin d)) (hr : r < 2)
    (a : Equiv.Perm (Fin d)) (ha : Function.Involutive a)
    (hedge : ∀ i (hi : i+1 < d), i%2 = r → a (p ⟨i, by omega⟩) = p ⟨i+1, hi⟩)
    (hfix : ∀ i, mate r hr i = i → a (p i) = p i) : matching p r hr = a := by
  apply Equiv.ext
  intro x
  rcases matching_arc p hr x with hx | ⟨i, hi, hp, h | h⟩
  · obtain ⟨j, rfl⟩ := p.surjective x
    rw [matching_apply] at hx
    rw [matching_apply, ← hx]
    exact (hfix j (p.injective hx.symm)).symm
  · have hx : x = p ⟨i, by omega⟩ := Fin.ext (h.1.trans (pos_apply p ⟨i, by omega⟩))
    have hy : matching p r hr x = p ⟨i+1, hi⟩ :=
      Fin.ext (h.2.trans (pos_apply p ⟨i+1, hi⟩))
    exact hy.trans ((congrArg a hx).trans (hedge i hi hp)).symm
  · have hx : x = p ⟨i+1, hi⟩ := Fin.ext (h.2.trans (pos_apply p ⟨i+1, hi⟩))
    have hy : matching p r hr x = p ⟨i, by omega⟩ :=
      Fin.ext (h.1.trans (pos_apply p ⟨i, by omega⟩))
    rw [hy, hx, ← hedge i hi hp, ha]

private theorem smallOK_of_pairOK {m : ℕ} (hd : 0 < 2*m)
    (a : Equiv.Perm (Fin (2*m)) × Equiv.Perm (Fin (2*m))) (ha : pairOK a) :
    ∃ p, smallOK p ∧ matchPair p = a := by
  rcases ha with ⟨⟨ht, htnc⟩, ⟨hu, hunc⟩, hfree, hcard, hexp, hconn⟩
  obtain ⟨x, y, hxy, hset⟩ := Set.ncard_eq_two.mp hcard
  obtain ⟨s, z, hsz, hzset⟩ : ∃ s z : Fin (2*m), s < z ∧ {i | a.2 i = i} = {s,z} := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x,y,h,hset⟩
    · exact ⟨y,x,h, hset.trans (by ext; simp [or_comm])⟩
  have hs : a.2 s = s := by
    change s ∈ {i | a.2 i = i}
    rw [hzset]
    simp
  have hw := alternatingWalk a.1 a.2 s ht hu hfree hs hconn
  rw [Fintype.card_fin] at hw
  let p : Equiv.Perm (Fin (2*m)) := Equiv.ofBijective _ hw.1
  have hfirst : p (firstFin _ hd) = s := rfl
  have hlast : a.2 (p (lastFin _ hd)) = p (lastFin _ hd) := hw.2
  have hlastz : p (lastFin _ hd) = z := by
    have hmem : p (lastFin _ hd) ∈ {i | a.2 i = i} := hlast
    rw [hzset] at hmem
    have hne : p (lastFin _ hd) ≠ s := by
      rw [← hfirst]
      intro h
      have hv := congrArg Fin.val (p.injective h)
      change 2*m-1 = 0 at hv
      omega
    simpa [hne] using hmem
  have hstep (i : ℕ) (hi : i+1 < 2*m) :
      p ⟨i+1, hi⟩ = step a.1 a.2 i (p ⟨i, by omega⟩) := rfl
  have h0 : matching p 0 (by decide) = a.1 := by
    apply matching_eq_of_steps p (by decide) a.1 ht
    · intro i hi hp
      simpa only [step, hp, if_true] using (hstep i hi).symm
    · intro i h
      exact (mate_zero_free i h).elim
  have h1 : matching p 1 (by decide) = a.2 := by
    apply matching_eq_of_steps p (by decide) a.2 hu
    · intro i hi hp
      have hp' : i%2 ≠ 0 := by omega
      simpa only [step, hp', if_false] using (hstep i hi).symm
    · intro i h
      rcases (mate_one_fixed i).mp h with h | h
      · have hi : i = firstFin _ hd := Fin.ext h
        rw [hi, hfirst]
        exact hs
      · have hi : i = lastFin _ hd := Fin.ext h
        exact hi ▸ hlast
  refine ⟨p, ⟨?_, ?_, ?_⟩, Prod.ext h0 h1⟩
  · apply lineOK_of_matching_nc
    intro r hr x y
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · simpa only [h0] using htnc x y
    · simpa only [h1] using hunc x y
  · rw [show pos p 0 = s.val by rw [← hfirst]; exact pos_apply p (firstFin _ hd),
        show pos p (2*m-1) = z.val by rw [← hlastz]; exact pos_apply p (lastFin _ hd)]
    exact hsz
  · intro i hi hp
    have hstep' := matching_next p (by decide : 1 < 2) hi hp
    rw [h1] at hstep'
    have hs' := hexp (p (firstFin _ hd)) (p ⟨i, by omega⟩) (by rw [hfirst]; exact hs)
    have hz' := hexp (p (lastFin _ hd)) (p ⟨i, by omega⟩) hlast
    rw [hstep'] at hs' hz'
    simpa only [← pos_apply, firstFin, lastFin] using And.intro hs' hz'

private theorem walk_matching {d : ℕ} (p : Equiv.Perm (Fin d)) (hd : 0 < d)
    (i : ℕ) (hi : i < d) :
    walk (matchPair p).1 (matchPair p).2 (p (firstFin _ hd)) i = p ⟨i, hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk, ih (by omega)]
    rcases Nat.mod_two_eq_zero_or_one i with hp | hp
    · rw [step, if_pos hp]
      exact matching_next p (by decide) hi hp
    · have hp' : i%2 ≠ 0 := by omega
      rw [step, if_neg hp']
      exact matching_next p (by decide) hi hp

private theorem small_injective {m : ℕ} (hd : 0 < 2*m)
    {p q : Equiv.Perm (Fin (2*m))} (hp : smallOK p) (hq : smallOK q)
    (h : matchPair p = matchPair q) : p = q := by
  have hq0 : pos q 0 < pos q (2*m-1) := hq.2.1
  have hp0 : pos p 0 < pos p (2*m-1) := hp.2.1
  have hfirst : p (firstFin _ hd) = q (firstFin _ hd) := by
    have hbottom := congrArg Prod.snd h
    have hmap (x : Fin (2*m)) :
        (x = p (firstFin _ hd) ∨ x = p (lastFin _ hd)) →
          (x = q (firstFin _ hd) ∨ x = q (lastFin _ hd)) :=
      fun hx => (matching_fixed q hd x).mp
        ((congrFun (congrArg DFunLike.coe hbottom) x).symm.trans ((matching_fixed p hd x).mpr hx))
    rcases hmap _ (Or.inl rfl) with h₀ | h₀
    · exact h₀
    · rcases hmap _ (Or.inr rfl) with h₁ | h₁
      all_goals
        have he₀ := congrArg Fin.val h₀
        have he₁ := congrArg Fin.val h₁
        simp only [← pos_apply, firstFin, lastFin] at he₀ he₁
        omega
  apply Equiv.ext
  intro i
  calc
    p i = walk (matchPair p).1 (matchPair p).2 (p (firstFin _ hd)) i :=
      (walk_matching p hd i i.isLt).symm
    _ = q i := by rw [h, hfirst]; exact walk_matching q hd i i.isLt

private noncomputable def smallEquiv (m : ℕ) (hm : 0 < m) :
    {p : Equiv.Perm (Fin (2*m)) // smallOK p} ≃
      {a : Equiv.Perm (Fin (2*m)) × Equiv.Perm (Fin (2*m)) // pairOK a} :=
  Equiv.ofBijective (fun p => ⟨matchPair p.val, pairOK_of_smallOK p.val p.property⟩)
    ⟨fun p q h => Subtype.ext (small_injective (by omega) p.property q.property
      (congrArg Subtype.val h)), by
      intro a
      obtain ⟨p, hp, heq⟩ := smallOK_of_pairOK (by omega) a.val a.property
      exact ⟨⟨p, hp⟩, Subtype.ext heq⟩⟩

private def foldedOK (d : ℕ) (v : ℕ → ℕ) : Prop :=
  v 0 = 0 ∧ lineOK d v

private def coveredOK (d bridge : ℕ) (v : ℕ → ℕ) : Prop :=
  foldedOK d v ∧ ∀ i : ℕ, i+1 < d → (Between (v 1) (v i) (v (i+1)) ↔ i = bridge)

-- List positions and finite permutations encode the same stack order.
private def legalList (d : ℕ) (l : List ℕ) : Prop :=
  l.length = d ∧ l.Nodup ∧ ∀ j ∈ l, j < d

private def permList {d : ℕ} (p : Equiv.Perm (Fin d)) : List ℕ :=
  List.ofFn (fun i => (p i).val)

private theorem permList_legal {d : ℕ} (p : Equiv.Perm (Fin d)) :
    legalList d (permList p) := by
  refine ⟨List.length_ofFn, List.nodup_ofFn.mpr (fun i j h => p.injective (Fin.ext h)), ?_⟩
  intro j hj
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
  exact (p i).isLt

private theorem permList_index {d : ℕ} (p : Equiv.Perm (Fin d)) (i : ℕ) :
    (permList p)[i]! = pos p i := by
  by_cases hi : i < d
  · have hlen : i < (permList p).length := by simpa [permList] using hi
    rw [getElem!_pos (permList p) i hlen]
    simp [permList, pos, hi]
  · have hlen : ¬ i < (permList p).length := by simpa [permList] using hi
    rw [getElem!_neg (permList p) i hlen]
    simp [pos, hi]

private theorem permList_injective {d : ℕ} : Function.Injective (@permList d) := by
  intro p q h
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hi := congrArg (fun l : List ℕ => l[i.val]!) h
  simpa only [permList_index, pos_apply] using hi

private theorem permList_surjective {d : ℕ} (l : List ℕ) (hl : legalList d l) :
    ∃ p : Equiv.Perm (Fin d), permList p = l := by
  have hidx (i : Fin d) : i.val < l.length := hl.1 ▸ i.isLt
  let f : Fin d → Fin d := fun i => ⟨l[i.val]'(hidx i), hl.2.2 _ (List.getElem_mem (hidx i))⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact (hl.2.1.getElem_inj_iff).mp (congrArg Fin.val h)
  let p := Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩
  refine ⟨p, List.ext_getElem ?_ ?_⟩
  · simpa only [permList, List.length_ofFn] using hl.1.symm
  · intro i hi hj
    exact (List.getElem_ofFn _).trans rfl

private noncomputable def listEquiv (d : ℕ) (P : (ℕ → ℕ) → Prop) :
    {p : Equiv.Perm (Fin d) // P (pos p)} ≃
      {l : List ℕ // legalList d l ∧ P (fun i => l[i]!)} := by
  have hidx (p : Equiv.Perm (Fin d)) : (fun i => (permList p)[i]!) = pos p :=
    funext (permList_index p)
  refine Equiv.ofBijective
    (fun p => ⟨permList p.val, permList_legal p.val, by rw [hidx]; exact p.property⟩) ?_
  refine ⟨fun p q h => Subtype.ext (permList_injective (congrArg Subtype.val h)), ?_⟩
  intro l
  obtain ⟨p, hp⟩ := permList_surjective l.val l.property.1
  refine ⟨⟨p, ?_⟩, Subtype.ext hp⟩
  rw [← hidx, hp]
  exact l.property.2

private theorem semi_card (d : ℕ) :
    ({p : Equiv.Perm (Fin d) | foldedOK d (pos p)} : Set _).ncard = semiMeanders d := by
  unfold semiMeanders
  rw [show {p | RootedFolding d p} =
    {l | legalList d l ∧ foldedOK d (fun i => l[i]!)} by ext l; simp [RootedFolding, legalList, foldedOK, lineOK, and_assoc]]
  exact Set.ncard_congr' (listEquiv d (foldedOK d))

private theorem covered_card (m b : ℕ) :
    ({p : Equiv.Perm (Fin (2*m+b+2)) | coveredOK (2*m+b+2) (2*m+1) (pos p)} : Set _).ncard =
      coveredCount (2*m+b+2) (m+1) := by
  unfold coveredCount
  have he (i : ℕ) : i+1 = 2*(m+1) ↔ i = 2*m+1 := by omega
  rw [show {p | RootedFolding (2*m+b+2) p ∧ ∀ i : ℕ, i+1 < 2*m+b+2 →
        (Between p[1]! p[i]! p[i+1]! ↔ i+1 = 2*(m+1))} =
    {l | legalList (2*m+b+2) l ∧ coveredOK (2*m+b+2) (2*m+1) (fun i => l[i]!)} by
      ext l
      simp [RootedFolding, legalList, foldedOK, coveredOK, lineOK, and_assoc, he]]
  exact Set.ncard_congr' (listEquiv _ (coveredOK _ _))

private theorem meander_card (m : ℕ) (hm : 0 < m) :
    ({p : Equiv.Perm (Fin (2*m)) | smallOK p} : Set _).ncard = meanders m :=
  Set.ncard_congr' (smallEquiv m hm)

private theorem pos_lt {d : ℕ} (p : Equiv.Perm (Fin d)) {i : ℕ} (hi : i < d) :
    pos p i < d := by
  rw [show pos p i = (p ⟨i, hi⟩).val from pos_apply p ⟨i, hi⟩]
  exact (p ⟨i, hi⟩).isLt

private theorem pos_pos {d : ℕ} (p : Equiv.Perm (Fin d))
    (h0 : pos p 0 = 0) {i : ℕ} (hi : i < d) (hi0 : 0 < i) :
    0 < pos p i := by
  by_contra! h
  have he := pos_injective p hi (by omega : 0 < d) (by omega : pos p i = pos p 0)
  omega

private noncomputable def permOfPositions (d : ℕ) (v : ℕ → ℕ)
    (hv : ∀ i < d, v i < d)
    (hinj : ∀ i j, i < d → j < d → v i = v j → i = j) : Equiv.Perm (Fin d) := by
  let f : Fin d → Fin d := fun i => ⟨v i, hv i i.isLt⟩
  have h : Function.Injective f :=
    fun i j h => Fin.ext (hinj i j i.isLt j.isLt (congrArg Fin.val h))
  exact Equiv.ofBijective f ⟨h, Finite.surjective_of_injective h⟩

private theorem permOfPositions_pos {d : ℕ} {v : ℕ → ℕ} {hv} {hinj} {i : ℕ} (hi : i < d) :
    pos (permOfPositions d v hv hinj) i = v i :=
  pos_apply (permOfPositions d v hv hinj) ⟨i, hi⟩

private theorem perm_eq_of_pos {d : ℕ} {p q : Equiv.Perm (Fin d)}
    (h : ∀ i < d, pos p i = pos q i) : p = q := by
  apply Equiv.ext
  intro i
  apply Fin.ext
  simpa only [pos_apply] using h i i.isLt

-- The Boolean identifies which side of stamp two contains the smaller labels.
private def center (a b : ℕ) (s : Bool) : ℕ := if s then b+1 else a+1

private def smallHeight (a b : ℕ) (s : Bool) (x : ℕ) : ℕ :=
  if s then b+2+x else a-x

private def bigHeight (a b : ℕ) (s : Bool) (x : ℕ) : ℕ :=
  if s then b+1-x else a+1+x

private structure Layout {a b : ℕ} (s : Bool) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin (b+1))) (v : ℕ → ℕ) : Prop where
  zero : v 0 = 0
  one : v 1 = center a b s
  small : ∀ i < a, v (i+2) = smallHeight a b s (pos p i)
  big : ∀ j, 0 < j → j ≤ b → v (a+1+j) = bigHeight a b s (pos q j)

private theorem layout_indices {a b i : ℕ} (hi : i < a+b+2) :
    i = 0 ∨ i = 1 ∨ (∃ j < a, i = j+2) ∨ (∃ j, 0<j ∧ j≤b ∧ i = a+1+j) := by
  by_cases h : i ≤ 1
  · omega
  · by_cases h' : i < a+2
    · exact Or.inr (Or.inr (Or.inl ⟨i-2, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i-(a+1), by omega, by omega, by omega⟩))

private theorem layout_bounded {a b : ℕ} {s : Bool} {p : Equiv.Perm (Fin a)}
    {q : Equiv.Perm (Fin (b+1))} {v : ℕ → ℕ} (L : Layout s p q v)
    (hq : pos q 0 = 0) (i : ℕ) (hi : i < a+b+2) : v i < a+b+2 := by
  rcases layout_indices hi with rfl | rfl | ⟨j, hj, rfl⟩ | ⟨j, hj0, hj, rfl⟩
  · rw [L.zero]
    omega
  · rw [L.one]
    cases s <;> simp [center] <;> omega
  · rw [L.small j hj]
    have h := pos_lt p hj
    cases s <;> simp [smallHeight] <;> omega
  · rw [L.big j hj0 hj]
    have h := pos_lt q (by omega : j < b+1)
    cases s <;> simp [bigHeight] <;> omega

private theorem layout_injective {a b : ℕ} {s : Bool} {p : Equiv.Perm (Fin a)}
    {q : Equiv.Perm (Fin (b+1))} {v : ℕ → ℕ} (L : Layout s p q v)
    (hq : pos q 0 = 0) (i j : ℕ) (hi : i < a+b+2) (hj : j < a+b+2)
    (he : v i = v j) : i = j := by
  rcases layout_indices hi with rfl | rfl | ⟨x, hx, rfl⟩ | ⟨x, hx0, hx, rfl⟩ <;>
    rcases layout_indices hj with rfl | rfl | ⟨y, hy, rfl⟩ | ⟨y, hy0, hy, rfl⟩
  all_goals try rfl
  all_goals
    try simp only [L.zero, L.one] at he
    try rw [L.small x hx] at he
    try rw [L.small y hy] at he
    try rw [L.big x hx0 hx] at he
    try rw [L.big y hy0 hy] at he
    try have hpx := pos_lt p hx
    try have hpy := pos_lt p hy
    try have hqx := pos_lt q (by omega : x < b+1)
    try have hqy := pos_lt q (by omega : y < b+1)
    try have hqx' := pos_pos q hq (by omega : x < b+1) hx0
    try have hqy' := pos_pos q hq (by omega : y < b+1) hy0
    cases s <;> simp only [center, smallHeight, bigHeight, Bool.false_eq_true,
      if_false, if_true] at he
    all_goals
      first
      | exfalso; omega
      | have heq := pos_injective p hx hy (by omega : pos p x = pos p y)
        omega
      | have heq := pos_injective q (by omega : x < b+1) (by omega : y < b+1)
          (by omega : pos q x = pos q y)
        omega

private def joinPos {a b : ℕ} (s : Bool) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin (b+1))) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then center a b s else
  if i < a+2 then smallHeight a b s (pos p (i-2))
  else bigHeight a b s (pos q (i-(a+1)))

private theorem joinPos_layout {a b : ℕ} (s : Bool) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin (b+1))) : Layout s p q (joinPos s p q) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro i hi
    have h0 : i+2 ≠ 0 := by omega
    have h1 : i+2 ≠ 1 := by omega
    have h2 : i+2 < a+2 := by omega
    simp [joinPos, h0, h1, h2]
  · intro i hi0 hi
    have h0 : a+1+i ≠ 0 := by omega
    have h1 : a+1+i ≠ 1 := by omega
    have h2 : ¬ a+1+i < a+2 := by omega
    simp [joinPos, h0, h1, h2]

private def edge (v : ℕ → ℕ) (i : ℕ) : ℕ × ℕ := (v i, v (i+1))

private def edgeCross (e f : ℕ × ℕ) : Prop := Crosses e.1 e.2 f.1 f.2

private theorem edgeCross_comm (e f : ℕ × ℕ) : edgeCross e f ↔ edgeCross f e :=
  cross_comm _ _ _ _

private theorem edgeCross_self (e : ℕ × ℕ) : ¬ edgeCross e e := by
  simp [edgeCross, Crosses]

private theorem edge_indices {a b i : ℕ} (hi : i+1 < a+b+2) :
    i = 0 ∨ i = 1 ∨ (∃ j, j+1 < a ∧ i = j+2) ∨ i = a+1 ∨
      (∃ j, 0 < j ∧ j+1 ≤ b ∧ i = a+1+j) := by
  by_cases h : i ≤ 1
  · omega
  · by_cases h' : i < a+1
    · exact Or.inr (Or.inr (Or.inl ⟨i-2, by omega, by omega⟩))
    · by_cases he : i = a+1
      · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i-(a+1), by omega, by omega, by omega⟩)))

private structure LayoutEdges {a b : ℕ} (s : Bool) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin (b+1))) (v : ℕ → ℕ) : Prop where
  zero : edge v 0 = (0, center a b s)
  one : edge v 1 = (center a b s, smallHeight a b s (pos p 0))
  small : ∀ i, i+1 < a →
    edge v (i+2) = (smallHeight a b s (pos p i), smallHeight a b s (pos p (i+1)))
  bridge : edge v (a+1) = (smallHeight a b s (pos p (a-1)), bigHeight a b s (pos q 1))
  big : ∀ j, 0 < j → j+1 ≤ b →
    edge v (a+1+j) = (bigHeight a b s (pos q j), bigHeight a b s (pos q (j+1)))

private theorem layoutEdges {a b : ℕ} {s : Bool} {p : Equiv.Perm (Fin a)}
    {q : Equiv.Perm (Fin (b+1))} {v : ℕ → ℕ} (L : Layout s p q v)
    (ha : 0 < a) (hb : 0 < b) : LayoutEdges s p q v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Prod.ext L.zero L.one
  · exact Prod.ext L.one (L.small 0 ha)
  · intro i hi
    exact Prod.ext (L.small i (by omega)) (by
      change v (i+2+1) = _
      rw [show i+2+1 = (i+1)+2 by omega, L.small _ hi])
  · exact Prod.ext (by
      change v (a+1) = _
      rw [show a+1 = (a-1)+2 by omega, L.small _ (by omega)]) (L.big 1 (by omega) hb)
  · intro j hj0 hj
    exact Prod.ext (L.big j hj0 (by omega)) (by
      change v (a+1+j+1) = _
      rw [show a+1+j+1 = a+1+(j+1) by omega, L.big _ (by omega) hj])

private theorem small_cross {a b x y z w : ℕ} (s : Bool)
    (hx : x < a) (hy : y < a) (hz : z < a) (hw : w < a) :
    edgeCross (smallHeight a b s x, smallHeight a b s y)
      (smallHeight a b s z, smallHeight a b s w) ↔ Crosses x y z w := by
  cases s <;> simp only [smallHeight, Bool.false_eq_true, if_false, if_true,
    edgeCross, Crosses, Between, Prod.fst, Prod.snd] <;> omega

private theorem big_cross {a b x y z w : ℕ} (s : Bool)
    (hx : x ≤ b) (hy : y ≤ b) (hz : z ≤ b) (hw : w ≤ b) :
    edgeCross (bigHeight a b s x, bigHeight a b s y)
      (bigHeight a b s z, bigHeight a b s w) ↔ Crosses x y z w := by
  cases s <;> simp only [bigHeight, Bool.false_eq_true, if_false, if_true,
    edgeCross, Crosses, Between, Prod.fst, Prod.snd] <;> omega

private theorem entrance_small_cross {a b x y z : ℕ} (s : Bool)
    (hx : x < a) (hy : y < a) (hz : z < a) :
    edgeCross (center a b s, smallHeight a b s x)
      (smallHeight a b s y, smallHeight a b s z) ↔ Between x y z := by
  cases s <;> simp only [center, smallHeight, Bool.false_eq_true, if_false, if_true,
    edgeCross, Crosses, Between, Prod.fst, Prod.snd] <;> omega

private theorem bridge_small_cross {a b w x y z : ℕ} (s : Bool)
    (hw : 0 < w) (hwb : w ≤ b) (hx : x < a) (hy : y < a) (hz : z < a) :
    edgeCross (smallHeight a b s x, bigHeight a b s w)
      (smallHeight a b s y, smallHeight a b s z) ↔ Between x y z := by
  cases s <;> simp only [smallHeight, bigHeight, Bool.false_eq_true, if_false, if_true,
    edgeCross, Crosses, Between, Prod.fst, Prod.snd] <;> omega

private theorem entrance_bridge_cross {a b x y z : ℕ} (s : Bool)
    (hx : x < a) (hy : y < a) (hz : 0 < z) (hzb : z ≤ b) :
    edgeCross (center a b s, smallHeight a b s x)
      (smallHeight a b s y, bigHeight a b s z) ↔ y < x := by
  cases s <;> simp only [center, smallHeight, bigHeight, Bool.false_eq_true, if_false, if_true,
    edgeCross, Crosses, Between, Prod.fst, Prod.snd] <;> omega

-- From the larger-label block, the bridge behaves like an edge from the new root.
private theorem bridge_big_cross {a b x y z w : ℕ} (s : Bool)
    (hx : x < a) (hy : y ≤ b) (hz : 0 < z) (hzb : z ≤ b) (hw : 0 < w) (hwb : w ≤ b) :
    edgeCross (smallHeight a b s x, bigHeight a b s y)
      (bigHeight a b s z, bigHeight a b s w) ↔ Crosses 0 y z w := by
  cases s <;> simp only [center, smallHeight, bigHeight, Bool.false_eq_true, if_false, if_true,
    edgeCross, Crosses, Between, Prod.fst, Prod.snd] <;> omega

private theorem layout_cover {a b : ℕ} {s : Bool} {p : Equiv.Perm (Fin a)}
    {q : Equiv.Perm (Fin (b+1))} {v : ℕ → ℕ} (L : Layout s p q v)
    (ha : 1 < a) (hb : 0 < b) (hq : pos q 0 = 0) :
    ∀ i : ℕ, i+1 < a+b+2 → (Between (v 1) (v i) (v (i+1)) ↔ i = a+1) := by
  have e := layoutEdges L (by omega) hb
  have hp0 := pos_lt p (by omega : 0 < a)
  have hpa := pos_lt p (by omega : a-1 < a)
  have hq1 := pos_lt q (by omega : 1 < b+1)
  have hq1' := pos_pos q hq (by omega : 1 < b+1) (by omega)
  intro i hi
  change Between (v 1) (edge v i).1 (edge v i).2 ↔ i = a+1
  rw [L.one]
  rcases edge_indices hi with rfl | rfl | ⟨x, hx, rfl⟩ | rfl | ⟨x, hx0, hx, rfl⟩
  · rw [e.zero]
    simp only [Prod.fst, Prod.snd, Between]
    omega
  · rw [e.one]
    simp only [Prod.fst, Prod.snd, Between]
    omega
  · rw [e.small x hx]
    have hx' := pos_lt p (by omega : x < a)
    have hx'' := pos_lt p hx
    cases s <;> simp only [center, smallHeight, Bool.false_eq_true, if_false, if_true,
      Between, Prod.fst, Prod.snd] <;> omega
  · rw [e.bridge]
    constructor
    · intro _
      rfl
    · intro _
      cases s
      · left
        change a - pos p (a-1) < a+1 ∧ a+1 < a+1+pos q 1
        omega
      · right
        change b+1 - pos q 1 < b+1 ∧ b+1 < b+2+pos p (a-1)
        omega
  · rw [e.big x hx0 hx]
    have hx' := pos_pos q hq (by omega : x < b+1) hx0
    have hx'' := pos_pos q hq (by omega : x+1 < b+1) (by omega)
    have hxb := pos_lt q (by omega : x < b+1)
    have hxbb := pos_lt q (by omega : x+1 < b+1)
    cases s <;> simp only [center, bigHeight, Bool.false_eq_true, if_false, if_true,
      Between, Prod.fst, Prod.snd] <;> omega

private theorem layout_smallOK {m b : ℕ} {s : Bool} {p : Equiv.Perm (Fin (2*m))}
    {q : Equiv.Perm (Fin (b+1))} {v : ℕ → ℕ} (L : Layout s p q v)
    (hm : 0 < m) (hb : 0 < b) (hq : pos q 0 = 0)
    (h : lineOK (2*m+b+2) v) : smallOK p := by
  have e := layoutEdges L (by omega) hb
  have hpa := pos_lt p (by omega : 2*m-1 < 2*m)
  have hp0 := pos_lt p (by omega : 0 < 2*m)
  have hq1 := pos_lt q (by omega : 1 < b+1)
  have hq1' := pos_pos q hq (by omega : 1 < b+1) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hi hj hp
    have hn : ¬ edgeCross (edge v (i+2)) (edge v (j+2)) :=
      h (i+2) (j+2) (by omega) (by omega) (by omega)
    rw [e.small i hi, e.small j hj, small_cross s (pos_lt p (by omega)) (pos_lt p hi)
      (pos_lt p (by omega)) (pos_lt p hj)] at hn
    exact hn
  · have hn : ¬ edgeCross (edge v 1) (edge v (2*m+1)) :=
      h 1 (2*m+1) (by omega) (by omega) (by omega)
    rw [e.one, e.bridge, entrance_bridge_cross s hp0 hpa hq1' (by omega)] at hn
    have hne : pos p 0 ≠ pos p (2*m-1) := by
      intro he
      have := pos_injective p (by omega : 0 < 2*m) (by omega : 2*m-1 < 2*m) he
      omega
    omega
  · intro i hi hp
    have hi' := pos_lt p (by omega : i < 2*m)
    have hi'' := pos_lt p hi
    have h1 : ¬ edgeCross (edge v 1) (edge v (i+2)) :=
      h 1 (i+2) (by omega) (by omega) (by omega)
    have h2 : ¬ edgeCross (edge v (2*m+1)) (edge v (i+2)) :=
      h (2*m+1) (i+2) (by omega) (by omega) (by omega)
    rw [e.one, e.small i hi, entrance_small_cross s hp0 hi' hi''] at h1
    rw [e.bridge, e.small i hi, bridge_small_cross s hq1' (by omega) hpa hi' hi''] at h2
    exact ⟨h1, h2⟩

private theorem layout_bigOK {m b : ℕ} {s : Bool} {p : Equiv.Perm (Fin (2*m))}
    {q : Equiv.Perm (Fin (b+1))} {v : ℕ → ℕ} (L : Layout s p q v)
    (hm : 0 < m) (hb : 0 < b) (hq : pos q 0 = 0)
    (h : lineOK (2*m+b+2) v) : foldedOK (b+1) (pos q) := by
  have e := layoutEdges L (by omega) hb
  have hpa := pos_lt p (by omega : 2*m-1 < 2*m)
  have hq1 := pos_lt q (by omega : 1 < b+1)
  refine ⟨hq, ?_⟩
  have hbnd (i : ℕ) (hi : i ≤ b) : pos q i ≤ b :=
    Nat.le_of_lt_succ (pos_lt q (by omega))
  have hpos (i : ℕ) (hi0 : 0 < i) (hi : i ≤ b) : 0 < pos q i :=
    pos_pos q hq (by omega) hi0
  intro i j hi hj hp
  change ¬ edgeCross (edge (pos q) i) (edge (pos q) j)
  wlog hij : i ≤ j generalizing i j
  · rw [edgeCross_comm]
    exact this j i hj hi hp.symm (by omega)
  by_cases hi0 : i = 0
  · subst i
    by_cases hj0 : j = 0
    · subst j
      exact edgeCross_self _
    · have he : ¬ edgeCross (edge v (2*m+1)) (edge v (2*m+1+j)) :=
        h (2*m+1) (2*m+1+j) (by omega) (by omega) (by omega)
      rw [e.bridge, e.big j (by omega) (by omega),
        bridge_big_cross s hpa (by omega) (hpos j (by omega) (by omega))
          (hbnd j (by omega)) (hpos (j+1) (by omega) (by omega)) (hbnd (j+1) (by omega))] at he
      simpa only [edgeCross, edge, Prod.fst, Prod.snd, hq, Nat.zero_add] using he
  · have he : ¬ edgeCross (edge v (2*m+1+i)) (edge v (2*m+1+j)) :=
      h (2*m+1+i) (2*m+1+j) (by omega) (by omega) (by omega)
    rw [e.big i (by omega) (by omega), e.big j (by omega) (by omega),
      big_cross s (hbnd i (by omega)) (hbnd (i+1) (by omega))
        (hbnd j (by omega)) (hbnd (j+1) (by omega))] at he
    exact he

private theorem layout_lineOK {m b : ℕ} {s : Bool} {p : Equiv.Perm (Fin (2*m))}
    {q : Equiv.Perm (Fin (b+1))} {v : ℕ → ℕ} (L : Layout s p q v)
    (hm : 0 < m) (hb : 0 < b) (hp : smallOK p) (hq : foldedOK (b+1) (pos q)) :
    lineOK (2*m+b+2) v := by
  have e := layoutEdges L (by omega) hb
  have hpa := pos_lt p (by omega : 2*m-1 < 2*m)
  have hp0 := pos_lt p (by omega : 0 < 2*m)
  have hq1 := pos_lt q (by omega : 1 < b+1)
  have hq1' := pos_pos q hq.1 (by omega : 1 < b+1) (by omega)
  have hord := hp.2.1
  intro i j hi hj hpar
  change ¬ edgeCross (edge v i) (edge v j)
  wlog hij : i ≤ j generalizing i j
  · rw [edgeCross_comm]
    exact this j i hj hi hpar.symm (by omega)
  rcases edge_indices hi with rfl | rfl | ⟨x, hx, rfl⟩ | rfl | ⟨x, hx0, hx, rfl⟩ <;>
    rcases edge_indices hj with rfl | rfl | ⟨y, hy, rfl⟩ | rfl | ⟨y, hy0, hy, rfl⟩
  all_goals try (exact edgeCross_self _)
  all_goals try (exfalso; omega)
  all_goals
    try simp only [e.zero, e.one, e.bridge]
    try rw [e.small x hx]
    try rw [e.small y hy]
    try rw [e.big x hx0 hx]
    try rw [e.big y hy0 hy]
    try have hpx := pos_lt p (by omega : x < 2*m)
    try have hpx' := pos_lt p hx
    try have hpy := pos_lt p (by omega : y < 2*m)
    try have hpy' := pos_lt p hy
    try have hqx := pos_lt q (by omega : x < b+1)
    try have hqx' := pos_lt q (by omega : x+1 < b+1)
    try have hqy := pos_lt q (by omega : y < b+1)
    try have hqy' := pos_lt q (by omega : y+1 < b+1)
    try have hqxp := pos_pos q hq.1 (by omega : x < b+1) hx0
    try have hqxp' := pos_pos q hq.1 (by omega : x+1 < b+1) (by omega)
    try have hqyp := pos_pos q hq.1 (by omega : y < b+1) hy0
    try have hqyp' := pos_pos q hq.1 (by omega : y+1 < b+1) (by omega)
    first
    | rw [small_cross s hpx hpx' hpy hpy']
      exact hp.1 x y hx hy (by omega)
    | rw [entrance_small_cross s hp0 hpy hpy']
      exact (hp.2.2 y hy (by omega)).1
    | rw [edgeCross_comm, bridge_small_cross s hq1' (by omega) hpa hpx hpx']
      exact (hp.2.2 x hx (by omega)).2
    | rw [entrance_bridge_cross s hp0 hpa hq1' (by omega)]
      omega
    | rw [big_cross s (by omega) (by omega) (by omega) (by omega)]
      exact hq.2 x y (by omega) (by omega) (by omega)
    | rw [bridge_big_cross s hpa (by omega) hqyp (by omega) hqyp' (by omega), ← hq.1]
      exact hq.2 0 y (by omega) (by omega) (by omega)
    | cases s <;> simp only [center, smallHeight, bigHeight, Bool.false_eq_true, if_true,
        if_false, edgeCross, Crosses, Between, Prod.fst, Prod.snd] <;> omega

private theorem side_chain {v : ℕ → ℕ} {c start length : ℕ}
    (hne : ∀ i < length, v (start+i) ≠ c)
    (hn : ∀ i, i+1 < length → ¬ Between c (v (start+i)) (v (start+i+1))) :
    ∀ i < length, v (start+i) < c ↔ v start < c := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    intro hi
    have h0 := hne i (by omega)
    have h1 := hne (i+1) hi
    have h2 := hn i hi
    rw [show start+i+1 = start+(i+1) by omega] at h2
    have he := ih (by omega)
    simp only [Between] at h2
    omega

private theorem interval_card {d lo hi : ℕ} (f : ℕ → ℕ)
    (hbound : ∀ i < d, lo ≤ f i ∧ f i < hi)
    (hinj : ∀ i j, i < d → j < d → f i = f j → i = j) : d ≤ hi-lo := by
  let F (i : Fin d) : Fin (hi-lo) := ⟨f i-lo, by obtain ⟨_, _⟩ := hbound i i.isLt; omega⟩
  have hF : Function.Injective F := by
    intro x y h
    apply Fin.ext
    apply hinj _ _ x.isLt y.isLt
    have he := congrArg Fin.val h
    change f x-lo = f y-lo at he
    have hx := (hbound x x.isLt).1
    have hy := (hbound y y.isLt).1
    omega
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective F hF

-- The sizes of the two blocks determine the height of stamp two.
private theorem center_of_sides {a b : ℕ} (p : Equiv.Perm (Fin (a+b+2))) (s : Bool)
    (h0 : pos p 0 = 0)
    (hs : ∀ i < a, if s then pos p 1 < pos p (i+2) else pos p (i+2) < pos p 1)
    (ht : ∀ j, 0 < j → j ≤ b →
      if s then pos p (a+1+j) < pos p 1 else pos p 1 < pos p (a+1+j)) :
    pos p 1 = center a b s := by
  let v := pos p
  let c := v 1
  have hub (i : ℕ) (hi : i < a+b+2) : v i < a+b+2 := pos_lt p hi
  have hlb (i : ℕ) (hi : i < a+b+2) (hi0 : 0 < i) : 0 < v i := pos_pos p h0 hi hi0
  have hB (j : ℕ) (hj : j < b) := ht (j+1) (by omega) (by omega)
  simp only [show ∀ j : ℕ, a+1+(j+1) = a+2+j by intro; omega] at hB
  have hinjS : ∀ i j, i < a → j < a → v (i+2) = v (j+2) → i = j := by
    intro i j hi hj he
    have := pos_injective p (by omega) (by omega) he
    omega
  have hinjB : ∀ i j, i < b → j < b → v (a+2+i) = v (a+2+j) → i = j := by
    intro i j hi hj he
    have := pos_injective p (by omega) (by omega) he
    omega
  have hc : 0 < c := hlb 1 (by omega) (by omega)
  have hcb : c < a+b+2 := hub 1 (by omega)
  cases s
  · have hS : a ≤ c-1 := interval_card (fun i => v (i+2))
      (fun i hi => ⟨hlb _ (by omega) (by omega), hs i hi⟩) hinjS
    have hB' : b ≤ a+b+2-(c+1) := interval_card (fun j => v (a+2+j))
      (fun j hj => ⟨hB j hj, hub _ (by omega)⟩) hinjB
    change c = a+1
    omega
  · have hS : a ≤ a+b+2-(c+1) := interval_card (fun i => v (i+2))
      (fun i hi => ⟨hs i hi, hub _ (by omega)⟩) hinjS
    have hB' : b ≤ c-1 := interval_card (fun j => v (a+2+j))
      (fun j hj => ⟨hlb _ (by omega) (by omega), hB j hj⟩) hinjB
    change c = b+1
    omega

private theorem extract_sides {a b : ℕ} (p : Equiv.Perm (Fin (a+b+2)))
    (ha : 0 < a) (hb : 0 < b) (h : coveredOK (a+b+2) (a+1) (pos p)) :
    ∃ s : Bool,
      (∀ i < a, if s then pos p 1 < pos p (i+2) else pos p (i+2) < pos p 1) ∧
      (∀ j, 0 < j → j ≤ b →
        if s then pos p (a+1+j) < pos p 1 else pos p 1 < pos p (a+1+j)) := by
  let v := pos p
  let c := v 1
  have hne (i : ℕ) (hi : i < a+b+2) (hi1 : i ≠ 1) : v i ≠ c := by
    intro he
    exact hi1 (pos_injective p hi (by omega) he)
  have hn (i : ℕ) (hi : i+1 < a+b+2) (hib : i ≠ a+1) :
      ¬ Between c (v i) (v (i+1)) := fun hh => hib ((h.2 i hi).mp hh)
  have hS := side_chain (v := v) (c := c) (start := 2) (length := a)
    (fun i hi => hne _ (by omega) (by omega)) (fun i hi => hn _ (by omega) (by omega))
  have hB := side_chain (v := v) (c := c) (start := a+2) (length := b)
    (fun i hi => hne _ (by omega) (by omega)) (fun i hi => hn _ (by omega) (by omega))
  have hSlast : v (a+1) < c ↔ v 2 < c := by
    simpa only [show 2+(a-1) = a+1 by omega] using hS (a-1) (by omega)
  have hbridge : Between c (v (a+1)) (v (a+2)) :=
    (h.2 (a+1) (by omega)).mpr rfl
  have hOpp : v (a+2) < c ↔ ¬ v 2 < c := by
    simp only [Between] at hbridge
    omega
  have hsmall (i : ℕ) (hi : i < a) : v (i+2) < c ↔ v 2 < c := by
    simpa only [Nat.add_comm 2 i] using hS i hi
  have hbig (j : ℕ) (hj0 : 0 < j) (hj : j ≤ b) :
      v (a+1+j) < c ↔ ¬ v 2 < c := by
    rw [← hOpp]
    simpa only [show a+2+(j-1) = a+1+j by omega] using hB (j-1) (by omega)
  by_cases he : v 2 < c
  · refine ⟨false, fun i hi => (hsmall i hi).mpr he, ?_⟩
    intro j hj0 hj
    have h₁ := hne (a+1+j) (by omega) (by omega)
    have h₂ := (hbig j hj0 hj).not.mpr (not_not_intro he)
    change c < v (a+1+j)
    omega
  · refine ⟨true, ?_, fun j hj0 hj => (hbig j hj0 hj).mpr he⟩
    intro i hi
    have h₁ := hne (i+2) (by omega) (by omega)
    have h₂ := (hsmall i hi).not.mpr he
    change c < v (i+2)
    omega

private def smallRank (a b : ℕ) (s : Bool) (x : ℕ) : ℕ :=
  if s then x-(b+2) else a-x

private def bigRank (a b : ℕ) (s : Bool) (x : ℕ) : ℕ :=
  if s then b+1-x else x-(a+1)

private theorem small_rank_bounds {a b x : ℕ} (s : Bool)
    (h0 : 0 < x) (hd : x < a+b+2)
    (hs : if s then center a b s < x else x < center a b s) :
    smallRank a b s x < a ∧ smallHeight a b s (smallRank a b s x) = x := by
  cases s <;> simp only [center, smallRank, smallHeight, Bool.false_eq_true,
    if_false, if_true] at * <;> omega

private theorem big_rank_bounds {a b x : ℕ} (s : Bool)
    (h0 : 0 < x) (hd : x < a+b+2)
    (hs : if s then x < center a b s else center a b s < x) :
    0 < bigRank a b s x ∧ bigRank a b s x < b+1 ∧
      bigHeight a b s (bigRank a b s x) = x := by
  cases s <;> simp only [center, bigRank, bigHeight, Bool.false_eq_true,
    if_false, if_true] at * <;> omega

private theorem cut_layout {a b : ℕ} (p : Equiv.Perm (Fin (a+b+2)))
    (ha : 0 < a) (hb : 0 < b) (h : coveredOK (a+b+2) (a+1) (pos p)) :
    ∃ (s : Bool) (small : Equiv.Perm (Fin a)) (big : Equiv.Perm (Fin (b+1))),
      pos big 0 = 0 ∧ Layout s small big (pos p) := by
  obtain ⟨s, hS, hB⟩ := extract_sides p ha hb h
  have hC := center_of_sides p s h.1.1 hS hB
  let v := pos p
  let small (i : ℕ) := smallRank a b s (v (i+2))
  have hsmall (i : ℕ) (hi : i < a) :
      small i < a ∧ smallHeight a b s (small i) = v (i+2) :=
    small_rank_bounds s (pos_pos p h.1.1 (by omega) (by omega))
      (pos_lt p (by omega)) (by rw [← hC]; exact hS i hi)
  let big (j : ℕ) := if j=0 then 0 else bigRank a b s (v (a+1+j))
  have hbig (j : ℕ) (hj0 : 0 < j) (hj : j < b+1) :
      0 < big j ∧ big j < b+1 ∧ bigHeight a b s (big j) = v (a+1+j) := by
    simp only [big, if_neg (by omega : j ≠ 0)]
    exact big_rank_bounds s (pos_pos p h.1.1 (by omega) (by omega))
      (pos_lt p (by omega)) (by rw [← hC]; exact hB j hj0 (by omega))
  have hinjS (i j : ℕ) (hi : i < a) (hj : j < a) (he : small i = small j) : i = j := by
    have hh : v (i+2) = v (j+2) := (hsmall i hi).2.symm.trans (he ▸ (hsmall j hj).2)
    have he' := pos_injective p (by omega) (by omega) hh
    omega
  have hboundB (j : ℕ) (hj : j < b+1) : big j < b+1 := by
    by_cases h0 : j = 0
    · simp [big, h0]
    · exact (hbig j (by omega) hj).2.1
  have hinjB (i j : ℕ) (hi : i < b+1) (hj : j < b+1) (he : big i = big j) : i = j := by
    by_cases hi0 : i = 0
    · by_contra hj0
      have hpj := (hbig j (by omega) hj).1
      have he' : big j = 0 := he.symm.trans (by simp [big, hi0])
      omega
    · by_cases hj0 : j = 0
      · have hpi := (hbig i (by omega) hi).1
        have he' : big i = 0 := he.trans (by simp [big, hj0])
        omega
      · have hh : v (a+1+i) = v (a+1+j) :=
          (hbig i (by omega) hi).2.2.symm.trans (he ▸ (hbig j (by omega) hj).2.2)
        have he' := pos_injective p (by omega) (by omega) hh
        omega
  let S := permOfPositions a small (fun i hi => (hsmall i hi).1) hinjS
  let B := permOfPositions (b+1) big hboundB hinjB
  refine ⟨s, S, B, ?_, h.1.1, hC, ?_, ?_⟩
  · rw [show pos B 0 = big 0 from permOfPositions_pos (by omega)]
    simp [big]
  · intro i hi
    rw [show pos S i = small i from permOfPositions_pos hi]
    exact (hsmall i hi).2.symm
  · intro j hj0 hj
    rw [show pos B j = big j from permOfPositions_pos (by omega)]
    exact (hbig j hj0 (by omega)).2.2.symm

private noncomputable def gluePerm {a b : ℕ} (s : Bool) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin (b+1))) (hq : pos q 0 = 0) : Equiv.Perm (Fin (a+b+2)) :=
  permOfPositions _ (joinPos s p q)
    (layout_bounded (joinPos_layout s p q) hq)
    (layout_injective (joinPos_layout s p q) hq)

private theorem gluePerm_layout {a b : ℕ} (s : Bool) (p : Equiv.Perm (Fin a))
    (q : Equiv.Perm (Fin (b+1))) (hq : pos q 0 = 0) :
    Layout s p q (pos (gluePerm s p q hq)) := by
  have L := joinPos_layout s p q
  have he (i : ℕ) (hi : i < a+b+2) :
      pos (gluePerm s p q hq) i = joinPos s p q i := permOfPositions_pos hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [he 0 (by omega), L.zero]
  · rw [he 1 (by omega), L.one]
  · intro i hi
    rw [he (i+2) (by omega), L.small i hi]
  · intro j hj0 hj
    rw [he (a+1+j) (by omega), L.big j hj0 hj]

private theorem layout_agree {a b : ℕ} {s : Bool} {p : Equiv.Perm (Fin a)}
    {q : Equiv.Perm (Fin (b+1))} {v w : ℕ → ℕ} (L : Layout s p q v)
    (L' : Layout s p q w) (i : ℕ) (hi : i < a+b+2) : v i = w i := by
  rcases layout_indices hi with rfl | rfl | ⟨j, hjs, rfl⟩ | ⟨j, hj0, hj, rfl⟩
  · rw [L.zero, L'.zero]
  · rw [L.one, L'.one]
  · rw [L.small j hjs, L'.small j hjs]
  · rw [L.big j hj0 hj, L'.big j hj0 hj]

private theorem layout_unique {a b : ℕ} {s t : Bool} {p p' : Equiv.Perm (Fin a)}
    {q q' : Equiv.Perm (Fin (b+1))} {v : ℕ → ℕ} (ha : 0 < a)
    (L : Layout s p q v) (L' : Layout t p' q' v) (hq : pos q 0 = 0) (hq' : pos q' 0 = 0) :
    s = t ∧ p = p' ∧ q = q' := by
  have hs : s = t := by
    have he₁ := L.one.symm.trans L'.one
    have he₂ := (L.small 0 ha).symm.trans (L'.small 0 ha)
    have h₁ := pos_lt p ha
    have h₂ := pos_lt p' ha
    cases s <;> cases t
    all_goals try rfl
    all_goals
      simp only [center, smallHeight, Bool.false_eq_true, if_true, if_false] at he₁ he₂
      omega
  subst t
  refine ⟨rfl, perm_eq_of_pos ?_, perm_eq_of_pos ?_⟩
  · intro i hi
    have he := (L.small i hi).symm.trans (L'.small i hi)
    have h₁ := pos_lt p hi
    have h₂ := pos_lt p' hi
    cases s <;> simp only [smallHeight, Bool.false_eq_true, if_true, if_false] at he <;> omega
  · intro j hj
    by_cases hj0 : j = 0
    · subst j
      rw [hq, hq']
    · have he := (L.big j (by omega) (by omega)).symm.trans (L'.big j (by omega) (by omega))
      have h₁ := pos_lt q hj
      have h₂ := pos_lt q' hj
      cases s <;> simp only [bigHeight, Bool.false_eq_true, if_true, if_false] at he <;> omega

-- Cutting and rejoining give a bijection with the side and the two block orders.
private noncomputable def glueEquiv (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    ((Bool × {q : Equiv.Perm (Fin (b+1)) // foldedOK (b+1) (pos q)}) ×
      {p : Equiv.Perm (Fin (2*m)) // smallOK p}) ≃
      {w : Equiv.Perm (Fin (2*m+b+2)) // coveredOK (2*m+b+2) (2*m+1) (pos w)} := by
  let F := fun (x : (Bool × {q : Equiv.Perm (Fin (b+1)) // foldedOK (b+1) (pos q)}) ×
      {p : Equiv.Perm (Fin (2*m)) // smallOK p}) =>
    gluePerm x.1.1 x.2.val x.1.2.val x.1.2.property.1
  have hL (x) : Layout x.1.1 x.2.val x.1.2.val (pos (F x)) :=
    gluePerm_layout _ _ _ _
  let G := fun x => (⟨F x, ⟨⟨(hL x).zero,
    layout_lineOK (hL x) hm hb x.2.property x.1.2.property⟩,
    layout_cover (hL x) (by omega) hb x.1.2.property.1⟩⟩ :
    {w : Equiv.Perm (Fin (2*m+b+2)) // coveredOK (2*m+b+2) (2*m+1) (pos w)})
  refine Equiv.ofBijective G ⟨?_, ?_⟩
  · intro x y h
    have hval : F x = F y := congrArg Subtype.val h
    have hLy := hL y
    rw [← hval] at hLy
    obtain ⟨hs, hp, hq⟩ := layout_unique (by omega) (hL x) hLy
      x.1.2.property.1 y.1.2.property.1
    exact Prod.ext (Prod.ext hs (Subtype.ext hq)) (Subtype.ext hp)
  · intro w
    obtain ⟨s, p, q, hq, hw⟩ := cut_layout w.val (by omega) hb w.property
    let x : (Bool × {q : Equiv.Perm (Fin (b+1)) // foldedOK (b+1) (pos q)}) ×
        {p : Equiv.Perm (Fin (2*m)) // smallOK p} :=
      ((s, ⟨q, layout_bigOK hw hm hb hq w.property.1.2⟩),
        ⟨p, layout_smallOK hw hm hb hq w.property.1.2⟩)
    exact ⟨x, Subtype.ext (perm_eq_of_pos (layout_agree (hL x) hw))⟩

private theorem count (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    coveredCount (2*m+b+2) (m+1) = 2 * semiMeanders (b+1) * meanders m := by
  let S : Set (Equiv.Perm (Fin (2*m))) := {p | smallOK p}
  let B : Set (Equiv.Perm (Fin (b+1))) := {q | foldedOK (b+1) (pos q)}
  let W : Set (Equiv.Perm (Fin (2*m+b+2))) := {w | coveredOK (2*m+b+2) (2*m+1) (pos w)}
  have h : Nat.card ((Bool × B) × S) = Nat.card W :=
    Nat.card_congr (glueEquiv m b hm hb)
  rw [Nat.card_prod, Nat.card_prod] at h
  rw [Nat.card_eq_fintype_card, Fintype.card_bool] at h
  change 2 * B.ncard * S.ncard = W.ncard at h
  rw [semi_card, meander_card m hm, covered_card] at h
  exact h.symm

private theorem finish :
    ∀ n k : ℕ, 2 ≤ k → 2*k+1 ≤ n →
    coveredCount n k = 2 * semiMeanders (n+1-2*k) * meanders (k-1) := by
  intro n k hk hn
  have h := count (k-1) (n-2*k) (by omega) (by omega)
  have hn' : 2*(k-1)+(n-2*k)+2 = n := by omega
  have hk' : k-1+1 = k := by omega
  have hf : n-2*k+1 = n+1-2*k := by omega
  rw [hn', hk', hf] at h
  exact h

end OMA.Folding

theorem OMA.solution : type_of% @OMA.S_oeis_a378944.main :=
  OMA.Folding.finish
