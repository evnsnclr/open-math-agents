import OMAStatements.S_mo_50137

/-
Crux. For every vertex type V, every path f : ℕ → V, every function
q : V → ℝ≥0∞, every i N : ℕ with i ≤ N, and every v : V, the number
of visits to v in [i,N) is at least q v times the number of good starts
in [i,N). A start k is good if there exists j with k < j ≤ N such that
for every w : V, the visits to w in [k,j) number at least q w * (j-k).
The invariant is the same inequality on every remaining suffix [i,N).

We use the concatenation idea from https://mathoverflow.net/a/50179.
Fixed windows yield enough disjoint blanket intervals with positive
probability, and a deterministic restart bounds the resulting tail.
-/

open scoped BigOperators ENNReal NNReal
open OMA.S_mo_50137

namespace OMA.Mo50137

noncomputable section

variable {V : Type*}

private def countIn (P : ℕ → Prop) (i j : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico i j).filter P).card

private theorem countIn_le (P : ℕ → Prop) (i j : ℕ) :
    countIn P i j ≤ j - i := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico _ _)

private theorem countIn_split (P : ℕ → Prop) {i j N : ℕ} (hij : i ≤ j) (hjN : j ≤ N) :
    countIn P i N = countIn P i j + countIn P j N := by
  classical
  unfold countIn
  have hd : Disjoint (Finset.Ico i j) (Finset.Ico j N) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_Ico.mp hx).2.not_ge (Finset.mem_Ico.mp hy).1
  rw [← Finset.Ico_union_Ico_eq_Ico hij hjN, Finset.filter_union,
    Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

private def goodAt (f : ℕ → V) (q : V → ℝ≥0∞) (N i : ℕ) : Prop :=
  ∃ j, i < j ∧ j ≤ N ∧ ∀ v, q v * ((j - i : ℕ) : ℝ≥0∞) ≤ countIn (fun k => f k = v) i j

private theorem goodAt_count (f : ℕ → V) (q : V → ℝ≥0∞) (N : ℕ) (v : V)
    {i : ℕ} (hi : i ≤ N) :
    q v * (countIn (goodAt f q N) i N : ℝ≥0∞) ≤ countIn (fun k => f k = v) i N := by
  classical
  suffices h : ∀ d i, N - i = d → i ≤ N →
      q v * (countIn (goodAt f q N) i N : ℝ≥0∞) ≤ countIn (fun k => f k = v) i N by
    exact h _ _ rfl hi
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i hdi hi
    by_cases hlt : i < N
    · have step : ∃ j, i < j ∧ j ≤ N ∧
          q v * (countIn (goodAt f q N) i j : ℝ≥0∞) ≤ countIn (fun k => f k = v) i j := by
        by_cases hg : goodAt f q N i
        · obtain ⟨j, hij, hjN, hj⟩ := hg
          refine ⟨j, hij, hjN, le_trans ?_ (hj v)⟩
          gcongr
          exact_mod_cast countIn_le (goodAt f q N) i j
        · refine ⟨i + 1, by omega, by omega, ?_⟩
          have he : (Finset.Ico i (i + 1)).filter (goodAt f q N) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro x hx
            have : x = i := by have := Finset.mem_Ico.mp hx; omega
            simpa only [this] using hg
          simp only [countIn, he, Finset.card_empty, Nat.cast_zero, mul_zero, zero_le]
      obtain ⟨j, hij, hjN, hj⟩ := step
      rw [countIn_split _ hij.le hjN, countIn_split (fun k => f k = v) hij.le hjN,
        Nat.cast_add, Nat.cast_add, mul_add]
      exact add_le_add hj (ih (N - j) (by omega) j rfl hjN)
    · have : i = N := by omega
      subst i
      simp [countIn]

private abbrev Path (n t : ℕ) := Fin (t + 1) → Fin n

private def slice {n t : ℕ} (p : Path n t) (a l : ℕ) (h : a + l ≤ t) : Path n l :=
  fun k => p ⟨a + k.val, by omega⟩

private theorem slice_zero_self {n t : ℕ} (p : Path n t) :
    slice p 0 t (by omega) = p := by
  funext k
  unfold slice
  exact congrArg p (Fin.ext (Nat.zero_add _))

private theorem slice_cons_succ {n t : ℕ} (a : Fin n) (p : Path n t)
    (i l : ℕ) (h : i + 1 + l ≤ t + 1) :
    slice (Fin.cons a p) (i + 1) l h = slice p i l (by omega) := by
  funext k
  unfold slice
  have he : (⟨i + 1 + k.val, by omega⟩ : Fin (t + 1 + 1)) =
      (⟨i + k.val, by omega⟩ : Fin (t + 1)).succ := by ext; simp; omega
  rw [he, Fin.cons_succ]

private theorem slice_cons_zero {n t : ℕ} (a : Fin n) (p : Path n t)
    (l : ℕ) (h : 0 + (l + 1) ≤ t + 1) :
    slice (Fin.cons a p) 0 (l + 1) h = Fin.cons a (slice p 0 l (by omega)) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [slice]
  · unfold slice
    have he : (⟨0 + j.succ.val, by omega⟩ : Fin (t + 1 + 1)) =
        (⟨j.val, by omega⟩ : Fin (t + 1)).succ := Fin.ext (Nat.zero_add _)
    rw [he, Fin.cons_succ, Fin.cons_succ]
    exact congrArg p (Fin.ext (Nat.zero_add _).symm)

private def headTail (n t : ℕ) : Path n (t + 1) ≃ Fin n × Path n t where
  toFun p := (p 0, Fin.tail p)
  invFun p := Fin.cons p.1 p.2
  left_inv p := Fin.cons_self_tail p
  right_inv := by rintro ⟨a, p⟩; simp

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def avg {t : ℕ} (u : Fin n) (F : Path n t → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ p, prefixWeight G u p * F p

private def indicator (P : Prop) : ℝ≥0∞ :=
  @ite ℝ≥0∞ P (Classical.propDecidable P) 1 0

private def mass {t : ℕ} (u : Fin n) (P : Path n t → Prop) : ℝ≥0∞ :=
  avg G u fun p => indicator (P p)

private theorem prefix_cons {t : ℕ} (u a : Fin n) (p : Path n t) :
    prefixWeight G u (Fin.cons a p) =
      if a = u then transition G u (p 0) * prefixWeight G (p 0) p else 0 := by
  classical
  by_cases h : a = u
  · subst a
    rw [if_pos rfl]
    simp only [prefixWeight, Fin.cons_zero, Fin.prod_univ_succ]
    congr 1
  · simp [prefixWeight, h]

private theorem avg_cons {t : ℕ} (u : Fin n) (F : Path n (t + 1) → ℝ≥0∞) :
    avg G u F = ∑ a, transition G u a * avg G a (fun p => F (Fin.cons u p)) := by
  classical
  unfold avg
  calc
    _ = ∑ a : Fin n, ∑ p : Path n t, prefixWeight G u (Fin.cons a p) * F (Fin.cons a p) := by
      refine ((headTail n t).symm.sum_comp (fun p => prefixWeight G u p * F p)).symm.trans ?_
      exact Fintype.sum_prod_type
        (fun ap : Fin n × Path n t => prefixWeight G u (Fin.cons ap.1 ap.2) * F (Fin.cons ap.1 ap.2))
    _ = ∑ p : Path n t, transition G u (p 0) * prefixWeight G (p 0) p * F (Fin.cons u p) := by
      simp_rw [prefix_cons, ite_mul, zero_mul]
      rw [Finset.sum_eq_single u]
      · simp
      · intro a _ ha
        simp [ha]
      · simp
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ)]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.sum_eq_single (p 0)]
      · simp [mul_assoc]
      · intro a _ ha
        simp [prefixWeight, Ne.symm ha]
      · simp

private theorem avg_zero (u : Fin n) (F : Path n 0 → ℝ≥0∞) :
    avg G u F = F (fun _ => u) := by
  classical
  unfold avg
  rw [Finset.sum_eq_single (fun _ => u)]
  · simp [prefixWeight]
  · intro p _ hp
    have h : p 0 ≠ u := by
      intro he
      apply hp
      funext i
      rw [show i = 0 by apply Fin.ext; have := i.isLt; simp]
      exact he
    simp [prefixWeight, h]
  · simp

private theorem row_sum (hdeg : ∀ u, 0 < G.degree u) (u : Fin n) :
    ∑ a, transition G u a = 1 := by
  classical
  unfold transition
  rw [← Finset.sum_filter]
  have he : Finset.univ.filter (G.Adj u) = G.neighborFinset u := by ext a; simp
  rw [he, Finset.sum_const, nsmul_eq_mul, G.card_neighborFinset_eq_degree]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast (hdeg u).ne') (by simp)

private theorem avg_one (hdeg : ∀ u, 0 < G.degree u) (t : ℕ) (u : Fin n) :
    avg G u (fun _ : Path n t => 1) = 1 := by
  induction t generalizing u with
  | zero => rw [avg_zero]
  | succ t ih =>
    rw [avg_cons]
    simp_rw [ih, mul_one]
    exact row_sum G hdeg u

private theorem avg_mono {t : ℕ} {F H : Path n t → ℝ≥0∞} (u : Fin n)
    (h : ∀ p, F p ≤ H p) : avg G u F ≤ avg G u H := by
  unfold avg
  gcongr with p
  exact h p

private theorem avg_mul {t : ℕ} (u : Fin n) (c : ℝ≥0∞) (F : Path n t → ℝ≥0∞) :
    avg G u (fun p => c * F p) = c * avg G u F := by
  simp only [avg, Finset.mul_sum, mul_left_comm]

private theorem avg_mul_prefix_zero {t : ℕ} (u : Fin n) (A : Path n 0 → ℝ≥0∞)
    (F : Path n t → ℝ≥0∞) :
    avg G u (fun p => A (slice p 0 0 (by omega)) * F p) =
      A (fun _ => u) * avg G u F := by
  unfold avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : p 0 = u
  · have he : slice p 0 0 (by omega) = fun _ => u := by
      funext k
      rw [show k = 0 by apply Fin.ext; have := k.isLt; simp]
      exact h
    simp [he, mul_left_comm]
  · simp [prefixWeight, h]

private theorem avg_split_le {t : ℕ} (F : Path n t → ℝ≥0∞) (c : ℝ≥0∞)
    (hF : ∀ u, avg G u F ≤ c) (i : ℕ) (u : Fin n) (A : Path n i → ℝ≥0∞) :
    avg G u (fun p : Path n (t + i) =>
      A (slice p 0 i (by omega)) * F (slice p i t (by omega))) ≤ c * avg G u A := by
  induction i generalizing u with
  | zero =>
    simp only [Nat.add_zero, slice_zero_self, avg_mul_prefix_zero, avg_zero]
    rw [mul_comm c]
    gcongr
    exact hF u
  | succ i ih =>
    rw [avg_cons, avg_cons G u A, Finset.mul_sum]
    simp_rw [slice_cons_zero, slice_cons_succ]
    apply Finset.sum_le_sum
    intro a _
    rw [mul_left_comm c]
    gcongr
    exact ih a (fun p => A (Fin.cons u p))

private theorem avg_split_le_time {t i l : ℕ} (ht : l + i = t)
    (F : Path n l → ℝ≥0∞) (c : ℝ≥0∞) (hF : ∀ u, avg G u F ≤ c)
    (u : Fin n) (A : Path n i → ℝ≥0∞) :
    avg G u (fun p : Path n t => A (slice p 0 i (by omega)) * F (slice p i l (by omega)))
      ≤ c * avg G u A := by
  subst t
  exact avg_split_le G F c hF i u A

private theorem avg_prefix_le (hdeg : ∀ u, 0 < G.degree u) {i t : ℕ} (hi : i ≤ t)
    (u : Fin n) (A : Path n i → ℝ≥0∞) :
    avg G u (fun p : Path n t => A (slice p 0 i (by omega))) ≤ avg G u A := by
  simpa only [mul_one, one_mul] using
    avg_split_le_time G (Nat.sub_add_cancel hi) (fun _ => 1) 1
      (fun a => (avg_one G hdeg (t - i) a).le) u A

private def readPath {n t : ℕ} (p : Path n t) (k : ℕ) : Fin n :=
  if h : k < t + 1 then p ⟨k, h⟩ else p 0

private theorem countIn_mono {P Q : ℕ → Prop} {i j a b : ℕ} (hai : a ≤ i) (hjb : j ≤ b)
    (h : ∀ k, i ≤ k → k < j → P k → Q k) : countIn P i j ≤ countIn Q a b := by
  classical
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hk, hp⟩ := Finset.mem_filter.mp hk
  obtain ⟨hli, hlj⟩ := Finset.mem_Ico.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hai.trans hli, hlj.trans_le hjb⟩, h k hli hlj hp⟩

private theorem countIn_visits {n t : ℕ} (p : Path n t) {a l s : ℕ} (h : a + l ≤ t)
    (hs : s ≤ l) (v : Fin n) :
    countIn (fun k => readPath p k = v) a (a + s + 1) = visits (slice p a l h) s v := by
  classical
  unfold countIn visits
  have bounds (k : ℕ) (hk : k ∈ Finset.Ico a (a + s + 1)) :
      a ≤ k ∧ k - a ≤ s ∧ k < t + 1 := by
    have := Finset.mem_Ico.mp hk
    omega
  refine Finset.card_bij (fun k hk => ⟨k - a, by
    simp only [Finset.mem_filter] at hk
    have := bounds k hk.1
    omega⟩) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    obtain ⟨hmem, hv⟩ := hk
    obtain ⟨hak, hks, hkt⟩ := bounds k hmem
    refine ⟨hks, ?_⟩
    simpa [slice, readPath, hkt, Nat.add_sub_of_le hak] using hv
  · intro k hk x hx he
    simp only [Finset.mem_filter] at hk hx
    have hk' := bounds k hk.1
    have hx' := bounds x hx.1
    have he' : k - a = x - a := congrArg Fin.val he
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    obtain ⟨hks, hv⟩ := hk
    refine ⟨a + k.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simpa [readPath, slice, show a + k.val < t + 1 by omega] using hv
    · apply Fin.ext
      simp

private theorem countIn_visits_full {n t s : ℕ} (p : Path n t) (hs : s ≤ t) (v : Fin n) :
    countIn (fun k => readPath p k = v) 0 (s + 1) = visits p s v := by
  simpa only [Nat.zero_add, slice_zero_self] using
    countIn_visits p (a := 0) (l := t) (by omega) hs v

private theorem visits_prefix {n t i s : ℕ} (p : Path n t) (hi : i ≤ t) (hs : s ≤ i) (v : Fin n) :
    visits (slice p 0 i (by omega)) s v = visits p s v := by
  rw [← countIn_visits p (by omega : 0 + i ≤ t) hs, Nat.zero_add, countIn_visits_full p (hs.trans hi)]

private theorem visits_suffix_le {n t i l : ℕ} (p : Path n t) (h : i + l ≤ t) (v : Fin n) :
    visits (slice p i l h) l v ≤ visits p t v := by
  rw [← countIn_visits p h le_rfl, ← countIn_visits_full p le_rfl]
  exact countIn_mono (Nat.zero_le _) (by omega) (fun _ _ _ hp => hp)

private def blank (δ : ℝ≥0) {t : ℕ} (p : Path n t) : Prop :=
  ∃ s : ℕ, 0 < s ∧ s ≤ t ∧
    ∀ v, (δ : ℝ≥0∞) * stationary G v * (s : ℝ≥0∞) ≤ (visits p s v : ℝ≥0∞)

private def quota {t : ℕ} (p : Path n t) : Prop :=
  ∀ v, stationary G v * coverTime G ≤ (visits p t v : ℝ≥0∞)

private theorem mass_mono {t : ℕ} (u : Fin n) {P Q : Path n t → Prop}
    (h : ∀ p, P p → Q p) : mass G u P ≤ mass G u Q := by
  classical
  apply avg_mono
  intro p
  by_cases hp : P p
  · simp [indicator, hp, h p hp]
  · simp [indicator, hp]

private theorem expected_eq (u : Fin n) (hitBy : (t : ℕ) → Path n t → Prop) :
    expectedTime G u hitBy = ∑' t, mass G u (fun p => ¬ hitBy t p) := by
  classical
  unfold expectedTime mass avg
  apply tsum_congr
  intro t
  refine Finset.sum_congr (by ext; simp) (fun p _ => ?_)
  by_cases h : hitBy t p <;> simp [indicator, h]
  exact congrArg (fun d : DecidableRel G.Adj => @prefixWeight n t G d u p) (Subsingleton.elim _ _)

private theorem blank_prefix (δ : ℝ≥0) {t i : ℕ} (p : Path n t) (hi : i ≤ t)
    (h : blank G δ (slice p 0 i (by omega))) : blank G δ p := by
  obtain ⟨s, hs, hsi, hv⟩ := h
  refine ⟨s, hs, hsi.trans hi, fun v => ?_⟩
  simpa only [visits_prefix p hi hsi] using hv v

private theorem blank_tail_mono (hdeg : ∀ u, 0 < G.degree u) (δ : ℝ≥0)
    {i t : ℕ} (hi : i ≤ t) (u : Fin n) :
    mass G u (fun p : Path n t => ¬ blank G δ p) ≤
      mass G u (fun p : Path n i => ¬ blank G δ p) := by
  classical
  refine le_trans (mass_mono G u (Q := fun p => ¬ blank G δ (slice p 0 i (by omega))) ?_) ?_
  · exact fun p hn hp => hn (blank_prefix G δ p hi hp)
  · exact avg_prefix_le G hdeg hi u (fun p => indicator (¬ blank G δ p))

private def half : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹

private theorem two_half : 2 * half = 1 :=
  ENNReal.mul_inv_cancel (by norm_num) (by simp)

private theorem blank_tail_small (hdeg : ∀ u, 0 < G.degree u) (δ : ℝ≥0)
    {L : ℕ} (hL : 0 < L) (hB : blanketTime G δ ≤ (L : ℝ≥0∞) * (half * half))
    (u : Fin n) : mass G u (fun p : Path n L => ¬ blank G δ p) ≤ half * half := by
  classical
  apply (ENNReal.mul_le_mul_iff_right (a := (L : ℝ≥0∞)) (by exact_mod_cast hL.ne') (by simp)).mp
  let tail (t : ℕ) := mass G u (fun p : Path n t => ¬ blank G δ p)
  change (L : ℝ≥0∞) * tail L ≤ _
  calc
    _ = ∑ t ∈ Finset.range L, tail L := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ t ∈ Finset.range L, tail t := by
      exact Finset.sum_le_sum (fun t ht => blank_tail_mono G hdeg δ (Finset.mem_range.mp ht).le u)
    _ ≤ ∑' t, tail t := ENNReal.sum_le_tsum _
    _ ≤ blanketTime G δ := by
      rw [← expected_eq G u (fun _ p => blank G δ p)]
      exact le_iSup (fun a => expectedTime G a (fun _ p => blank G δ p)) u
    _ ≤ _ := hB

private def window (δ : ℝ≥0) {t : ℕ} (p : Path n t) (L i : ℕ) : Prop :=
  ∃ h : i + L ≤ t, blank G δ (slice p i L h)

private theorem slice_slice_zero {n t : ℕ} (p : Path n t) {i m L : ℕ}
    (h : i + m ≤ t) (hL : L ≤ m) :
    slice (slice p i m h) 0 L (by omega) = slice p i L (by omega) := by
  funext k
  unfold slice
  apply congrArg p
  apply Fin.ext
  simp

private theorem avg_window_fail (hdeg : ∀ u, 0 < G.degree u) (δ : ℝ≥0)
    {L t i : ℕ} (hi : i + L ≤ t)
    (hB : ∀ a, mass G a (fun p : Path n L => ¬ blank G δ p) ≤ half * half)
    (u : Fin n) :
    mass G u (fun p : Path n t => ¬ window G δ p L i) ≤ half * half := by
  classical
  let F (p : Path n (t - i)) : ℝ≥0∞ := indicator (¬ blank G δ (slice p 0 L (by omega)))
  have hF (a : Fin n) : avg G a F ≤ half * half :=
    (avg_prefix_le G hdeg (by omega : L ≤ t - i) a
      (fun p => indicator (¬ blank G δ p))).trans (hB a)
  have hW (p : Path n t) : window G δ p L i ↔ blank G δ (slice p i L hi) :=
    ⟨fun ⟨_, h⟩ => h, fun h => ⟨hi, h⟩⟩
  have hslice (p : Path n t) :
      slice (slice p i (t - i) (by omega)) 0 L (by omega) = slice p i L hi :=
    slice_slice_zero p (by omega) (by omega)
  simpa only [F, mass, one_mul, avg_one G hdeg, mul_one, hslice, ← hW] using
    avg_split_le_time G (Nat.sub_add_cancel (by omega : i ≤ t)) F (half * half) hF u (fun _ => 1)

private theorem window_good (δ : ℝ≥0) {t L i : ℕ} (p : Path n t) (h : window G δ p L i) :
    goodAt (readPath p) (fun v => (δ : ℝ≥0∞) * stationary G v * half) (t + 1) i := by
  obtain ⟨hi, s, hs, hsL, hv⟩ := h
  -- The interval contains s + 1 positions, which are counted only once.
  refine ⟨i + s + 1, by omega, by omega, fun v => ?_⟩
  have he : i + s + 1 - i = s + 1 := by omega
  have hs' : half * ((s + 1 : ℕ) : ℝ≥0∞) ≤ s := by
    apply (ENNReal.mul_le_mul_iff_right (a := 2) (by norm_num) (by simp)).mp
    rw [← mul_assoc, two_half, one_mul]
    exact_mod_cast (show s + 1 ≤ 2 * s by omega)
  rw [he, mul_assoc, countIn_visits p hi hsL]
  exact (mul_le_mul_right hs' _).trans (hv v)

private theorem countIn_partition (P : ℕ → Prop) (L : ℕ) :
    countIn P 0 L + countIn (fun i => ¬ P i) 0 L = L := by
  classical
  unfold countIn
  rw [Finset.card_filter_add_card_filter_not, Nat.card_Ico, Nat.sub_zero]

private theorem countIn_indicator (P : ℕ → Prop) (L : ℕ) :
    (countIn P 0 L : ℝ≥0∞) = ∑ i ∈ Finset.Ico 0 L, indicator (P i) := by
  classical
  unfold countIn indicator
  rw [← Finset.sum_filter]
  simp

private theorem bad_window_count (δ : ℝ≥0) {L : ℕ} (p : Path n (2 * L))
    (hC : coverTime G ≤ (δ : ℝ≥0∞) * half * (half * (L : ℝ≥0∞)))
    (h : ¬ quota G p) :
    half * (L : ℝ≥0∞) ≤ (countIn (fun i => ¬ window G δ p L i) 0 L : ℝ≥0∞) := by
  by_contra! hb
  have hg : half * (L : ℝ≥0∞) ≤ (countIn (window G δ p L) 0 L : ℝ≥0∞) := by
    by_contra! hg
    have ht := ENNReal.add_lt_add hg hb
    rw [← Nat.cast_add, countIn_partition, ← add_mul, ← two_mul, two_half, one_mul] at ht
    exact lt_irrefl _ ht
  have hn : countIn (window G δ p L) 0 L ≤
      countIn (goodAt (readPath p) (fun v => (δ : ℝ≥0∞) * stationary G v * half) (2 * L + 1))
        0 (2 * L + 1) :=
    countIn_mono le_rfl (by omega) (fun _ _ _ hw => window_good G δ p hw)
  apply h
  intro v
  calc
    _ ≤ stationary G v * ((δ : ℝ≥0∞) * half * (half * (L : ℝ≥0∞))) := mul_le_mul_right hC _
    _ = ((δ : ℝ≥0∞) * stationary G v * half) * (half * (L : ℝ≥0∞)) := by ac_rfl
    _ ≤ ((δ : ℝ≥0∞) * stationary G v * half) *
          (countIn (goodAt (readPath p) (fun w => (δ : ℝ≥0∞) * stationary G w * half) (2 * L + 1))
            0 (2 * L + 1) : ℝ≥0∞) :=
      mul_le_mul_right (hg.trans (by exact_mod_cast hn)) _
    _ ≤ (countIn (fun k => readPath p k = v) 0 (2 * L + 1) : ℝ≥0∞) :=
      goodAt_count (readPath p) (fun w => (δ : ℝ≥0∞) * stationary G w * half)
        (2 * L + 1) v (Nat.zero_le _)
    _ = _ := by rw [countIn_visits_full p le_rfl]

private theorem quota_tail_small (hdeg : ∀ u, 0 < G.degree u) (δ : ℝ≥0) {L : ℕ}
    (hL : 0 < L) (hC : coverTime G ≤ (δ : ℝ≥0∞) * half * (half * (L : ℝ≥0∞)))
    (hB : blanketTime G δ ≤ (L : ℝ≥0∞) * (half * half)) (u : Fin n) :
    mass G u (fun p : Path n (2 * L) => ¬ quota G p) ≤ half := by
  let failures (p : Path n (2 * L)) := countIn (fun i => ¬ window G δ p L i) 0 L
  have hcoef : half * (L : ℝ≥0∞) ≠ 0 := by
    simp [half, hL.ne']
  have htop : half * (L : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp [half]) (by simp)
  apply (ENNReal.mul_le_mul_iff_right hcoef htop).mp
  calc
    _ = avg G u (fun p => (half * (L : ℝ≥0∞)) * indicator (¬ quota G p)) := (avg_mul G _ _ _).symm
    _ ≤ avg G u (fun p => (failures p : ℝ≥0∞)) := by
      apply avg_mono
      intro p
      by_cases h : quota G p
      · simp [indicator, h]
      · simpa [indicator, h, failures] using bad_window_count G δ p hC h
    _ = ∑ i ∈ Finset.Ico 0 L, mass G u (fun p : Path n (2 * L) => ¬ window G δ p L i) := by
      unfold failures avg mass
      simp_rw [countIn_indicator, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _ ∈ Finset.Ico 0 L, half * half := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := (Finset.mem_Ico.mp hi).2
      exact avg_window_fail G hdeg δ (by omega) (blank_tail_small G hdeg δ hL hB) u
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ac_rfl

private theorem quota_of_slice {t i l : ℕ} (p : Path n t) (h : i + l ≤ t)
    (hq : quota G (slice p i l h)) : quota G p := by
  intro v
  exact (hq v).trans (by exact_mod_cast visits_suffix_le p h v)

private def quotaTail (t : ℕ) : ℝ≥0∞ :=
  ⨆ u, mass G u (fun p : Path n t => ¬ quota G p)

private theorem quotaTail_le_one (hdeg : ∀ u, 0 < G.degree u) (t : ℕ) :
    quotaTail G t ≤ 1 := by
  apply iSup_le
  intro u
  rw [← avg_one G hdeg t u]
  apply avg_mono
  intro p
  by_cases h : quota G p <;> simp [indicator, h]

private theorem quotaTail_contract {M : ℕ}
    (hM : ∀ u, mass G u (fun p : Path n M => ¬ quota G p) ≤ half)
    (t : ℕ) : quotaTail G (M + t) ≤ half * quotaTail G t := by
  let F (p : Path n t) := indicator (¬ quota G p)
  let A (p : Path n M) := indicator (¬ quota G p)
  have hF (a : Fin n) : avg G a F ≤ quotaTail G t :=
    le_iSup (fun u => mass G u (fun p : Path n t => ¬ quota G p)) a
  apply iSup_le
  intro u
  calc
    _ ≤ avg G u (fun p : Path n (M + t) =>
        A (slice p 0 M (by omega)) * F (slice p M t (by omega))) := by
      apply avg_mono
      intro p
      by_cases h : quota G p
      · simp [indicator, h]
      · have hA : ¬ quota G (slice p 0 M (by omega)) := fun hs => h (quota_of_slice G p _ hs)
        have hF' : ¬ quota G (slice p M t (by omega)) := fun hs => h (quota_of_slice G p _ hs)
        simp [A, F, indicator, h, hA, hF']
    _ ≤ quotaTail G t * avg G u A :=
      avg_split_le_time G (Nat.add_comm t M) F _ hF u A
    _ ≤ quotaTail G t * half := mul_le_mul_right (hM u) _
    _ = _ := mul_comm _ _

private theorem tsum_le_of_block (M : ℕ) (hM : 0 < M) (z : ℕ → ℝ≥0∞)
    (hz : ∀ t, z t ≤ 1) (hs : ∀ t, z (M + t) ≤ half * z t) :
    ∑' t, z t ≤ 2 * (M : ℝ≥0∞) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  have hpart (K : ℕ) : ∑ t ∈ Finset.range K, z t ≤ (K : ℝ≥0∞) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range K, (1 : ℝ≥0∞) := Finset.sum_le_sum (fun t _ => hz t)
      _ = _ := by simp
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N ≤ M
    · calc
        _ ≤ (N : ℝ≥0∞) := hpart N
        _ ≤ (M : ℝ≥0∞) := by exact_mod_cast h
        _ = 1 * (M : ℝ≥0∞) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_left (by norm_num) _
    · have hshift : ∑ t ∈ Finset.range (N - M), z (M + t) ≤
          half * ∑ t ∈ Finset.range (N - M), z t := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum (fun t _ => hs t)
      have he : N = M + (N - M) := by omega
      rw [he, Finset.sum_range_add]
      calc
        _ ≤ (M : ℝ≥0∞) + half * ∑ t ∈ Finset.range (N - M), z t := by
          simpa only [Nat.add_comm] using add_le_add (hpart M) hshift
        _ ≤ (M : ℝ≥0∞) + half * (2 * (M : ℝ≥0∞)) := by
          gcongr
          exact ih (N - M) (by omega)
        _ = _ := by rw [← mul_assoc, mul_comm half 2, two_half, one_mul, two_mul]

private theorem quota_mean_bound (hdeg : ∀ u, 0 < G.degree u) {M : ℕ} (hM : 0 < M)
    (hs : ∀ u, mass G u (fun p : Path n M => ¬ quota G p) ≤ half) :
    quotaTime G ≤ 2 * (M : ℝ≥0∞) := by
  unfold quotaTime
  apply iSup_le
  intro u
  change expectedTime G u (fun _ p => quota G p) ≤ _
  rw [expected_eq]
  exact (ENNReal.tsum_le_tsum (fun t => le_iSup
      (fun a => mass G a (fun p : Path n t => ¬ quota G p)) u)).trans
    (tsum_le_of_block M hM (quotaTail G) (quotaTail_le_one G hdeg) (quotaTail_contract G hs))

private theorem one_le_cover [Nontrivial (Fin n)] (u : Fin n) :
    1 ≤ coverTime G := by
  let cover (t : ℕ) (p : Path n t) := ∀ v, 0 < visits p t v
  let tail (t : ℕ) := mass G u (fun p : Path n t => ¬ cover t p)
  have hn : ¬ cover 0 (fun _ => u) := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne u
    have hp := h v
    simp [visits, Ne.symm hv] at hp
  calc
    1 = tail 0 := by simp [tail, mass, avg_zero, indicator, hn]
    _ ≤ ∑' t, tail t := by
      simpa using (ENNReal.sum_le_tsum (f := tail) {0})
    _ = expectedTime G u cover := (expected_eq G u cover).symm
    _ ≤ coverTime G := le_iSup (fun a => expectedTime G a cover) u

private theorem four_quarter : (half * half) * (2 * 2) = 1 := by
  calc
    _ = (2 * half) * (2 * half) := by ac_rfl
    _ = _ := by rw [two_half, mul_one]

private theorem bound_from_blanket (δ a : ℝ≥0) (hδ : 0 < δ)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 2 ≤ n) (hc : G.Connected)
    (hB : blanketTime G δ ≤ (a : ℝ≥0∞) * coverTime G) :
    quotaTime G ≤ (((2 * 2) * ((2 * 2) * a + (2 * 2) * δ⁻¹ + 2) : ℝ≥0) : ℝ≥0∞) * coverTime G := by
  let K : ℝ≥0 := (2 * 2) * a + (2 * 2) * δ⁻¹
  let b : ℝ≥0 := (2 * 2) * (K + 2)
  change quotaTime G ≤ (b : ℝ≥0∞) * coverTime G
  have hb : 0 < b := by positivity
  by_cases htop : coverTime G = ∞
  · rw [htop, ENNReal.mul_top (by exact_mod_cast hb.ne')]
    exact le_top
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hdeg (u : Fin n) := hc.preconnected.degree_pos_of_nontrivial u
  let u : Fin n := ⟨0, by omega⟩
  have hC1 : 1 ≤ coverTime G := one_le_cover G u
  let c := (coverTime G).toNNReal
  have hc' : (c : ℝ≥0∞) = coverTime G := ENNReal.coe_toNNReal htop
  let L : ℕ := ⌈K * c⌉₊ + 1
  have hL : 0 < L := Nat.zero_lt_succ _
  have hLlo : K * c ≤ (L : ℝ≥0) := by
    exact (Nat.le_ceil (K * c)).trans (by exact_mod_cast Nat.le_succ ⌈K * c⌉₊)
  have hLhi : (L : ℝ≥0) ≤ K * c + 2 := by
    have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ K * c)).le
    change ((⌈K * c⌉₊ + 1 : ℕ) : ℝ≥0) ≤ K * c + 2
    rw [Nat.cast_succ]
    calc
      _ ≤ (K * c + 1) + 1 := by gcongr
      _ = _ := by rw [add_assoc, one_add_one_eq_two]
  have hlo : (K : ℝ≥0∞) * coverTime G ≤ L := by
    rw [← hc']
    exact_mod_cast hLlo
  have hhi : (L : ℝ≥0∞) ≤ ((K : ℝ≥0∞) + 2) * coverTime G := by
    calc
      _ ≤ (K : ℝ≥0∞) * coverTime G + 2 := by rw [← hc']; exact_mod_cast hLhi
      _ = (K : ℝ≥0∞) * coverTime G + 2 * 1 := by rw [mul_one]
      _ ≤ (K : ℝ≥0∞) * coverTime G + 2 * coverTime G := by gcongr
      _ = _ := by rw [add_mul]
  have hK : (K : ℝ≥0∞) = (2 * 2) * (a : ℝ≥0∞) + (2 * 2) * (δ : ℝ≥0∞)⁻¹ := by
    simp [K, hδ.ne']
  have hCa : (2 * 2) * ((a : ℝ≥0∞) * coverTime G) ≤ L := by
    calc
      _ = ((2 * 2) * (a : ℝ≥0∞)) * coverTime G := (mul_assoc _ _ _).symm
      _ ≤ (K : ℝ≥0∞) * coverTime G := by rw [hK]; gcongr; exact self_le_add_right _ _
      _ ≤ _ := hlo
  have hCd : ((2 * 2) * (δ : ℝ≥0∞)⁻¹) * coverTime G ≤ L := by
    refine le_trans ?_ hlo
    rw [hK]
    gcongr
    exact self_le_add_left _ _
  have hB' : blanketTime G δ ≤ (L : ℝ≥0∞) * (half * half) := by
    calc
      _ ≤ (a : ℝ≥0∞) * coverTime G := hB
      _ = (half * half) * ((2 * 2) * ((a : ℝ≥0∞) * coverTime G)) := by
        rw [← mul_assoc, four_quarter, one_mul]
      _ ≤ (half * half) * (L : ℝ≥0∞) := mul_le_mul_right hCa _
      _ = _ := mul_comm _ _
  have hC' : coverTime G ≤ (δ : ℝ≥0∞) * half * (half * (L : ℝ≥0∞)) := by
    have hδ' : (δ : ℝ≥0∞) * (δ : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by exact_mod_cast hδ.ne') (by simp)
    calc
      _ = ((δ : ℝ≥0∞) * half * half) * (((2 * 2) * (δ : ℝ≥0∞)⁻¹) * coverTime G) := by
        symm
        calc
          _ = (((δ : ℝ≥0∞) * (δ : ℝ≥0∞)⁻¹) * ((half * half) * (2 * 2))) * coverTime G := by ac_rfl
          _ = _ := by rw [hδ', four_quarter, one_mul, one_mul]
      _ ≤ ((δ : ℝ≥0∞) * half * half) * (L : ℝ≥0∞) := mul_le_mul_right hCd _
      _ = _ := mul_assoc _ _ _
  calc
    _ ≤ 2 * ((2 * L : ℕ) : ℝ≥0∞) :=
      quota_mean_bound G hdeg (by omega) (quota_tail_small G hdeg δ hL hC' hB')
    _ = (2 * 2) * (L : ℝ≥0∞) := by simp [Nat.cast_mul, mul_assoc]
    _ ≤ (2 * 2) * (((K : ℝ≥0∞) + 2) * coverTime G) := mul_le_mul_right hhi _
    _ = _ := by simp [b, mul_assoc]

end

end OMA.Mo50137

theorem OMA.solution : type_of% @OMA.S_mo_50137.main := by
  intro h
  obtain ⟨δ, a, hδ, _, _, h⟩ := h
  refine ⟨(2 * 2) * ((2 * 2) * a + (2 * 2) * δ⁻¹ + 2), by positivity, ?_⟩
  intro n G _ hn hc
  exact OMA.Mo50137.bound_from_blanket δ a hδ G hn hc (h n G hn hc)
