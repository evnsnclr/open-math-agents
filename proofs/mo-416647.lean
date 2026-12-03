import OMAStatements.S_mo_416647

/-
Crux (a word-graph hole). For all natural numbers t and m, every type V with
decidable equality, every injection e : V → (Fin t → Fin (2*m)), and every
A B : Finset V with 2*m^t < A.card and 2*m^t < B.card, there are i : Fin t
and j : Fin (2*m) such that each of the two j-fibers at coordinate i
has cardinality at least the cardinality of its parent set divided by
2*(t*(2*m)), in the sense of the cross-multiplied inequalities.

The construction is the word graph in Section 3 of Holes in Graphs
(Peng, Rödl and Ruciński). At the threshold needed here, deleting all
rare fibers leaves at least half of each set, by a union bound.
-/

open Finset
open OMA.S_mo_416647

namespace WordGraphCounterexample

open scoped Classical

private def fiber {V : Type*} {t k : ℕ}
    (e : V → Fin t → Fin k) (S : Finset V) (i : Fin t) (j : Fin k) : Finset V :=
  S.filter fun x => e x i = j

private def frequent {V : Type*} {t k : ℕ}
    (e : V → Fin t → Fin k) (S : Finset V) (i : Fin t) : Finset (Fin k) :=
  univ.filter fun j => S.card ≤ 2 * (t * k) * (fiber e S i j).card

private theorem retain_frequent {V : Type*} [DecidableEq V] {t k : ℕ}
    (e : V → Fin t → Fin k) (S : Finset V) :
    ∃ T : Finset V, T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ x ∈ T, ∀ i, e x i ∈ frequent e S i := by
  classical
  let rare : Fin t × Fin k → Finset V := fun z =>
    if z.2 ∈ frequent e S z.1 then ∅ else fiber e S z.1 z.2
  let bad : Finset V := univ.biUnion rare
  have hsub : bad ⊆ S := by
    intro x hx
    obtain ⟨z, _, hz⟩ := mem_biUnion.mp hx
    by_cases hf : z.2 ∈ frequent e S z.1
    · simp [rare, hf] at hz
    · exact (mem_filter.mp (by simpa [rare, hf] using hz :
        x ∈ fiber e S z.1 z.2)).1
  have hcard : bad.card ≤ (t * k) * (S.card / (2 * (t * k))) := by
    have h := card_biUnion_le_card_mul (univ : Finset (Fin t × Fin k)) rare
      (S.card / (2 * (t * k))) ?_
    · simpa using h
    · intro z _
      by_cases hf : z.2 ∈ frequent e S z.1
      · simp [rare, hf]
      · have hlt : 2 * (t * k) * (fiber e S z.1 z.2).card < S.card := by
          simpa [frequent] using hf
        have hpos : 0 < 2 * (t * k) := by
          exact Nat.mul_pos (by omega)
            (Nat.mul_pos (Nat.zero_lt_of_lt z.1.isLt) (Nat.zero_lt_of_lt z.2.isLt))
        simpa [rare, hf] using (Nat.le_div_iff_mul_le hpos).2
          (by simpa [Nat.mul_comm] using hlt.le :
            (fiber e S z.1 z.2).card * (2 * (t * k)) ≤ S.card)
  have hhalf : 2 * bad.card ≤ S.card := calc
    2 * bad.card ≤ 2 * ((t * k) * (S.card / (2 * (t * k)))) :=
      Nat.mul_le_mul_left _ hcard
    _ = (S.card / (2 * (t * k))) * (2 * (t * k)) := by ac_rfl
    _ ≤ S.card := Nat.div_mul_le_self _ _
  refine ⟨S \ bad, sdiff_subset, ?_, ?_⟩
  · rw [card_sdiff_of_subset hsub]
    omega
  · intro x hx i
    obtain ⟨hxS, hxb⟩ := mem_sdiff.mp hx
    by_contra hf
    apply hxb
    exact mem_biUnion.mpr ⟨(i, e x i), mem_univ _,
      by simpa [rare, hf, fiber] using hxS⟩

private theorem word_hole {V : Type*} [DecidableEq V] {t m : ℕ}
    (e : V → Fin t → Fin (2 * m)) (he : Function.Injective e)
    (A B : Finset V) (hA : 2 * m ^ t < A.card) (hB : 2 * m ^ t < B.card) :
    ∃ i : Fin t, ∃ j : Fin (2 * m),
      A.card ≤ 2 * (t * (2 * m)) * (fiber e A i j).card ∧
      B.card ≤ 2 * (t * (2 * m)) * (fiber e B i j).card := by
  classical
  by_contra h
  have hd (i : Fin t) : Disjoint (frequent e A i) (frequent e B i) := by
    refine disjoint_left.mpr fun j hjA hjB => h ⟨i, j, ?_, ?_⟩
    · simpa [frequent] using hjA
    · simpa [frequent] using hjB
  obtain ⟨A₀, _, hA₀, hAf⟩ := retain_frequent e A
  obtain ⟨B₀, _, hB₀, hBf⟩ := retain_frequent e B
  have hcount : A₀.card * B₀.card ≤
      ∏ i : Fin t, (frequent e A i).card * (frequent e B i).card := by
    rw [← card_product, ← show
        (Fintype.piFinset fun i => (frequent e A i) ×ˢ (frequent e B i)).card =
          ∏ i : Fin t, (frequent e A i).card * (frequent e B i).card by simp]
    refine card_le_card_of_injOn (fun z : V × V => fun i => (e z.1 i, e z.2 i)) ?_ ?_
    · intro z hz
      obtain ⟨hx, hy⟩ := mem_product.mp hz
      exact Fintype.mem_piFinset.mpr fun i => mem_product.mpr ⟨hAf _ hx i, hBf _ hy i⟩
    · intro x _ y _ hxy
      exact Prod.ext (he (funext fun i => congrArg (fun f => (f i).1) hxy))
        (he (funext fun i => congrArg (fun f => (f i).2) hxy))
  have hcoord (i : Fin t) : (frequent e A i).card * (frequent e B i).card ≤ m * m := by
    have hs : (frequent e A i).card + (frequent e B i).card ≤ 2 * m := by
      rw [← card_union_of_disjoint (hd i)]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _)
    have hsquare := Nat.pow_le_pow_left hs 2
    have ham := four_mul_le_sq_add (frequent e A i).card (frequent e B i).card
    have hh : 4 * ((frequent e A i).card * (frequent e B i).card) ≤ 4 * (m * m) := by
      calc
        _ = 4 * (frequent e A i).card * (frequent e B i).card := by ring
        _ ≤ (2 * m) ^ 2 := ham.trans hsquare
        _ = _ := by ring
    omega
  have hub : A₀.card * B₀.card ≤ m ^ t * m ^ t := calc
    _ ≤ ∏ i : Fin t, (frequent e A i).card * (frequent e B i).card := hcount
    _ ≤ ∏ _i : Fin t, m * m := Finset.prod_le_prod' fun i _ => hcoord i
    _ = _ := by simp [mul_pow]
  have ha : m ^ t < A₀.card := by omega
  have hb : m ^ t < B₀.card := by omega
  exact (Nat.mul_lt_mul_of_lt_of_le ha hb.le (by omega : 0 < B₀.card)).not_ge hub

private def wordSize (m : ℕ) : ℕ := (2 * (m + 1)) ^ (m + 1)

private theorem wordSize_strictMono : StrictMono wordSize := by
  intro a b hab
  unfold wordSize
  calc
    (2 * (a + 1)) ^ (a + 1) < (2 * (b + 1)) ^ (a + 1) :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    _ ≤ (2 * (b + 1)) ^ (b + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)

private theorem le_wordSize (m : ℕ) : m + 1 ≤ wordSize m :=
  (by omega : m + 1 ≤ 2 * (m + 1)).trans (Nat.le_self_pow (by omega) _)

private noncomputable def wordLabels (m n : ℕ) (h : wordSize m = n) :
    Fin n ≃ (Fin (m + 1) → Fin (2 * (m + 1))) :=
  Fintype.equivOfCardEq (by simpa [Fintype.card_pi_const, wordSize] using h.symm)

private noncomputable def wordGraph (m n : ℕ) (h : wordSize m = n) : SimpleGraph (Fin n) where
  Adj x y := ∀ i, wordLabels m n h x i ≠ wordLabels m n h y i
  symm := ⟨fun _ _ hxy i => (hxy i).symm⟩
  loopless := ⟨fun _ hxx => hxx ⟨0, Nat.zero_lt_succ m⟩ rfl⟩

private noncomputable def counterexample (n : ℕ) : SimpleGraph (Fin n) :=
  if h : ∃ m, wordSize m = n then wordGraph h.choose n h.choose_spec else ⊤

private theorem counterexample_wordSize (m : ℕ) :
    counterexample (wordSize m) = wordGraph m (wordSize m) rfl := by
  have h : ∃ a, wordSize a = wordSize m := ⟨m, rfl⟩
  have heq (a : ℕ) (ha : wordSize a = wordSize m) :
      wordGraph a (wordSize m) ha = wordGraph m (wordSize m) rfl := by
    have hm : a = m := wordSize_strictMono.injective ha
    subst a
    rfl
  unfold counterexample
  rw [dif_pos h]
  exact heq _ _

private theorem wordGraph_degree (m n : ℕ) (h : wordSize m = n) (x : Fin n) :
    (wordGraph m n h).degree x = (2 * (m + 1) - 1) ^ (m + 1) := by
  let e := wordLabels m n h
  let letters (i : Fin (m + 1)) : Finset (Fin (2 * (m + 1))) := {e x i}ᶜ
  have hmap : ((wordGraph m n h).neighborFinset x).map e.toEmbedding =
      Fintype.piFinset letters := by
    ext w
    constructor
    · intro hw
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hw
      have hadj := ((wordGraph m n h).mem_neighborFinset x y).mp hy
      exact Fintype.mem_piFinset.mpr fun i => by
        simpa [letters] using (hadj i).symm
    · intro hw
      refine mem_map.mpr ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      apply ((wordGraph m n h).mem_neighborFinset x _).mpr
      intro i
      change e x i ≠ e (e.symm w) i
      rw [e.apply_symm_apply]
      have hi := Fintype.mem_piFinset.mp hw i
      exact (show w i ≠ e x i by simpa [letters] using hi).symm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_map e.toEmbedding, hmap,
    Fintype.card_piFinset]
  simp [letters, card_compl]

private theorem wordGraph_degree_lower (m n : ℕ) (h : wordSize m = n) (x : Fin n) :
    n ≤ 2 * (wordGraph m n h).degree x := by
  rw [wordGraph_degree, ← h]
  let k : ℕ := 2 * (m + 1)
  change k ^ (m + 1) ≤ 2 * (k - 1) ^ (m + 1)
  have hk : (1 : ℕ) ≤ k := by dsimp [k]; omega
  have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hb : (1 : ℝ) / 2 ≤ (1 + (-(1 / (k : ℝ)))) ^ (m + 1) := by
    have hlin : (↑(m + 1) : ℝ) / (k : ℝ) = 1 / 2 := by
      apply (div_eq_iff hkpos.ne').2
      simp [k]
    have hbase : (-2 : ℝ) ≤ -(1 / (k : ℝ)) := by
      have := (div_le_iff₀ hkpos).2 (show (1 : ℝ) ≤ 1 * (k : ℝ) by simpa using hkr)
      linarith
    have hBern := one_add_mul_le_pow hbase (m + 1)
    rw [mul_neg, ← mul_div_assoc, mul_one, hlin] at hBern
    linarith
  have heq : (1 : ℝ) + -(1 / (k : ℝ)) = ((k : ℝ) - 1) / (k : ℝ) := by
    field_simp; ring
  rw [heq, div_pow] at hb
  have hr := (le_div_iff₀ (pow_pos hkpos (m + 1))).1 hb
  have hh : (k : ℝ) ^ (m + 1) ≤ 2 * (((k - 1 : ℕ) : ℝ) ^ (m + 1)) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    linarith
  exact_mod_cast hh

private theorem dense_of_degree {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ x, n ≤ 2 * G.degree x) : (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ edgeCount G := by
  have hsum : n * n ≤ 4 * edgeCount G := calc
    n * n = ∑ _x : Fin n, n := by simp
    _ ≤ ∑ x : Fin n, 2 * G.degree x := sum_le_sum fun x _ => hdeg x
    _ = 4 * edgeCount G := by
      rw [← mul_sum, G.sum_degrees_eq_twice_card_edges, edgeCount]
      ring
  have hr : (n : ℝ) * (n : ℝ) ≤ 4 * (edgeCount G : ℝ) := by exact_mod_cast hsum
  linarith [sq (n : ℝ)]

private theorem counterexample_dense (n : ℕ) (hn : 2 ≤ n) :
    (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ edgeCount (counterexample n) := by
  unfold counterexample
  split
  · rename_i h
    exact dense_of_degree _ (wordGraph_degree_lower _ _ h.choose_spec)
  · have hd (G : SimpleGraph (Fin n)) (hG : G = ⊤) :
        (1 / 4 : ℝ) * (n : ℝ) ^ 2 ≤ edgeCount G := by
      apply dense_of_degree
      intro x
      have heq : G.neighborFinset x = univ.erase x := by
        ext y
        rw [G.mem_neighborFinset]
        simp [hG, ne_comm]
      rw [← SimpleGraph.card_neighborFinset_eq_degree, heq, card_erase_of_mem (mem_univ x),
        card_univ, Fintype.card_fin]
      omega
    exact hd ⊤ rfl

private theorem choose_wordSize (p c C ε : ℝ) (hp : 0 < p) (hc : 0 < c)
    (hC : 0 < C) (hε : 0 < ε) (N : ℕ) :
    ∃ m : ℕ, N ≤ wordSize m ∧ 4 < c * (2 : ℝ) ^ (m + 1) ∧
      8 * C * ((↑(m + 1) : ℝ) ^ 2) < p * c * (wordSize m : ℝ) ^ ε := by
  let b : ℝ := (N : ℝ) + 4 / c + 3 / ε + C / (p * c)
  obtain ⟨m, hm⟩ := exists_nat_gt b
  have hfour : 0 < 4 / c := by positivity
  have hthree : 0 < 3 / ε := by positivity
  have hquot : 0 < C / (p * c) := by positivity
  have hNreal : (N : ℝ) < (m : ℝ) := by dsimp [b] at hm; linarith
  have hN : N < m := by exact_mod_cast hNreal
  refine ⟨m, (by omega : N ≤ m + 1).trans (le_wordSize m), ?_, ?_⟩
  · have hm' : 4 / c < (↑(m + 1) : ℝ) := by
      dsimp [b] at hm
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hexp : (↑(m + 1) : ℝ) < (2 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m + 1))
    have h := (div_lt_iff₀ hc).mp (hm'.trans hexp)
    simpa only [mul_comm] using h
  · have hthree' : 3 / ε < (↑(m + 1) : ℝ) := by
      dsimp [b] at hm
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hquot' : C / (p * c) < (↑(m + 1) : ℝ) := by
      dsimp [b] at hm
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) N]
    have hexp := (div_lt_iff₀ hε).mp hthree'
    have hcoeff := (div_lt_iff₀ (mul_pos hp hc)).mp hquot'
    let x : ℝ := (↑(m + 1) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hbase : 1 ≤ 2 * x := by dsimp [x]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
    have hpower : (2 * x) ^ (3 : ℕ) ≤ (wordSize m : ℝ) ^ ε := by
      have h := Real.rpow_le_rpow_of_exponent_le hbase hexp.le
      rw [Real.rpow_natCast_mul (by positivity : 0 ≤ 2 * x) (m + 1) ε] at h
      have hs : (wordSize m : ℝ) = (2 * x) ^ (m + 1) := by
        simp [wordSize, x]
      rw [hs]
      rw [← Real.rpow_natCast (2 * x) 3]
      exact h
    calc
      8 * C * x ^ 2 < 8 * (x * (p * c)) * x ^ 2 := by
        exact mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_left hcoeff (by norm_num)) (sq_pos_of_pos hx)
      _ = p * c * (2 * x) ^ (3 : ℕ) := by ring
      _ ≤ p * c * (wordSize m : ℝ) ^ ε := mul_le_mul_of_nonneg_left hpower (mul_pos hp hc).le

private theorem jumbled_hole {n : ℕ} {H : SimpleGraph (Fin n)}
    {A B A' B' : Finset (Fin n)} {p β : ℝ} (hp : 0 < p)
    (hJ : Jumbled H A B p β) (hA : A' ⊆ A) (hB : B' ⊆ B)
    (hpos : 0 < (A'.card : ℝ) * (B'.card : ℝ))
    (he : ∀ x ∈ A', ∀ y ∈ B', ¬ H.Adj x y) :
    p * Real.sqrt ((A'.card : ℝ) * (B'.card : ℝ)) ≤ β := by
  have h := hJ A' hA B' hB
  have hempty : H.interedges A' B' = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hx, hy, hadj⟩ := H.mem_interedges_iff.mp hz
    exact he z.1 hx z.2 hy hadj
  rw [hempty] at h
  simp only [card_empty, Nat.cast_zero, zero_sub, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ p * (A'.card : ℝ) * (B'.card : ℝ))] at h
  apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.2 hpos)).mp
  rwa [mul_assoc, Real.mul_self_sqrt hpos.le, ← mul_assoc]

end WordGraphCounterexample

open WordGraphCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416647.main) := by
  classical
  intro h
  obtain ⟨p, c, C, ε, hp, hc, hC, hε, N, hJ⟩ :=
    h counterexample ⟨1 / 4, by norm_num, 2, counterexample_dense⟩
  obtain ⟨m, hN, hsmall, hlarge⟩ := choose_wordSize p c C ε hp hc hC hε N
  obtain ⟨A, B, H, hsub, _, hbal, hsize, hj⟩ := hJ (wordSize m) hN
  let t : ℝ := (↑(m + 1) : ℝ)
  let n : ℝ := (wordSize m : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hn : 0 < n :=
    lt_of_lt_of_le ht (by dsimp [t, n]; exact_mod_cast le_wordSize m)
  have hbal' : (A.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hbal
  have hsizeA : c * n ≤ 2 * (A.card : ℝ) := by
    change c * n ≤ (A.card : ℝ) + (B.card : ℝ) at hsize
    linarith
  have hsizeB : c * n ≤ 2 * (B.card : ℝ) := by simpa only [hbal'] using hsizeA
  have hbase : n = (2 : ℝ) ^ (m + 1) * t ^ (m + 1) := by
    simp [n, t, wordSize, mul_pow]
  have hcut : 4 * t ^ (m + 1) < c * n := calc
    _ < (c * (2 : ℝ) ^ (m + 1)) * t ^ (m + 1) :=
      mul_lt_mul_of_pos_right hsmall (pow_pos ht _)
    _ = c * n := by rw [hbase, mul_assoc]
  have hA : 2 * (m + 1) ^ (m + 1) < A.card := by
    have hlt : 2 * t ^ (m + 1) < (A.card : ℝ) := by linarith
    dsimp [t] at hlt
    exact_mod_cast hlt
  have hB : 2 * (m + 1) ^ (m + 1) < B.card := by
    simpa only [hbal] using hA
  let e := wordLabels m (wordSize m) rfl
  obtain ⟨i, j, hleft, hright⟩ := word_hole e e.injective A B hA hB
  let A' := fiber e A i j
  let B' := fiber e B i j
  let r := c * n / (8 * t ^ 2)
  have hden : 0 < 8 * t ^ 2 := by positivity
  have hr : 0 < r := by dsimp [r]; positivity
  have hfiber {S T : Finset (Fin (wordSize m))}
      (hs : c * n ≤ 2 * (S.card : ℝ))
      (hf : S.card ≤ 2 * ((m + 1) * (2 * (m + 1))) * T.card) :
      r ≤ (T.card : ℝ) := by
    have hf' : (S.card : ℝ) ≤ 2 * (t * (2 * t)) * (T.card : ℝ) := by
      dsimp [t]
      exact_mod_cast hf
    apply (div_le_iff₀ hden).2
    calc
      c * n ≤ 2 * (S.card : ℝ) := hs
      _ ≤ 2 * (2 * (t * (2 * t)) * (T.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hf' (by norm_num)
      _ = _ := by ring
  have ha : r ≤ (A'.card : ℝ) := hfiber hsizeA hleft
  have hb : r ≤ (B'.card : ℝ) := hfiber hsizeB hright
  have hab : 0 < (A'.card : ℝ) * (B'.card : ℝ) :=
    mul_pos (hr.trans_le ha) (hr.trans_le hb)
  have hnoedge : ∀ x ∈ A', ∀ y ∈ B', ¬ H.Adj x y := by
    have hg : H ≤ wordGraph m (wordSize m) rfl := by
      simpa only [counterexample_wordSize] using hsub
    intro x hx y hy hxy
    have hxi : e x i = j := (mem_filter.mp hx).2
    have hyi : e y i = j := (mem_filter.mp hy).2
    exact (hg hxy) i (hxi.trans hyi.symm)
  have hbound : p * Real.sqrt ((A'.card : ℝ) * (B'.card : ℝ)) ≤ C * n ^ (1 - ε) :=
    jumbled_hole hp hj (filter_subset _ _) (filter_subset _ _) hab hnoedge
  have hsqrt : r ≤ Real.sqrt ((A'.card : ℝ) * (B'.card : ℝ)) := by
    rw [← Real.sqrt_sq hr.le]
    apply Real.sqrt_le_sqrt
    exact (sq r).trans_le (mul_le_mul ha hb hr.le (hr.trans_le ha).le)
  have hpr : p * r ≤ C * n ^ (1 - ε) :=
    (mul_le_mul_of_nonneg_left hsqrt hp.le).trans hbound
  have hscale : n ^ (1 - ε) * n ^ ε = n := by
    rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
  have hineq : p * c * n ≤ C * n ^ (1 - ε) * (8 * t ^ 2) := by
    have hd : p * r = p * c * n / (8 * t ^ 2) := by
      dsimp [r]
      ring
    rw [hd] at hpr
    exact (div_le_iff₀ hden).mp hpr
  have hfinal := mul_le_mul_of_nonneg_right hineq (Real.rpow_nonneg hn.le ε)
  have hcancel : (p * c * n ^ ε) * n ≤ (8 * C * t ^ 2) * n := calc
    _ = (p * c * n) * n ^ ε := by ring
    _ ≤ (C * n ^ (1 - ε) * (8 * t ^ 2)) * n ^ ε := hfinal
    _ = (8 * C * t ^ 2) * (n ^ (1 - ε) * n ^ ε) := by ring
    _ = _ := by rw [hscale]
  exact hlarge.not_ge ((mul_le_mul_iff_of_pos_right hn).mp hcancel)
