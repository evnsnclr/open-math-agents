import OMAStatements.S_mo_388852

/-
Crux (the annular cancellation estimate in Lemma 4 of the linked paper).
For all a b : ℝ with 2 ≤ a, all L U M N : ℤ, and all z w : ℂ with
‖z‖ = ‖w‖ = 1, one has
  ‖(1 - z) * ∑ n ∈ Finset.Icc M N,
      ∑ m ∈ (Finset.Icc L U).filter
        (fun m => a ^ 2 < (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ∧
          (m : ℝ) ^ 2 + (n : ℝ) ^ 2 ≤ b ^ 2),
        z ^ m * w ^ n / (↑((m : ℝ) ^ 2 + (n : ℝ) ^ 2) : ℂ)‖ ≤ 64 / a.
The two halves of each row are intervals, and the weights on each
interval are monotone. Summing their variation gives the decay in a.
-/

open Filter OMA.S_mo_388852
open scoped BigOperators Topology Interval

private theorem interval_weight (w : ℤ → ℝ) (z : ℂ) (hz : ‖z‖ = 1)
    (l u : ℤ) (hlu : l ≤ u) (B : ℝ)
    (hw : ∀ j ∈ Set.Icc l u, 0 ≤ w j ∧ w j ≤ B)
    (hm : MonotoneOn w (Set.Icc l u) ∨ AntitoneOn w (Set.Icc l u)) :
    ‖(1 - z) * ∑ j ∈ Finset.Icc l u, (w j : ℂ) * z ^ j‖ ≤ 2 * B := by
  have hn : ∀ j : ℤ, ‖z ^ j‖ = 1 := fun j => by rw [Complex.norm_zpow, hz, one_zpow]
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  let S (v : ℤ) : ℂ := (1 - z) * ∑ j ∈ Finset.Ico l v, (w j : ℂ) * z ^ j
  let F (v : ℤ) : ℂ := S v + (w v : ℂ) * z ^ v
  have inc (v : ℤ) (hlv : l ≤ v) :
      S (v + 1) = S v + (1 - z) * ((w v : ℂ) * z ^ v) := by
    simp only [S, ← Finset.sum_Ico_add_eq_sum_Ico_add_one hlv, mul_add]
  have step (v : ℤ) (hlv : l ≤ v) :
      F (v + 1) = F v + ((w (v + 1) - w v : ℝ) : ℂ) * z ^ (v + 1) := by
    simp only [F, inc v hlv, zpow_add_one₀ hz0, Complex.ofReal_sub]
    ring
  have hl := hw l ⟨le_rfl, hlu⟩
  have inv (v : ℤ) (hlv : l ≤ v) :
      v ≤ u → ‖F v‖ ≤ w l + |w v - w l| := by
    refine Int.leInduction ?_ ?_ v hlv
    · intro _
      simp [F, S, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl.1]
    · intro j hlj ih hj
      have hj' : j ≤ u := by omega
      have hjmem : j ∈ Set.Icc l u := ⟨hlj, hj'⟩
      have hsmem : j + 1 ∈ Set.Icc l u := ⟨by omega, hj⟩
      have hlmem : l ∈ Set.Icc l u := ⟨le_rfl, hlu⟩
      have habs : |w j - w l| + |w (j + 1) - w j| = |w (j + 1) - w l| := by
        rcases hm with hm | hm
        · have h₁ := hm hlmem hjmem hlj
          have h₂ := hm hjmem hsmem (by omega : j ≤ j + 1)
          rw [abs_of_nonneg (sub_nonneg.mpr h₁), abs_of_nonneg (sub_nonneg.mpr h₂),
            abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
          ring
        · have h₁ := hm hlmem hjmem hlj
          have h₂ := hm hjmem hsmem (by omega : j ≤ j + 1)
          rw [abs_of_nonpos (sub_nonpos.mpr h₁), abs_of_nonpos (sub_nonpos.mpr h₂),
            abs_of_nonpos (sub_nonpos.mpr (h₂.trans h₁))]
          ring
      calc
        ‖F (j + 1)‖ ≤ ‖F j‖ + |w (j + 1) - w j| := by
          rw [step j hlj]
          simpa only [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs]
            using norm_add_le (F j) (((w (j + 1) - w j : ℝ) : ℂ) * z ^ (j + 1))
        _ ≤ w l + |w (j + 1) - w l| := by linarith [ih hj']
  rw [← Finset.sum_Ico_add_eq_sum_Icc hlu, mul_add]
  have hlast : S u + (1 - z) * ((w u : ℂ) * z ^ u) =
      F u - (w u : ℂ) * z ^ (u + 1) := by
    simp only [F, zpow_add_one₀ hz0]
    ring
  change ‖S u + (1 - z) * ((w u : ℂ) * z ^ u)‖ ≤ 2 * B
  rw [hlast]
  have hu := hw u ⟨hlu, le_rfl⟩
  calc
    _ ≤ ‖F u‖ + w u := by
      simpa only [norm_mul, hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hu.1] using norm_sub_le (F u) ((w u : ℂ) * z ^ (u + 1))
    _ ≤ 2 * B := by
      have h := inv u hlu le_rfl
      rcases le_total (w l) (w u) with h' | h'
      · rw [abs_of_nonneg (sub_nonneg.mpr h')] at h
        linarith [hu.2]
      · rw [abs_of_nonpos (sub_nonpos.mpr h')] at h
        linarith [hl.2]

private noncomputable def radiusSq (m n : ℤ) : ℝ := (m : ℝ) ^ 2 + (n : ℝ) ^ 2

private theorem row_half (a b : ℝ) (ha : 2 ≤ a) (L U n : ℤ)
    (hside : 0 ≤ L ∨ U ≤ 0) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖(1 - z) * ∑ m ∈ (Finset.Icc L U).filter
      (fun m => a ^ 2 < radiusSq m n ∧ radiusSq m n ≤ b ^ 2),
        z ^ m * w ^ n / (↑(radiusSq m n) : ℂ)‖ ≤ 2 * (4 / (a + |(n : ℝ)|) ^ 2) := by
  let s := (Finset.Icc L U).filter
    (fun m => a ^ 2 < radiusSq m n ∧ radiusSq m n ≤ b ^ 2)
  change ‖(1 - z) * ∑ m ∈ s, z ^ m * w ^ n / (↑(radiusSq m n) : ℂ)‖ ≤ _
  have hs_mem {m : ℤ} : m ∈ s ↔ L ≤ m ∧ m ≤ U ∧
      a ^ 2 < radiusSq m n ∧ radiusSq m n ≤ b ^ 2 := by
    simp [s, and_assoc]
  by_cases hs : s.Nonempty
  · let l := s.min' hs
    let u := s.max' hs
    have hl := hs_mem.mp (s.min'_mem hs)
    have hu := hs_mem.mp (s.max'_mem hs)
    have hlu : l ≤ u := s.min'_le _ (s.max'_mem hs)
    have hmono : MonotoneOn (fun m => radiusSq m n) (Set.Icc L U) ∨
        AntitoneOn (fun m => radiusSq m n) (Set.Icc L U) := by
      rcases hside with hp | hn
      · left
        intro i hi j hj hij
        have hii : (0 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hp.trans hi.1
        have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        exact add_le_add (pow_le_pow_left₀ hii hij' 2) le_rfl
      · right
        intro i hi j hj hij
        have hjj : (0 : ℝ) ≤ -(j : ℝ) := by
          exact neg_nonneg.mpr (by exact_mod_cast hj.2.trans hn)
        have hij' : -(j : ℝ) ≤ -(i : ℝ) := by
          exact neg_le_neg (by exact_mod_cast hij)
        simpa only [radiusSq, even_two.neg_pow] using
          add_le_add (pow_le_pow_left₀ hjj hij' 2) (le_refl ((n : ℝ) ^ 2))
    have hinterval : s = Finset.Icc l u := by
      ext j
      constructor
      · intro hj
        exact Finset.mem_Icc.mpr ⟨s.min'_le _ hj, s.le_max' _ hj⟩
      · intro hj
        obtain ⟨hjl, hju⟩ := Finset.mem_Icc.mp hj
        have hl' : l ∈ Set.Icc L U := ⟨hl.1, hl.2.1⟩
        have hu' : u ∈ Set.Icc L U := ⟨hu.1, hu.2.1⟩
        have hj' : j ∈ Set.Icc L U := ⟨hl.1.trans hjl, hju.trans hu.2.1⟩
        refine hs_mem.mpr ⟨hj'.1, hj'.2, ?_⟩
        rcases hmono with hm | hm
        · exact ⟨hl.2.2.1.trans_le (hm hl' hj' hjl), (hm hj' hu' hju).trans hu.2.2.2⟩
        · exact ⟨hu.2.2.1.trans_le (hm hj' hu' hju), (hm hl' hj' hjl).trans hl.2.2.2⟩
    have mem (m : ℤ) (hm : m ∈ Set.Icc l u) :
        L ≤ m ∧ m ≤ U ∧ a ^ 2 < radiusSq m n ∧ radiusSq m n ≤ b ^ 2 :=
      hs_mem.mp (hinterval ▸ Finset.mem_Icc.mpr hm)
    have hpos (m : ℤ) (hm : m ∈ Set.Icc l u) : 0 < radiusSq m n :=
      (sq_nonneg a).trans_lt (mem m hm).2.2.1
    have hwgt (m : ℤ) (hm : m ∈ Set.Icc l u) :
        0 ≤ (radiusSq m n)⁻¹ ∧ (radiusSq m n)⁻¹ ≤ 4 / (a + |(n : ℝ)|) ^ 2 := by
      refine ⟨inv_nonneg.mpr (hpos m hm).le, ?_⟩
      have hp : 0 < a + |(n : ℝ)| := by linarith [abs_nonneg (n : ℝ)]
      rw [inv_eq_one_div, div_le_div_iff₀ (hpos m hm) (sq_pos_of_pos hp), one_mul]
      have hq := (mem m hm).2.2.1
      unfold radiusSq at *
      nlinarith [sq_nonneg (m : ℝ), sq_nonneg (a - |(n : ℝ)|), sq_abs (n : ℝ)]
    have hmw : MonotoneOn (fun m => (radiusSq m n)⁻¹) (Set.Icc l u) ∨
        AntitoneOn (fun m => (radiusSq m n)⁻¹) (Set.Icc l u) := by
      have hsub : Set.Icc l u ⊆ Set.Icc L U := fun m hm =>
        ⟨(mem m hm).1, (mem m hm).2.1⟩
      rcases hmono with hm | hm
      · right
        intro i hi j hj hij
        exact inv_anti₀ (hpos i hi) (hm (hsub hi) (hsub hj) hij)
      · left
        intro i hi j hj hij
        exact inv_anti₀ (hpos j hj) (hm (hsub hi) (hsub hj) hij)
    have heq : (∑ m ∈ s, z ^ m * w ^ n / (↑(radiusSq m n) : ℂ)) =
        (∑ m ∈ s, ((radiusSq m n)⁻¹ : ℝ) * z ^ m) * w ^ n := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      simp only [Complex.ofReal_inv, div_eq_mul_inv]
      ring
    rw [heq, ← mul_assoc, norm_mul, Complex.norm_zpow, hw, one_zpow, mul_one, hinterval]
    exact interval_weight _ z hz l u hlu _ hwgt hmw
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp only [Finset.sum_empty, mul_zero, norm_zero]
    positivity

private theorem row_bound (a b : ℝ) (ha : 2 ≤ a) (L U n : ℤ)
    (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖(1 - z) * ∑ m ∈ (Finset.Icc L U).filter
      (fun m => a ^ 2 < radiusSq m n ∧ radiusSq m n ≤ b ^ 2),
        z ^ m * w ^ n / (↑(radiusSq m n) : ℂ)‖ ≤ 16 / (a + |(n : ℝ)|) ^ 2 := by
  let s := (Finset.Icc L U).filter
    (fun m => a ^ 2 < radiusSq m n ∧ radiusSq m n ≤ b ^ 2)
  let f (m : ℤ) : ℂ := z ^ m * w ^ n / (↑(radiusSq m n) : ℂ)
  have hp : (s.filter fun m => 0 ≤ m) = (Finset.Icc (max 0 L) U).filter
      (fun m => a ^ 2 < radiusSq m n ∧ radiusSq m n ≤ b ^ 2) := by
    ext m
    simp [s, and_left_comm, and_assoc, and_comm]
  have hn : (s.filter fun m => ¬ 0 ≤ m) = (Finset.Icc L (min (-1) U)).filter
      (fun m => a ^ 2 < radiusSq m n ∧ radiusSq m n ≤ b ^ 2) := by
    ext m
    simp only [s, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hL, hU⟩, hq⟩, hs⟩
      exact ⟨⟨hL, le_min (by omega) hU⟩, hq⟩
    · rintro ⟨⟨hL, hU⟩, hq⟩
      exact ⟨⟨⟨hL, hU.trans (min_le_right ..)⟩, hq⟩, by
        have h := hU.trans (min_le_left (-1 : ℤ) U)
        omega⟩
  change ‖(1 - z) * ∑ m ∈ s, f m‖ ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not s (fun m => 0 ≤ m), hp, hn, mul_add]
  refine (norm_add_le _ _).trans ?_
  have h₁ := row_half a b ha (max 0 L) U n (Or.inl (le_max_left ..)) z w hz hw
  have h₂ := row_half a b ha L (min (-1) U) n (Or.inr (by omega)) z w hz hw
  dsimp [f]
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁, h₂]

private theorem reciprocal_difference (t : ℝ) (ht : 1 ≤ t) :
    (t ^ 2)⁻¹ ≤ 2 * (t⁻¹ - (t + 1)⁻¹) ∧
      ((t + 1) ^ 2)⁻¹ ≤ 2 * (t⁻¹ - (t + 1)⁻¹) := by
  have hp : 0 < t := by linarith
  have hp' : 0 < t + 1 := by linarith
  have he : t⁻¹ - (t + 1)⁻¹ = (t * (t + 1))⁻¹ := by
    field_simp
    ring
  rw [he, ← div_eq_mul_inv]
  constructor <;> rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  · nlinarith [mul_nonneg hp.le (show 0 ≤ t - 1 by linarith)]
  · nlinarith

private theorem sum_row_majorant (a : ℝ) (ha : 2 ≤ a) (M N : ℤ) :
    ∑ n ∈ Finset.Icc M N, 16 / (a + |(n : ℝ)|) ^ 2 ≤ 64 / a := by
  have ha' : 0 < a := by linarith
  let g (n : ℤ) : ℝ :=
    if 0 ≤ n then (a + (n : ℝ))⁻¹ else 2 / a - (a - (n : ℝ))⁻¹
  have gneg (n : ℤ) (hn : n ≤ 0) : g n = 2 / a - (a - (n : ℝ))⁻¹ := by
    rcases eq_or_lt_of_le hn with rfl | h
    · simp only [g, le_refl, if_true, Int.cast_zero, add_zero, sub_zero]
      ring
    · simp [g, not_le.mpr h]
  have gh (n : ℤ) : 0 ≤ g n ∧ g n ≤ 2 / a := by
    rcases le_total 0 n with h | h
    · have hn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      have h' := inv_anti₀ ha' (show a ≤ a + (n : ℝ) by linarith)
      simp only [g, if_pos h]
      exact ⟨by positivity, h'.trans (by rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr ha'.le])⟩
    · have hn : (n : ℝ) ≤ 0 := by exact_mod_cast h
      have h' := inv_anti₀ ha' (show a ≤ a - (n : ℝ) by linarith)
      rw [gneg n h, div_eq_mul_inv]
      constructor <;> linarith [inv_nonneg.mpr ha'.le,
        inv_nonneg.mpr (show 0 ≤ a - (n : ℝ) by linarith)]
  have hg_step (n : ℤ) :
      ((a + |(n : ℝ)|) ^ 2)⁻¹ ≤ 2 * (g n - g (n + 1)) := by
    by_cases h : 0 ≤ n
    · have hn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h
      simp only [g, if_pos h, if_pos (show 0 ≤ n + 1 by omega), Int.cast_add, Int.cast_one,
        abs_of_nonneg hn, ← add_assoc]
      exact (reciprocal_difference (a + (n : ℝ)) (by linarith)).1
    · have hn : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
      have hn' : (n : ℝ) ≤ 0 := by linarith
      rw [gneg n (by omega), gneg (n + 1) (by omega), abs_of_nonpos hn',
        Int.cast_add, Int.cast_one]
      have h₁ : a + -(n : ℝ) = (a - ((n : ℝ) + 1)) + 1 := by ring
      have h₂ : a - (n : ℝ) = (a - ((n : ℝ) + 1)) + 1 := by ring
      rw [h₁, h₂]
      linarith only [(reciprocal_difference (a - ((n : ℝ) + 1)) (by linarith)).2]
  by_cases hMN : M ≤ N
  · have htel (k : ℤ) (hk : M ≤ k) :
        (∑ n ∈ Finset.Ico M k, (g n - g (n + 1))) = g M - g k := by
      refine Int.leInduction (by simp) ?_ k hk
      intro j hj ih
      rw [← Finset.sum_Ico_add_eq_sum_Ico_add_one hj, ih]
      ring
    calc
      _ ≤ ∑ n ∈ Finset.Icc M N, 32 * (g n - g (n + 1)) := by
        apply Finset.sum_le_sum
        intro n _
        rw [div_eq_mul_inv]
        linarith only [hg_step n]
      _ = 32 * (g M - g (N + 1)) := by
        rw [← Finset.mul_sum, ← Finset.sum_Ico_add_eq_sum_Icc hMN,
          Finset.sum_Ico_add_eq_sum_Ico_add_one hMN, htel _ (by omega)]
      _ ≤ 64 / a := by
        have h := (gh M).2
        simp only [div_eq_mul_inv] at h ⊢
        linarith [(gh (N + 1)).1]
  · rw [Finset.Icc_eq_empty_of_lt (lt_of_not_ge hMN), Finset.sum_empty]
    positivity

private theorem annular_bound (a b : ℝ) (ha : 2 ≤ a) (L U M N : ℤ) (z w : ℂ)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖(1 - z) * ∑ n ∈ Finset.Icc M N,
      ∑ m ∈ (Finset.Icc L U).filter (fun m => a ^ 2 < radiusSq m n ∧ radiusSq m n ≤ b ^ 2),
        z ^ m * w ^ n / (↑(radiusSq m n) : ℂ)‖ ≤ 64 / a := by
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (sum_row_majorant a ha M N))
  intro n _
  exact row_bound a b ha L U n z w hz hw

private noncomputable def latticeBox (i : ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-i) i).product (Finset.Icc (-i) i)

private noncomputable def latticeDisk (t : ℝ) : Finset (ℤ × ℤ) :=
  (latticeBox ⌈t⌉).filter (fun k => k ≠ 0 ∧ radiusSq k.1 k.2 ≤ t ^ 2)

private theorem mem_latticeBox {i : ℤ} {k : ℤ × ℤ} :
    k ∈ latticeBox i ↔ (-i ≤ k.1 ∧ k.1 ≤ i) ∧ (-i ≤ k.2 ∧ k.2 ≤ i) := by
  simp [latticeBox]

private theorem coord_bound {m n : ℤ} {t : ℝ} (ht : 0 ≤ t)
    (h : radiusSq m n ≤ t ^ 2) : |(m : ℝ)| ≤ t ∧ |(n : ℝ)| ≤ t := by
  unfold radiusSq at h
  exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg (n : ℝ)]) ht,
    abs_le_of_sq_le_sq (by linarith [sq_nonneg (m : ℝ)]) ht⟩

private theorem mem_latticeDisk {t : ℝ} (ht : 0 ≤ t) {k : ℤ × ℤ} :
    k ∈ latticeDisk t ↔ k ≠ 0 ∧ radiusSq k.1 k.2 ≤ t ^ 2 := by
  simp only [latticeDisk, Finset.mem_filter, and_iff_right_iff_imp]
  intro h
  obtain ⟨h₁, h₂⟩ := coord_bound ht h.2
  have ceil := Int.le_ceil t
  rw [mem_latticeBox]
  constructor
  · obtain ⟨h₁l, h₁u⟩ := abs_le.mp (h₁.trans ceil)
    exact ⟨by exact_mod_cast h₁l, by exact_mod_cast h₁u⟩
  · obtain ⟨h₂l, h₂u⟩ := abs_le.mp (h₂.trans ceil)
    exact ⟨by exact_mod_cast h₂l, by exact_mod_cast h₂u⟩

private theorem disk_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    latticeDisk a ⊆ latticeDisk b := by
  intro k hk
  obtain ⟨hne, hq⟩ := (mem_latticeDisk ha).mp hk
  exact (mem_latticeDisk (ha.trans hab)).mpr ⟨hne, hq.trans (pow_le_pow_left₀ ha hab 2)⟩

private noncomputable def diskSum (z w : ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ latticeDisk t, z ^ k.1 * w ^ k.2 / (↑(radiusSq k.1 k.2) : ℂ)

private theorem diskSum_swap (z w : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    diskSum z w t = diskSum w z t := by
  unfold diskSum
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) ?_
  · intro k hk
    rw [mem_latticeDisk ht] at hk ⊢
    exact ⟨fun h => hk.1 (by simpa using congrArg Prod.swap h),
      by simpa [radiusSq, add_comm] using hk.2⟩
  · intro k hk
    rw [mem_latticeDisk ht] at hk ⊢
    exact ⟨fun h => hk.1 (by simpa using congrArg Prod.swap h),
      by simpa [radiusSq, add_comm] using hk.2⟩
  · intro k _
    simp [radiusSq, add_comm, mul_comm]

set_option maxHeartbeats 800000 in
private theorem diskSum_diff (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b)
    (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    ‖1 - z‖ * ‖diskSum z w b - diskSum z w a‖ ≤ 64 / a := by
  have ha' : 0 ≤ a := by linarith
  have hb : 0 ≤ b := ha'.trans hab
  let i := Finset.Icc (-⌈b⌉) ⌈b⌉
  have hset : latticeDisk b \ latticeDisk a =
      (i.product i).filter (fun k => a ^ 2 < radiusSq k.1 k.2 ∧ radiusSq k.1 k.2 ≤ b ^ 2) := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    rw [mem_latticeDisk ha']
    constructor
    · rintro ⟨h, hn⟩
      have hk := (mem_latticeDisk hb).mp h
      exact ⟨(Finset.mem_filter.mp h).1, lt_of_not_ge (fun hh => hn ⟨hk.1, hh⟩), hk.2⟩
    · rintro ⟨_, hql, hqu⟩
      have hk : k ≠ 0 := by
        rintro rfl
        simp [radiusSq] at hql
        exact (not_lt_of_ge (sq_nonneg a)) hql
      exact ⟨(mem_latticeDisk hb).mpr ⟨hk, hqu⟩, fun h => (not_le_of_gt hql) h.2⟩
  rw [← norm_mul, diskSum, diskSum, ← Finset.sum_sdiff_eq_sub (disk_mono ha' hab), hset]
  rw [Finset.sum_filter, Finset.product_eq_sprod, Finset.sum_product_right i i]
  simp only [← Finset.sum_filter]
  exact annular_bound a b ha _ _ _ _ z w hz hw

private noncomputable def twoPi : ℝ := 2 * Real.pi

private theorem twoPi_pos : 0 < twoPi := by unfold twoPi; positivity

private noncomputable def phase (u : ℝ) : ℂ :=
  Complex.exp (Complex.I * (↑(twoPi * u) : ℂ))

private theorem phase_norm (u : ℝ) : ‖phase u‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem phase_add (u v : ℝ) : phase (u + v) = phase u * phase v := by
  rw [phase, phase, phase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_zpow (u : ℝ) (k : ℤ) : phase u ^ k = phase ((k : ℝ) * u) := by
  rw [phase, ← Complex.exp_int_mul, phase]
  congr 1
  push_cast
  ring

private theorem phase_add_int (u : ℝ) (k : ℤ) : phase (u + k) = phase u := by
  have hk : phase (k : ℝ) = 1 := by
    unfold phase twoPi
    rw [← Complex.exp_int_mul_two_pi_mul_I k]
    congr 1
    push_cast
    ring
  rw [phase_add, hk, mul_one]

private theorem phase_lower (u : ℝ) (hu : |u| ≤ 1 / 2) : 4 * |u| ≤ ‖1 - phase u‖ := by
  have hπ := Real.pi_pos
  have h : |Real.pi * u| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos hπ]
    linarith [mul_le_mul_of_nonneg_left hu hπ.le]
  have hs := Real.mul_abs_le_abs_sin h
  rw [abs_mul, abs_of_pos hπ] at hs
  have hcancel : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
    field_simp
  rw [hcancel] at hs
  rw [norm_sub_rev, phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have he : twoPi * u / 2 = Real.pi * u := by unfold twoPi; ring
  rw [he]
  linarith

private theorem disk_tail (u v d a b : ℝ) (hd : 0 < d) (hsq : d ^ 2 = u ^ 2 + v ^ 2)
    (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) (ha : 2 ≤ a) (hab : a ≤ b) :
    ‖diskSum (phase u) (phase v) b - diskSum (phase u) (phase v) a‖ ≤ (32 / d) / a := by
  suffices dominant : ∀ s t : ℝ, d ^ 2 = s ^ 2 + t ^ 2 → |s| ≤ 1 / 2 → |t| ≤ |s| →
      ‖diskSum (phase s) (phase t) b - diskSum (phase s) (phase t) a‖ ≤ (32 / d) / a by
    rcases le_total |v| |u| with h | h
    · exact dominant u v hsq hu h
    · rw [diskSum_swap _ _ b (by linarith), diskSum_swap _ _ a (by linarith)]
      exact dominant v u (by linarith) hv h
  intro s t hst hs ht
  have hds : d ≤ 2 * |s| := by
    apply (sq_le_sq₀ hd.le (by positivity)).mp
    have ht' : t ^ 2 ≤ s ^ 2 := sq_le_sq.mpr ht
    nlinarith [sq_abs s, sq_nonneg s]
  have hfactor : 2 * d ≤ ‖1 - phase s‖ := by
    linarith [phase_lower s hs]
  let T := ‖diskSum (phase s) (phase t) b - diskSum (phase s) (phase t) a‖
  have hprod : (2 * d) * T ≤ 64 / a :=
    (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)).trans
      (diskSum_diff a b ha hab _ _ (phase_norm _) (phase_norm _))
  have ha' : 0 < a := by linarith
  apply (le_div_iff₀ ha').mpr
  apply (le_div_iff₀ hd).mpr
  have hh := (le_div_iff₀ ha').mp hprod
  linarith only [show (2 * d * T) * a = 2 * (T * a * d) by ring, hh]

private theorem disk_limit (z w : ℂ) (D : ℝ)
    (h : ∀ a b : ℝ, 2 ≤ a → a ≤ b → ‖diskSum z w b - diskSum z w a‖ ≤ D / a) :
    ∃ g : ℂ, Tendsto (diskSum z w) atTop (𝓝 g) ∧
      ∀ a : ℝ, 2 ≤ a → ‖g - diskSum z w a‖ ≤ D / a := by
  have hc : CauchySeq (diskSum z w) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    let N := max 2 (D / ε + 1)
    have hN : 2 ≤ N := le_max_left ..
    have hN' : D / ε < N := (by linarith : D / ε < D / ε + 1).trans_le (le_max_right ..)
    refine ⟨N, fun m hm => ?_⟩
    rw [dist_eq_norm]
    apply (h N m hN hm).trans_lt
    exact (div_lt_iff₀ (by linarith : 0 < N)).mpr (by
      simpa only [mul_comm] using (div_lt_iff₀ hε).mp hN')
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨g, hg, fun a ha => ?_⟩
  apply le_of_tendsto (hg.sub tendsto_const_nhds).norm
  exact (eventually_ge_atTop a).mono fun b hb => h a b ha hb

private theorem plane_norm_sq (x : Plane) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem abs_add_int_ge {t : ℝ} (ht : |t| < 1 / 2) (k : ℤ) :
    |t| ≤ |t + (k : ℝ)| := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk' : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have h := abs_sub_le (t + (k : ℝ)) 0 t
    simp only [sub_zero, zero_sub, abs_neg, add_sub_cancel_left] at h
    linarith

private theorem short_translate (x y : Plane) (hx : torusDist x y < 1 / 2) :
    ∃ k : ℤ × ℤ, let z := x - y + latticeVector k
      torusDist x y = ‖z‖ ∧ |z 0| < 1 / 2 ∧ |z 1| < 1 / 2 := by
  have hb : BddBelow (Set.range fun k : ℤ × ℤ => ‖x - y + latticeVector k‖) := by
    use 0
    rintro _ ⟨k, rfl⟩
    exact norm_nonneg _
  obtain ⟨k, hk⟩ : ∃ k : ℤ × ℤ, ‖x - y + latticeVector k‖ < 1 / 2 :=
    (ciInf_lt_iff hb).mp hx
  let z := x - y + latticeVector k
  have hs := plane_norm_sq z
  have h0 : |z 0| < 1 / 2 := by
    apply lt_of_le_of_lt _ hk
    exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (z 1)]) (norm_nonneg _)
  have h1 : |z 1| < 1 / 2 := by
    apply lt_of_le_of_lt _ hk
    exact abs_le_of_sq_le_sq (by linarith [sq_nonneg (z 0)]) (norm_nonneg _)
  refine ⟨k, le_antisymm (ciInf_le hb k) (le_ciInf fun j => ?_), h0, h1⟩
  let z' := x - y + latticeVector j
  change ‖z‖ ≤ ‖z'‖
  have he0 : z' 0 = z 0 + ((j.1 - k.1 : ℤ) : ℝ) := by
    change (x 0 - y 0) + (j.1 : ℝ) = (x 0 - y 0) + (k.1 : ℝ) + _
    push_cast
    ring
  have he1 : z' 1 = z 1 + ((j.2 - k.2 : ℤ) : ℝ) := by
    change (x 1 - y 1) + (j.2 : ℝ) = (x 1 - y 1) + (k.2 : ℝ) + _
    push_cast
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [plane_norm_sq, plane_norm_sq]
  exact add_le_add (sq_le_sq.mpr (he0 ▸ abs_add_int_ge h0 (j.1 - k.1)))
    (sq_le_sq.mpr (he1 ▸ abs_add_int_ge h1 (j.2 - k.2)))

private theorem freq_norm_sq (k : ℤ × ℤ) :
    ‖frequency k‖ ^ 2 = twoPi ^ 2 * radiusSq k.1 k.2 := by
  change ‖twoPi • latticeVector k‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos twoPi_pos, mul_pow, plane_norm_sq]
  rfl

private theorem frequency_inner (k : ℤ × ℤ) (x : Plane) :
    inner ℝ (frequency k) x = twoPi * ((k.1 : ℝ) * x 0 + (k.2 : ℝ) * x 1) := by
  change inner ℝ (twoPi • latticeVector k) x = _
  rw [real_inner_smul_left, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, Real.inner_apply]
  rfl

private theorem green_from_disk (x y : Plane) (j : ℤ × ℤ) (R : ℝ) (hR : 0 ≤ R) :
    let u := (x - y + latticeVector j) 0
    let v := (x - y + latticeVector j) 1
    greenPartialSum x y R = -(diskSum (phase u) (phase v) (R / twoPi)) /
      (↑(twoPi ^ 2) : ℂ) := by
  dsimp only
  have h0 : phase ((x - y + latticeVector j) 0) = phase ((x - y) 0) :=
    phase_add_int _ j.1
  have h1 : phase ((x - y + latticeVector j) 1) = phase ((x - y) 1) :=
    phase_add_int _ j.2
  rw [h0, h1]
  have hcut (k : ℤ × ℤ) : ‖frequency k‖ ≤ R ↔ radiusSq k.1 k.2 ≤ (R / twoPi) ^ 2 := by
    rw [← sq_le_sq₀ (norm_nonneg _) hR, freq_norm_sq, div_pow,
      le_div_iff₀ (sq_pos_of_pos twoPi_pos), mul_comm]
  unfold greenPartialSum
  simp_rw [hcut]
  change -(∑ k ∈ latticeDisk (R / twoPi), _) = _
  rw [diskSum, neg_div, neg_inj, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k _
  rw [freq_norm_sq, frequency_inner, ← phase, phase_add, ← phase_zpow, ← phase_zpow,
    Complex.ofReal_mul, div_div, mul_comm (↑(twoPi ^ 2) : ℂ)]

private noncomputable def diskMass (t : ℝ) : ℝ :=
  ∑ k ∈ latticeDisk t, (radiusSq k.1 k.2)⁻¹

private theorem radiusSq_pos {k : ℤ × ℤ} (hk : k ≠ 0) : 0 < radiusSq k.1 k.2 := by
  unfold radiusSq
  by_contra! h
  have h₁ : (k.1 : ℝ) ^ 2 = 0 := by linarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  have h₂ : (k.2 : ℝ) ^ 2 = 0 := by linarith [sq_nonneg (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
  exact hk (Prod.ext (by exact_mod_cast sq_eq_zero_iff.mp h₁) (by exact_mod_cast sq_eq_zero_iff.mp h₂))

private theorem disk_card (t : ℝ) (ht : 2 ≤ t) :
    ((latticeDisk t).card : ℝ) ≤ (4 * t) ^ 2 := by
  have hceil : 0 ≤ ⌈t⌉ := by
    exact_mod_cast (show (0 : ℝ) ≤ (⌈t⌉ : ℝ) from (by linarith : 0 ≤ t).trans (Int.le_ceil t))
  have hcard := Int.card_Icc_of_le (-⌈t⌉) ⌈t⌉ (by omega)
  have hcard' : ((Finset.Icc (-⌈t⌉) ⌈t⌉).card : ℝ) = 2 * (⌈t⌉ : ℝ) + 1 := by
    have he : ((Finset.Icc (-⌈t⌉) ⌈t⌉).card : ℝ) = (⌈t⌉ : ℝ) + 1 - -(⌈t⌉ : ℝ) := by
      exact_mod_cast hcard
    rw [he]
    ring
  calc
    _ ≤ ((latticeBox ⌈t⌉).card : ℝ) := by
      exact_mod_cast Finset.card_filter_le _ _
    _ = (2 * (⌈t⌉ : ℝ) + 1) ^ 2 := by
      simp only [latticeBox, Finset.product_eq_sprod, Finset.card_product, Nat.cast_mul, hcard', pow_two]
    _ ≤ (4 * t) ^ 2 := by
      have h : (0 : ℝ) ≤ (⌈t⌉ : ℝ) := by exact_mod_cast hceil
      exact pow_le_pow_left₀ (by linarith) (by linarith [Int.ceil_lt_add_one t]) 2

private theorem disk_low (u v d t : ℝ) (hd : 0 < d) (ht : 2 ≤ t)
    (hsq : d ^ 2 = u ^ 2 + v ^ 2) (hs : twoPi * d * t ≤ 1) :
    ‖diskSum (phase u) (phase v) t - (diskMass t : ℂ)‖ ≤ 16 := by
  have ht' : 0 ≤ t := by linarith
  have hp := twoPi_pos
  let θ (k : ℤ × ℤ) : ℝ := twoPi * ((k.1 : ℝ) * u + (k.2 : ℝ) * v)
  let X (k : ℤ × ℤ) : ℂ := Complex.I * (θ k : ℂ)
  let q (k : ℤ × ℤ) : ℝ := radiusSq k.1 k.2
  have hphase (k : ℤ × ℤ) : (phase u) ^ k.1 * (phase v) ^ k.2 = Complex.exp (X k) := by
    rw [phase_zpow, phase_zpow, ← phase_add]
    rfl
  have hneg (k : ℤ × ℤ) : q (-k) = q k := by
    simp [q, radiusSq]
  have hxneg (k : ℤ × ℤ) : X (-k) = -X k := by
    simp only [X, θ, Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_neg]
    ring
  have hzero : ∑ k ∈ latticeDisk t, X k / (q k : ℂ) = 0 := by
    let f (k : ℤ × ℤ) := X k / (q k : ℂ)
    have hmem (k : ℤ × ℤ) (hk : k ∈ latticeDisk t) : -k ∈ latticeDisk t := by
      rw [mem_latticeDisk ht'] at hk ⊢
      refine ⟨neg_ne_zero.mpr hk.1, ?_⟩
      change q (-k) ≤ t ^ 2
      rw [hneg]
      exact hk.2
    have hsum : (∑ k ∈ latticeDisk t, f k) = ∑ k ∈ latticeDisk t, -f k := by
      refine Finset.sum_nbij' Neg.neg Neg.neg hmem hmem (by simp) (by simp) ?_
      intro k _
      simp [f, hneg, hxneg, neg_div]
    rw [Finset.sum_neg_distrib] at hsum
    change (∑ k ∈ latticeDisk t, f k) = 0
    linear_combination hsum / 2
  have hrepr : diskSum (phase u) (phase v) t - (diskMass t : ℂ) =
      ∑ k ∈ latticeDisk t, (Complex.exp (X k) - 1 - X k) / (q k : ℂ) := by
    symm
    simp only [sub_div, Finset.sum_sub_distrib, hzero, sub_zero]
    simp only [diskSum, diskMass, hphase, Complex.ofReal_sum, Complex.ofReal_inv, one_div, q]
  have hremainder (k : ℤ × ℤ) (hk : k ∈ latticeDisk t) :
      ‖(Complex.exp (X k) - 1 - X k) / (q k : ℂ)‖ ≤ (twoPi * d) ^ 2 := by
    obtain ⟨hne, hq⟩ := (mem_latticeDisk ht').mp hk
    have hqpos : 0 < q k := radiusSq_pos hne
    have hxy : ((k.1 : ℝ) * u + (k.2 : ℝ) * v) ^ 2 ≤ d ^ 2 * q k := by
      rw [hsq]
      unfold q radiusSq
      nlinarith [sq_nonneg ((k.1 : ℝ) * v - (k.2 : ℝ) * u)]
    have hX : ‖X k‖ ^ 2 ≤ (twoPi * d) ^ 2 * q k := by
      have hn : ‖X k‖ = |θ k| := by
        simp only [X, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [hn, sq_abs]
      dsimp only [θ]
      calc
        _ = twoPi ^ 2 * ((k.1 : ℝ) * u + (k.2 : ℝ) * v) ^ 2 := mul_pow ..
        _ ≤ twoPi ^ 2 * (d ^ 2 * q k) := mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
        _ = _ := by ring
    have hX' : ‖X k‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      calc
        _ ≤ (twoPi * d) ^ 2 * q k := hX
        _ ≤ (twoPi * d) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
        _ = (twoPi * d * t) ^ 2 := (mul_pow ..).symm
        _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hs 2
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hqpos]
    exact (div_le_iff₀ hqpos).mpr ((Complex.norm_exp_sub_one_sub_id_le hX').trans hX)
  rw [hrepr]
  calc
    _ ≤ ∑ k ∈ latticeDisk t, ‖(Complex.exp (X k) - 1 - X k) / (q k : ℂ)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _k ∈ latticeDisk t, (twoPi * d) ^ 2 := Finset.sum_le_sum hremainder
    _ ≤ (4 * t) ^ 2 * (twoPi * d) ^ 2 := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using
        mul_le_mul_of_nonneg_right (disk_card t ht) (sq_nonneg (twoPi * d))
    _ = 16 * (twoPi * d * t) ^ 2 := by ring
    _ ≤ 16 := by
      have h : (twoPi * d * t) ^ 2 ≤ (1 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hs 2
      rw [one_pow] at h
      linarith only [h]

private noncomputable def boxMass (n : ℕ) : ℝ :=
  ∑ k ∈ latticeBox n, (radiusSq k.1 k.2)⁻¹

private theorem box_shell (n : ℕ) :
    boxMass (n + 1) - boxMass n =
      8 * (∑ i ∈ Finset.range (n + 1), (((n + 1 : ℕ) : ℝ) ^ 2 + (i : ℝ) ^ 2)⁻¹) -
        2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  let h := (n : ℤ) + 1
  let I₀ := Finset.Icc (-(n : ℤ)) n
  let I₁ := Finset.Icc (-h) h
  let f (i j : ℤ) := (radiusSq i j)⁻¹
  have hf₁ (i j : ℤ) : f (-i) j = f i j := by simp [f, radiusSq]
  have hf₂ (i j : ℤ) : f i (-j) = f i j := by simp [f, radiusSq]
  have hfs (i j : ℤ) : f i j = f j i := by simp [f, radiusSq, add_comm]
  have hstep (g : ℤ → ℝ) :
      ∑ i ∈ I₁, g i = g h + g (-h) + ∑ i ∈ I₀, g i :=
    Finset.sum_Icc_succ_eq_add_endpoints g
  have hb (m : ℕ) :
      boxMass m = ∑ i ∈ Finset.Icc (-(m : ℤ)) m, ∑ j ∈ Finset.Icc (-(m : ℤ)) m, f i j := by
    rw [boxMass, latticeBox, Finset.product_eq_sprod, Finset.sum_product]
  have hi (i : ℤ) : ∑ j ∈ I₁, f i j = f h i + f h i + ∑ j ∈ I₀, f i j := by
    rw [hstep (f i), hf₂, hfs i h]
  have hs : boxMass (n + 1) - boxMass n = 4 * (∑ i ∈ I₀, f h i) + 4 * f h h := by
    rw [hb, hb, Nat.cast_succ]
    change (∑ i ∈ I₁, ∑ j ∈ I₁, f i j) - (∑ i ∈ I₀, ∑ j ∈ I₀, f i j) = _
    rw [hstep (fun i => ∑ j ∈ I₁, f i j)]
    simp only [hf₁]
    rw [hstep (f h), hf₂]
    have hm : (∑ i ∈ I₀, ∑ j ∈ I₁, f i j) =
        (∑ i ∈ I₀, f h i) + (∑ i ∈ I₀, f h i) + ∑ i ∈ I₀, ∑ j ∈ I₀, f i j := by
      simp only [hi, Finset.sum_add_distrib]
    rw [hm]
    ring
  have he : (∑ i ∈ I₀, f h i) = 2 * (∑ i ∈ Finset.range (n + 1), f h i) - f h 0 := by
    dsimp only [I₀]
    rw [Finset.sum_Icc_of_even_eq_range (hf₂ h), two_nsmul]
    ring
  have h0 : f h 0 = (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by simp [f, radiusSq, h]
  have hc : f h h = f h 0 / 2 := by
    simp only [f, radiusSq, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [← two_mul, mul_inv_rev, div_eq_mul_inv]
  have hr (i : ℕ) : f h i = ((((n + 1 : ℕ) : ℝ) ^ 2) + (i : ℝ) ^ 2)⁻¹ := by
    simp [f, radiusSq, h]
  rw [hs, he, hc, h0]
  simp_rw [hr]
  ring

private theorem box_shell_error (n : ℕ) :
    |boxMass (n + 1) - boxMass n - twoPi / ((n + 1 : ℕ) : ℝ)| ≤
      8 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
  let m := n + 1
  let v : ℝ := m
  have hv : 0 < v := by dsimp [v, m]; positivity
  let f (x : ℝ) := (1 + (x / v) ^ 2)⁻¹
  have hanti : AntitoneOn f (Set.Icc (0 : ℝ) (m : ℝ)) := by
    intro x hx y _ hxy
    apply inv_anti₀ (by positivity)
    exact add_le_add le_rfl
      (pow_le_pow_left₀ (div_nonneg hx.1 hv.le) (div_le_div_of_nonneg_right hxy hv.le) 2)
  have hi : (∫ x in (0 : ℝ)..v, f x) = v * Real.pi / 4 := by
    change (∫ x in (0 : ℝ)..v, (fun y : ℝ => (1 + y ^ 2)⁻¹) (x / v)) = _
    rw [intervalIntegral.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) hv.ne']
    simp [hv.ne', Real.arctan_one, smul_eq_mul]
    <;> ring
  have hzero : ((0 : ℕ) : ℝ) = (0 : ℝ) := Nat.cast_zero
  have hanti' : AntitoneOn f (Set.Icc ((0 : ℕ) : ℝ) (m : ℝ)) := hzero ▸ hanti
  let S := ∑ i ∈ Finset.range m, f i
  have hl : v * Real.pi / 4 ≤ S := by
    rw [← hi]
    have h := AntitoneOn.integral_le_sum_Ico (a := 0) (b := m) (Nat.zero_le m) hanti'
    rwa [Nat.Ico_zero_eq_range, hzero] at h
  have hu : (∑ i ∈ Finset.range m, f ((i + 1 : ℕ) : ℝ)) ≤ v * Real.pi / 4 := by
    rw [← hi]
    have h := AntitoneOn.sum_le_integral_Ico (a := 0) (b := m) (Nat.zero_le m) hanti'
    rwa [Nat.Ico_zero_eq_range, hzero] at h
  have hshift : S + f v = (∑ i ∈ Finset.range m, f ((i + 1 : ℕ) : ℝ)) + f 0 := by
    have h₁ := Finset.sum_range_succ (fun i : ℕ => f (i : ℝ)) m
    have h₂ := Finset.sum_range_succ' (fun i : ℕ => f (i : ℝ)) m
    have hh := h₁.symm.trans h₂
    rwa [hzero] at hh
  have hu' : S ≤ v * Real.pi / 4 + 1 := by
    have h0 : f 0 = 1 := by simp [f]
    have hnonneg : 0 ≤ f v := by positivity
    linarith only [hu, hshift, h0, hnonneg]
  have hscale (x : ℝ) : (v ^ 2 + x ^ 2)⁻¹ = f x / v ^ 2 := by
    have hd : (1 + (x / v) ^ 2) * v ^ 2 = v ^ 2 + x ^ 2 := by
      rw [div_pow]
      field_simp [hv.ne']
      <;> ring
    rw [← hd, mul_inv_rev, div_eq_mul_inv, mul_comm]
    rfl
  change |boxMass (n + 1) - boxMass n - twoPi / v| ≤ 8 / v ^ 2
  rw [box_shell]
  change |8 * (∑ i ∈ Finset.range m, (v ^ 2 + (i : ℝ) ^ 2)⁻¹) -
    2 / v ^ 2 - twoPi / v| ≤ 8 / v ^ 2
  simp_rw [hscale]
  rw [← Finset.sum_div]
  change |8 * (S / v ^ 2) - 2 / v ^ 2 - twoPi / v| ≤ 8 / v ^ 2
  have hp : 0 ≤ v ^ 2 := sq_nonneg v
  have hc : 8 * (v * Real.pi / 4 / v ^ 2) = twoPi / v := by
    unfold twoPi
    field_simp [hv.ne']
    <;> ring
  have l := div_le_div_of_nonneg_right hl hp
  have u := div_le_div_of_nonneg_right hu' hp
  rw [add_div] at u
  have hh : 0 ≤ 1 / v ^ 2 := by positivity
  apply abs_le.mpr
  constructor <;> simp only [div_eq_mul_inv] at l u hc hh ⊢ <;> linarith only [l, u, hc, hh]

private theorem box_log_bound : ∃ B : ℝ, ∀ n : ℕ, 0 < n →
    |boxMass n - twoPi * Real.log n| ≤ B := by
  let e (j : ℕ) := 8 / ((j + 1 : ℕ) : ℝ) ^ 2
  have he : Summable e := by
    have hs := (summable_nat_add_iff (f := fun j : ℕ => ((j : ℝ) ^ 2)⁻¹) 1).mpr
      ((Real.summable_nat_pow_inv (p := 2)).mpr (by omega))
    simpa only [e, div_eq_mul_inv] using hs.mul_left (8 : ℝ)
  let B := ∑' j : ℕ, e j
  refine ⟨B + twoPi, fun n hn => ?_⟩
  let E (j : ℕ) := boxMass (j + 1) - boxMass j - twoPi / ((j + 1 : ℕ) : ℝ)
  have htel (m : ℕ) : boxMass m - twoPi * (harmonic m : ℝ) = ∑ j ∈ Finset.range m, E j := by
    induction m with
    | zero =>
      simp [boxMass, latticeBox, Finset.product_eq_sprod, radiusSq]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      simp only [E, div_eq_mul_inv]
      ring
  have hB : |boxMass n - twoPi * (harmonic n : ℝ)| ≤ B := by
    rw [htel]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ => box_shell_error j).trans
        (he.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)))
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.log n ≤ (harmonic n : ℝ) :=
    (Real.log_le_log hpos (by exact_mod_cast Nat.le_succ n)).trans (log_add_one_le_harmonic n)
  have hu := harmonic_le_one_add_log n
  have hp := twoPi_pos
  calc
    _ = |(boxMass n - twoPi * (harmonic n : ℝ)) + twoPi * ((harmonic n : ℝ) - Real.log n)| := by
      congr 1
      ring
    _ ≤ |boxMass n - twoPi * (harmonic n : ℝ)| + |twoPi * ((harmonic n : ℝ) - Real.log n)| :=
      abs_add_le _ _
    _ ≤ B + twoPi := by
      rw [abs_mul, abs_of_pos hp, abs_of_nonneg (sub_nonneg.mpr hl)]
      exact add_le_add hB (mul_le_of_le_one_right hp.le (by linarith only [hu]))

private theorem disk_log_bound : ∃ B : ℝ, ∀ a : ℝ, 2 ≤ a →
    |diskMass a - twoPi * Real.log a| ≤ B := by
  obtain ⟨B, hB⟩ := box_log_bound
  refine ⟨B + twoPi * Real.log 4, fun a ha => ?_⟩
  have ha' : 0 < a := by linarith
  let l := ⌊a / 2⌋₊
  let u := ⌊a⌋₊
  have hl : 0 < l := Nat.floor_pos.mpr (by linarith)
  have hu : 0 < u := Nat.floor_pos.mpr (by linarith)
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hla : (l : ℝ) ≤ a / 2 := Nat.floor_le (by positivity)
  have hua : (u : ℝ) ≤ a := Nat.floor_le ha'.le
  have ha4 : a ≤ 4 * (l : ℝ) := by linarith [Nat.lt_floor_add_one (a / 2)]
  have hlow : latticeBox l ⊆ insert 0 (latticeDisk a) := by
    intro k hk
    by_cases h : k = 0
    · simp [h]
    apply Finset.mem_insert_of_mem
    refine (mem_latticeDisk ha'.le).mpr ⟨h, ?_⟩
    rw [mem_latticeBox] at hk
    have hcoord (j : ℤ) (hj : -(l : ℤ) ≤ j ∧ j ≤ l) : (j : ℝ) ^ 2 ≤ (l : ℝ) ^ 2 := by
      have hh : |(j : ℝ)| ≤ (l : ℝ) :=
        abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
      apply sq_le_sq.mpr
      simpa only [abs_of_nonneg (Nat.cast_nonneg l : (0 : ℝ) ≤ l)] using hh
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * (l : ℝ))
      (show 2 * (l : ℝ) ≤ a by linarith only [hla]) 2
    unfold radiusSq
    nlinarith only [hcoord k.1 hk.1, hcoord k.2 hk.2, hsq, sq_nonneg (l : ℝ)]
  have hupp : insert 0 (latticeDisk a) ⊆ latticeBox u := by
    intro k hk
    have hq : radiusSq k.1 k.2 ≤ a ^ 2 := by
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa [radiusSq] using sq_nonneg a
      · exact ((mem_latticeDisk ha'.le).mp hk).2
    obtain ⟨h1, h2⟩ := coord_bound ha'.le hq
    have hcoord (j : ℤ) (hj : |(j : ℝ)| ≤ a) : -(u : ℤ) ≤ j ∧ j ≤ u := by
      rw [show (u : ℤ) = ⌊a⌋ from Int.natCast_floor_eq_floor ha'.le]
      have hneg : ((-j : ℤ) : ℝ) ≤ a := by
        rw [Int.cast_neg]
        linarith only [(abs_le.mp hj).1]
      exact ⟨by have h := Int.le_floor.mpr hneg; omega, Int.le_floor.mpr (abs_le.mp hj).2⟩
    exact mem_latticeBox.mpr ⟨hcoord k.1 h1, hcoord k.2 h2⟩
  have hmass : (∑ k ∈ insert 0 (latticeDisk a), (radiusSq k.1 k.2)⁻¹) = diskMass a := by
    rw [Finset.sum_insert (by simp [mem_latticeDisk ha'.le]), diskMass]
    simp [radiusSq]
  have hwl : boxMass l ≤ diskMass a := by
    rw [← hmass, boxMass]
    exact Finset.sum_le_sum_of_subset_of_nonneg hlow (by intro k _ _; unfold radiusSq; positivity)
  have hwu : diskMass a ≤ boxMass u := by
    rw [← hmass, boxMass]
    exact Finset.sum_le_sum_of_subset_of_nonneg hupp (by intro k _ _; unfold radiusSq; positivity)
  have hlogl : Real.log a ≤ Real.log 4 + Real.log l := by
    have hpos : (0 : ℝ) < l := by linarith
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hpos.ne']
    exact Real.log_le_log ha' ha4
  have hp := twoPi_pos
  have hll := mul_le_mul_of_nonneg_left hlogl hp.le
  have huu := mul_le_mul_of_nonneg_left (Real.log_le_log hu' hua) hp.le
  have hn : 0 ≤ twoPi * Real.log 4 := mul_nonneg hp.le (Real.log_nonneg (by norm_num))
  rw [mul_add] at hll
  apply abs_le.mpr
  constructor
  · linarith only [hwl, (abs_le.mp (hB l hl)).1, hll]
  · linarith only [hwu, (abs_le.mp (hB u hu)).2, huu, hn]

theorem OMA.solution : type_of% @OMA.S_mo_388852.main := by
  obtain ⟨B, hB⟩ := disk_log_bound
  have hp := twoPi_pos
  refine ⟨min (1 / 2) (1 / (2 * twoPi)), lt_min (by norm_num) (by positivity),
    (32 * twoPi + 16 + B + twoPi * |Real.log twoPi|) / twoPi ^ 2, ?_⟩
  intro x _ y _ d hd hd'
  have hd0 : 0 < d := hd
  have hd1 : d < 1 / 2 := hd'.trans_le (min_le_left _ _)
  have hd2 : d < 1 / (2 * twoPi) := hd'.trans_le (min_le_right _ _)
  obtain ⟨j, hj⟩ := short_translate x y hd1
  let z := x - y + latticeVector j
  let u := z 0
  let v := z 1
  obtain ⟨hj, hu, hv⟩ : d = ‖z‖ ∧ |u| < 1 / 2 ∧ |v| < 1 / 2 := hj
  have hsq : d ^ 2 = u ^ 2 + v ^ 2 := by rw [hj, plane_norm_sq]
  obtain ⟨g, hg, htail⟩ := disk_limit (phase u) (phase v) (32 / d)
    (fun a b ha hab => disk_tail u v d a b hd0 hsq hu.le hv.le ha hab)
  let a := (twoPi * d)⁻¹
  have ha : 2 ≤ a := by
    change 2 ≤ (twoPi * d)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (mul_pos hp hd0)]
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * twoPi)).mp hd2
    nlinarith only [h]
  have hscale : twoPi * d * a = 1 := mul_inv_cancel₀ (ne_of_gt (mul_pos hp hd0))
  have huniform : (32 / d) / a = 32 * twoPi := by
    dsimp only [a]
    rw [div_inv_eq_mul]
    field_simp
  refine ⟨-g / (↑(twoPi ^ 2) : ℂ), ?_, ?_⟩
  · have hR : Tendsto (fun R : ℝ => R / twoPi) atTop atTop :=
      (tendsto_div_const_atTop_of_pos hp).mpr tendsto_id
    have h := ((hg.comp hR).neg).div_const
      (↑(twoPi ^ 2) : ℂ)
    apply h.congr'
    exact (eventually_ge_atTop (0 : ℝ)).mono fun R hR => (green_from_disk x y j R hR).symm
  · change ‖-g / (↑(twoPi ^ 2) : ℂ) - (↑((1 / twoPi) * Real.log d) : ℂ)‖ ≤ _
    have hsum : ‖g - (↑(twoPi * Real.log a) : ℂ)‖ ≤ 32 * twoPi + 16 + B := by
      calc
        _ ≤ ‖g - diskSum (phase u) (phase v) a‖ +
              ‖diskSum (phase u) (phase v) a - (diskMass a : ℂ)‖ +
                ‖(diskMass a : ℂ) - (↑(twoPi * Real.log a) : ℂ)‖ := by
          exact (norm_sub_le_norm_sub_add_norm_sub g (diskMass a : ℂ) _).trans
            (add_le_add (norm_sub_le_norm_sub_add_norm_sub g
              (diskSum (phase u) (phase v) a) (diskMass a : ℂ)) le_rfl)
        _ ≤ _ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have ht := htail a ha
          rw [huniform] at ht
          exact add_le_add (add_le_add ht (disk_low u v d a hd0 ha hsq hscale.le)) (hB a ha)
    have hlog : Real.log a = -Real.log twoPi - Real.log d := by
      dsimp only [a]
      rw [Real.log_inv, Real.log_mul hp.ne' hd0.ne']
      ring
    have he : -g / (↑(twoPi ^ 2) : ℂ) - (↑((1 / twoPi) * Real.log d) : ℂ) =
        -(g - (↑(twoPi * Real.log a) : ℂ) - (↑(twoPi * Real.log twoPi) : ℂ)) /
          (↑(twoPi ^ 2) : ℂ) := by
      rw [hlog]
      push_cast
      have hn : (twoPi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
      ring
    rw [he, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg twoPi)]
    apply div_le_div_of_nonneg_right _ (sq_nonneg twoPi)
    refine (norm_sub_le _ _).trans (add_le_add hsum ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
