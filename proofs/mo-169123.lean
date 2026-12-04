import OMAStatements.S_mo_169123

/-
Crux: For every m d : ℕ, edges : Finset (Fin 4 × Fin m), and u v : Fin 4,
if m < 4, IsExpander edges d 2 (1 / 10), and u ≠ v, then
Disjoint (neighbors edges {u}) (neighbors edges {v}).
-/

open OMA.S_mo_169123

private theorem disjoint_neighbors_of_expansion
    {m d : ℕ} {edges : Finset (Fin 4 × Fin m)} (hm : m < 4)
    (hexp : IsExpander edges d 2 (1 / 10)) {u v : Fin 4} (huv : u ≠ v) :
    Disjoint (neighbors edges {u}) (neighbors edges {v}) := by
  obtain ⟨hregular, hexpand⟩ := hexp
  have hdm : d ≤ m := by
    simpa only [hregular u, Fintype.card_fin] using
      Finset.card_le_univ (neighbors edges {u})
  have hd : d ≤ 3 := by omega
  apply Finset.disjoint_left.mpr
  intro x hxu hxv
  have hunion : neighbors edges ({u, v} : Finset (Fin 4)) =
      neighbors edges {u} ∪ neighbors edges {v} := by
    ext y
    simp [neighbors]
  have hcard : (neighbors edges ({u, v} : Finset (Fin 4))).card + 1 ≤ 2 * d := by
    have hinter : 0 < (neighbors edges {u} ∩ neighbors edges {v}).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨hxu, hxv⟩⟩
    have hsum := Finset.card_union_add_card_inter (neighbors edges {u}) (neighbors edges {v})
    rw [← hunion, hregular u, hregular v] at hsum
    omega
  have hpair : ({u, v} : Finset (Fin 4)).card = 2 := by simp [huv]
  have h := hexpand ({u, v} : Finset (Fin 4)) (by simp) (by simp [hpair])
  have hdreal : (d : ℝ) ≤ 3 := by exact_mod_cast hd
  have hcardreal :
      ((neighbors edges ({u, v} : Finset (Fin 4))).card : ℝ) + 1 ≤ 2 * (d : ℝ) := by
    exact_mod_cast hcard
  norm_num [hpair] at h
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_169123.main) := by
  intro h
  obtain ⟨_, _, _, _, hexists⟩ := h
  obtain ⟨m, d, edges, hm, hexp, _, _⟩ :=
    hexists 4 2 (1 / 10) (by decide) (by decide) (by norm_num)
  have hd : 0 < d := by
    by_contra! hd
    have hd₀ : d = 0 := by omega
    have h := hexp.2 ({(0 : Fin 4)} : Finset (Fin 4)) (by simp) (by simp)
    rw [hexp.1 0, hd₀] at h
    norm_num at h
  have hnonempty (u : Fin 4) : (neighbors edges {u}).Nonempty := by
    apply Finset.card_pos.mp
    rwa [hexp.1 u]
  choose f hf using hnonempty
  have hinj : Function.Injective f := by
    intro u v heq
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_neighbors_of_expansion hm hexp hne)
      (hf u) (heq ▸ hf v)
  have hsize : 4 ≤ m := by simpa using Fintype.card_le_of_injective f hinj
  omega
