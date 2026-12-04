import OMAStatements.S_mo_439519

/-
Crux: For every m n d : ℕ, every centers : Fin n ↪ EuclideanSpace ℝ (Fin d),
and every left right : Fin m ↪ Fin n with ∀ a b : Fin m, left a ≠ right b,
suppose that for every a b : Fin m there exists y : EuclideanSpace ℝ (Fin d)
with dist y (centers (left a)) ≤ 1 and dist y (centers (right b)) ≤ 1.
Suppose further that for every a b : Fin m, y : EuclideanSpace ℝ (Fin d),
and i : Fin n, if dist y (centers (left a)) ≤ 1,
dist y (centers (right b)) ≤ 1, and dist y (centers i) ≤ 1,
then i = left a or i = right b. Then m * m ≤ cechBetti centers 1 + n.
-/

open OMA.S_mo_439519
open scoped InnerProductSpace

private theorem cross_edge_bound {m n d : ℕ}
    (centers : Fin n ↪ EuclideanSpace ℝ (Fin d))
    (left right : Fin m ↪ Fin n)
    (hne : ∀ a b, left a ≠ right b)
    (hpairs : ∀ a b, ∃ y : EuclideanSpace ℝ (Fin d),
      dist y (centers (left a)) ≤ 1 ∧ dist y (centers (right b)) ≤ 1)
    (honly : ∀ a b (y : EuclideanSpace ℝ (Fin d)) (i : Fin n),
      dist y (centers (left a)) ≤ 1 → dist y (centers (right b)) ≤ 1 →
      dist y (centers i) ≤ 1 → i = left a ∨ i = right b) :
    m * m ≤ cechBetti centers 1 + n := by
  classical
  letI := Fintype.ofFinite (CechSimplex centers 0)
  letI := Fintype.ofFinite (CechSimplex centers 1)
  letI := Fintype.ofFinite (CechSimplex centers 2)
  let edge : Fin m × Fin m ↪ CechSimplex centers 1 :=
    { toFun := fun p => ⟨{left p.1, right p.2}, by
        refine ⟨?_, ?_⟩
        · rw [Finset.card_insert_of_notMem, Finset.card_singleton]
          simpa using hne p.1 p.2
        · obtain ⟨y, hl, hr⟩ := hpairs p.1 p.2
          refine ⟨y, ?_⟩
          intro i hi
          rcases Finset.mem_insert.mp hi with h | h
          · simpa only [h] using hl
          · simpa only [Finset.mem_singleton.mp h] using hr⟩
      inj' := by
        intro p q he
        have he' : ({left p.1, right p.2} : Finset (Fin n)) = {left q.1, right q.2} :=
          congrArg Subtype.val he
        have hl : left p.1 ∈ ({left q.1, right q.2} : Finset (Fin n)) := by
          rw [← he']; simp
        have hr : right p.2 ∈ ({left q.1, right q.2} : Finset (Fin n)) := by
          rw [← he']; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl hr
        exact Prod.ext (left.injective (hl.resolve_right (hne _ _)))
          (right.injective (hr.resolve_left (Ne.symm (hne _ _)))) }
  let cross : Finset (CechSimplex centers 1) := Finset.univ.map edge
  have hcard : cross.card = m * m := by simp [cross]
  have hcross_zero (e : CechSimplex centers 1) (he : e ∈ cross)
      (t : CechSimplex centers 2) : cechBoundary centers 1 e t = 0 := by
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp he
    change (∑ i ∈ t.val, if t.val.erase i = ({left p.1, right p.2} : Finset (Fin n))
      then (-1 : ℚ) ^ (t.val.filter (· < i)).card else 0) = 0
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro hf
    obtain ⟨y, hy⟩ := t.property.2
    have hs : ({left p.1, right p.2} : Finset (Fin n)) ⊆ t.val := by
      rw [← hf]; exact Finset.erase_subset _ _
    have hl := hy (left p.1) (hs (by simp))
    have hr := hy (right p.2) (hs (by simp))
    have hsub : t.val ⊆ ({left p.1, right p.2} : Finset (Fin n)) := by
      intro v hv
      simpa only [Finset.mem_insert, Finset.mem_singleton] using honly p.1 p.2 y v hl hr (hy v hv)
    have hc := Finset.card_le_card hsub
    rw [t.property.1, Finset.card_insert_of_notMem, Finset.card_singleton] at hc
    · omega
    · simpa using hne p.1 p.2
  have hupper : cechBoundaryRank centers 1 ≤ (Finset.univ \ cross).card := by
    unfold cechBoundaryRank
    apply Matrix.rank_le_card_of_support_subset
    intro e he
    change e ∈ Finset.univ \ cross
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hex
    apply he
    funext t
    exact hcross_zero e hex t
  let vertex : Fin n → CechSimplex centers 0 := fun i => ⟨{i}, by
    refine ⟨by simp, centers i, ?_⟩
    intro v hv
    simp only [Finset.mem_singleton] at hv
    subst v
    simp⟩
  have hv : Function.Surjective vertex := by
    intro v
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp v.property.1
    exact ⟨i, Subtype.ext hi.symm⟩
  have hlower : cechBoundaryRank centers 0 ≤ n := by
    unfold cechBoundaryRank
    exact (Matrix.rank_le_card_height _).trans (by
      simpa using Fintype.card_le_of_surjective vertex hv)
  have hcount := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ cross)
  rw [hcard, Finset.card_univ, ← Nat.card_eq_fintype_card] at hcount
  change m * m ≤ (Nat.card (CechSimplex centers 1) - cechBoundaryRank centers 0 -
    cechBoundaryRank centers 1) + n
  omega

private theorem eq_of_mem_tangent_ball {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b x : E}
    (ha : ‖a‖ ^ 2 = 2) (hb : ‖b‖ ^ 2 = 2) (hx : ‖x‖ ^ 2 = 2)
    (hab : ⟪a, b⟫_ℝ = 0) (hbx : ⟪b, x⟫_ℝ = 0)
    (h : dist (midpoint ℝ a b) x ≤ 1) : x = a := by
  have hmid : ‖midpoint ℝ a b‖ ^ 2 = 1 := by
    rw [midpoint_eq_smul_add, norm_smul, mul_pow, norm_add_sq_real, ha, hb, hab]
    norm_num [invOf_eq_inv, Real.norm_eq_abs]
  have hinner : ⟪midpoint ℝ a b, x⟫_ℝ = (1 / 2) * ⟪a, x⟫_ℝ := by
    rw [midpoint_eq_smul_add, real_inner_smul_left, inner_add_left, hbx, add_zero,
      invOf_eq_inv, one_div]
  have hdist : dist (midpoint ℝ a b) x ^ 2 = 1 + dist a x ^ 2 / 2 := by
    simp only [dist_eq_norm, norm_sub_sq_real, hmid, hinner, ha, hx]
    ring
  have hle := pow_le_pow_left₀ dist_nonneg h 2
  have hzero : dist a x ^ 2 = 0 := by nlinarith [sq_nonneg (dist a x)]
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp hzero)).symm

private theorem orthogonal_configuration (m : ℕ) :
    ∃ centers : Fin (m + m) ↪ EuclideanSpace ℝ (Fin 4),
      (∀ a b : Fin m, ∃ y : EuclideanSpace ℝ (Fin 4),
        dist y (centers (Fin.castAdd m a)) ≤ 1 ∧ dist y (centers (Fin.natAdd m b)) ≤ 1) ∧
      (∀ (a b : Fin m) (y : EuclideanSpace ℝ (Fin 4)) (i : Fin (m + m)),
        dist y (centers (Fin.castAdd m a)) ≤ 1 → dist y (centers (Fin.natAdd m b)) ≤ 1 →
        dist y (centers i) ≤ 1 → i = Fin.castAdd m a ∨ i = Fin.natAdd m b) := by
  let t (i : Fin m) : ℝ := (i.val : ℝ) / ((m : ℝ) + 1)
  have htinj : Function.Injective t := by
    intro i j h
    have hd : (m : ℝ) + 1 ≠ 0 := by positivity
    have ht : (i.val : ℝ) = j.val := (div_left_inj' hd).mp h
    exact Fin.ext (by exact_mod_cast ht)
  have ht_nonneg (i : Fin m) : 0 ≤ t i := by dsimp [t]; positivity
  have ht_le (i : Fin m) : t i ≤ 1 := by
    have hi : (i.val : ℝ) ≤ m := by exact_mod_cast i.isLt.le
    exact (div_le_one₀ (by positivity)).2 (by linarith)
  let r (i : Fin m) : ℝ := Real.sqrt (2 - t i ^ 2)
  have hrad (i : Fin m) : 0 < 2 - t i ^ 2 := by
    linarith [pow_le_pow_left₀ (ht_nonneg i) (ht_le i) 2]
  have hrpos (i : Fin m) : 0 < r i := Real.sqrt_pos.2 (hrad i)
  have hrsq (i : Fin m) : r i ^ 2 = 2 - t i ^ 2 := Real.sq_sqrt (hrad i).le
  let A (i : Fin m) : EuclideanSpace ℝ (Fin 4) := !₂[r i, t i, 0, 0]
  let B (i : Fin m) : EuclideanSpace ℝ (Fin 4) := !₂[0, 0, r i, t i]
  have hAnorm (i : Fin m) : ‖A i‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    change r i ^ 2 + t i ^ 2 + (0 : ℝ) ^ 2 + 0 ^ 2 = 2
    rw [hrsq]
    ring
  have hBnorm (i : Fin m) : ‖B i‖ ^ 2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    change (0 : ℝ) ^ 2 + 0 ^ 2 + r i ^ 2 + t i ^ 2 = 2
    rw [hrsq]
    ring
  have horth (i j : Fin m) : ⟪A i, B j⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_four]
    change ⟪r i, (0 : ℝ)⟫_ℝ + ⟪t i, (0 : ℝ)⟫_ℝ +
      ⟪(0 : ℝ), r j⟫_ℝ + ⟪(0 : ℝ), t j⟫_ℝ = 0
    simp
  let centers : Fin (m + m) ↪ EuclideanSpace ℝ (Fin 4) :=
    ⟨Fin.append A B, Fin.append_injective_iff.2 ⟨
      fun _ _ eq => htinj (congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) eq),
      fun _ _ eq => htinj (congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) eq),
      fun i _ eq => (hrpos i).ne' (congrArg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) eq)⟩⟩
  have hleft (i : Fin m) : centers (Fin.castAdd m i) = A i := Fin.append_left A B i
  have hright (i : Fin m) : centers (Fin.natAdd m i) = B i := Fin.append_right A B i
  have hdist (i j : Fin m) : dist (A i) (B j) = 2 := by
    have hsq : dist (A i) (B j) ^ 2 = 4 := by
      rw [dist_eq_norm, norm_sub_sq_real, hAnorm, hBnorm, horth]
      norm_num
    nlinarith [dist_nonneg (x := A i) (y := B j)]
  refine ⟨centers, ?_, ?_⟩
  · intro a b
    refine ⟨midpoint ℝ (A a) (B b), ?_, ?_⟩
    · rw [hleft, dist_midpoint_left, hdist]
      norm_num [Real.norm_eq_abs]
    · rw [hright, dist_midpoint_right, hdist]
      norm_num [Real.norm_eq_abs]
  · intro a b y i hyL hyR hyi
    rw [hleft] at hyL
    rw [hright] at hyR
    have htri := dist_triangle (A a) y (B b)
    rw [hdist, dist_comm (A a) y] at htri
    have hmid : y = midpoint ℝ (A a) (B b) := by
      apply eq_midpoint_of_dist_eq_half
      · rw [dist_comm (A a) y, hdist]
        linarith
      · rw [hdist]
        linarith
    subst y
    induction i using Fin.addCases with
    | left k =>
      left
      apply centers.injective
      rw [hleft, hleft]
      rw [hleft] at hyi
      exact eq_of_mem_tangent_ball (hAnorm a) (hBnorm b) (hAnorm k) (horth a b)
        ((real_inner_comm (A k) (B b)).trans (horth k b)) hyi
    | right k =>
      right
      apply centers.injective
      rw [hright, hright]
      rw [hright, midpoint_comm] at hyi
      exact eq_of_mem_tangent_ball (hBnorm b) (hAnorm a) (hBnorm k)
        ((real_inner_comm (A a) (B b)).trans (horth a b)) (horth a k) hyi

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439519.main) := by
  intro h
  obtain ⟨c, hc⟩ := h 4 1 (by omega) (by omega)
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * c + 2) 0)
  obtain ⟨centers, hpairs, honly⟩ := orthogonal_configuration m
  let left : Fin m ↪ Fin (m + m) := ⟨Fin.castAdd m, Fin.castAdd_injective m m⟩
  let right : Fin m ↪ Fin (m + m) := ⟨Fin.natAdd m, Fin.natAdd_injective m m⟩
  have hne (a b : Fin m) : left a ≠ right b := by
    intro hEq
    have hh := congrArg Fin.val hEq
    change a.val = m + b.val at hh
    exact (Nat.not_le_of_lt a.isLt) (by omega)
  have hlarge := cross_edge_bound centers left right hne hpairs honly
  have hlarge' : (m : ℝ) * m ≤ (cechBetti centers 1 : ℝ) + ((m + m : ℕ) : ℝ) := by
    exact_mod_cast hlarge
  have hsmall := hc (m + m) centers
  have hmpos : (0 : ℝ) < m := (le_max_right _ _).trans_lt hm
  have hgap : 0 < (m : ℝ) - (2 * c + 2) :=
    sub_pos.mpr ((le_max_left _ _).trans_lt hm)
  have := mul_pos hmpos hgap
  push_cast at hlarge' hsmall
  nlinarith
