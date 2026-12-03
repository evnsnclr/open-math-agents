import OMAStatements.S_oeis_a272719

/- Crux:
   ∀ p : Fin (18 + 1) → OMA.S_oeis_a272719.GridPoint 8,
     OMA.S_oeis_a272719.Nontouching p →
     ¬ StrictMono (fun i : Fin 18 =>
       OMA.S_oeis_a272719.lengthSq (p i.castSucc) (p i.succ)).
   A descending search on the 8 × 8 grid checks this using integer orientation
   tests, with at most one common endpoint for consecutive edges. Reflection
   at a diagonal endpoint also orders the coordinates of the preceding point. -/

namespace OMA.A272719

open S_oeis_a272719

private abbrev P := GridPoint 8
private abbrev R := ℝ × ℝ

private def x (p : P) : ℤ := p.1.val
private def y (p : P) : ℤ := p.2.val

private def det (a b c : P) : ℤ :=
  (x b - x a) * (y c - y a) - (y b - y a) * (x c - x a)

private def orient (a b c : R) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

private theorem orient_coord (a b c : P) :
    orient (coordinates a) (coordinates b) (coordinates c) = (det a b c : ℝ) := by
  simp [orient, coordinates, det, x, y]

private def blend (a b : R) (t : ℝ) : R :=
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

private theorem in_segment {a b z : R} :
    z ∈ segment ℝ a b ↔ ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ blend a b t = z := by
  rw [segment_eq_image']
  rfl

private theorem orient_blend (a b c d : R) (t : ℝ) :
    orient a b (blend c d t) = (1 - t) * orient a b c + t * orient a b d := by
  simp only [orient, blend]
  ring

private theorem orient_along (a b : R) (t : ℝ) : orient a b (blend a b t) = 0 := by
  simp only [orient, blend]
  ring

private theorem unit_of_product {u v : ℝ} (hv : v ≠ 0) (h : u * (u - v) ≤ 0) :
    0 ≤ u / v ∧ u / v ≤ 1 := by
  have he : (u / v) * (u / v - 1) = (u * (u - v)) / (v * v) := by
    field_simp
  have hp : (u / v) * (u / v - 1) ≤ 0 := by
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg h (mul_self_nonneg v)
  constructor
  · by_contra! hn
    exact (not_lt_of_ge hp) (mul_pos_of_neg_of_neg hn (by linarith))
  · by_contra! hn
    exact (not_lt_of_ge hp) (mul_pos (by linarith) (by linarith))

private theorem between_segment (a b c : R)
    (hdet : orient a b c = 0)
    (hx : (c.1 - a.1) * (c.1 - b.1) ≤ 0)
    (hy : (c.2 - a.2) * (c.2 - b.2) ≤ 0) :
    c ∈ segment ℝ a b := by
  rw [in_segment]
  by_cases ex : b.1 = a.1
  · have ec : c.1 = a.1 := by
      rw [ex] at hx
      nlinarith
    by_cases ey : b.2 = a.2
    · have fc : c.2 = a.2 := by
        rw [ey] at hy
        nlinarith
      exact ⟨0, by norm_num, Prod.ext (by simp [blend, ec]) (by simp [blend, fc])⟩
    · have hy' : (c.2 - a.2) * (c.2 - a.2 - (b.2 - a.2)) ≤ 0 := by
        convert hy using 1 <;> ring
      refine ⟨(c.2 - a.2) / (b.2 - a.2), unit_of_product (sub_ne_zero.mpr ey) hy', ?_⟩
      apply Prod.ext
      · simp [blend, ex, ec]
      · dsimp [blend]
        field_simp [sub_ne_zero.mpr ey]
        ring
  · have hx' : (c.1 - a.1) * (c.1 - a.1 - (b.1 - a.1)) ≤ 0 := by
      convert hx using 1 <;> ring
    refine ⟨(c.1 - a.1) / (b.1 - a.1), unit_of_product (sub_ne_zero.mpr ex) hx', ?_⟩
    apply Prod.ext
    · dsimp [blend]
      field_simp [sub_ne_zero.mpr ex]
      ring
    · dsimp [blend]
      field_simp [sub_ne_zero.mpr ex]
      unfold orient at hdet
      linear_combination -hdet

private theorem between_first (a b c : R) (hne : b.1 ≠ a.1)
    (hdet : orient a b c = 0) (hlo : min a.1 b.1 ≤ c.1) (hhi : c.1 ≤ max a.1 b.1) :
    c ∈ segment ℝ a b := by
  have hx : (c.1 - a.1) * (c.1 - b.1) ≤ 0 := by
    rcases le_total a.1 b.1 with h | h
    · rw [min_eq_left h] at hlo
      rw [max_eq_right h] at hhi
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (sub_nonpos.mpr hhi)
    · rw [min_eq_right h] at hlo
      rw [max_eq_left h] at hhi
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hhi) (sub_nonneg.mpr hlo)
  have hx' : (c.1 - a.1) * (c.1 - a.1 - (b.1 - a.1)) ≤ 0 := by
    convert hx using 1 <;> ring
  refine in_segment.mpr ⟨(c.1 - a.1) / (b.1 - a.1), unit_of_product (sub_ne_zero.mpr hne) hx', ?_⟩
  apply Prod.ext
  · dsimp [blend]
    field_simp [sub_ne_zero.mpr hne]
    ring
  · dsimp [blend]
    field_simp [sub_ne_zero.mpr hne]
    unfold orient at hdet
    linear_combination -hdet

private theorem overlap_endpoints (a b c d : ℝ)
    (h₁ : min c d ≤ max a b) (h₂ : min a b ≤ max c d) :
    (min a b ≤ c ∧ c ≤ max a b) ∨ (min a b ≤ d ∧ d ≤ max a b) ∨
      (min c d ≤ a ∧ a ≤ max c d) ∨ (min c d ≤ b ∧ b ≤ max c d) := by
  rcases le_total (min a b) (min c d) with h | h
  · rcases le_total c d with hc | hd
    · rw [min_eq_left hc] at h h₁
      exact Or.inl ⟨h, h₁⟩
    · rw [min_eq_right hd] at h h₁
      exact Or.inr (Or.inl ⟨h, h₁⟩)
  · rcases le_total a b with ha | hb
    · rw [min_eq_left ha] at h h₂
      exact Or.inr (Or.inr (Or.inl ⟨h, h₂⟩))
    · rw [min_eq_right hb] at h h₂
      exact Or.inr (Or.inr (Or.inr ⟨h, h₂⟩))

private theorem collinear_first (a b c d : R)
    (hne : b.1 ≠ a.1 ∨ d.1 ≠ c.1)
    (hx₁ : min c.1 d.1 ≤ max a.1 b.1) (hx₂ : min a.1 b.1 ≤ max c.1 d.1)
    (hu : orient a b c = 0) (hv : orient a b d = 0)
    (hw : orient c d a = 0) (hz : orient c d b = 0) :
    ∃ z, z ∈ segment ℝ a b ∧ z ∈ segment ℝ c d := by
  by_cases hab : b.1 = a.1
  · have hcd : d.1 ≠ c.1 := hne.resolve_left (fun hh => hh hab)
    rw [hab, max_self] at hx₁
    rw [hab, min_self] at hx₂
    exact ⟨a, left_mem_segment ℝ a b, between_first c d a hcd hw hx₁ hx₂⟩
  · by_cases hcd : d.1 = c.1
    · rw [hcd, min_self] at hx₁
      rw [hcd, max_self] at hx₂
      exact ⟨c, between_first a b c hab hu hx₂ hx₁, left_mem_segment ℝ c d⟩
    · rcases overlap_endpoints _ _ _ _ hx₁ hx₂ with h | h | h | h
      · exact ⟨c, between_first a b c hab hu h.1 h.2, left_mem_segment ℝ c d⟩
      · exact ⟨d, between_first a b d hab hv h.1 h.2, right_mem_segment ℝ c d⟩
      · exact ⟨a, left_mem_segment ℝ a b, between_first c d a hcd hw h.1 h.2⟩
      · exact ⟨b, right_mem_segment ℝ a b, between_first c d b hcd hz h.1 h.2⟩

private def transpose (a : R) : R := (a.2, a.1)

private theorem orient_transpose (a b c : R) :
    orient (transpose a) (transpose b) (transpose c) = -orient a b c := by
  unfold orient transpose
  ring

private theorem untranspose_mem {a b z : R}
    (h : z ∈ segment ℝ (transpose a) (transpose b)) : transpose z ∈ segment ℝ a b := by
  obtain ⟨t, ht, he⟩ := in_segment.mp h
  refine in_segment.mpr ⟨t, ht, Prod.ext ?_ ?_⟩
  · exact congrArg Prod.snd he
  · exact congrArg Prod.fst he

private theorem closed_cross (a b c d : R)
    (hx₁ : min c.1 d.1 ≤ max a.1 b.1) (hx₂ : min a.1 b.1 ≤ max c.1 d.1)
    (hy₁ : min c.2 d.2 ≤ max a.2 b.2) (hy₂ : min a.2 b.2 ≤ max c.2 d.2)
    (hab : orient a b c * orient a b d ≤ 0)
    (hcd : orient c d a * orient c d b ≤ 0) :
    ∃ z, z ∈ segment ℝ a b ∧ z ∈ segment ℝ c d := by
  let delta := orient a b d - orient a b c
  have rel : orient c d a - delta = orient c d b := by
    dsimp [delta, orient]
    ring
  by_cases hd : delta = 0
  · have he : orient a b d = orient a b c := sub_eq_zero.mp hd
    have hf : orient c d a = orient c d b := by simpa only [hd, sub_zero] using rel
    rw [he] at hab
    rw [← hf] at hcd
    have hu : orient a b c = 0 := by nlinarith
    have hv : orient a b d = 0 := he.trans hu
    have hw : orient c d a = 0 := by nlinarith
    have hz : orient c d b = 0 := hf.symm.trans hw
    by_cases hx : b.1 ≠ a.1 ∨ d.1 ≠ c.1
    · exact collinear_first a b c d hx hx₁ hx₂ hu hv hw hz
    · by_cases hy : b.2 ≠ a.2 ∨ d.2 ≠ c.2
      · obtain ⟨z, hz₁, hz₂⟩ := collinear_first (transpose a) (transpose b)
          (transpose c) (transpose d) hy hy₁ hy₂
          (by simp [orient_transpose, hu]) (by simp [orient_transpose, hv])
          (by simp [orient_transpose, hw]) (by simp [orient_transpose, hz])
        exact ⟨transpose z, untranspose_mem hz₁, untranspose_mem hz₂⟩
      · push_neg at hx hy
        rw [hx.1, hx.2, min_self, max_self] at hx₁ hx₂
        rw [hy.1, hy.2, min_self, max_self] at hy₁ hy₂
        have hac : a = c := Prod.ext (le_antisymm hx₂ hx₁) (le_antisymm hy₂ hy₁)
        exact ⟨a, left_mem_segment ℝ a b, by rw [hac]; exact left_mem_segment ℝ c d⟩
  · have ht : orient c d a * (orient c d a - delta) ≤ 0 := by
      rw [rel]
      exact hcd
    have hs : -orient a b c * (-orient a b c - delta) ≤ 0 := by
      have he : -orient a b c - delta = -orient a b d := by dsimp [delta]; ring
      rw [he, neg_mul_neg]
      exact hab
    refine ⟨blend a b (orient c d a / delta), in_segment.mpr ⟨_, unit_of_product hd ht, rfl⟩,
      in_segment.mpr ⟨-orient a b c / delta, unit_of_product hd hs, ?_⟩⟩
    apply Prod.ext <;> dsimp only [blend] <;> field_simp [hd] <;> dsimp [delta, orient] <;> ring

private def on (a b c : P) : Bool :=
  det a b c == 0 &&
    decide ((x c - x a) * (x c - x b) ≤ 0) &&
    decide ((y c - y a) * (y c - y b) ≤ 0)

private def inside (a b c : Nat) : Bool :=
  decide (min a b ≤ c) && decide (c ≤ max a b)

private theorem inside_eq (a b c : Nat) :
    inside a b c = decide (((c : ℤ) - a) * ((c : ℤ) - b) ≤ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [inside, Bool.and_eq_true, decide_eq_true_eq, mul_nonpos_iff, min_le_iff, le_max_iff]
  omega

private def onWith (turn : ℤ) (a b c : P) : Bool :=
  turn == 0 && inside a.1.val b.1.val c.1.val && inside a.2.val b.2.val c.2.val

private theorem onWith_det (a b c : P) : onWith (det a b c) a b c = on a b c := by
  apply Bool.eq_iff_iff.mpr
  simp only [onWith, on, inside_eq, x, y, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h, hx⟩, hy⟩
    exact ⟨⟨h, decide_eq_true hx⟩, decide_eq_true hy⟩
  · rintro ⟨⟨h, hx⟩, hy⟩
    exact ⟨⟨h, of_decide_eq_true hx⟩, of_decide_eq_true hy⟩

private def joint (a b c : P) : Bool :=
  let u := det a b c
  !onWith u a b c && !onWith u b c a

private theorem det_rotate (a b c : P) : det a b c = det b c a := by
  unfold det
  ring

private theorem on_mem {a b c : P} (h : on a b c = true) :
    coordinates c ∈ segment ℝ (coordinates a) (coordinates b) := by
  simp only [on, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  apply between_segment
  · rw [orient_coord, h.1.1]
    norm_num
  · change (((x c : ℤ) : ℝ) - (x a : ℤ)) * (((x c : ℤ) : ℝ) - (x b : ℤ)) ≤ 0
    exact_mod_cast h.1.2
  · change (((y c : ℤ) : ℝ) - (y a : ℤ)) * (((y c : ℤ) : ℝ) - (y b : ℤ)) ≤ 0
    exact_mod_cast h.2

private def areaPlus (a b c : P) : Nat :=
  a.1.val * b.2.val + b.1.val * c.2.val + c.1.val * a.2.val

private def areaMinus (a b c : P) : Nat :=
  a.2.val * b.1.val + b.2.val * c.1.val + c.2.val * a.1.val

private theorem det_area (a b c : P) :
    det a b c = (areaPlus a b c : ℤ) - (areaMinus a b c : ℤ) := by
  unfold det x y areaPlus areaMinus
  push_cast
  ring

private def side (a b c : P) : Nat :=
  if Nat.blt (areaPlus a b c) (areaMinus a b c) then 0
  else if areaPlus a b c == areaMinus a b c then 1
  else 2

private theorem side_rule (a b c : P) :
    (side a b c = 0 ↔ det a b c < 0) ∧
      (side a b c = 2 ↔ 0 < det a b c) ∧ side a b c ≤ 2 := by
  have hn : det a b c < 0 ↔ areaPlus a b c < areaMinus a b c := by
    rw [det_area, sub_neg]
    norm_cast
  have hp : 0 < det a b c ↔ areaMinus a b c < areaPlus a b c := by
    rw [det_area, sub_pos]
    norm_cast
  rcases lt_trichotomy (areaPlus a b c) (areaMinus a b c) with h | h | h
  · simp [side, hn, hp, h, not_lt_of_ge h.le]
  · simp [side, hn, hp, h]
  · simp [side, hn, hp, h, h.ne.symm, not_lt_of_ge h.le]

private def sameStrictSide (u v : Nat) : Bool := u == v && u != 1

private theorem sameStrictSide_rule (a b c d : P) :
    sameStrictSide (side a b c) (side a b d) = true ↔ 0 < det a b c * det a b d := by
  simp only [sameStrictSide, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, mul_pos_iff]
  obtain ⟨h₁, h₂, h₃⟩ := side_rule a b c
  obtain ⟨h₄, h₅, h₆⟩ := side_rule a b d
  omega

private def apart (a b c d : Nat) : Bool :=
  Nat.blt (max a b) (min c d) || Nat.blt (max c d) (min a b)

private def clear (a b c d : P) : Bool :=
  apart a.1.val b.1.val c.1.val d.1.val ||
    apart a.2.val b.2.val c.2.val d.2.val ||
    sameStrictSide (side a b c) (side a b d) ||
    sameStrictSide (side c d a) (side c d b)

private theorem clear_of_disjoint {a b c d : P}
    (h : Disjoint (segment ℝ (coordinates a) (coordinates b))
      (segment ℝ (coordinates c) (coordinates d))) : clear a b c d = true := by
  by_contra hn
  simp only [clear, apart, Bool.or_eq_true, Nat.blt_eq, sameStrictSide_rule, not_or, not_lt] at hn
  rcases hn with ⟨⟨⟨⟨hx₁, hx₂⟩, hy₁, hy₂⟩, h₁⟩, h₂⟩
  have ax₁ : min (coordinates c).1 (coordinates d).1 ≤ max (coordinates a).1 (coordinates b).1 := by
    change min (c.1.val : ℝ) d.1.val ≤ max (a.1.val : ℝ) b.1.val
    exact_mod_cast hx₁
  have ax₂ : min (coordinates a).1 (coordinates b).1 ≤ max (coordinates c).1 (coordinates d).1 := by
    change min (a.1.val : ℝ) b.1.val ≤ max (c.1.val : ℝ) d.1.val
    exact_mod_cast hx₂
  have ay₁ : min (coordinates c).2 (coordinates d).2 ≤ max (coordinates a).2 (coordinates b).2 := by
    change min (c.2.val : ℝ) d.2.val ≤ max (a.2.val : ℝ) b.2.val
    exact_mod_cast hy₁
  have ay₂ : min (coordinates a).2 (coordinates b).2 ≤ max (coordinates c).2 (coordinates d).2 := by
    change min (a.2.val : ℝ) b.2.val ≤ max (c.2.val : ℝ) d.2.val
    exact_mod_cast hy₂
  have b₁ : orient (coordinates a) (coordinates b) (coordinates c) *
      orient (coordinates a) (coordinates b) (coordinates d) ≤ 0 := by
    simp only [orient_coord]
    exact_mod_cast h₁
  have b₂ : orient (coordinates c) (coordinates d) (coordinates a) *
      orient (coordinates c) (coordinates d) (coordinates b) ≤ 0 := by
    simp only [orient_coord]
    exact_mod_cast h₂
  obtain ⟨z, hz₁, hz₂⟩ := closed_cross _ _ _ _ ax₁ ax₂ ay₁ ay₂ b₁ b₂
  exact Set.disjoint_left.mp h hz₁ hz₂

private theorem coord_inj : Function.Injective (@coordinates 8) := by
  intro a b h
  apply Prod.ext
  · apply Fin.ext
    have hh := congrArg Prod.fst h
    change (a.1.val : ℝ) = (b.1.val : ℝ) at hh
    exact_mod_cast hh
  · apply Fin.ext
    have hh := congrArg Prod.snd h
    change (a.2.val : ℝ) = (b.2.val : ℝ) at hh
    exact_mod_cast hh

private theorem joint_of_inter {a b c : P} (hab : a ≠ b) (hbc : b ≠ c)
    (h : segment ℝ (coordinates a) (coordinates b) ∩
      segment ℝ (coordinates b) (coordinates c) = {coordinates b}) : joint a b c = true := by
  have hc : on a b c = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    have hz : coordinates c ∈ segment ℝ (coordinates a) (coordinates b) ∩
        segment ℝ (coordinates b) (coordinates c) :=
      ⟨on_mem hc, right_mem_segment ℝ _ _⟩
    rw [h, Set.mem_singleton_iff] at hz
    exact hbc (coord_inj hz.symm)
  have ha : on b c a = false := by
    apply Bool.eq_false_iff.mpr
    intro ha
    have hz : coordinates a ∈ segment ℝ (coordinates a) (coordinates b) ∩
        segment ℝ (coordinates b) (coordinates c) :=
      ⟨left_mem_segment ℝ _ _, on_mem ha⟩
    rw [h, Set.mem_singleton_iff] at hz
    exact hab (coord_inj hz)
  have hr : onWith (det a b c) b c a = on b c a := by
    rw [det_rotate a b c, onWith_det]
  simp only [joint, onWith_det, hr, hc, ha, Bool.not_false, Bool.true_and]

private theorem blend_pos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 0 ≤ t ∧ t ≤ 1) : 0 < (1 - t) * a + t * b := by
  by_cases h : t = 1
  · simpa [h]
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (lt_of_le_of_ne ht.2 h)) ha) (mul_nonneg ht.1 hb.le)

private theorem disjoint_of_side {a b c d : R}
    (h : orient a b c * orient a b d > 0) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨t, ht, rfl⟩ := in_segment.mp hz
  obtain ⟨s, hs, he⟩ := in_segment.mp hz'
  have hzero : orient a b (blend c d s) = 0 := by rw [he, orient_along]
  rw [orient_blend] at hzero
  rcases mul_pos_iff.mp h with hp | hn
  · exact (blend_pos hp.1 hp.2 hs).ne' hzero
  · have hpos := blend_pos (neg_pos.mpr hn.1) (neg_pos.mpr hn.2) hs
    linarith only [hzero, hpos]

private theorem disjoint_of_gap {a b c d : R} (f : R → ℝ)
    (hf : ∀ u v t, f (blend u v t) = (1 - t) * f u + t * f v)
    (h : max (f a) (f b) < min (f c) (f d)) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  obtain ⟨t, ht, rfl⟩ := in_segment.mp hz
  obtain ⟨s, hs, he⟩ := in_segment.mp hz'
  have hfirst : f (blend a b t) ≤ max (f a) (f b) := by
    rw [hf]
    have h₁ := mul_le_mul_of_nonneg_left (le_max_left (f a) (f b)) (sub_nonneg.mpr ht.2)
    have h₂ := mul_le_mul_of_nonneg_left (le_max_right (f a) (f b)) ht.1
    linarith only [h₁, h₂]
  have hsecond : min (f c) (f d) ≤ f (blend c d s) := by
    rw [hf]
    have h₁ := mul_le_mul_of_nonneg_left (min_le_left (f c) (f d)) (sub_nonneg.mpr hs.2)
    have h₂ := mul_le_mul_of_nonneg_left (min_le_right (f c) (f d)) hs.1
    linarith only [h₁, h₂]
  rw [he] at hsecond
  linarith only [h, hfirst, hsecond]

private def separated (a b c d : P) : Prop :=
  0 < det a b c * det a b d ∨ 0 < det c d a * det c d b ∨
  max (x a) (x b) < min (x c) (x d) ∨ max (x c) (x d) < min (x a) (x b) ∨
  max (y a) (y b) < min (y c) (y d) ∨ max (y c) (y d) < min (y a) (y b)

private instance (a b c d : P) : Decidable (separated a b c d) := by
  unfold separated
  infer_instance

private theorem separated_disjoint {a b c d : P}
    (h : separated a b c d) : Disjoint (segment ℝ (coordinates a) (coordinates b))
      (segment ℝ (coordinates c) (coordinates d)) := by
  have hfst (u v : R) (t : ℝ) :
      (blend u v t).1 = (1 - t) * u.1 + t * v.1 := by
    simp only [blend]
    ring
  have hsnd (u v : R) (t : ℝ) :
      (blend u v t).2 = (1 - t) * u.2 + t * v.2 := by
    simp only [blend]
    ring
  rcases h with h | h | h | h | h | h
  · apply disjoint_of_side
    simp only [orient_coord]
    exact_mod_cast h
  · apply Disjoint.symm
    apply disjoint_of_side
    simp only [orient_coord]
    exact_mod_cast h
  · apply disjoint_of_gap Prod.fst hfst
    change max (↑(x a) : ℝ) (↑(x b)) < min (↑(x c)) (↑(x d))
    exact_mod_cast h
  · apply Disjoint.symm
    apply disjoint_of_gap Prod.fst hfst
    change max (↑(x c) : ℝ) (↑(x d)) < min (↑(x a)) (↑(x b))
    exact_mod_cast h
  · apply disjoint_of_gap Prod.snd hsnd
    change max (↑(y a) : ℝ) (↑(y b)) < min (↑(y c)) (↑(y d))
    exact_mod_cast h
  · apply Disjoint.symm
    apply disjoint_of_gap Prod.snd hsnd
    change max (↑(y c) : ℝ) (↑(y d)) < min (↑(y a)) (↑(y b))
    exact_mod_cast h

private theorem inter_vertex {a b c : P} (h : det a b c ≠ 0) :
    segment ℝ (coordinates a) (coordinates b) ∩ segment ℝ (coordinates b) (coordinates c) =
    {coordinates b} := by
  have hr : orient (coordinates a) (coordinates b) (coordinates c) ≠ 0 := by
    rw [orient_coord]
    exact_mod_cast h
  ext z
  constructor
  · rintro ⟨hz, hz'⟩
    obtain ⟨t, ht, rfl⟩ := in_segment.mp hz
    obtain ⟨s, hs, eq⟩ := in_segment.mp hz'
    have hb : orient (coordinates a) (coordinates b) (coordinates b) = 0 := by
      simp only [orient]
      ring
    have hz : orient (coordinates a) (coordinates b) (blend (coordinates b) (coordinates c) s)
        = 0 := by rw [eq, orient_along]
    rw [orient_blend, hb, mul_zero, zero_add] at hz
    have hsz : s = 0 := (mul_eq_zero.mp hz).resolve_right hr
    rw [hsz] at eq
    rw [Set.mem_singleton_iff, ← eq]
    ext <;> simp [blend]
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

private def witnessList : List P :=
  [(7,6), (7,0), (6,0), (7,7), (6,1), (5,0), (6,5), (4,0), (6,6), (3,0),
   (6,7), (2,0), (4,4), (2,1), (5,6), (1,0), (2,2), (0,0), (5,7), (0,1),
   (3,5), (0,2), (4,7), (2,7), (1,4), (1,7), (0,3), (0,7)]

private def witness (i : Fin 28) : P := witnessList.get i

private theorem witness_rule : Nontouching witness ∧
    Function.Injective (fun i : Fin 27 => lengthSq (witness i.castSucc) (witness i.succ)) := by
  have hinj : ∀ i j : Fin 28, witness i = witness j → i = j := by decide +kernel
  have hlen : ∀ i j : Fin 27,
      lengthSq (witness i.castSucc) (witness i.succ) =
      lengthSq (witness j.castSucc) (witness j.succ) → i = j := by decide +kernel
  have hgeom : ∀ i j : Fin 27, i < j →
      if i.val + 1 = j.val then det (witness i.castSucc) (witness i.succ) (witness j.succ) ≠ 0
      else separated (witness i.castSucc) (witness i.succ) (witness j.castSucc) (witness j.succ) := by
    decide +kernel
  refine ⟨⟨fun {i j} => hinj i j, ?_⟩, fun {i j} => hlen i j⟩
  intro i j hij
  have h := hgeom i j hij
  split_ifs at h ⊢ with hstep
  · have hj : i.succ = j.castSucc := Fin.ext hstep
    unfold edge
    rw [← hj]
    exact inter_vertex h
  · exact separated_disjoint h

private theorem at_least_27 : 27 ≤ maxSteps 8 (fun _ => Function.Injective) := by
  apply le_csSup
  · refine ⟨64, ?_⟩
    rintro k ⟨path, hp, -⟩
    have hb := Fintype.card_le_of_injective path hp.1
    have hlt : k < 64 := by simpa [Fintype.card_prod] using hb
    exact hlt.le
  · exact ⟨witness, witness_rule⟩

private def fit (a b : P) : List P → Bool
  | [] => true
  | c :: l => match l with
    | [] => true
    | d :: _ => clear a b c d && fit a b l

private def good (a b : P) : List P → Bool
  | [] => true
  | c :: l => joint a b c && fit a b (c :: l)

private def len (a b : P) : Nat := (lengthSq a b).toNat

private def lengths : List Nat :=
  [0,1,2,4,5,8,9,10,13,16,17,18,20,25,26,29,32,34,36,37,40,41,45,49,50,52,53,58,61,65,72,74,85,98]

private theorem lengths_order (i j : Fin 34) (h : i < j) :
    lengths.get i < lengths.get j := by
  have hs : lengths.Pairwise (· < ·) := by decide +kernel
  exact List.pairwise_iff_getElem.mp hs i.val j.val i.isLt j.isLt h

private theorem len_mem (a b : P) : len a b ∈ lengths := by
  have h : ∀ i j : Fin 8, i.val ^ 2 + j.val ^ 2 ∈ lengths := by decide +kernel
  have hai : (a.1.val : ℤ) - (b.1.val : ℤ) < 8 := by have := a.1.isLt; omega
  have hbi : -8 < (a.1.val : ℤ) - (b.1.val : ℤ) := by have := b.1.isLt; omega
  have haj : (a.2.val : ℤ) - (b.2.val : ℤ) < 8 := by have := a.2.isLt; omega
  have hbj : -8 < (a.2.val : ℤ) - (b.2.val : ℤ) := by have := b.2.isLt; omega
  let i : Fin 8 := ⟨((a.1.val : ℤ) - (b.1.val : ℤ)).natAbs, by omega⟩
  let j : Fin 8 := ⟨((a.2.val : ℤ) - (b.2.val : ℤ)).natAbs, by omega⟩
  have he : len a b = i.val ^ 2 + j.val ^ 2 := by
    have hs : ∀ z : ℤ, (z.natAbs : ℤ) ^ 2 = z ^ 2 := by
      intro z
      rcases Int.natAbs_eq z with hz | hz
      · exact congrArg (fun t : ℤ => t ^ 2) hz.symm
      · calc
          (z.natAbs : ℤ) ^ 2 = (-(z.natAbs : ℤ)) ^ 2 := by ring
          _ = z ^ 2 := congrArg (fun t : ℤ => t ^ 2) hz.symm
    unfold len lengthSq
    rw [← hs ((a.1.val : ℤ) - (b.1.val : ℤ)), ← hs ((a.2.val : ℤ) - (b.2.val : ℤ))]
    change (((i.val : ℤ) ^ 2 + (j.val : ℤ) ^ 2)).toNat = _
    push_cast
    norm_cast
  rw [he]
  exact h i j

private theorem len_pos {a b : P} (h : a ≠ b) : 0 < len a b := by
  unfold len lengthSq
  by_contra! hn
  have hsum : ((a.1.val : ℤ) - b.1.val) ^ 2 + ((a.2.val : ℤ) - b.2.val) ^ 2 ≤ 0 := by omega
  apply h
  apply Prod.ext <;> apply Fin.ext
  · have hsq : ((a.1.val : ℤ) - b.1.val) ^ 2 = 0 := by
      have hn₂ := sq_nonneg ((a.2.val : ℤ) - b.2.val)
      have hn₁ := sq_nonneg ((a.1.val : ℤ) - b.1.val)
      linarith
    have hz := eq_zero_of_pow_eq_zero hsq
    omega
  · have hsq : ((a.2.val : ℤ) - b.2.val) ^ 2 = 0 := by
      have hn₂ := sq_nonneg ((a.2.val : ℤ) - b.2.val)
      have hn₁ := sq_nonneg ((a.1.val : ℤ) - b.1.val)
      linarith
    have hz := eq_zero_of_pow_eq_zero hsq
    omega

private def rank (l : Nat) : Fin 34 := ⟨lengths.idxOf l % 34, Nat.mod_lt _ (by decide)⟩

private theorem rank_lookup {l : Nat} (h : l ∈ lengths) : lengths.get (rank l) = l := by
  have hr : lengths.idxOf l < lengths.length := List.idxOf_lt_length_of_mem h
  have he : lengths.idxOf l % 34 = lengths.idxOf l := Nat.mod_eq_of_lt hr
  change lengths[lengths.idxOf l % 34] = l
  convert List.getElem_idxOf hr using 1
  simp only [he]

private theorem rank_lt {l m : Nat} (hl : l ∈ lengths) (hm : m ∈ lengths) (h : l < m) :
    rank l < rank m := by
  by_contra! hh
  rcases lt_or_eq_of_le hh with hp | hp
  · have hn := lengths_order _ _ hp
    rw [rank_lookup hm, rank_lookup hl] at hn
    omega
  · have hn := congrArg lengths.get hp
    rw [rank_lookup hm, rank_lookup hl] at hn
    omega

private theorem len_lt_limit (a b : P) : len a b < 99 := by
  have h : lengths.all (· < 99) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h _ (len_mem a b))

private def lenFast (a b : P) : Nat :=
  let dx := (a.1.val - b.1.val) + (b.1.val - a.1.val)
  let dy := (a.2.val - b.2.val) + (b.2.val - a.2.val)
  dx * dx + dy * dy

private theorem lenFast_eq (a b : P) : lenFast a b = len a b := by
  have h : ∀ u v : P, lenFast u v = len u v := by decide +kernel
  exact h a b

-- The packed rows encode neighbors in increasing order of squared length.
-- The cutoff for a length counts the entries strictly below that length.
private def neighborRows : Array Nat := #[
  39391178822761615251743660652688562689894861101876653014191917006010085646514842019933081296782186803617163917951040,
  39391179075622637106019319576917334972704860511245803689385584310191246905948505196922658857354993267744041880264705,
  39391179300905131275615750265328978575572674242907570864995005506059052029476419168456606326187244272869594882388034,
  39391329497022739077530166711835814380914350563106201841378337571769936930033324981733449411381746287752025404620931,
  35091507387670471296524251860591051136745146074782768251993100593646013693466126884928034252560193826574675857133764,
  35032427640138134919389283472105002408436116277852562785336769565213676539542652928065830495977892647133670026797317,
  35032427115589614188501011887181404444862215028177041246921404525610553840241944343519930981246167014912964645384518,
  35032426790482266124283503685391122319366432738743192725246652341298486805358020271154924960368886299011013760577927,
  39324861190863694607594190018005250034139189533563753631477527017415328449047663740832069368249756851902135004073992,
  39391178822761615251743726936423261796616684597438703925300578186755114380422030581446990198471454210847260625371209,
  39391179075622230892522810192678449888218297292781218728541994447031252059060667771431909099461673150575070466052234,
  39391315553697903165890411873850181391875316605221019341914201447285135415301621238700873196414936788782637124722891,
  35091474660591970426198816929982285623613162367333144767493355843333786089874858474585888145167256790427123898953996,
  35032427115625337323099369949715073200891261832366874263211662262832482584738055152479145631555439937423197259481421,
  35032426790482266124283854962195264361704560006836729922554369734824149831441733827340108312157076041066454428995982,
  34947161263756688115567889053980925396804523967440377933005319975626549902922224168296793382455669189471140113605071,
  39324860356742092741586329445739144847139493549118092731867872474809477426886479974402310616163759076577700969779728,
  39324861190860270485054310743258979733721538479226588244899552838070939546095962511042011538343784470937655117939281,
  39391178822763963026379567280072140802693747206259200130198858503778139372767994965746339110375183535910461471789714,
  39391315553697903165890411438652790739684225828793840939855599879972514114642188767191633045700547391241406471283411,
  35091474660591970426198816236176812271712864018839493176581030806394720218851098086462878371186118252937429185278740,
  35032426790521840839053758963015880728126838154875526228875308975829986243324681734233624755022671390638093142410069,
  34947161263753250799086419980646241046444117118285252827971513164349964510298125130041116395180020428202745997906838,
  34947160281722890218348939561765878978041220488548802334918179281562539331819127941973879024218976165241319868687319,
  39316592637543163523908057144192505893919844911466605902031115643034733084335941052842889322796584312546340240462872,
  39316629013004587780439749169947776680711750867319625573186403501680841530191305915178846185676752566763858680185945,
  39316629013004653410854419160399109556581752596069266682758284540901416529384853264909650092749837642590284610901146,
  39391313574380084565661447303193483680346769672994120574359538172774550148199061360081618475312968893427261381911771,
  35091472387705191608930561297771601816547096681054485343220719453483985803395688306213650787422336648570942283691292,
  34938633021601552307862366302091968514387862081478481174011980589078618676366872745004731950028309128616364029363549,
  34938633021601477929528418837579357365933563142645268667223144133698944156330517509201392024370715798005802034124190,
  34938591950201637433325306788637224597551087149654633641491716000988552266552813629033525915496210800945191460922847,
  4918015762725021275860738334234399940566208801546247771337751271627184618070905963897421979511355431294505695974944,
  4917901868157125862906989618947377414301747334092018444665392149058702183976654682088733710340492996980081045407329,
  4917901868157175383630429057599199031494103802114081003826332371019380705292653720468484918767818005385822780397218,
  4917899868007594546078992176369913427052564899755677448192839577544548600759722816058758681745517258706384512493283,
  539918261428941763565958720080412518705586869990213493049921231259144739389828543532773824319294797669205437462308,
  539905876754069838868963400378047348714913881820112224148820570598240371936282032503769899712883541725344280758117,
  539905876754016011995659286563177766482734260147011139928840620317526177236543595949705270097959023668182030112678,
  540015075383495185277987978679118644197450983671270460630632857604747436582249048418678136273949093561864875304935,
  4454847070601888946456975293786007071590340910132705256484040867354335964153787376407355519831497779404708195244072,
  4454845258026899516646417353758427461594438816491166790646657622905419703021965528186111545420799265784811179640937,
  4454844932923357821824567899542819423121791140072540522878201261456735036927717415652999270215296081159225810524330,
  4367347622473068103453954249043299178670194312408029673740918357494842521372602085141323392810888659311544035879147,
  67506729367117865822251377244827760599487456601547008189749417521383893246926210718031282620675318856415605864748,
  77145005816360350072843448262065085836927022317752168836610124726574812021727377816719221452607067991087462926701,
  77145258674673426958420468251776414310586128739330427718867871170289542695809442726429390247853412804190426552750,
  77146995582126623736954591165328853237340850892745456852577732767191514885622331703566422827332293396802182244847,
  4454845257741258695345887845891926687056729611717452373572718674214337774364073796824097007707679485238525852588592,
  4454844932632930731535326640038258131878528985320738830347466811384565247853662444474610987685083587985520580037233,
  4369579405907850991759312663606893806759924557450076357714690536386048511944102458105837130538238424069232940489394,
  4367347622473024358599769214809608995999043258275886025224496716736116598870645876271000433357714537392197965392627,
  67506729367091618908174270879548056623422214741267569647181210809846765441761604865809135373715046591623939439412,
  10827373665751018615766170465938940796689041857071473776682791354518223720956158381013554375525450308012547459957,
  77145005526755461066791061208249143512316893851504314885361177828461907575527410061363313530982914181265342028726,
  77145258389037185197139690302826352007145384191426523922576114982272163337685104399163072781823869643541937351671,
  4454844932632930731533149945753049870687503343333532120161230289717893688644796540574116531930890643342560221174840,
  4369579405908332607464506129714668454817705760147888346118728134267506487526389346673191465254889070714749878766713,
  4369578700749835997418474820888831552403088315905652271102733826143001942179722007553526971257311014805368560655546,
  4367323998290530352868163867393564009964288137433994718415552287734079585306359834191606358523835836792388057279739,
  67501888938262571862249016148800765795083428255507369243027831043986535993179216069053856869514681454187221859644,
  10827039981440142485815980845851905078221774569532787055670789271273957556649549549868085696526978891904437702013,
  10827373630094668620552916347509547398625582092258850788745731882042447568587956171817717407159641223460244413886,
  77145005526755461064634416011040970164809022064232236224945796835037353597840080614899031647620960614866510147071]

private def positionRows : Array Nat := #[
  39391921180557766055864122787275344232746261049497149953558997294608561499542226133556127306836817864390114808184896,
  39391921291820445774836007655139226220952248716965618300748451274593901290169583424088389779580218323854279816257537,
  39391925988951246051671025777082619867308657310639024125353006739351865249049924076088941790494639732818193787912262,
  39391921256926475813356440060388265013736283141905951883049294611814886663174612212626084218988741307054733855297935,
  38756570070442961601464568122601029778269958669203505164636035037517767446590099109422245520884356743578575788336090,
  36870521355383892073024303880628782677576633584547386419838496852647657165126159504192799047424308459087032359646688,
  33118717497078953949784936620534314183858287154195227831228087186812521130796172015033063365289787457174737788155623,
  27548794132100789776906910561743390795704685677608887066884099607111833367781494506230232300971604439788614850537579,
  39382146396067708348725089616649062741349997714804521155803010961687996822741810678008596741970422098705526277308673,
  39391921180558605960109068742976602064958292475638231312834342790796435692339952516059426002098611536379656916459589,
  39391921255160863769453391006240719113479872975422208166627131785944690033636809823294462671796728014671136377278796,
  39391770950192223683562593482811689380782834221458186523139791002489871272053495397600366797266085295295191253799703,
  38746950439450545326565614933168516061783729989322521421002905881048898858578009358618410458968414613579572937278947,
  35629586609392984455437505816547237208426535456280524794985575259674790124395097163838986124968372948505474697881579,
  31858238253106151539461169621811074134428504247737964813464533904257994634441362494790954292476347986850519970326896,
  25046778914653553897426883975776587228803074806334174850304816295240835183864980385728726740551814322802398915328627,
  39381685895902601931321113018167919529691733122799118655108070602168359479641471326627537265200860407970252771611206,
  39382139351005075620834088568958024457610447942354234360254746669717930296888630379175122230428134860952008619774540,
  39391921179457491447497659644322654537641233800191748319384356779873249147130566458215084979706563248884507926369109,
  39391770950192223683528428315416721056906655542073240646893223345213903671963434776807494684985510393551662486967650,
  38746950439450545324379044219890543333708285674450661449319759204105628735911567461663091470281129492185526861912240,
  35609741424568536607349612713799430281883639160262886879775986562140936158860626070412149509056351638016360814344886,
  28731097255058569780559915672320522691608068117127560409856373354321948369660831827432674833280430759069046698298360,
  21919785910346874417901673899777499184482945920567815354492539090046026226049470091526439506310104202989758695504954,
  39352209150953278538469252599237402815592593473026531056023350196498872488219186040988825389732219231515119659607183,
  39371455605960381243484336811149469825128651199915950719985912489104188486530699241931620726435467291885145490294039,
  39371915995510094171287758505589045384018000474838054642462097568814375508257509014344123166529254561126064011450146,
  39391603869382464478032830151055326169701366771389976576479551465766654004046713893180626758390994752022623593814387,
  38736257267625956172660761698771977606930666616335555842160292170361168946849385816277958562852297039270099717348603,
  31837624835100507090136532903172004050207655528761361194609449122556969015079221867594213959560255254088864987016509,
  23727672704596565829879578425822670614095178967499982642786052735768242424131439386027805950889003832544668604616061,
  16916664250188296465214421309569078209017918150867711875538048812993727347900848222799500906381105665699585509743997,
  38697160436706122635343637854953364026535441746298247585014200670091194275145950053944743962980181183445497403283226,
  38697313093704483528643831300671305499567838651944176789022875303326671254397889420617420285919414975115550114859107,
  38706930411794675188490758434240679603594620361723548618299320348165288312590991522741956950515902131181742143212208,
  38696852636779746650426702657308316148039844739687497027296442066884333169019962888111574259239183077000770110291451,
  33674184577446634402194028313859402811454670886842963844245463628533789939081183972368414102116290574503133455548159,
  24332180186599184504315679321223633483873562302745995153927879520148380989181620290949165821905952809344846530826047,
  17454144510367406676302843587730490756216054638142182241507738225520407958148044181120245063975226258523219509333823,
  10672004414223096728192632328932287267302736668758788968036443595798323931304731560104465603946770653679611152649919,
  36801322548838974192498658048192561539697806039472057385641557879212723083838985287227204914692522665656701013621024,
  35569551781022354883927278943455294809001531141019453522466106973114172854240879893189196831545266488430764715067883,
  35530462672176418927858715163042480676526517038339089945140512442729603526788051817406508682840787125137385861344438,
  31777294057810598091796031237943873815716836113831448133150233759572050010904191281715919208866277765304405609123517,
  24244503683760677952993270799651872133305162926159530730710091989751980025770464927760350362393583932194453568335743,
  14969994098954806839997690945485530613355739870615923828991675854517549502046871651339020102471112372686152839970687,
  10574424410163177992878103181914224633624068880106869438153528666822016185051217840073894918709454738402737893912447,
  5042843463199725843099870125919158474798871659239268814284476134108658846170245130176959675022871944643085685452671,
  33048445220736907756544470770272290543807358038748445111718750762110326467827515214601251297383047887561483176036967,
  31787667637308989005872399587751857328127875678334332797449052553467508720847405725417333113088208198890728537136048,
  28651057277188659294156561247800526044441799141777405658036995211479652857016303111638408809098524480389138578628024,
  23666864984457839897138721199890184115060455781566258652609167768140042222333693564748819332864855879466131816156861,
  17403123542312103286460177437075128422179849326074575381554348034981080165275418590578761274923985033314245672152959,
  10543733207749966782881619132570962378201910916603458318703451851650642693466985267696370924804932706300347212353471,
  4964815110507622742703966238558312963753610746304351177366591207574295398418086471735272341258462568470292270923647,
  1896608699807008540758404979972177856113866494538188148173654618404361148047501065799834735858733436753385887608703,
  27419742308927055915605639148453748003057135905595027260207892341645476977437206389807304079339484977371857888160619,
  24917879709469668814053514900801513649060299539504332385442112575816321683037843156067978556900971270540891567377587,
  21781267074762567779046945386550194345021879192076701488028323998257114470768901387922303305923835932512573378747834,
  16787464581869525244298381558707674184285581046954139455979276400211469259057023237058678595424688583980881427795709,
  10543565936998256951423178712637479354647679841030546985236228159742533693382427520094988724827114641137846798499711,
  4954114629157381122083025708457956813871812593164096177420297203748859234386067460892244234677380208217720852565951,
  1847286582494250590014332441248166412323743280819557658211782238882467340643366374078011972020209643913399037841343,
  20014881671177526760105454839311234969957926796362367446629279355099664706123042329900359943415646340233728081791]

private def cutoffRows : Array Nat := #[
  2650453566042244549570063246227047539098197538640200562830888891019614579790646639264600984713854140539664550363582115395959201075529325980292758611913899099547312337240945550948622684059343575299619111208796288,
  2650777147236975625696246870112690051440521444164165962729068871541260482991460451356603201831929095227556919274160649660495965626872923635475272240321286125702731289953464084861448411409359545507593997405716608,
  2650777147236975625696246870112820744844265727406953755102781222317394507270820741155515018039138067169006078064876249398341956842040643107758018522225844371701954018442658412643019319709541282678020398439792768,
  2650777147236975625696246870112820744844265727406953755967637620444085494985075960286735375743492407858711909585614326079316633704616284785524204807512829053457117214188490240942787037462761441593986990833991808,
  2650777147236975625696246870112820744844265727406953755967637620444085494985075960286735375743492407858711909585614326079316633704616284785524204807512829053457117214188490240942787037462761441593986990833991808,
  2650777147236975625696246870112820744844265727406953755102781222317394507270820741155515018039138067169006078064876249398341956842040643107758018522225844371701954018442658412643019319709541282678020398439792768,
  2650777147236975625696246870112690051440521444164165962729068871541260482991460451356603201831929095227556919274160649660495965626872923635475272240321286125702731289953464084861448411409359545507593997405716608,
  2650453566042244549570063246227047539098197538640200562830888891019614579790646639264600984713854140539664550363582115395959201075529325980292758611913899099547312337240945550948622684059343575299619111208796288,
  2650777147236975625696246870112690051440521444164165962729068871541260482991460451356603201831929095227556919274160649660495965626872923635475272240321286125702731289953464084861448411409359545507593997405716608,
  2650777147236975625696246870112820744844265727406953755967584833798692020287113271764174214069573588027460125438294337987875953846206621867737811337896636633342689987216788613127465317796835779324761877281587328,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878511117663116792308035135230576081897282133072223318683733121816750903465294904366972838367827593106804291808007956742453214658688,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786407221218876177782637946989830676672048982986171451677552511626992385048261721661457435634252027569886703206528,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786407221218876177782637946989830676672048982986171451677552511626992385048261721661457435634252027569886703206528,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878511117663116792308035135230576081897282133072223318683733121816750903465294904366972838367827593106804291808007956742453214658688,
  2650777147236975625696246870112820744844265727406953755967584833798692020287113271764174214069573588027460125438294337987875953846206621867737811337896636633342689987216788613127465317796835779324761877281587328,
  2650777147236975625696246870112690051440521444164165962729068871541260482991460451356603201831929095227556919274160649660495965626872923635475272240321286125702731289953464084861448411409359545507593997405716608,
  2650777147236975625696246870112820744844265727406953755102781222317394507270820741155515018039138067169006078064876249398341956842040643107758018522225844371701954018442658412643019319709541282678020398439792768,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878511117663116792308035135230576081897282133072223318683733121816750903465294904366972838367827593106804291808007956742453214658688,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445091468023405977988029085209156726986680949866533638012426635175208431721761823594114110314268253924202987648,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453804817600981363943165358565634314762044924045256248058904200211893478550373090586620149888,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453804817600981363943165358565634314762044924045256248058904200211893478550373090586620149888,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445091468023405977988029085209156726986680949866533638012426635175208431721761823594114110314268253924202987648,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878511117663116792308035135230576081897282133072223318683733121816750903465294904366972838367827593106804291808007956742453214658688,
  2650777147236975625696246870112820744844265727406953755102781222317394507270820741155515018039138067169006078064876249398341956842040643107758018522225844371701954018442658412643019319709541282678020398439792768,
  2650777147236975625696246870112820744844265727406953755967637620444085494985075960286735375743492407858711909585614326079316633704616284785524204807512829053457117214188490240942787037462761441593986990833991808,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786407221218876177782637946989830676672048982986171451677552511626992385048261721661457435634252027569886703206528,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453804817600981363943165358565634314762044924045256248058904200211893478550373090586620149888,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453805068220565066513702178696445251803863942274958436427509442198763994976375543492960665728,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453805068220565066513702178696445251803863942274958436427509442198763994976375543492960665728,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453804817600981363943165358565634314762044924045256248058904200211893478550373090586620149888,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786407221218876177782637946989830676672048982986171451677552511626992385048261721661457435634252027569886703206528,
  2650777147236975625696246870112820744844265727406953755967637620444085494985075960286735375743492407858711909585614326079316633704616284785524204807512829053457117214188490240942787037462761441593986990833991808,
  2650777147236975625696246870112820744844265727406953755967637620444085494985075960286735375743492407858711909585614326079316633704616284785524204807512829053457117214188490240942787037462761441593986990833991808,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786407221218876177782637946989830676672048982986171451677552511626992385048261721661457435634252027569886703206528,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453804817600981363943165358565634314762044924045256248058904200211893478550373090586620149888,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453805068220565066513702178696445251803863942274958436427509442198763994976375543492960665728,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453805068220565066513702178696445251803863942274958436427509442198763994976375543492960665728,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453804817600981363943165358565634314762044924045256248058904200211893478550373090586620149888,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786407221218876177782637946989830676672048982986171451677552511626992385048261721661457435634252027569886703206528,
  2650777147236975625696246870112820744844265727406953755967637620444085494985075960286735375743492407858711909585614326079316633704616284785524204807512829053457117214188490240942787037462761441593986990833991808,
  2650777147236975625696246870112820744844265727406953755102781222317394507270820741155515018039138067169006078064876249398341956842040643107758018522225844371701954018442658412643019319709541282678020398439792768,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878511117663116792308035135230576081897282133072223318683733121816750903465294904366972838367827593106804291808007956742453214658688,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445091468023405977988029085209156726986680949866533638012426635175208431721761823594114110314268253924202987648,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453804817600981363943165358565634314762044924045256248058904200211893478550373090586620149888,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445093779581066188453804817600981363943165358565634314762044924045256248058904200211893478550373090586620149888,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786445091468023405977988029085209156726986680949866533638012426635175208431721761823594114110314268253924202987648,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878511117663116792308035135230576081897282133072223318683733121816750903465294904366972838367827593106804291808007956742453214658688,
  2650777147236975625696246870112820744844265727406953755102781222317394507270820741155515018039138067169006078064876249398341956842040643107758018522225844371701954018442658412643019319709541282678020398439792768,
  2650777147236975625696246870112690051440521444164165962729068871541260482991460451356603201831929095227556919274160649660495965626872923635475272240321286125702731289953464084861448411409359545507593997405716608,
  2650777147236975625696246870112820744844265727406953755967584833798692020287113271764174214069573588027460125438294337987875953846206621867737811337896636633342689987216788613127465317796835779324761877281587328,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878511117663116792308035135230576081897282133072223318683733121816750903465294904366972838367827593106804291808007956742453214658688,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786407221218876177782637946989830676672048982986171451677552511626992385048261721661457435634252027569886703206528,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878860430380486343786407221218876177782637946989830676672048982986171451677552511626992385048261721661457435634252027569886703206528,
  2650777147236975625696246870112820744844265727406953755967637620444085495078843878511117663116792308035135230576081897282133072223318683733121816750903465294904366972838367827593106804291808007956742453214658688,
  2650777147236975625696246870112820744844265727406953755967584833798692020287113271764174214069573588027460125438294337987875953846206621867737811337896636633342689987216788613127465317796835779324761877281587328,
  2650777147236975625696246870112690051440521444164165962729068871541260482991460451356603201831929095227556919274160649660495965626872923635475272240321286125702731289953464084861448411409359545507593997405716608,
  2650453566042244549570063246227047539098197538640200562830888891019614579790646639264600984713854140539664550363582115395959201075529325980292758611913899099547312337240945550948622684059343575299619111208796288,
  2650777147236975625696246870112690051440521444164165962729068871541260482991460451356603201831929095227556919274160649660495965626872923635475272240321286125702731289953464084861448411409359545507593997405716608,
  2650777147236975625696246870112820744844265727406953755102781222317394507270820741155515018039138067169006078064876249398341956842040643107758018522225844371701954018442658412643019319709541282678020398439792768,
  2650777147236975625696246870112820744844265727406953755967637620444085494985075960286735375743492407858711909585614326079316633704616284785524204807512829053457117214188490240942787037462761441593986990833991808,
  2650777147236975625696246870112820744844265727406953755967637620444085494985075960286735375743492407858711909585614326079316633704616284785524204807512829053457117214188490240942787037462761441593986990833991808,
  2650777147236975625696246870112820744844265727406953755102781222317394507270820741155515018039138067169006078064876249398341956842040643107758018522225844371701954018442658412643019319709541282678020398439792768,
  2650777147236975625696246870112690051440521444164165962729068871541260482991460451356603201831929095227556919274160649660495965626872923635475272240321286125702731289953464084861448411409359545507593997405716608,
  2650453566042244549570063246227047539098197538640200562830888891019614579790646639264600984713854140539664550363582115395959201075529325980292758611913899099547312337240945550948622684059343575299619111208796288]

private def pointCode (a : P) : Nat := 8 * a.1.val + a.2.val

private def lookupPacked (row width i : Nat) : Nat := (row >>> (width * i)) % (2 ^ width)

private def neighbor (b : P) (i : Nat) : P :=
  let z := lookupPacked neighborRows[pointCode b]! 6 i
  (Fin.ofNat 8 (z / 8), Fin.ofNat 8 z)

private def position (b a : P) : Nat := lookupPacked positionRows[pointCode b]! 6 (pointCode a)

private def cutoff (b : P) (d : Nat) : Nat := lookupPacked cutoffRows[pointCode b]! 7 d

private theorem cutoff_step (b : P) (i : Fin 99) : cutoff b i.val ≤ cutoff b (i.val + 1) := by
  obtain ⟨x, y⟩ := b
  have h0 : ∀ (z : Fin 8) (j : Fin 99),
      cutoff (0, z) j.val ≤ cutoff (0, z) (j.val + 1) := by decide +kernel
  have h1 : ∀ (z : Fin 8) (j : Fin 99),
      cutoff (1, z) j.val ≤ cutoff (1, z) (j.val + 1) := by decide +kernel
  have h2 : ∀ (z : Fin 8) (j : Fin 99),
      cutoff (2, z) j.val ≤ cutoff (2, z) (j.val + 1) := by decide +kernel
  have h3 : ∀ (z : Fin 8) (j : Fin 99),
      cutoff (3, z) j.val ≤ cutoff (3, z) (j.val + 1) := by decide +kernel
  have h4 : ∀ (z : Fin 8) (j : Fin 99),
      cutoff (4, z) j.val ≤ cutoff (4, z) (j.val + 1) := by decide +kernel
  have h5 : ∀ (z : Fin 8) (j : Fin 99),
      cutoff (5, z) j.val ≤ cutoff (5, z) (j.val + 1) := by decide +kernel
  have h6 : ∀ (z : Fin 8) (j : Fin 99),
      cutoff (6, z) j.val ≤ cutoff (6, z) (j.val + 1) := by decide +kernel
  have h7 : ∀ (z : Fin 8) (j : Fin 99),
      cutoff (7, z) j.val ≤ cutoff (7, z) (j.val + 1) := by decide +kernel
  fin_cases x
  exacts [h0 y i, h1 y i, h2 y i, h3 y i, h4 y i, h5 y i, h6 y i, h7 y i]

private theorem cutoff_mono (b : P) {m n : Nat} (hmn : m ≤ n) (hn : n ≤ 99) :
    cutoff b m ≤ cutoff b n := by
  induction n with
  | zero =>
    have he : m = 0 := by omega
    rw [he]
  | succ n ih =>
    by_cases he : m = n + 1
    · rw [he]
    · exact (ih (by omega) (by omega)).trans (cutoff_step b ⟨n, by omega⟩)

private theorem position_valid (b a : P) :
    neighbor b (position b a) = a ∧
      cutoff b (lenFast a b) ≤ position b a ∧ position b a < cutoff b (lenFast a b + 1) := by
  obtain ⟨x, y⟩ := b
  have h0 : ∀ (z : Fin 8) (a : P),
      neighbor (0, z) (position (0, z) a) = a ∧
        cutoff (0, z) (lenFast a (0, z)) ≤ position (0, z) a ∧
        position (0, z) a < cutoff (0, z) (lenFast a (0, z) + 1) := by decide +kernel
  have h1 : ∀ (z : Fin 8) (a : P),
      neighbor (1, z) (position (1, z) a) = a ∧
        cutoff (1, z) (lenFast a (1, z)) ≤ position (1, z) a ∧
        position (1, z) a < cutoff (1, z) (lenFast a (1, z) + 1) := by decide +kernel
  have h2 : ∀ (z : Fin 8) (a : P),
      neighbor (2, z) (position (2, z) a) = a ∧
        cutoff (2, z) (lenFast a (2, z)) ≤ position (2, z) a ∧
        position (2, z) a < cutoff (2, z) (lenFast a (2, z) + 1) := by decide +kernel
  have h3 : ∀ (z : Fin 8) (a : P),
      neighbor (3, z) (position (3, z) a) = a ∧
        cutoff (3, z) (lenFast a (3, z)) ≤ position (3, z) a ∧
        position (3, z) a < cutoff (3, z) (lenFast a (3, z) + 1) := by decide +kernel
  have h4 : ∀ (z : Fin 8) (a : P),
      neighbor (4, z) (position (4, z) a) = a ∧
        cutoff (4, z) (lenFast a (4, z)) ≤ position (4, z) a ∧
        position (4, z) a < cutoff (4, z) (lenFast a (4, z) + 1) := by decide +kernel
  have h5 : ∀ (z : Fin 8) (a : P),
      neighbor (5, z) (position (5, z) a) = a ∧
        cutoff (5, z) (lenFast a (5, z)) ≤ position (5, z) a ∧
        position (5, z) a < cutoff (5, z) (lenFast a (5, z) + 1) := by decide +kernel
  have h6 : ∀ (z : Fin 8) (a : P),
      neighbor (6, z) (position (6, z) a) = a ∧
        cutoff (6, z) (lenFast a (6, z)) ≤ position (6, z) a ∧
        position (6, z) a < cutoff (6, z) (lenFast a (6, z) + 1) := by decide +kernel
  have h7 : ∀ (z : Fin 8) (a : P),
      neighbor (7, z) (position (7, z) a) = a ∧
        cutoff (7, z) (lenFast a (7, z)) ≤ position (7, z) a ∧
        position (7, z) a < cutoff (7, z) (lenFast a (7, z) + 1) := by decide +kernel
  fin_cases x
  exacts [h0 y a, h1 y a, h2 y a, h3 y a, h4 y a, h5 y a, h6 y a, h7 y a]

private def candidates (need lim : Nat) (b : P) : List (P × Nat) :=
  let start := cutoff b lengths[need]!
  (List.range' start (cutoff b lim - start)).map fun i =>
    let a := neighbor b i
    (a, lenFast a b)

private theorem candidate_mem (a b : P) {need lim : Nat}
    (hneed : lengths[need]! ≤ len a b) (hlt : len a b < lim) (hlim : lim ≤ 99) :
    (a, len a b) ∈ candidates need lim b := by
  obtain ⟨hpoint, hlo, hhi⟩ := position_valid b a
  rw [lenFast_eq] at hlo hhi
  have hle : cutoff b lengths[need]! ≤ position b a :=
    (cutoff_mono b hneed (by omega)).trans hlo
  have hlt' : position b a < cutoff b lim :=
    hhi.trans_le (cutoff_mono b (by omega) hlim)
  apply List.mem_map.mpr
  refine ⟨position b a, List.mem_range'_1.mpr ?_, ?_⟩
  · exact ⟨hle, by omega⟩
  · dsimp only
    rw [hpoint, lenFast_eq]

-- If the last vertex lies on the diagonal, reflection fixes it. Choose
-- the orientation in which the preceding vertex lies on or above the diagonal.
private def rootOK (b a : P) : Bool :=
  !(b.1.val == b.2.val) || decide (a.1.val ≤ a.2.val)

private def next (k lim : Nat) (b : P) (tail : List P) : List (P × Nat) :=
  (candidates k lim b).filter (fun (a, _) => (!tail.isEmpty || rootOK b a) && good a b tail)

private def search : ℕ → Nat → P → List P → Bool
  | 0, _, _, _ => true
  | k+1, lim, b, tail =>
    (next (k+1) lim b tail).any (fun (a,n) => search k n a (b :: tail))

private theorem search_step_false {k lim : Nat} {b : P} {tail : List P}
    {l : List (P × Nat)} (h : next (k+1) lim b tail = l)
    (hh : l.all (fun (a,n) => !search k n a (b :: tail)) = true) :
    search (k+1) lim b tail = false := by
  rw [search, h]
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨c, hc, hv⟩ := List.any_eq_true.mp he
  have := List.all_eq_true.mp hh c hc
  simp [hv] at this

private def vertex (p : Fin 19 → P) (i : Nat) : P := p (Fin.ofNat 19 i)

private def trail (p : Fin 19 → P) (i : Nat) : List P :=
  (List.range' (i+1) (18-i)).map (vertex p)

private theorem trail_succ (p : Fin 19 → P) {i : Nat} (hi : i < 18) :
    trail p i = vertex p (i+1) :: trail p (i+1) := by
  unfold trail
  have h : 18 - i = (18 - (i+1)) + 1 := by omega
  rw [h, List.range'_succ, List.map_cons]

private theorem vertex_ne {p : Fin 19 → P} (h : Function.Injective p)
    {i j : Nat} (hij : i < j) (hj : j ≤ 18) : vertex p i ≠ vertex p j := by
  intro he
  have eq := congrArg Fin.val (h he)
  change i % 19 = j % 19 at eq
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at eq
  omega

private theorem consecutive {p : Fin 19 → P} (h : Nontouching p)
    {i : Nat} (hi : i+1 < 18) :
    joint (vertex p i) (vertex p (i+1)) (vertex p (i+2)) = true := by
  apply joint_of_inter (vertex_ne h.1 (by omega) (by omega)) (vertex_ne h.1 (by omega) (by omega))
  let a : Fin 18 := ⟨i, by omega⟩
  let b : Fin 18 := ⟨i+1, hi⟩
  have he := h.2 a b (show a < b from Nat.lt_succ_self i)
  rw [if_pos (show a.val + 1 = b.val from rfl)] at he
  have h₀ : Fin.ofNat 19 i = a.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h₁ : Fin.ofNat 19 (i+1) = a.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h₃ : Fin.ofNat 19 (i+2) = b.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  unfold vertex
  rw [h₀, h₁, h₃]
  have hmid : a.succ = b.castSucc := Fin.ext rfl
  simpa only [hmid, edge] using he

private theorem nonconsecutive {p : Fin 19 → P} (h : Nontouching p)
    {i j : Nat} (hij : i+1 < j) (hj : j < 18) :
    clear (vertex p i) (vertex p (i+1)) (vertex p j) (vertex p (j+1)) = true := by
  apply clear_of_disjoint
  let a : Fin 18 := ⟨i, by omega⟩
  let b : Fin 18 := ⟨j, hj⟩
  have he := h.2 a b (show a < b from by change i < j; omega)
  have hn : a.val+1 ≠ b.val := by change i+1 ≠ j; omega
  rw [if_neg hn] at he
  have h₀ : Fin.ofNat 19 i = a.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h₁ : Fin.ofNat 19 (i+1) = a.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h₂ : Fin.ofNat 19 j = b.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
  have h₃ : Fin.ofNat 19 (j+1) = b.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  unfold vertex
  rw [h₀, h₁, h₂, h₃]
  exact he

private theorem fit_trail {p : Fin 19 → P} (hp : Nontouching p) (i j : Nat)
    (hij : i+1 < j) (hj : j ≤ 18) :
    fit (vertex p i) (vertex p (i+1)) (vertex p j :: trail p j) = true := by
  induction d : 18 - j generalizing j with
  | zero =>
    have hj' : j = 18 := by omega
    subst j
    rfl
  | succ d ih =>
    have hj' : j < 18 := by omega
    rw [trail_succ p hj', fit, Bool.and_eq_true]
    exact ⟨nonconsecutive hp hij hj', ih (j+1) (by omega) (by omega) (by omega)⟩

private theorem good_trail {p : Fin 19 → P} (hp : Nontouching p) {i : Nat} (hi : i < 18) :
    good (vertex p i) (vertex p (i+1)) (trail p (i+1)) = true := by
  by_cases h : i+1 < 18
  · rw [trail_succ p h, good, Bool.and_eq_true]
    exact ⟨consecutive hp h, fit_trail hp i (i+2) (by omega) (by omega)⟩
  · have he : i+1 = 18 := by omega
    rw [he]
    rfl

private theorem search_true {p : Fin 19 → P} (hp : Nontouching p)
    (hm : StrictMono (fun i : Fin 18 => lengthSq (p i.castSucc) (p i.succ)))
    (hs : rootOK (p 18) (p 17) = true) :
    search 18 99 (vertex p 18) [] = true := by
  let l (i : Nat) := len (vertex p i) (vertex p (i+1))
  have lmono {i j : Nat} (hij : i < j) (hj : j < 18) : l i < l j := by
    let a : Fin 18 := ⟨i, by omega⟩
    let b : Fin 18 := ⟨j, hj⟩
    have hh : lengthSq (p a.castSucc) (p a.succ) < lengthSq (p b.castSucc) (p b.succ) :=
      hm (show a < b from hij)
    have h₀ : Fin.ofNat 19 i = a.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h₁ : Fin.ofNat 19 (i+1) = a.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h₂ : Fin.ofNat 19 j = b.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h₃ : Fin.ofNat 19 (j+1) = b.succ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    simp only [l, len, vertex, h₀, h₁, h₂, h₃]
    have hn : 0 ≤ lengthSq (p a.castSucc) (p a.succ) :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    omega
  have rank_lower (i : Nat) (hi : i < 18) : i+1 ≤ (rank (l i)).val := by
    induction i with
    | zero =>
      have hs : l 0 > 0 := len_pos (vertex_ne hp.1 (by omega) (by omega))
      have hr : rank 0 < rank (l 0) := rank_lt (by decide) (len_mem _ _) hs
      have hh : (rank 0).val = 0 := by decide
      change (rank 0).val < (rank (l 0)).val at hr
      omega
    | succ i ih =>
      have hr := rank_lt (len_mem (vertex p i) (vertex p (i+1)))
        (len_mem (vertex p (i+1)) (vertex p (i+2))) (lmono (Nat.lt_succ_self i) hi)
      have hl := ih (by omega)
      change (rank (l i)).val < (rank (l (i+1))).val at hr
      omega
  have aux (k : Nat) (hk : k ≤ 18) :
      search k (if k < 18 then l k else 99) (vertex p k) (trail p k) = true := by
    induction k with
    | zero => rfl
    | succ i ih =>
      have hi : i < 18 := by omega
      have hr := rank_lower i hi
      have hlookup : lengths.get (rank (l i)) = l i :=
        rank_lookup (len_mem (vertex p i) (vertex p (i+1)))
      have hcut : lengths[i+1]! ≤ l i := by
        let j : Fin 34 := ⟨i+1, by omega⟩
        have he : lengths[i+1]! = lengths.get j := getElem!_pos lengths (i+1) j.isLt
        rw [he, ← hlookup]
        change lengths.get j ≤ lengths.get (rank (l i))
        rcases lt_or_eq_of_le (show j ≤ rank (l i) from hr) with hh | hh
        · exact (lengths_order _ _ hh).le
        · rw [hh]
      have hlim : l i < if i+1 < 18 then l (i+1) else 99 := by
        split_ifs with h
        · exact lmono (Nat.lt_succ_self i) h
        · exact len_lt_limit _ _
      rw [search, List.any_eq_true]
      refine ⟨(vertex p i, l i), ?_, ?_⟩
      · apply List.mem_filter.mpr
        constructor
        · apply candidate_mem _ _ hcut hlim
          split_ifs
          · exact (len_lt_limit _ _).le
          · rfl
        · have hroot : (!((trail p (i+1)).isEmpty) ||
              rootOK (vertex p (i+1)) (vertex p i)) = true := by
            by_cases hlt : i+1 < 18
            · rw [trail_succ p hlt]
              rfl
            · have h17 : i = 17 := by omega
              subst i
              exact hs
          simp only [hroot, good_trail hp hi, Bool.true_and]
      · have hre := ih hi.le
        rwa [if_pos hi, trail_succ p hi] at hre
  simpa only [show trail p 18 = [] from rfl, if_neg (lt_irrefl 18)] using aux 18 (by decide)

private theorem map_nontouching {p : Fin 19 → P} (hp : Nontouching p)
    {f : P → P} {g : R → R} (hg : Function.Injective g)
    (hc : ∀ a, coordinates (f a) = g (coordinates a))
    (hb : ∀ a b t, g (blend a b t) = blend (g a) (g b) t) :
    Nontouching (f ∘ p) := by
  have hedge (i : Fin 18) : edge (f ∘ p) i = g '' edge p i := by
    ext z
    simp only [edge, Function.comp_apply, hc, in_segment, Set.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨t, ht, rfl⟩, hb _ _ _⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ht, (hb _ _ _).symm⟩
  refine ⟨?_, ?_⟩
  · intro i j he
    exact hp.1 (coord_inj (hg (by simpa only [← hc, Function.comp_apply] using congrArg (@coordinates 8) he)))
  · intro i j hij
    rw [hedge i, hedge j]
    have hs := hp.2 i j hij
    split_ifs at hs ⊢
    · rw [← Set.image_inter hg, hs, Set.image_singleton, Function.comp_apply, hc]
    · exact hs.image (hg.injOn (s := Set.univ)) (Set.subset_univ _) (Set.subset_univ _)

private def flipX (a : P) : P := (a.1.rev, a.2)
private def flipY (a : P) : P := (a.1, a.2.rev)
private def swap (a : P) : P := (a.2, a.1)

private theorem flipX_nt {p : Fin 19 → P} (hp : Nontouching p) : Nontouching (flipX ∘ p) := by
  apply map_nontouching hp (g := fun a => (7 - a.1, a.2))
  · intro a b h
    apply Prod.ext
    · have hh := congrArg Prod.fst h
      dsimp at hh
      linarith
    · have hh := congrArg (fun z : R => z.2) h
      exact hh
  · intro a
    have ha : 7 - a.1.val = a.1.rev.val := by rw [Fin.val_rev]; omega
    have hal : a.1.val ≤ 7 := by have := a.1.isLt; omega
    apply Prod.ext
    · change (a.1.rev.val : ℝ) = 7 - (a.1.val : ℝ)
      rw [← ha, Nat.cast_sub hal]
      norm_num
    · rfl
  · intro a b t
    apply Prod.ext <;> dsimp [blend] <;> ring

private theorem flipY_nt {p : Fin 19 → P} (hp : Nontouching p) : Nontouching (flipY ∘ p) := by
  apply map_nontouching hp (g := fun a => (a.1, 7 - a.2))
  · intro a b h
    apply Prod.ext
    · have hh := congrArg (fun z : R => z.1) h
      exact hh
    · have hh := congrArg Prod.snd h
      dsimp at hh
      linarith
  · intro a
    have ha : 7 - a.2.val = a.2.rev.val := by rw [Fin.val_rev]; omega
    have hal : a.2.val ≤ 7 := by have := a.2.isLt; omega
    apply Prod.ext
    · rfl
    · change (a.2.rev.val : ℝ) = 7 - (a.2.val : ℝ)
      rw [← ha, Nat.cast_sub hal]
      norm_num
  · intro a b t
    apply Prod.ext <;> dsimp [blend] <;> ring

private theorem swap_nt {p : Fin 19 → P} (hp : Nontouching p) : Nontouching (swap ∘ p) := by
  apply map_nontouching hp (g := Prod.swap)
  · exact Prod.swap_injective
  · intro a
    rfl
  · intro a b t
    rfl

private theorem flipX_length (a b : P) : lengthSq (flipX a) (flipX b) = lengthSq a b := by
  have h : ∀ u v : P, lengthSq (flipX u) (flipX v) = lengthSq u v :=
    by decide +kernel
  exact h a b

private theorem flipY_length (a b : P) : lengthSq (flipY a) (flipY b) = lengthSq a b := by
  have h : ∀ u v : P, lengthSq (flipY u) (flipY v) = lengthSq u v :=
    by decide +kernel
  exact h a b

private theorem swap_length (a b : P) : lengthSq (swap a) (swap b) = lengthSq a b := by
  unfold lengthSq swap
  dsimp
  ring

private def canonical (a : P) : Prop := a.1.val ≤ a.2.val ∧ a.2.val ≤ 3

private theorem canonical_path (p : Fin 19 → P) (hp : Nontouching p)
    (hm : StrictMono (fun i : Fin 18 => lengthSq (p i.castSucc) (p i.succ))) :
    ∃ q : Fin 19 → P, Nontouching q ∧
      StrictMono (fun i : Fin 18 => lengthSq (q i.castSucc) (q i.succ)) ∧ canonical (q 18) := by
  let p₁ := if (p 18).1.val ≤ 3 then p else flipX ∘ p
  have hp₁ : Nontouching p₁ ∧
      StrictMono (fun i : Fin 18 => lengthSq (p₁ i.castSucc) (p₁ i.succ)) ∧ (p₁ 18).1.val ≤ 3 := by
    unfold p₁
    split_ifs with h
    · exact ⟨hp, hm, h⟩
    · refine ⟨flipX_nt hp, ?_, ?_⟩
      · simpa only [Function.comp_apply, flipX_length] using hm
      · simp only [Function.comp_apply, flipX, Fin.val_rev]
        omega
  let p₂ := if (p₁ 18).2.val ≤ 3 then p₁ else flipY ∘ p₁
  have hp₂ : Nontouching p₂ ∧
      StrictMono (fun i : Fin 18 => lengthSq (p₂ i.castSucc) (p₂ i.succ)) ∧
      (p₂ 18).1.val ≤ 3 ∧ (p₂ 18).2.val ≤ 3 := by
    unfold p₂
    split_ifs with h
    · exact ⟨hp₁.1, hp₁.2.1, hp₁.2.2, h⟩
    · refine ⟨flipY_nt hp₁.1, ?_, hp₁.2.2, ?_⟩
      · simpa only [Function.comp_apply, flipY_length] using hp₁.2.1
      · simp only [Function.comp_apply, flipY, Fin.val_rev]
        omega
  by_cases h : (p₂ 18).1.val ≤ (p₂ 18).2.val
  · exact ⟨p₂, hp₂.1, hp₂.2.1, h, hp₂.2.2.2⟩
  · refine ⟨swap ∘ p₂, swap_nt hp₂.1, ?_, ?_, hp₂.2.2.1⟩
    · simpa only [Function.comp_apply, swap_length] using hp₂.2.1
    · change (p₂ 18).2.val ≤ (p₂ 18).1.val
      omega

private theorem canonical_root (p : Fin 19 → P) (hp : Nontouching p)
    (hm : StrictMono (fun i : Fin 18 => lengthSq (p i.castSucc) (p i.succ))) :
    ∃ q : Fin 19 → P, Nontouching q ∧
      StrictMono (fun i : Fin 18 => lengthSq (q i.castSucc) (q i.succ)) ∧
      canonical (q 18) ∧ rootOK (q 18) (q 17) = true := by
  obtain ⟨q, hq, hqm, hc⟩ := canonical_path p hp hm
  by_cases h : (q 18).1.val = (q 18).2.val
  · by_cases h' : (q 17).1.val ≤ (q 17).2.val
    · exact ⟨q, hq, hqm, hc, by simp [rootOK, h']⟩
    · refine ⟨swap ∘ q, swap_nt hq, ?_, ?_, ?_⟩
      · simpa only [Function.comp_apply, swap_length] using hqm
      · exact ⟨h.ge, hc.1.trans hc.2⟩
      · have hle : (q 17).2.val ≤ (q 17).1.val := (lt_of_not_ge h').le
        simp [rootOK, swap, hle]
  · exact ⟨q, hq, hqm, hc, by simp [rootOK, h]⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_0 : search 17 36 (0,6) [(0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_1 : search 17 37 (1,6) [(0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_2 : search 17 40 (2,6) [(0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_3 : search 17 41 (4,5) [(0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_4 : search 17 45 (3,6) [(0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_0 : search 16 34 (3,2) [(0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_1 : search 16 34 (5,4) [(0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_2 : search 16 36 (6,7) [(0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_3_0 : search 15 32 (5,5) [(1,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_3_1 : search 15 34 (4,6) [(1,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_3_2 : search 15 34 (6,4) [(1,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_3_3 : search 15 36 (1,7) [(1,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_3_4 : search 15 36 (7,1) [(1,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_3 : search 16 37 (1,1) [(0,7), (0,0)] = false := by
  apply search_step_false (l := [((5,5),32), ((4,6),34), ((6,4),34), ((1,7),36), ((7,1),36)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_5_3_0, check_00_5_3_1, check_00_5_3_2, check_00_5_3_3, check_00_5_3_4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_4 : search 16 37 (6,6) [(0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_0 : search 15 32 (6,5) [(2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_1 : search 15 34 (5,6) [(2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_2 : search 15 34 (7,4) [(2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_3 : search 15 36 (2,7) [(2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_0 : search 14 29 (3,2) [(1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_1 : search 14 29 (6,5) [(1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_2 : search 14 32 (5,3) [(1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_3 : search 14 34 (4,2) [(1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_4 : search 14 34 (6,4) [(1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_5_0 : search 13 26 (2,6) [(7,7), (1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_5_1 : search 13 26 (6,2) [(7,7), (1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_5_2 : search 13 29 (2,5) [(7,7), (1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_5_3 : search 13 29 (5,2) [(7,7), (1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_5_4 : search 13 32 (3,3) [(7,7), (1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_5_5 : search 13 34 (2,4) [(7,7), (1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_5_6 : search 13 34 (4,2) [(7,7), (1,7), (2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4_5 : search 14 36 (7,7) [(1,7), (2,1), (0,7), (0,0)] = false := by
  apply search_step_false (l := [((2,6),26), ((6,2),26), ((2,5),29), ((5,2),29), ((3,3),32), ((2,4),34), ((4,2),34)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_5_5_4_5_0, check_00_5_5_4_5_1, check_00_5_5_4_5_2, check_00_5_5_4_5_3, check_00_5_5_4_5_4, check_00_5_5_4_5_5, check_00_5_5_4_5_6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_4 : search 15 37 (1,7) [(2,1), (0,7), (0,0)] = false := by
  apply search_step_false (l := [((3,2),29), ((6,5),29), ((5,3),32), ((4,2),34), ((6,4),34), ((7,7),36)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_5_5_4_0, check_00_5_5_4_1, check_00_5_5_4_2, check_00_5_5_4_3, check_00_5_5_4_4, check_00_5_5_4_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5_5 : search 15 37 (3,7) [(2,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_5 : search 16 40 (2,1) [(0,7), (0,0)] = false := by
  apply search_step_false (l := [((6,5),32), ((5,6),34), ((7,4),34), ((2,7),36), ((1,7),37), ((3,7),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_5_5_0, check_00_5_5_1, check_00_5_5_2, check_00_5_5_3, check_00_5_5_4, check_00_5_5_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_6 : search 16 40 (6,5) [(0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_7 : search 16 41 (4,2) [(0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_8 : search 16 41 (5,3) [(0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_0 : search 15 32 (7,5) [(3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_1 : search 15 34 (6,6) [(3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_2 : search 15 36 (3,7) [(3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_3 : search 15 37 (2,7) [(3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_4 : search 15 37 (4,7) [(3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_5_0 : search 14 29 (3,2) [(1,7), (3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_5_1 : search 14 29 (6,5) [(1,7), (3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_5_2 : search 14 32 (5,3) [(1,7), (3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_5_3 : search 14 34 (4,2) [(1,7), (3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_5_4 : search 14 34 (6,4) [(1,7), (3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_5_5 : search 14 36 (7,7) [(1,7), (3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_5_6 : search 14 37 (7,6) [(1,7), (3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_5 : search 15 40 (1,7) [(3,1), (0,7), (0,0)] = false := by
  apply search_step_false (l := [((3,2),29), ((6,5),29), ((5,3),32), ((4,2),34), ((6,4),34), ((7,7),36), ((7,6),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_5_9_5_0, check_00_5_9_5_1, check_00_5_9_5_2, check_00_5_9_5_3, check_00_5_9_5_4, check_00_5_9_5_5, check_00_5_9_5_6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_6 : search 15 40 (5,7) [(3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9_7 : search 15 41 (7,6) [(3,1), (0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_9 : search 16 45 (3,1) [(0,7), (0,0)] = false := by
  apply search_step_false (l := [((7,5),32), ((6,6),34), ((3,7),36), ((2,7),37), ((4,7),37), ((1,7),40), ((5,7),40), ((7,6),41)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_5_9_0, check_00_5_9_1, check_00_5_9_2, check_00_5_9_3, check_00_5_9_4, check_00_5_9_5, check_00_5_9_6, check_00_5_9_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5_10 : search 16 45 (6,4) [(0,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_5 : search 17 49 (0,7) [(0,0)] = false := by
  apply search_step_false (l := [((3,2),34), ((5,4),34), ((6,7),36), ((1,1),37), ((6,6),37), ((2,1),40), ((6,5),40), ((4,2),41), ((5,3),41), ((3,1),45), ((6,4),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_5_0, check_00_5_1, check_00_5_2, check_00_5_3, check_00_5_4, check_00_5_5, check_00_5_6, check_00_5_7,
      check_00_5_8, check_00_5_9, check_00_5_10]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_0 : search 16 34 (4,2) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_1 : search 16 34 (6,4) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_2 : search 16 36 (1,1) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_3 : search 16 36 (7,7) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_4 : search 16 37 (0,1) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_5 : search 16 37 (2,1) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_6 : search 16 37 (7,6) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_7 : search 16 40 (3,1) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_8_0 : search 15 32 (3,1) [(7,5), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_8_1 : search 15 34 (2,2) [(7,5), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_8_2 : search 15 34 (4,0) [(7,5), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_8_3 : search 15 36 (1,5) [(7,5), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_8_4 : search 15 37 (1,4) [(7,5), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_8_5 : search 15 37 (1,6) [(7,5), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_8 : search 16 40 (7,5) [(1,7), (0,0)] = false := by
  apply search_step_false (l := [((3,1),32), ((2,2),34), ((4,0),34), ((1,5),36), ((1,4),37), ((1,6),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_6_8_0, check_00_6_8_1, check_00_6_8_2, check_00_6_8_3, check_00_6_8_4, check_00_6_8_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_9 : search 16 41 (5,2) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_10 : search 16 41 (6,3) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_11 : search 16 45 (4,1) [(1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12_0 : search 15 32 (3,0) [(7,4), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12_1 : search 15 34 (2,1) [(7,4), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12_2 : search 15 34 (2,7) [(7,4), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12_3 : search 15 36 (1,4) [(7,4), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12_4 : search 15 37 (1,3) [(7,4), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12_5 : search 15 37 (1,5) [(7,4), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12_6 : search 15 40 (1,2) [(7,4), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12_7 : search 15 40 (1,6) [(7,4), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12_8 : search 15 41 (2,0) [(7,4), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_12 : search 16 45 (7,4) [(1,7), (0,0)] = false := by
  apply search_step_false (l := [((3,0),32), ((2,1),34), ((2,7),34), ((1,4),36), ((1,3),37), ((1,5),37), ((1,2),40), ((1,6),40), ((2,0),41)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_6_12_0, check_00_6_12_1, check_00_6_12_2, check_00_6_12_3, check_00_6_12_4, check_00_6_12_5, check_00_6_12_6, check_00_6_12_7,
      check_00_6_12_8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_0 : search 15 32 (5,4) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_1 : search 15 34 (4,5) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_2 : search 15 34 (6,3) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_3 : search 15 36 (7,0) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_4 : search 15 37 (2,6) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_5 : search 15 37 (7,1) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_6 : search 15 40 (3,6) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_7 : search 15 40 (7,2) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_8 : search 15 41 (5,5) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_9 : search 15 41 (6,4) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_10 : search 15 45 (4,6) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13_11 : search 15 45 (7,3) [(1,0), (1,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6_13 : search 16 49 (1,0) [(1,7), (0,0)] = false := by
  apply search_step_false (l := [((5,4),32), ((4,5),34), ((6,3),34), ((7,0),36), ((2,6),37), ((7,1),37), ((3,6),40), ((7,2),40), ((5,5),41), ((6,4),41), ((4,6),45), ((7,3),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_6_13_0, check_00_6_13_1, check_00_6_13_2, check_00_6_13_3, check_00_6_13_4, check_00_6_13_5, check_00_6_13_6, check_00_6_13_7,
      check_00_6_13_8, check_00_6_13_9, check_00_6_13_10, check_00_6_13_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_6 : search 17 50 (1,7) [(0,0)] = false := by
  apply search_step_false (l := [((4,2),34), ((6,4),34), ((1,1),36), ((7,7),36), ((0,1),37), ((2,1),37), ((7,6),37), ((3,1),40), ((7,5),40), ((5,2),41), ((6,3),41), ((4,1),45), ((7,4),45), ((1,0),49)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_6_0, check_00_6_1, check_00_6_2, check_00_6_3, check_00_6_4, check_00_6_5, check_00_6_6, check_00_6_7,
      check_00_6_8, check_00_6_9, check_00_6_10, check_00_6_11, check_00_6_12, check_00_6_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_7 : search 17 50 (5,5) [(0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_8 : search 17 52 (4,6) [(0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_0 : search 16 34 (5,2) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_1 : search 16 34 (7,4) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_2 : search 16 36 (2,1) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_3 : search 16 37 (1,1) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_4 : search 16 37 (3,1) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_5 : search 16 40 (0,1) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_6 : search 16 40 (4,1) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_7 : search 16 41 (6,2) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_8 : search 16 41 (7,3) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_9 : search 16 45 (5,1) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_10 : search 16 49 (2,0) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_0 : search 15 32 (5,4) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_1 : search 15 34 (4,5) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_2 : search 15 34 (6,3) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_3 : search 15 36 (7,0) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_4 : search 15 37 (2,6) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_5 : search 15 37 (7,1) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_6 : search 15 40 (3,6) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_7 : search 15 40 (7,2) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_8 : search 15 41 (5,5) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_9 : search 15 41 (6,4) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_10 : search 15 45 (4,6) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11_11 : search 15 45 (7,3) [(1,0), (2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_11 : search 16 50 (1,0) [(2,7), (0,0)] = false := by
  apply search_step_false (l := [((5,4),32), ((4,5),34), ((6,3),34), ((7,0),36), ((2,6),37), ((7,1),37), ((3,6),40), ((7,2),40), ((5,5),41), ((6,4),41), ((4,6),45), ((7,3),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_9_11_0, check_00_9_11_1, check_00_9_11_2, check_00_9_11_3, check_00_9_11_4, check_00_9_11_5, check_00_9_11_6, check_00_9_11_7,
      check_00_9_11_8, check_00_9_11_9, check_00_9_11_10, check_00_9_11_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_12 : search 16 50 (3,0) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_13 : search 16 50 (7,2) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9_14 : search 16 52 (6,1) [(2,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_9 : search 17 53 (2,7) [(0,0)] = false := by
  apply search_step_false (l := [((5,2),34), ((7,4),34), ((2,1),36), ((1,1),37), ((3,1),37), ((0,1),40), ((4,1),40), ((6,2),41), ((7,3),41), ((5,1),45), ((2,0),49), ((1,0),50), ((3,0),50), ((7,2),50), ((6,1),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_9_0, check_00_9_1, check_00_9_2, check_00_9_3, check_00_9_4, check_00_9_5, check_00_9_6, check_00_9_7,
      check_00_9_8, check_00_9_9, check_00_9_10, check_00_9_11, check_00_9_12, check_00_9_13, check_00_9_14]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_0 : search 16 34 (0,2) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_1 : search 16 34 (6,2) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_2 : search 16 36 (3,1) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_3 : search 16 37 (2,1) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_4 : search 16 37 (4,1) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_5 : search 16 40 (1,1) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_6 : search 16 40 (5,1) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_7 : search 16 41 (7,2) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_8 : search 16 45 (0,1) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_9 : search 16 45 (6,1) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_10 : search 16 49 (3,0) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_11 : search 16 50 (2,0) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_12 : search 16 50 (4,0) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_13 : search 16 52 (7,1) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_0 : search 15 32 (5,4) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_1 : search 15 34 (4,5) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_2 : search 15 34 (6,3) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_3 : search 15 36 (7,0) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_4 : search 15 37 (7,1) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_5 : search 15 40 (3,6) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_6 : search 15 40 (7,2) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_7 : search 15 41 (5,5) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_8 : search 15 41 (6,4) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_9 : search 15 45 (4,6) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_10 : search 15 45 (7,3) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_11 : search 15 50 (6,5) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_12 : search 15 52 (5,6) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14_13 : search 15 52 (7,4) [(1,0), (3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_14 : search 16 53 (1,0) [(3,7), (0,0)] = false := by
  apply search_step_false (l := [((5,4),32), ((4,5),34), ((6,3),34), ((7,0),36), ((7,1),37), ((3,6),40), ((7,2),40), ((5,5),41), ((6,4),41), ((4,6),45), ((7,3),45), ((6,5),50), ((5,6),52), ((7,4),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_10_14_0, check_00_10_14_1, check_00_10_14_2, check_00_10_14_3, check_00_10_14_4, check_00_10_14_5, check_00_10_14_6, check_00_10_14_7,
      check_00_10_14_8, check_00_10_14_9, check_00_10_14_10, check_00_10_14_11, check_00_10_14_12, check_00_10_14_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10_15 : search 16 53 (5,0) [(3,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_10 : search 17 58 (3,7) [(0,0)] = false := by
  apply search_step_false (l := [((0,2),34), ((6,2),34), ((3,1),36), ((2,1),37), ((4,1),37), ((1,1),40), ((5,1),40), ((7,2),41), ((0,1),45), ((6,1),45), ((3,0),49), ((2,0),50), ((4,0),50), ((7,1),52), ((1,0),53), ((5,0),53)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_10_0, check_00_10_1, check_00_10_2, check_00_10_3, check_00_10_4, check_00_10_5, check_00_10_6, check_00_10_7,
      check_00_10_8, check_00_10_9, check_00_10_10, check_00_10_11, check_00_10_12, check_00_10_13, check_00_10_14, check_00_10_15]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_0 : search 16 34 (0,3) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_1 : search 16 34 (2,1) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_2 : search 16 36 (5,0) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_3 : search 16 37 (4,0) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_4 : search 16 37 (6,0) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_5 : search 16 40 (3,0) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_6 : search 16 40 (7,0) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_7 : search 16 41 (0,2) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_8 : search 16 41 (1,1) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_9 : search 16 45 (2,0) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_10 : search 16 50 (0,1) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11_11 : search 16 52 (1,0) [(5,6), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_11 : search 17 61 (5,6) [(0,0)] = false := by
  apply search_step_false (l := [((0,3),34), ((2,1),34), ((5,0),36), ((4,0),37), ((6,0),37), ((3,0),40), ((7,0),40), ((0,2),41), ((1,1),41), ((2,0),45), ((0,1),50), ((1,0),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_11_0, check_00_11_1, check_00_11_2, check_00_11_3, check_00_11_4, check_00_11_5, check_00_11_6, check_00_11_7,
      check_00_11_8, check_00_11_9, check_00_11_10, check_00_11_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_0 : search 16 34 (1,2) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_1 : search 16 34 (7,2) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_2 : search 16 36 (4,1) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_3 : search 16 37 (3,1) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_4 : search 16 37 (5,1) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_5 : search 16 40 (2,1) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_6 : search 16 40 (6,1) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_7 : search 16 41 (0,2) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_8 : search 16 45 (1,1) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_9 : search 16 45 (7,1) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_10 : search 16 49 (4,0) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_11 : search 16 50 (3,0) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_12 : search 16 50 (5,0) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_13 : search 16 52 (0,1) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_14 : search 16 53 (2,0) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_15 : search 16 53 (6,0) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_0 : search 15 32 (5,4) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_1 : search 15 34 (4,5) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_2 : search 15 34 (6,3) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_3 : search 15 36 (7,0) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_4 : search 15 37 (7,1) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_5 : search 15 40 (7,2) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_6 : search 15 41 (5,5) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_7 : search 15 41 (6,4) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_8 : search 15 45 (4,6) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_9 : search 15 45 (7,3) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_10 : search 15 50 (6,5) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_11 : search 15 52 (5,6) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16_12 : search 15 52 (7,4) [(1,0), (4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_16 : search 16 58 (1,0) [(4,7), (0,0)] = false := by
  apply search_step_false (l := [((5,4),32), ((4,5),34), ((6,3),34), ((7,0),36), ((7,1),37), ((7,2),40), ((5,5),41), ((6,4),41), ((4,6),45), ((7,3),45), ((6,5),50), ((5,6),52), ((7,4),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_12_16_0, check_00_12_16_1, check_00_12_16_2, check_00_12_16_3, check_00_12_16_4, check_00_12_16_5, check_00_12_16_6, check_00_12_16_7,
      check_00_12_16_8, check_00_12_16_9, check_00_12_16_10, check_00_12_16_11, check_00_12_16_12]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12_17 : search 16 58 (7,0) [(4,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_12 : search 17 65 (4,7) [(0,0)] = false := by
  apply search_step_false (l := [((1,2),34), ((7,2),34), ((4,1),36), ((3,1),37), ((5,1),37), ((2,1),40), ((6,1),40), ((0,2),41), ((1,1),45), ((7,1),45), ((4,0),49), ((3,0),50), ((5,0),50), ((0,1),52), ((2,0),53), ((6,0),53), ((1,0),58), ((7,0),58)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_12_0, check_00_12_1, check_00_12_2, check_00_12_3, check_00_12_4, check_00_12_5, check_00_12_6, check_00_12_7,
      check_00_12_8, check_00_12_9, check_00_12_10, check_00_12_11, check_00_12_12, check_00_12_13, check_00_12_14, check_00_12_15,
      check_00_12_16, check_00_12_17]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_13 : search 17 72 (6,6) [(0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_0 : search 16 34 (0,4) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_1 : search 16 34 (2,2) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_2 : search 16 36 (5,1) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_3 : search 16 37 (4,1) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_4 : search 16 37 (6,1) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_5 : search 16 40 (3,1) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_6 : search 16 40 (7,1) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_7 : search 16 41 (0,3) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_8 : search 16 41 (1,2) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_9 : search 16 45 (2,1) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_10 : search 16 49 (5,0) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_11 : search 16 50 (0,2) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_12 : search 16 50 (4,0) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_13 : search 16 50 (6,0) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_0 : search 15 32 (5,5) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_1 : search 15 34 (6,4) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_2 : search 15 36 (7,1) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_3 : search 15 37 (7,0) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_4 : search 15 37 (7,2) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_5 : search 15 40 (7,3) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_6 : search 15 41 (5,6) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_7 : search 15 41 (6,5) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_8 : search 15 45 (7,4) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14_9 : search 15 50 (6,6) [(1,1), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_14 : search 16 52 (1,1) [(5,7), (0,0)] = false := by
  apply search_step_false (l := [((5,5),32), ((6,4),34), ((7,1),36), ((7,0),37), ((7,2),37), ((7,3),40), ((5,6),41), ((6,5),41), ((7,4),45), ((6,6),50)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_14_14_0, check_00_14_14_1, check_00_14_14_2, check_00_14_14_3, check_00_14_14_4, check_00_14_14_5, check_00_14_14_6, check_00_14_14_7,
      check_00_14_14_8, check_00_14_14_9]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_15 : search 16 53 (3,0) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_16 : search 16 53 (7,0) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_17 : search 16 58 (2,0) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_18 : search 16 61 (0,1) [(5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_0 : search 15 32 (5,4) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_1 : search 15 34 (4,5) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_2 : search 15 34 (6,3) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_3 : search 15 36 (7,0) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_4 : search 15 37 (7,1) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_5 : search 15 40 (7,2) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_6 : search 15 41 (5,5) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_7 : search 15 41 (6,4) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_8 : search 15 45 (7,3) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_9 : search 15 50 (6,5) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_10 : search 15 52 (5,6) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_11 : search 15 52 (7,4) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_12 : search 15 61 (6,6) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19_13 : search 15 61 (7,5) [(1,0), (5,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14_19 : search 16 65 (1,0) [(5,7), (0,0)] = false := by
  apply search_step_false (l := [((5,4),32), ((4,5),34), ((6,3),34), ((7,0),36), ((7,1),37), ((7,2),40), ((5,5),41), ((6,4),41), ((7,3),45), ((6,5),50), ((5,6),52), ((7,4),52), ((6,6),61), ((7,5),61)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_14_19_0, check_00_14_19_1, check_00_14_19_2, check_00_14_19_3, check_00_14_19_4, check_00_14_19_5, check_00_14_19_6, check_00_14_19_7,
      check_00_14_19_8, check_00_14_19_9, check_00_14_19_10, check_00_14_19_11, check_00_14_19_12, check_00_14_19_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_14 : search 17 74 (5,7) [(0,0)] = false := by
  apply search_step_false (l := [((0,4),34), ((2,2),34), ((5,1),36), ((4,1),37), ((6,1),37), ((3,1),40), ((7,1),40), ((0,3),41), ((1,2),41), ((2,1),45), ((5,0),49), ((0,2),50), ((4,0),50), ((6,0),50), ((1,1),52), ((3,0),53), ((7,0),53), ((2,0),58), ((0,1),61), ((1,0),65)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_14_0, check_00_14_1, check_00_14_2, check_00_14_3, check_00_14_4, check_00_14_5, check_00_14_6, check_00_14_7,
      check_00_14_8, check_00_14_9, check_00_14_10, check_00_14_11, check_00_14_12, check_00_14_13, check_00_14_14, check_00_14_15,
      check_00_14_16, check_00_14_17, check_00_14_18, check_00_14_19]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_0 : search 16 34 (1,4) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_1 : search 16 34 (3,2) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_2 : search 16 36 (0,7) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_3 : search 16 36 (6,1) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_4 : search 16 37 (0,6) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_5 : search 16 37 (5,1) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_6 : search 16 37 (7,1) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_7 : search 16 40 (0,5) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_8 : search 16 40 (4,1) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_9 : search 16 41 (1,3) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_10 : search 16 41 (2,2) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_11 : search 16 45 (0,4) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_12 : search 16 45 (3,1) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_13 : search 16 49 (6,0) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_14 : search 16 50 (1,2) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_15 : search 16 50 (5,0) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_16 : search 16 50 (7,0) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_17 : search 16 52 (0,3) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_18 : search 16 52 (2,1) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_19 : search 16 53 (4,0) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_20 : search 16 58 (3,0) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_21 : search 16 61 (0,2) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_22 : search 16 61 (1,1) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_23 : search 16 65 (2,0) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_24 : search 16 72 (0,1) [(6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_0 : search 15 32 (5,4) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_1 : search 15 34 (6,3) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_2 : search 15 36 (7,0) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_3 : search 15 37 (7,1) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_4 : search 15 40 (7,2) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_5 : search 15 41 (5,5) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_6 : search 15 41 (6,4) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_7 : search 15 45 (7,3) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_8 : search 15 50 (6,5) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_9 : search 15 52 (7,4) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_10 : search 15 61 (6,6) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_11 : search 15 61 (7,5) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25_12 : search 15 72 (7,6) [(1,0), (6,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15_25 : search 16 74 (1,0) [(6,7), (0,0)] = false := by
  apply search_step_false (l := [((5,4),32), ((6,3),34), ((7,0),36), ((7,1),37), ((7,2),40), ((5,5),41), ((6,4),41), ((7,3),45), ((6,5),50), ((7,4),52), ((6,6),61), ((7,5),61), ((7,6),72)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_15_25_0, check_00_15_25_1, check_00_15_25_2, check_00_15_25_3, check_00_15_25_4, check_00_15_25_5, check_00_15_25_6, check_00_15_25_7,
      check_00_15_25_8, check_00_15_25_9, check_00_15_25_10, check_00_15_25_11, check_00_15_25_12]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_15 : search 17 85 (6,7) [(0,0)] = false := by
  apply search_step_false (l := [((1,4),34), ((3,2),34), ((0,7),36), ((6,1),36), ((0,6),37), ((5,1),37), ((7,1),37), ((0,5),40), ((4,1),40), ((1,3),41), ((2,2),41), ((0,4),45), ((3,1),45), ((6,0),49), ((1,2),50), ((5,0),50), ((7,0),50), ((0,3),52), ((2,1),52), ((4,0),53), ((3,0),58), ((0,2),61), ((1,1),61), ((2,0),65), ((0,1),72), ((1,0),74)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_15_0, check_00_15_1, check_00_15_2, check_00_15_3, check_00_15_4, check_00_15_5, check_00_15_6, check_00_15_7,
      check_00_15_8, check_00_15_9, check_00_15_10, check_00_15_11, check_00_15_12, check_00_15_13, check_00_15_14, check_00_15_15,
      check_00_15_16, check_00_15_17, check_00_15_18, check_00_15_19, check_00_15_20, check_00_15_21, check_00_15_22, check_00_15_23,
      check_00_15_24, check_00_15_25]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_0 : search 16 34 (2,4) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_1 : search 16 34 (4,2) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_2 : search 16 36 (1,7) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_3 : search 16 36 (7,1) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_4 : search 16 37 (1,6) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_5 : search 16 37 (6,1) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_6 : search 16 40 (1,5) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_7 : search 16 40 (5,1) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_8 : search 16 41 (2,3) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_9 : search 16 41 (3,2) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_10 : search 16 45 (1,4) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_11 : search 16 45 (4,1) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_12 : search 16 49 (0,7) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_13 : search 16 49 (7,0) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_14 : search 16 50 (0,6) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_15 : search 16 50 (6,0) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_16 : search 16 52 (1,3) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_17 : search 16 52 (3,1) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_18 : search 16 53 (0,5) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_19 : search 16 53 (5,0) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_20 : search 16 58 (0,4) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_21 : search 16 58 (4,0) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_22 : search 16 61 (1,2) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_23 : search 16 61 (2,1) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_24 : search 16 65 (0,3) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_25 : search 16 65 (3,0) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_26 : search 16 74 (0,2) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_27 : search 16 74 (2,0) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_28 : search 16 85 (0,1) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16_29 : search 16 85 (1,0) [(7,7), (0,0)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00_16 : search 17 98 (7,7) [(0,0)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,2),34), ((1,7),36), ((7,1),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45), ((4,1),45), ((0,7),49), ((7,0),49), ((0,6),50), ((6,0),50), ((1,3),52), ((3,1),52), ((0,5),53), ((5,0),53), ((0,4),58), ((4,0),58), ((1,2),61), ((2,1),61), ((0,3),65), ((3,0),65), ((0,2),74), ((2,0),74), ((0,1),85), ((1,0),85)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_16_0, check_00_16_1, check_00_16_2, check_00_16_3, check_00_16_4, check_00_16_5, check_00_16_6, check_00_16_7,
      check_00_16_8, check_00_16_9, check_00_16_10, check_00_16_11, check_00_16_12, check_00_16_13, check_00_16_14, check_00_16_15,
      check_00_16_16, check_00_16_17, check_00_16_18, check_00_16_19, check_00_16_20, check_00_16_21, check_00_16_22, check_00_16_23,
      check_00_16_24, check_00_16_25, check_00_16_26, check_00_16_27, check_00_16_28, check_00_16_29]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_00 : search 18 99 (0,0) [] = false := by
  apply search_step_false (l := [((0,6),36), ((1,6),37), ((2,6),40), ((4,5),41), ((3,6),45), ((0,7),49), ((1,7),50), ((5,5),50), ((4,6),52), ((2,7),53), ((3,7),58), ((5,6),61), ((4,7),65), ((6,6),72), ((5,7),74), ((6,7),85), ((7,7),98)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_00_0, check_00_1, check_00_2, check_00_3, check_00_4, check_00_5, check_00_6, check_00_7,
      check_00_8, check_00_9, check_00_10, check_00_11, check_00_12, check_00_13, check_00_14, check_00_15,
      check_00_16]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_0 : search 17 36 (0,7) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_1 : search 17 36 (6,1) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_2 : search 17 37 (1,7) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_3 : search 17 37 (6,0) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_4 : search 17 37 (6,2) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_5 : search 17 40 (2,7) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_6 : search 17 40 (6,3) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_7 : search 17 41 (4,6) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_8 : search 17 41 (5,5) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_9_0 : search 16 34 (0,2) [(3,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_9_1 : search 16 34 (6,2) [(3,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_9_2 : search 16 36 (3,1) [(3,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_9_3 : search 16 37 (2,1) [(3,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_9_4 : search 16 37 (4,1) [(3,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_9_5 : search 16 40 (1,1) [(3,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_9_6 : search 16 40 (5,1) [(3,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_9_7 : search 16 41 (7,2) [(3,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_9 : search 17 45 (3,7) [(0,1)] = false := by
  apply search_step_false (l := [((0,2),34), ((6,2),34), ((3,1),36), ((2,1),37), ((4,1),37), ((1,1),40), ((5,1),40), ((7,2),41)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_9_0, check_01_9_1, check_01_9_2, check_01_9_3, check_01_9_4, check_01_9_5, check_01_9_6, check_01_9_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_10 : search 17 45 (6,4) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_0 : search 16 34 (2,4) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_1 : search 16 34 (4,6) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_2 : search 16 36 (7,7) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_3 : search 16 37 (1,0) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_4 : search 16 37 (1,2) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_5 : search 16 37 (6,7) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_6 : search 16 40 (1,3) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_7 : search 16 40 (5,7) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_8 : search 16 41 (2,5) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_9 : search 16 41 (3,6) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_10 : search 16 45 (1,4) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11_11 : search 16 45 (4,7) [(7,1), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_11 : search 17 49 (7,1) [(0,1)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,6),34), ((7,7),36), ((1,0),37), ((1,2),37), ((6,7),37), ((1,3),40), ((5,7),40), ((2,5),41), ((3,6),41), ((1,4),45), ((4,7),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_11_0, check_01_11_1, check_01_11_2, check_01_11_3, check_01_11_4, check_01_11_5, check_01_11_6, check_01_11_7,
      check_01_11_8, check_01_11_9, check_01_11_10, check_01_11_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_12 : search 17 50 (5,6) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_0 : search 16 34 (2,3) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_1 : search 16 34 (4,5) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_2 : search 16 36 (1,0) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_3 : search 16 36 (7,6) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_4 : search 16 37 (1,1) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_5 : search 16 37 (6,6) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_0 : search 15 32 (5,6) [(1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_1 : search 15 34 (4,7) [(1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_2 : search 15 34 (6,5) [(1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_3 : search 15 36 (7,2) [(1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_0 : search 14 29 (2,3) [(7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_1 : search 14 29 (5,6) [(7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_2 : search 14 32 (3,5) [(7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_3 : search 14 34 (2,4) [(7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_4 : search 14 34 (4,6) [(7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_5_0 : search 13 26 (2,6) [(7,7), (7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_5_1 : search 13 26 (6,2) [(7,7), (7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_5_2 : search 13 29 (2,5) [(7,7), (7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_5_3 : search 13 29 (5,2) [(7,7), (7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_5_4 : search 13 32 (3,3) [(7,7), (7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_5_5 : search 13 34 (2,4) [(7,7), (7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_5_6 : search 13 34 (4,2) [(7,7), (7,1), (1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4_5 : search 14 36 (7,7) [(7,1), (1,2), (7,0), (0,1)] = false := by
  apply search_step_false (l := [((2,6),26), ((6,2),26), ((2,5),29), ((5,2),29), ((3,3),32), ((2,4),34), ((4,2),34)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_6_4_5_0, check_01_13_6_4_5_1, check_01_13_6_4_5_2, check_01_13_6_4_5_3, check_01_13_6_4_5_4, check_01_13_6_4_5_5, check_01_13_6_4_5_6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_4 : search 15 37 (7,1) [(1,2), (7,0), (0,1)] = false := by
  apply search_step_false (l := [((2,3),29), ((5,6),29), ((3,5),32), ((2,4),34), ((4,6),34), ((7,7),36)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_6_4_0, check_01_13_6_4_1, check_01_13_6_4_2, check_01_13_6_4_3, check_01_13_6_4_4, check_01_13_6_4_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6_5 : search 15 37 (7,3) [(1,2), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_6 : search 16 40 (1,2) [(7,0), (0,1)] = false := by
  apply search_step_false (l := [((5,6),32), ((4,7),34), ((6,5),34), ((7,2),36), ((7,1),37), ((7,3),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_6_0, check_01_13_6_1, check_01_13_6_2, check_01_13_6_3, check_01_13_6_4, check_01_13_6_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_7 : search 16 40 (5,6) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_8 : search 16 41 (2,4) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_9 : search 16 41 (3,5) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_0 : search 15 32 (5,7) [(1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_1 : search 15 34 (6,6) [(1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_2 : search 15 36 (7,3) [(1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_3 : search 15 37 (7,2) [(1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_4 : search 15 37 (7,4) [(1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_5_0 : search 14 29 (2,3) [(7,1), (1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_5_1 : search 14 29 (5,6) [(7,1), (1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_5_2 : search 14 32 (3,5) [(7,1), (1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_5_3 : search 14 34 (2,4) [(7,1), (1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_5_4 : search 14 34 (4,6) [(7,1), (1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_5_5 : search 14 36 (7,7) [(7,1), (1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_5_6 : search 14 37 (6,7) [(7,1), (1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_5 : search 15 40 (7,1) [(1,3), (7,0), (0,1)] = false := by
  apply search_step_false (l := [((2,3),29), ((5,6),29), ((3,5),32), ((2,4),34), ((4,6),34), ((7,7),36), ((6,7),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_10_5_0, check_01_13_10_5_1, check_01_13_10_5_2, check_01_13_10_5_3, check_01_13_10_5_4, check_01_13_10_5_5, check_01_13_10_5_6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_6 : search 15 40 (7,5) [(1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10_7 : search 15 41 (6,7) [(1,3), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_10 : search 16 45 (1,3) [(7,0), (0,1)] = false := by
  apply search_step_false (l := [((5,7),32), ((6,6),34), ((7,3),36), ((7,2),37), ((7,4),37), ((7,1),40), ((7,5),40), ((6,7),41)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_10_0, check_01_13_10_1, check_01_13_10_2, check_01_13_10_3, check_01_13_10_4, check_01_13_10_5, check_01_13_10_6, check_01_13_10_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_11 : search 16 45 (4,6) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_12 : search 16 49 (0,0) [(7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_0 : search 15 32 (3,3) [(7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_1 : search 15 34 (2,4) [(7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_2 : search 15 34 (4,2) [(7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_3 : search 15 36 (1,7) [(7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_4 : search 15 37 (1,6) [(7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_5_0 : search 14 29 (1,3) [(6,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_5_1 : search 14 29 (4,6) [(6,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_5_2 : search 14 32 (2,5) [(6,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_5_3 : search 14 34 (1,4) [(6,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_5_4 : search 14 34 (3,6) [(6,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_5_5 : search 14 36 (6,7) [(6,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_5 : search 15 37 (6,1) [(7,7), (7,0), (0,1)] = false := by
  apply search_step_false (l := [((1,3),29), ((4,6),29), ((2,5),32), ((1,4),34), ((3,6),34), ((6,7),36)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_13_5_0, check_01_13_13_5_1, check_01_13_13_5_2, check_01_13_13_5_3, check_01_13_13_5_4, check_01_13_13_5_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_6 : search 15 40 (1,5) [(7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_0 : search 14 29 (0,3) [(5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_1 : search 14 29 (3,6) [(5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_2 : search 14 32 (1,5) [(5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_3 : search 14 34 (0,4) [(5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_4 : search 14 34 (2,6) [(5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_5 : search 14 36 (5,7) [(5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_6 : search 14 37 (4,7) [(5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_7_0 : search 13 26 (1,6) [(6,7), (5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_7_1 : search 13 26 (5,2) [(6,7), (5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_7_2 : search 13 29 (1,5) [(6,7), (5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_7_3 : search 13 29 (4,2) [(6,7), (5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_7_4 : search 13 32 (2,3) [(6,7), (5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_7_5 : search 13 34 (1,4) [(6,7), (5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_7_6 : search 13 34 (3,2) [(6,7), (5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_7_7 : search 13 36 (0,7) [(6,7), (5,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7_7 : search 14 37 (6,7) [(5,1), (7,7), (7,0), (0,1)] = false := by
  apply search_step_false (l := [((1,6),26), ((5,2),26), ((1,5),29), ((4,2),29), ((2,3),32), ((1,4),34), ((3,2),34), ((0,7),36)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_13_7_7_0, check_01_13_13_7_7_1, check_01_13_13_7_7_2, check_01_13_13_7_7_3, check_01_13_13_7_7_4, check_01_13_13_7_7_5, check_01_13_13_7_7_6, check_01_13_13_7_7_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_7 : search 15 40 (5,1) [(7,7), (7,0), (0,1)] = false := by
  apply search_step_false (l := [((0,3),29), ((3,6),29), ((1,5),32), ((0,4),34), ((2,6),34), ((5,7),36), ((4,7),37), ((6,7),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_13_7_0, check_01_13_13_7_1, check_01_13_13_7_2, check_01_13_13_7_3, check_01_13_13_7_4, check_01_13_13_7_5, check_01_13_13_7_6, check_01_13_13_7_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_8 : search 15 41 (2,3) [(7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_9 : search 15 41 (3,2) [(7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_10 : search 15 45 (1,4) [(7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_0 : search 14 29 (2,6) [(4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_1 : search 14 29 (6,6) [(4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_2 : search 14 32 (0,5) [(4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_3 : search 14 34 (1,6) [(4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_4 : search 14 36 (4,7) [(4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_5 : search 14 37 (3,7) [(4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_6 : search 14 37 (5,7) [(4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_7 : search 14 40 (2,7) [(4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_8_0 : search 13 26 (1,6) [(6,7), (4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_8_1 : search 13 29 (1,5) [(6,7), (4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_8_2 : search 13 29 (4,2) [(6,7), (4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_8_3 : search 13 32 (2,3) [(6,7), (4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_8_4 : search 13 34 (1,4) [(6,7), (4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_8_5 : search 13 34 (3,2) [(6,7), (4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_8_6 : search 13 36 (0,7) [(6,7), (4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_8_7 : search 13 37 (0,6) [(6,7), (4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_8 : search 14 40 (6,7) [(4,1), (7,7), (7,0), (0,1)] = false := by
  apply search_step_false (l := [((1,6),26), ((1,5),29), ((4,2),29), ((2,3),32), ((1,4),34), ((3,2),34), ((0,7),36), ((0,6),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_13_11_8_0, check_01_13_13_11_8_1, check_01_13_13_11_8_2, check_01_13_13_11_8_3, check_01_13_13_11_8_4, check_01_13_13_11_8_5, check_01_13_13_11_8_6, check_01_13_13_11_8_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11_9 : search 14 41 (0,6) [(4,1), (7,7), (7,0), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13_11 : search 15 45 (4,1) [(7,7), (7,0), (0,1)] = false := by
  apply search_step_false (l := [((2,6),29), ((6,6),29), ((0,5),32), ((1,6),34), ((4,7),36), ((3,7),37), ((5,7),37), ((2,7),40), ((6,7),40), ((0,6),41)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_13_11_0, check_01_13_13_11_1, check_01_13_13_11_2, check_01_13_13_11_3, check_01_13_13_11_4, check_01_13_13_11_5, check_01_13_13_11_6, check_01_13_13_11_7,
      check_01_13_13_11_8, check_01_13_13_11_9]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13_13 : search 16 49 (7,7) [(7,0), (0,1)] = false := by
  apply search_step_false (l := [((3,3),32), ((2,4),34), ((4,2),34), ((1,7),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45), ((4,1),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_13_0, check_01_13_13_1, check_01_13_13_2, check_01_13_13_3, check_01_13_13_4, check_01_13_13_5, check_01_13_13_6, check_01_13_13_7,
      check_01_13_13_8, check_01_13_13_9, check_01_13_13_10, check_01_13_13_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_13 : search 17 50 (7,0) [(0,1)] = false := by
  apply search_step_false (l := [((2,3),34), ((4,5),34), ((1,0),36), ((7,6),36), ((1,1),37), ((6,6),37), ((1,2),40), ((5,6),40), ((2,4),41), ((3,5),41), ((1,3),45), ((4,6),45), ((0,0),49), ((7,7),49)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_13_0, check_01_13_1, check_01_13_2, check_01_13_3, check_01_13_4, check_01_13_5, check_01_13_6, check_01_13_7,
      check_01_13_8, check_01_13_9, check_01_13_10, check_01_13_11, check_01_13_12, check_01_13_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_0 : search 16 34 (2,5) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_1 : search 16 34 (4,7) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_2 : search 16 36 (1,2) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_3 : search 16 37 (1,1) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_4 : search 16 37 (1,3) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_5 : search 16 40 (1,0) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_6 : search 16 40 (1,4) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_7 : search 16 41 (2,6) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_8 : search 16 41 (3,7) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_9 : search 16 45 (1,5) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14_10 : search 16 49 (0,2) [(7,2), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_14 : search 17 50 (7,2) [(0,1)] = false := by
  apply search_step_false (l := [((2,5),34), ((4,7),34), ((1,2),36), ((1,1),37), ((1,3),37), ((1,0),40), ((1,4),40), ((2,6),41), ((3,7),41), ((1,5),45), ((0,2),49)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_14_0, check_01_14_1, check_01_14_2, check_01_14_3, check_01_14_4, check_01_14_5, check_01_14_6, check_01_14_7,
      check_01_14_8, check_01_14_9, check_01_14_10]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_0 : search 16 34 (1,2) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_1 : search 16 34 (7,2) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_2 : search 16 36 (4,1) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_3 : search 16 37 (3,1) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_4 : search 16 37 (5,1) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_5 : search 16 40 (2,1) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_6 : search 16 40 (6,1) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_7 : search 16 41 (0,2) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_8 : search 16 45 (1,1) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_9 : search 16 45 (7,1) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_10 : search 16 49 (4,0) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_11 : search 16 50 (3,0) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15_12 : search 16 50 (5,0) [(4,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_15 : search 17 52 (4,7) [(0,1)] = false := by
  apply search_step_false (l := [((1,2),34), ((7,2),34), ((4,1),36), ((3,1),37), ((5,1),37), ((2,1),40), ((6,1),40), ((0,2),41), ((1,1),45), ((7,1),45), ((4,0),49), ((3,0),50), ((5,0),50)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_15_0, check_01_15_1, check_01_15_2, check_01_15_3, check_01_15_4, check_01_15_5, check_01_15_6, check_01_15_7,
      check_01_15_8, check_01_15_9, check_01_15_10, check_01_15_11, check_01_15_12]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_16 : search 17 52 (6,5) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_0 : search 16 34 (2,0) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_1 : search 16 34 (2,6) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_2 : search 16 36 (1,3) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_3 : search 16 37 (1,2) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_4 : search 16 37 (1,4) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_5 : search 16 40 (1,1) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_6 : search 16 40 (1,5) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_7 : search 16 41 (2,7) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_8 : search 16 45 (1,0) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_9 : search 16 45 (1,6) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_10 : search 16 49 (0,3) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_11 : search 16 50 (0,2) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_12 : search 16 50 (0,4) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17_13 : search 16 52 (1,7) [(7,3), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_17 : search 17 53 (7,3) [(0,1)] = false := by
  apply search_step_false (l := [((2,0),34), ((2,6),34), ((1,3),36), ((1,2),37), ((1,4),37), ((1,1),40), ((1,5),40), ((2,7),41), ((1,0),45), ((1,6),45), ((0,3),49), ((0,2),50), ((0,4),50), ((1,7),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_17_0, check_01_17_1, check_01_17_2, check_01_17_3, check_01_17_4, check_01_17_5, check_01_17_6, check_01_17_7,
      check_01_17_8, check_01_17_9, check_01_17_10, check_01_17_11, check_01_17_12, check_01_17_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_0 : search 16 34 (2,1) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_1 : search 16 34 (2,7) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_2 : search 16 36 (1,4) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_3 : search 16 37 (1,3) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_4 : search 16 37 (1,5) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_5 : search 16 40 (1,2) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_6 : search 16 40 (1,6) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_7 : search 16 41 (2,0) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_8 : search 16 45 (1,1) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_9 : search 16 45 (1,7) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_10 : search 16 49 (0,4) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_11 : search 16 50 (0,3) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_12 : search 16 50 (0,5) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_13 : search 16 52 (1,0) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_14 : search 16 53 (0,2) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18_15 : search 16 53 (0,6) [(7,4), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_18 : search 17 58 (7,4) [(0,1)] = false := by
  apply search_step_false (l := [((2,1),34), ((2,7),34), ((1,4),36), ((1,3),37), ((1,5),37), ((1,2),40), ((1,6),40), ((2,0),41), ((1,1),45), ((1,7),45), ((0,4),49), ((0,3),50), ((0,5),50), ((1,0),52), ((0,2),53), ((0,6),53)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_18_0, check_01_18_1, check_01_18_2, check_01_18_3, check_01_18_4, check_01_18_5, check_01_18_6, check_01_18_7,
      check_01_18_8, check_01_18_9, check_01_18_10, check_01_18_11, check_01_18_12, check_01_18_13, check_01_18_14, check_01_18_15]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_0 : search 16 34 (0,4) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_1 : search 16 34 (2,2) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_2 : search 16 36 (5,1) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_3 : search 16 37 (4,1) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_4 : search 16 37 (6,1) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_5 : search 16 40 (3,1) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_6 : search 16 40 (7,1) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_7 : search 16 41 (0,3) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_8 : search 16 41 (1,2) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_9 : search 16 45 (2,1) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_10 : search 16 49 (5,0) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_11 : search 16 50 (0,2) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_12 : search 16 50 (4,0) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_13 : search 16 50 (6,0) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_0 : search 15 32 (5,5) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_1 : search 15 34 (6,4) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_2 : search 15 36 (7,1) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_3 : search 15 37 (7,0) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_4 : search 15 37 (7,2) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_5 : search 15 40 (7,3) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_6 : search 15 41 (5,6) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_7 : search 15 41 (6,5) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_8 : search 15 45 (7,4) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14_9 : search 15 50 (6,6) [(1,1), (5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_14 : search 16 52 (1,1) [(5,7), (0,1)] = false := by
  apply search_step_false (l := [((5,5),32), ((6,4),34), ((7,1),36), ((7,0),37), ((7,2),37), ((7,3),40), ((5,6),41), ((6,5),41), ((7,4),45), ((6,6),50)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_19_14_0, check_01_19_14_1, check_01_19_14_2, check_01_19_14_3, check_01_19_14_4, check_01_19_14_5, check_01_19_14_6, check_01_19_14_7,
      check_01_19_14_8, check_01_19_14_9]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_15 : search 16 53 (3,0) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_16 : search 16 53 (7,0) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19_17 : search 16 58 (2,0) [(5,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_19 : search 17 61 (5,7) [(0,1)] = false := by
  apply search_step_false (l := [((0,4),34), ((2,2),34), ((5,1),36), ((4,1),37), ((6,1),37), ((3,1),40), ((7,1),40), ((0,3),41), ((1,2),41), ((2,1),45), ((5,0),49), ((0,2),50), ((4,0),50), ((6,0),50), ((1,1),52), ((3,0),53), ((7,0),53), ((2,0),58)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_19_0, check_01_19_1, check_01_19_2, check_01_19_3, check_01_19_4, check_01_19_5, check_01_19_6, check_01_19_7,
      check_01_19_8, check_01_19_9, check_01_19_10, check_01_19_11, check_01_19_12, check_01_19_13, check_01_19_14, check_01_19_15,
      check_01_19_16, check_01_19_17]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_20 : search 17 61 (6,6) [(0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_0 : search 16 34 (2,2) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_1 : search 16 34 (4,0) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_2 : search 16 36 (1,5) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_3 : search 16 37 (1,4) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_4 : search 16 37 (1,6) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_5 : search 16 40 (1,3) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_6 : search 16 40 (1,7) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_7 : search 16 41 (2,1) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_8 : search 16 41 (3,0) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_9 : search 16 45 (1,2) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_10 : search 16 49 (0,5) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_11 : search 16 50 (0,4) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_12 : search 16 50 (0,6) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_13 : search 16 50 (2,0) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_14 : search 16 52 (1,1) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_15 : search 16 53 (0,3) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_16 : search 16 53 (0,7) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_17 : search 16 58 (0,2) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21_18 : search 16 61 (1,0) [(7,5), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_21 : search 17 65 (7,5) [(0,1)] = false := by
  apply search_step_false (l := [((2,2),34), ((4,0),34), ((1,5),36), ((1,4),37), ((1,6),37), ((1,3),40), ((1,7),40), ((2,1),41), ((3,0),41), ((1,2),45), ((0,5),49), ((0,4),50), ((0,6),50), ((2,0),50), ((1,1),52), ((0,3),53), ((0,7),53), ((0,2),58), ((1,0),61)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_21_0, check_01_21_1, check_01_21_2, check_01_21_3, check_01_21_4, check_01_21_5, check_01_21_6, check_01_21_7,
      check_01_21_8, check_01_21_9, check_01_21_10, check_01_21_11, check_01_21_12, check_01_21_13, check_01_21_14, check_01_21_15,
      check_01_21_16, check_01_21_17, check_01_21_18]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_0 : search 16 34 (1,4) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_1 : search 16 34 (3,2) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_2 : search 16 36 (0,7) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_3 : search 16 36 (6,1) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_4 : search 16 37 (0,6) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_5 : search 16 37 (5,1) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_6 : search 16 37 (7,1) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_7 : search 16 40 (0,5) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_8 : search 16 40 (4,1) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_9 : search 16 41 (1,3) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_10 : search 16 41 (2,2) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_11 : search 16 45 (0,4) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_12 : search 16 45 (3,1) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_13 : search 16 49 (6,0) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_14 : search 16 50 (5,0) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_15 : search 16 50 (7,0) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_16 : search 16 52 (0,3) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_17 : search 16 52 (2,1) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_18 : search 16 53 (4,0) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_19 : search 16 58 (3,0) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_20 : search 16 61 (0,2) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_21 : search 16 61 (1,1) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22_22 : search 16 65 (2,0) [(6,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_22 : search 17 72 (6,7) [(0,1)] = false := by
  apply search_step_false (l := [((1,4),34), ((3,2),34), ((0,7),36), ((6,1),36), ((0,6),37), ((5,1),37), ((7,1),37), ((0,5),40), ((4,1),40), ((1,3),41), ((2,2),41), ((0,4),45), ((3,1),45), ((6,0),49), ((5,0),50), ((7,0),50), ((0,3),52), ((2,1),52), ((4,0),53), ((3,0),58), ((0,2),61), ((1,1),61), ((2,0),65)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_22_0, check_01_22_1, check_01_22_2, check_01_22_3, check_01_22_4, check_01_22_5, check_01_22_6, check_01_22_7,
      check_01_22_8, check_01_22_9, check_01_22_10, check_01_22_11, check_01_22_12, check_01_22_13, check_01_22_14, check_01_22_15,
      check_01_22_16, check_01_22_17, check_01_22_18, check_01_22_19, check_01_22_20, check_01_22_21, check_01_22_22]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_0 : search 16 34 (2,3) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_1 : search 16 34 (4,1) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_2 : search 16 36 (1,6) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_3 : search 16 36 (7,0) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_4 : search 16 37 (1,5) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_5 : search 16 37 (1,7) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_6 : search 16 37 (6,0) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_7 : search 16 40 (1,4) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_8 : search 16 40 (5,0) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_9 : search 16 41 (2,2) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_10 : search 16 41 (3,1) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_11 : search 16 45 (1,3) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_12 : search 16 45 (4,0) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_13 : search 16 49 (0,6) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_14 : search 16 50 (0,5) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_15 : search 16 50 (0,7) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_16 : search 16 50 (2,1) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_17 : search 16 52 (1,2) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_18 : search 16 52 (3,0) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_19 : search 16 53 (0,4) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_20 : search 16 58 (0,3) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_21 : search 16 61 (1,1) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_22 : search 16 61 (2,0) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_23 : search 16 65 (0,2) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23_24 : search 16 72 (1,0) [(7,6), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_23 : search 17 74 (7,6) [(0,1)] = false := by
  apply search_step_false (l := [((2,3),34), ((4,1),34), ((1,6),36), ((7,0),36), ((1,5),37), ((1,7),37), ((6,0),37), ((1,4),40), ((5,0),40), ((2,2),41), ((3,1),41), ((1,3),45), ((4,0),45), ((0,6),49), ((0,5),50), ((0,7),50), ((2,1),50), ((1,2),52), ((3,0),52), ((0,4),53), ((0,3),58), ((1,1),61), ((2,0),61), ((0,2),65), ((1,0),72)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_23_0, check_01_23_1, check_01_23_2, check_01_23_3, check_01_23_4, check_01_23_5, check_01_23_6, check_01_23_7,
      check_01_23_8, check_01_23_9, check_01_23_10, check_01_23_11, check_01_23_12, check_01_23_13, check_01_23_14, check_01_23_15,
      check_01_23_16, check_01_23_17, check_01_23_18, check_01_23_19, check_01_23_20, check_01_23_21, check_01_23_22, check_01_23_23,
      check_01_23_24]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_0 : search 16 34 (2,4) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_1 : search 16 34 (4,2) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_2 : search 16 36 (1,7) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_3 : search 16 36 (7,1) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_4 : search 16 37 (1,6) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_5 : search 16 37 (6,1) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_6 : search 16 40 (1,5) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_7 : search 16 40 (5,1) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_8 : search 16 41 (2,3) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_9 : search 16 41 (3,2) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_10 : search 16 45 (1,4) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_11 : search 16 45 (4,1) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_12 : search 16 49 (0,7) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_13 : search 16 49 (7,0) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_14 : search 16 50 (0,6) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_15 : search 16 50 (2,2) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_16 : search 16 50 (6,0) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_17 : search 16 52 (1,3) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_18 : search 16 52 (3,1) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_19 : search 16 53 (0,5) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_20 : search 16 53 (5,0) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_21 : search 16 58 (0,4) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_22 : search 16 58 (4,0) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_23 : search 16 61 (1,2) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_24 : search 16 61 (2,1) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_25 : search 16 65 (0,3) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_26 : search 16 65 (3,0) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_27 : search 16 72 (1,1) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_28 : search 16 74 (0,2) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24_29 : search 16 74 (2,0) [(7,7), (0,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01_24 : search 17 85 (7,7) [(0,1)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,2),34), ((1,7),36), ((7,1),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45), ((4,1),45), ((0,7),49), ((7,0),49), ((0,6),50), ((2,2),50), ((6,0),50), ((1,3),52), ((3,1),52), ((0,5),53), ((5,0),53), ((0,4),58), ((4,0),58), ((1,2),61), ((2,1),61), ((0,3),65), ((3,0),65), ((1,1),72), ((0,2),74), ((2,0),74)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_24_0, check_01_24_1, check_01_24_2, check_01_24_3, check_01_24_4, check_01_24_5, check_01_24_6, check_01_24_7,
      check_01_24_8, check_01_24_9, check_01_24_10, check_01_24_11, check_01_24_12, check_01_24_13, check_01_24_14, check_01_24_15,
      check_01_24_16, check_01_24_17, check_01_24_18, check_01_24_19, check_01_24_20, check_01_24_21, check_01_24_22, check_01_24_23,
      check_01_24_24, check_01_24_25, check_01_24_26, check_01_24_27, check_01_24_28, check_01_24_29]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_01 : search 18 99 (0,1) [] = false := by
  apply search_step_false (l := [((0,7),36), ((6,1),36), ((1,7),37), ((6,0),37), ((6,2),37), ((2,7),40), ((6,3),40), ((4,6),41), ((5,5),41), ((3,7),45), ((6,4),45), ((7,1),49), ((5,6),50), ((7,0),50), ((7,2),50), ((4,7),52), ((6,5),52), ((7,3),53), ((7,4),58), ((5,7),61), ((6,6),61), ((7,5),65), ((6,7),72), ((7,6),74), ((7,7),85)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_01_0, check_01_1, check_01_2, check_01_3, check_01_4, check_01_5, check_01_6, check_01_7,
      check_01_8, check_01_9, check_01_10, check_01_11, check_01_12, check_01_13, check_01_14, check_01_15,
      check_01_16, check_01_17, check_01_18, check_01_19, check_01_20, check_01_21, check_01_22, check_01_23,
      check_01_24]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_0 : search 17 36 (6,2) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_1 : search 17 37 (6,1) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_2 : search 17 37 (6,3) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_3 : search 17 40 (6,0) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_4 : search 17 40 (6,4) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_5 : search 17 41 (4,7) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_6 : search 17 41 (5,6) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_7 : search 17 45 (6,5) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_8 : search 17 49 (7,2) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_9 : search 17 50 (5,7) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_0 : search 16 34 (2,4) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_1 : search 16 34 (4,6) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_2 : search 16 36 (1,1) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_3 : search 16 36 (7,7) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_4 : search 16 37 (1,0) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_5 : search 16 37 (1,2) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_6 : search 16 37 (6,7) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_7 : search 16 40 (1,3) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_8 : search 16 40 (5,7) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_9 : search 16 41 (2,5) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_10 : search 16 41 (3,6) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_11 : search 16 45 (1,4) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_12 : search 16 45 (4,7) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10_13 : search 16 49 (0,1) [(7,1), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_10 : search 17 50 (7,1) [(0,2)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,6),34), ((1,1),36), ((7,7),36), ((1,0),37), ((1,2),37), ((6,7),37), ((1,3),40), ((5,7),40), ((2,5),41), ((3,6),41), ((1,4),45), ((4,7),45), ((0,1),49)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_10_0, check_02_10_1, check_02_10_2, check_02_10_3, check_02_10_4, check_02_10_5, check_02_10_6, check_02_10_7,
      check_02_10_8, check_02_10_9, check_02_10_10, check_02_10_11, check_02_10_12, check_02_10_13]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_11 : search 17 50 (7,3) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_12 : search 17 52 (6,6) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_0 : search 16 34 (2,3) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_1 : search 16 34 (4,5) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_2 : search 16 36 (1,0) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_3 : search 16 36 (7,6) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_4 : search 16 37 (1,1) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_5 : search 16 37 (6,6) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_0 : search 15 32 (5,6) [(1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_1 : search 15 34 (4,7) [(1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_2 : search 15 34 (6,5) [(1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_3 : search 15 36 (7,2) [(1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_0 : search 14 29 (2,3) [(7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_1 : search 14 29 (5,6) [(7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_2 : search 14 32 (3,5) [(7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_3 : search 14 34 (2,4) [(7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_4 : search 14 34 (4,6) [(7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_5_0 : search 13 26 (2,6) [(7,7), (7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_5_1 : search 13 26 (6,2) [(7,7), (7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_5_2 : search 13 29 (2,5) [(7,7), (7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_5_3 : search 13 29 (5,2) [(7,7), (7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_5_4 : search 13 32 (3,3) [(7,7), (7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_5_5 : search 13 34 (2,4) [(7,7), (7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_5_6 : search 13 34 (4,2) [(7,7), (7,1), (1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4_5 : search 14 36 (7,7) [(7,1), (1,2), (7,0), (0,2)] = false := by
  apply search_step_false (l := [((2,6),26), ((6,2),26), ((2,5),29), ((5,2),29), ((3,3),32), ((2,4),34), ((4,2),34)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_6_4_5_0, check_02_13_6_4_5_1, check_02_13_6_4_5_2, check_02_13_6_4_5_3, check_02_13_6_4_5_4, check_02_13_6_4_5_5, check_02_13_6_4_5_6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_4 : search 15 37 (7,1) [(1,2), (7,0), (0,2)] = false := by
  apply search_step_false (l := [((2,3),29), ((5,6),29), ((3,5),32), ((2,4),34), ((4,6),34), ((7,7),36)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_6_4_0, check_02_13_6_4_1, check_02_13_6_4_2, check_02_13_6_4_3, check_02_13_6_4_4, check_02_13_6_4_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6_5 : search 15 37 (7,3) [(1,2), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_6 : search 16 40 (1,2) [(7,0), (0,2)] = false := by
  apply search_step_false (l := [((5,6),32), ((4,7),34), ((6,5),34), ((7,2),36), ((7,1),37), ((7,3),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_6_0, check_02_13_6_1, check_02_13_6_2, check_02_13_6_3, check_02_13_6_4, check_02_13_6_5]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_7 : search 16 40 (5,6) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_8 : search 16 41 (2,4) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_9 : search 16 41 (3,5) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_10_0 : search 15 32 (5,7) [(1,3), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_10_1 : search 15 34 (6,6) [(1,3), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_10_2 : search 15 36 (7,3) [(1,3), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_10_3 : search 15 37 (7,2) [(1,3), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_10_4 : search 15 37 (7,4) [(1,3), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_10_5 : search 15 40 (7,1) [(1,3), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_10_6 : search 15 40 (7,5) [(1,3), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_10_7 : search 15 41 (6,7) [(1,3), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_10 : search 16 45 (1,3) [(7,0), (0,2)] = false := by
  apply search_step_false (l := [((5,7),32), ((6,6),34), ((7,3),36), ((7,2),37), ((7,4),37), ((7,1),40), ((7,5),40), ((6,7),41)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_10_0, check_02_13_10_1, check_02_13_10_2, check_02_13_10_3, check_02_13_10_4, check_02_13_10_5, check_02_13_10_6, check_02_13_10_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_11 : search 16 45 (4,6) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_12 : search 16 49 (0,0) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_0 : search 15 32 (3,3) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_1 : search 15 34 (2,4) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_2 : search 15 34 (4,2) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_3 : search 15 36 (1,7) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_4 : search 15 37 (1,6) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_5 : search 15 37 (6,1) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_6 : search 15 40 (1,5) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_0 : search 14 29 (0,3) [(5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_1 : search 14 29 (3,6) [(5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_2 : search 14 32 (1,5) [(5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_3 : search 14 34 (0,4) [(5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_4 : search 14 34 (2,6) [(5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_5 : search 14 36 (5,7) [(5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_6 : search 14 37 (4,7) [(5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_7_0 : search 13 26 (1,6) [(6,7), (5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_7_1 : search 13 26 (5,2) [(6,7), (5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_7_2 : search 13 29 (1,5) [(6,7), (5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_7_3 : search 13 29 (4,2) [(6,7), (5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_7_4 : search 13 32 (2,3) [(6,7), (5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_7_5 : search 13 34 (1,4) [(6,7), (5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_7_6 : search 13 34 (3,2) [(6,7), (5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_7_7 : search 13 36 (0,7) [(6,7), (5,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7_7 : search 14 37 (6,7) [(5,1), (7,7), (7,0), (0,2)] = false := by
  apply search_step_false (l := [((1,6),26), ((5,2),26), ((1,5),29), ((4,2),29), ((2,3),32), ((1,4),34), ((3,2),34), ((0,7),36)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_13_7_7_0, check_02_13_13_7_7_1, check_02_13_13_7_7_2, check_02_13_13_7_7_3, check_02_13_13_7_7_4, check_02_13_13_7_7_5, check_02_13_13_7_7_6, check_02_13_13_7_7_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_7 : search 15 40 (5,1) [(7,7), (7,0), (0,2)] = false := by
  apply search_step_false (l := [((0,3),29), ((3,6),29), ((1,5),32), ((0,4),34), ((2,6),34), ((5,7),36), ((4,7),37), ((6,7),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_13_7_0, check_02_13_13_7_1, check_02_13_13_7_2, check_02_13_13_7_3, check_02_13_13_7_4, check_02_13_13_7_5, check_02_13_13_7_6, check_02_13_13_7_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_8 : search 15 41 (2,3) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_9 : search 15 41 (3,2) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_10 : search 15 45 (1,4) [(7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_0 : search 14 29 (2,6) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_1 : search 14 29 (6,6) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_2 : search 14 32 (0,5) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_3 : search 14 34 (1,6) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_4 : search 14 36 (4,7) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_5 : search 14 37 (3,7) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_6 : search 14 37 (5,7) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_7 : search 14 40 (2,7) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_8 : search 14 40 (6,7) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11_9 : search 14 41 (0,6) [(4,1), (7,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13_11 : search 15 45 (4,1) [(7,7), (7,0), (0,2)] = false := by
  apply search_step_false (l := [((2,6),29), ((6,6),29), ((0,5),32), ((1,6),34), ((4,7),36), ((3,7),37), ((5,7),37), ((2,7),40), ((6,7),40), ((0,6),41)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_13_11_0, check_02_13_13_11_1, check_02_13_13_11_2, check_02_13_13_11_3, check_02_13_13_11_4, check_02_13_13_11_5, check_02_13_13_11_6, check_02_13_13_11_7,
      check_02_13_13_11_8, check_02_13_13_11_9]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_13 : search 16 49 (7,7) [(7,0), (0,2)] = false := by
  apply search_step_false (l := [((3,3),32), ((2,4),34), ((4,2),34), ((1,7),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45), ((4,1),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_13_0, check_02_13_13_1, check_02_13_13_2, check_02_13_13_3, check_02_13_13_4, check_02_13_13_5, check_02_13_13_6, check_02_13_13_7,
      check_02_13_13_8, check_02_13_13_9, check_02_13_13_10, check_02_13_13_11]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_14 : search 16 50 (0,1) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_15 : search 16 50 (2,5) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_0 : search 15 32 (2,3) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_1 : search 15 34 (1,4) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_2 : search 15 34 (3,2) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_3 : search 15 36 (0,7) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_4 : search 15 36 (6,1) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_5 : search 15 37 (0,6) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_6 : search 15 37 (5,1) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_7 : search 15 37 (7,1) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_8 : search 15 40 (0,5) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_9 : search 15 40 (4,1) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_10 : search 15 41 (1,3) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_11 : search 15 41 (2,2) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16_12 : search 15 45 (0,4) [(6,7), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_16 : search 16 50 (6,7) [(7,0), (0,2)] = false := by
  apply search_step_false (l := [((2,3),32), ((1,4),34), ((3,2),34), ((0,7),36), ((6,1),36), ((0,6),37), ((5,1),37), ((7,1),37), ((0,5),40), ((4,1),40), ((1,3),41), ((2,2),41), ((0,4),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_16_0, check_02_13_16_1, check_02_13_16_2, check_02_13_16_3, check_02_13_16_4, check_02_13_16_5, check_02_13_16_6, check_02_13_16_7,
      check_02_13_16_8, check_02_13_16_9, check_02_13_16_10, check_02_13_16_11, check_02_13_16_12]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17_0 : search 15 34 (6,1) [(1,4), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17_1 : search 15 34 (6,7) [(1,4), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17_2 : search 15 36 (7,4) [(1,4), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17_3 : search 15 37 (7,3) [(1,4), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17_4 : search 15 37 (7,5) [(1,4), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17_5 : search 15 40 (7,2) [(1,4), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17_6 : search 15 40 (7,6) [(1,4), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17_7 : search 15 45 (7,1) [(1,4), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17_8 : search 15 45 (7,7) [(1,4), (7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_17 : search 16 52 (1,4) [(7,0), (0,2)] = false := by
  apply search_step_false (l := [((6,1),34), ((6,7),34), ((7,4),36), ((7,3),37), ((7,5),37), ((7,2),40), ((7,6),40), ((7,1),45), ((7,7),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_17_0, check_02_13_17_1, check_02_13_17_2, check_02_13_17_3, check_02_13_17_4, check_02_13_17_5, check_02_13_17_6, check_02_13_17_7,
      check_02_13_17_8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13_18 : search 16 52 (3,6) [(7,0), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_13 : search 17 53 (7,0) [(0,2)] = false := by
  apply search_step_false (l := [((2,3),34), ((4,5),34), ((1,0),36), ((7,6),36), ((1,1),37), ((6,6),37), ((1,2),40), ((5,6),40), ((2,4),41), ((3,5),41), ((1,3),45), ((4,6),45), ((0,0),49), ((7,7),49), ((0,1),50), ((2,5),50), ((6,7),50), ((1,4),52), ((3,6),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_13_0, check_02_13_1, check_02_13_2, check_02_13_3, check_02_13_4, check_02_13_5, check_02_13_6, check_02_13_7,
      check_02_13_8, check_02_13_9, check_02_13_10, check_02_13_11, check_02_13_12, check_02_13_13, check_02_13_14, check_02_13_15,
      check_02_13_16, check_02_13_17, check_02_13_18]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_14 : search 17 53 (7,4) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_15 : search 17 58 (7,5) [(0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_0 : search 16 34 (1,4) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_1 : search 16 34 (3,2) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_2 : search 16 36 (0,7) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_3 : search 16 36 (6,1) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_4 : search 16 37 (0,6) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_5 : search 16 37 (5,1) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_6 : search 16 37 (7,1) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_7 : search 16 40 (0,5) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_8 : search 16 40 (4,1) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_9 : search 16 41 (1,3) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_10 : search 16 41 (2,2) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_11 : search 16 45 (0,4) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_12 : search 16 45 (3,1) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_13 : search 16 49 (6,0) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_14 : search 16 50 (1,2) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_15 : search 16 50 (5,0) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_16 : search 16 50 (7,0) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_17 : search 16 52 (0,3) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_18 : search 16 52 (2,1) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_19 : search 16 53 (4,0) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16_20 : search 16 58 (3,0) [(6,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_16 : search 17 61 (6,7) [(0,2)] = false := by
  apply search_step_false (l := [((1,4),34), ((3,2),34), ((0,7),36), ((6,1),36), ((0,6),37), ((5,1),37), ((7,1),37), ((0,5),40), ((4,1),40), ((1,3),41), ((2,2),41), ((0,4),45), ((3,1),45), ((6,0),49), ((1,2),50), ((5,0),50), ((7,0),50), ((0,3),52), ((2,1),52), ((4,0),53), ((3,0),58)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_16_0, check_02_16_1, check_02_16_2, check_02_16_3, check_02_16_4, check_02_16_5, check_02_16_6, check_02_16_7,
      check_02_16_8, check_02_16_9, check_02_16_10, check_02_16_11, check_02_16_12, check_02_16_13, check_02_16_14, check_02_16_15,
      check_02_16_16, check_02_16_17, check_02_16_18, check_02_16_19, check_02_16_20]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_0 : search 16 34 (2,3) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_1 : search 16 34 (4,1) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_2 : search 16 36 (1,6) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_3 : search 16 36 (7,0) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_4 : search 16 37 (1,5) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_5 : search 16 37 (1,7) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_6 : search 16 37 (6,0) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_7 : search 16 40 (1,4) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_8 : search 16 40 (5,0) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_9 : search 16 41 (2,2) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_10 : search 16 41 (3,1) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_11 : search 16 45 (1,3) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_12 : search 16 45 (4,0) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_13 : search 16 49 (0,6) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_14 : search 16 50 (0,5) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_15 : search 16 50 (0,7) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_16 : search 16 50 (2,1) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_17 : search 16 52 (1,2) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_18 : search 16 52 (3,0) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_19 : search 16 53 (0,4) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_20 : search 16 58 (0,3) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_21 : search 16 61 (1,1) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17_22 : search 16 61 (2,0) [(7,6), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_17 : search 17 65 (7,6) [(0,2)] = false := by
  apply search_step_false (l := [((2,3),34), ((4,1),34), ((1,6),36), ((7,0),36), ((1,5),37), ((1,7),37), ((6,0),37), ((1,4),40), ((5,0),40), ((2,2),41), ((3,1),41), ((1,3),45), ((4,0),45), ((0,6),49), ((0,5),50), ((0,7),50), ((2,1),50), ((1,2),52), ((3,0),52), ((0,4),53), ((0,3),58), ((1,1),61), ((2,0),61)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_17_0, check_02_17_1, check_02_17_2, check_02_17_3, check_02_17_4, check_02_17_5, check_02_17_6, check_02_17_7,
      check_02_17_8, check_02_17_9, check_02_17_10, check_02_17_11, check_02_17_12, check_02_17_13, check_02_17_14, check_02_17_15,
      check_02_17_16, check_02_17_17, check_02_17_18, check_02_17_19, check_02_17_20, check_02_17_21, check_02_17_22]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_0 : search 16 34 (2,4) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_1 : search 16 34 (4,2) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_2 : search 16 36 (1,7) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_3 : search 16 36 (7,1) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_4 : search 16 37 (1,6) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_5 : search 16 37 (6,1) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_6 : search 16 40 (1,5) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_7 : search 16 40 (5,1) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_8 : search 16 41 (2,3) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_9 : search 16 41 (3,2) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_10 : search 16 45 (1,4) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_11 : search 16 45 (4,1) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_12 : search 16 49 (0,7) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_13 : search 16 49 (7,0) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_14 : search 16 50 (0,6) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_15 : search 16 50 (2,2) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_16 : search 16 50 (6,0) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_17 : search 16 52 (1,3) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_18 : search 16 52 (3,1) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_19 : search 16 53 (0,5) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_20 : search 16 53 (5,0) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_21 : search 16 58 (0,4) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_22 : search 16 58 (4,0) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23_0 : search 15 34 (6,5) [(1,2), (7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23_1 : search 15 36 (7,2) [(1,2), (7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23_2 : search 15 37 (7,1) [(1,2), (7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23_3 : search 15 37 (7,3) [(1,2), (7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23_4 : search 15 40 (7,0) [(1,2), (7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23_5 : search 15 40 (7,4) [(1,2), (7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23_6 : search 15 41 (6,6) [(1,2), (7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23_7 : search 15 45 (7,5) [(1,2), (7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23_8 : search 15 52 (7,6) [(1,2), (7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_23 : search 16 61 (1,2) [(7,7), (0,2)] = false := by
  apply search_step_false (l := [((6,5),34), ((7,2),36), ((7,1),37), ((7,3),37), ((7,0),40), ((7,4),40), ((6,6),41), ((7,5),45), ((7,6),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_18_23_0, check_02_18_23_1, check_02_18_23_2, check_02_18_23_3, check_02_18_23_4, check_02_18_23_5, check_02_18_23_6, check_02_18_23_7,
      check_02_18_23_8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_24 : search 16 61 (2,1) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_25 : search 16 65 (0,3) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_26 : search 16 65 (3,0) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18_27 : search 16 72 (1,1) [(7,7), (0,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02_18 : search 17 74 (7,7) [(0,2)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,2),34), ((1,7),36), ((7,1),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45), ((4,1),45), ((0,7),49), ((7,0),49), ((0,6),50), ((2,2),50), ((6,0),50), ((1,3),52), ((3,1),52), ((0,5),53), ((5,0),53), ((0,4),58), ((4,0),58), ((1,2),61), ((2,1),61), ((0,3),65), ((3,0),65), ((1,1),72)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_18_0, check_02_18_1, check_02_18_2, check_02_18_3, check_02_18_4, check_02_18_5, check_02_18_6, check_02_18_7,
      check_02_18_8, check_02_18_9, check_02_18_10, check_02_18_11, check_02_18_12, check_02_18_13, check_02_18_14, check_02_18_15,
      check_02_18_16, check_02_18_17, check_02_18_18, check_02_18_19, check_02_18_20, check_02_18_21, check_02_18_22, check_02_18_23,
      check_02_18_24, check_02_18_25, check_02_18_26, check_02_18_27]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_02 : search 18 99 (0,2) [] = false := by
  apply search_step_false (l := [((6,2),36), ((6,1),37), ((6,3),37), ((6,0),40), ((6,4),40), ((4,7),41), ((5,6),41), ((6,5),45), ((7,2),49), ((5,7),50), ((7,1),50), ((7,3),50), ((6,6),52), ((7,0),53), ((7,4),53), ((7,5),58), ((6,7),61), ((7,6),65), ((7,7),74)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_02_0, check_02_1, check_02_2, check_02_3, check_02_4, check_02_5, check_02_6, check_02_7,
      check_02_8, check_02_9, check_02_10, check_02_11, check_02_12, check_02_13, check_02_14, check_02_15,
      check_02_16, check_02_17, check_02_18]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_0 : search 17 36 (6,3) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_1 : search 17 37 (6,2) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_2 : search 17 37 (6,4) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_3 : search 17 40 (6,1) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_4 : search 17 40 (6,5) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_5 : search 17 41 (5,7) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_6 : search 17 45 (6,0) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_7 : search 17 45 (6,6) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_8 : search 17 49 (7,3) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_9 : search 17 50 (7,2) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_10 : search 17 50 (7,4) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_0 : search 16 34 (1,4) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_1 : search 16 34 (3,2) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_2 : search 16 36 (0,7) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_3 : search 16 36 (6,1) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_4 : search 16 37 (0,6) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_5 : search 16 37 (5,1) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_6 : search 16 37 (7,1) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_7 : search 16 40 (0,5) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_8 : search 16 40 (4,1) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_9 : search 16 41 (1,3) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_10 : search 16 41 (2,2) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_11 : search 16 45 (0,4) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_12 : search 16 45 (3,1) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_13 : search 16 49 (6,0) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_14 : search 16 50 (1,2) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_15 : search 16 50 (5,0) [(6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_0 : search 15 32 (3,4) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_1 : search 15 34 (2,3) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_2 : search 15 34 (4,5) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_3 : search 15 36 (1,0) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_4 : search 15 36 (7,6) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_5 : search 15 37 (1,1) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_6 : search 15 37 (6,6) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_7 : search 15 40 (1,2) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_8 : search 15 40 (5,6) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_9 : search 15 41 (2,4) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_10 : search 15 45 (1,3) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_11 : search 15 49 (0,0) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16_12 : search 15 49 (7,7) [(7,0), (6,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11_16 : search 16 50 (7,0) [(6,7), (0,3)] = false := by
  apply search_step_false (l := [((3,4),32), ((2,3),34), ((4,5),34), ((1,0),36), ((7,6),36), ((1,1),37), ((6,6),37), ((1,2),40), ((5,6),40), ((2,4),41), ((1,3),45), ((0,0),49), ((7,7),49)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_11_16_0, check_03_11_16_1, check_03_11_16_2, check_03_11_16_3, check_03_11_16_4, check_03_11_16_5, check_03_11_16_6, check_03_11_16_7,
      check_03_11_16_8, check_03_11_16_9, check_03_11_16_10, check_03_11_16_11, check_03_11_16_12]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_11 : search 17 52 (6,7) [(0,3)] = false := by
  apply search_step_false (l := [((1,4),34), ((3,2),34), ((0,7),36), ((6,1),36), ((0,6),37), ((5,1),37), ((7,1),37), ((0,5),40), ((4,1),40), ((1,3),41), ((2,2),41), ((0,4),45), ((3,1),45), ((6,0),49), ((1,2),50), ((5,0),50), ((7,0),50)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_11_0, check_03_11_1, check_03_11_2, check_03_11_3, check_03_11_4, check_03_11_5, check_03_11_6, check_03_11_7,
      check_03_11_8, check_03_11_9, check_03_11_10, check_03_11_11, check_03_11_12, check_03_11_13, check_03_11_14, check_03_11_15,
      check_03_11_16]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_0 : search 16 34 (2,4) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_1 : search 16 34 (4,6) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_2 : search 16 36 (1,1) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_3 : search 16 36 (7,7) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_4 : search 16 37 (1,0) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_5 : search 16 37 (1,2) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_6 : search 16 37 (6,7) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_7 : search 16 40 (1,3) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_8 : search 16 40 (5,7) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_9 : search 16 41 (2,5) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_10 : search 16 41 (3,6) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_11 : search 16 45 (1,4) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_12 : search 16 45 (4,7) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_13 : search 16 49 (0,1) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_14 : search 16 50 (0,0) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_15 : search 16 50 (0,2) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_16 : search 16 50 (2,6) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_17 : search 16 52 (1,5) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12_18 : search 16 52 (3,7) [(7,1), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_12 : search 17 53 (7,1) [(0,3)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,6),34), ((1,1),36), ((7,7),36), ((1,0),37), ((1,2),37), ((6,7),37), ((1,3),40), ((5,7),40), ((2,5),41), ((3,6),41), ((1,4),45), ((4,7),45), ((0,1),49), ((0,0),50), ((0,2),50), ((2,6),50), ((1,5),52), ((3,7),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_12_0, check_03_12_1, check_03_12_2, check_03_12_3, check_03_12_4, check_03_12_5, check_03_12_6, check_03_12_7,
      check_03_12_8, check_03_12_9, check_03_12_10, check_03_12_11, check_03_12_12, check_03_12_13, check_03_12_14, check_03_12_15,
      check_03_12_16, check_03_12_17, check_03_12_18]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_13 : search 17 53 (7,5) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_0 : search 16 34 (2,3) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_1 : search 16 34 (4,5) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_2 : search 16 36 (1,0) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_3 : search 16 36 (7,6) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_4 : search 16 37 (1,1) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_5 : search 16 37 (6,6) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_6 : search 16 40 (1,2) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_7 : search 16 40 (5,6) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_8 : search 16 41 (2,4) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_9 : search 16 41 (3,5) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_10_0 : search 15 32 (5,7) [(1,3), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_10_1 : search 15 34 (6,6) [(1,3), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_10_2 : search 15 36 (7,3) [(1,3), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_10_3 : search 15 37 (7,2) [(1,3), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_10_4 : search 15 37 (7,4) [(1,3), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_10_5 : search 15 40 (7,1) [(1,3), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_10_6 : search 15 40 (7,5) [(1,3), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_10_7 : search 15 41 (6,7) [(1,3), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_10 : search 16 45 (1,3) [(7,0), (0,3)] = false := by
  apply search_step_false (l := [((5,7),32), ((6,6),34), ((7,3),36), ((7,2),37), ((7,4),37), ((7,1),40), ((7,5),40), ((6,7),41)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_14_10_0, check_03_14_10_1, check_03_14_10_2, check_03_14_10_3, check_03_14_10_4, check_03_14_10_5, check_03_14_10_6, check_03_14_10_7]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_11 : search 16 45 (4,6) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_12 : search 16 49 (0,0) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_0 : search 15 32 (3,3) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_1 : search 15 34 (2,4) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_2 : search 15 34 (4,2) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_3 : search 15 36 (1,7) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_4 : search 15 37 (1,6) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_5 : search 15 37 (6,1) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_6 : search 15 40 (1,5) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_7_0 : search 14 29 (3,6) [(5,1), (7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_7_1 : search 14 32 (1,5) [(5,1), (7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_7_2 : search 14 34 (0,4) [(5,1), (7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_7_3 : search 14 34 (2,6) [(5,1), (7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_7_4 : search 14 36 (5,7) [(5,1), (7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_7_5 : search 14 37 (4,7) [(5,1), (7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_7_6 : search 14 37 (6,7) [(5,1), (7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_7 : search 15 40 (5,1) [(7,7), (7,0), (0,3)] = false := by
  apply search_step_false (l := [((3,6),29), ((1,5),32), ((0,4),34), ((2,6),34), ((5,7),36), ((4,7),37), ((6,7),37)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_14_13_7_0, check_03_14_13_7_1, check_03_14_13_7_2, check_03_14_13_7_3, check_03_14_13_7_4, check_03_14_13_7_5, check_03_14_13_7_6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_8 : search 15 41 (2,3) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_9 : search 15 41 (3,2) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13_10 : search 15 45 (1,4) [(7,7), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_13 : search 16 49 (7,7) [(7,0), (0,3)] = false := by
  apply search_step_false (l := [((3,3),32), ((2,4),34), ((4,2),34), ((1,7),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_14_13_0, check_03_14_13_1, check_03_14_13_2, check_03_14_13_3, check_03_14_13_4, check_03_14_13_5, check_03_14_13_6, check_03_14_13_7,
      check_03_14_13_8, check_03_14_13_9, check_03_14_13_10]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_14 : search 16 50 (0,1) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_15 : search 16 50 (2,5) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_16 : search 16 50 (6,7) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17_0 : search 15 34 (6,1) [(1,4), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17_1 : search 15 34 (6,7) [(1,4), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17_2 : search 15 36 (7,4) [(1,4), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17_3 : search 15 37 (7,3) [(1,4), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17_4 : search 15 37 (7,5) [(1,4), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17_5 : search 15 40 (7,2) [(1,4), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17_6 : search 15 40 (7,6) [(1,4), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17_7 : search 15 45 (7,1) [(1,4), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17_8 : search 15 45 (7,7) [(1,4), (7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_17 : search 16 52 (1,4) [(7,0), (0,3)] = false := by
  apply search_step_false (l := [((6,1),34), ((6,7),34), ((7,4),36), ((7,3),37), ((7,5),37), ((7,2),40), ((7,6),40), ((7,1),45), ((7,7),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_14_17_0, check_03_14_17_1, check_03_14_17_2, check_03_14_17_3, check_03_14_17_4, check_03_14_17_5, check_03_14_17_6, check_03_14_17_7,
      check_03_14_17_8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_18 : search 16 52 (3,6) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_19 : search 16 53 (0,2) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14_20 : search 16 53 (5,7) [(7,0), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_14 : search 17 58 (7,0) [(0,3)] = false := by
  apply search_step_false (l := [((2,3),34), ((4,5),34), ((1,0),36), ((7,6),36), ((1,1),37), ((6,6),37), ((1,2),40), ((5,6),40), ((2,4),41), ((3,5),41), ((1,3),45), ((4,6),45), ((0,0),49), ((7,7),49), ((0,1),50), ((2,5),50), ((6,7),50), ((1,4),52), ((3,6),52), ((0,2),53), ((5,7),53)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_14_0, check_03_14_1, check_03_14_2, check_03_14_3, check_03_14_4, check_03_14_5, check_03_14_6, check_03_14_7,
      check_03_14_8, check_03_14_9, check_03_14_10, check_03_14_11, check_03_14_12, check_03_14_13, check_03_14_14, check_03_14_15,
      check_03_14_16, check_03_14_17, check_03_14_18, check_03_14_19, check_03_14_20]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_15 : search 17 58 (7,6) [(0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_0 : search 16 34 (2,4) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_1 : search 16 34 (4,2) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_2 : search 16 36 (1,7) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_3 : search 16 36 (7,1) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_4 : search 16 37 (1,6) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_5 : search 16 37 (6,1) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_6 : search 16 40 (1,5) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_7 : search 16 40 (5,1) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_8 : search 16 41 (2,3) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_9 : search 16 41 (3,2) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_10 : search 16 45 (1,4) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_11 : search 16 45 (4,1) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_12 : search 16 49 (0,7) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_13 : search 16 49 (7,0) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_14 : search 16 50 (0,6) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_15 : search 16 50 (2,2) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_16 : search 16 50 (6,0) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17_0 : search 15 34 (6,0) [(1,3), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17_1 : search 15 34 (6,6) [(1,3), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17_2 : search 15 36 (7,3) [(1,3), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17_3 : search 15 37 (7,2) [(1,3), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17_4 : search 15 37 (7,4) [(1,3), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17_5 : search 15 40 (7,1) [(1,3), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17_6 : search 15 40 (7,5) [(1,3), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17_7 : search 15 45 (7,0) [(1,3), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17_8 : search 15 45 (7,6) [(1,3), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_17 : search 16 52 (1,3) [(7,7), (0,3)] = false := by
  apply search_step_false (l := [((6,0),34), ((6,6),34), ((7,3),36), ((7,2),37), ((7,4),37), ((7,1),40), ((7,5),40), ((7,0),45), ((7,6),45)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_16_17_0, check_03_16_17_1, check_03_16_17_2, check_03_16_17_3, check_03_16_17_4, check_03_16_17_5, check_03_16_17_6, check_03_16_17_7,
      check_03_16_17_8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_18 : search 16 52 (3,1) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_19 : search 16 53 (0,5) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_20 : search 16 53 (5,0) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_21 : search 16 58 (0,4) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_22 : search 16 58 (4,0) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23_0 : search 15 34 (6,5) [(1,2), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23_1 : search 15 36 (7,2) [(1,2), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23_2 : search 15 37 (7,1) [(1,2), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23_3 : search 15 37 (7,3) [(1,2), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23_4 : search 15 40 (7,0) [(1,2), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23_5 : search 15 40 (7,4) [(1,2), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23_6 : search 15 41 (6,6) [(1,2), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23_7 : search 15 45 (7,5) [(1,2), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23_8 : search 15 52 (7,6) [(1,2), (7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_23 : search 16 61 (1,2) [(7,7), (0,3)] = false := by
  apply search_step_false (l := [((6,5),34), ((7,2),36), ((7,1),37), ((7,3),37), ((7,0),40), ((7,4),40), ((6,6),41), ((7,5),45), ((7,6),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_16_23_0, check_03_16_23_1, check_03_16_23_2, check_03_16_23_3, check_03_16_23_4, check_03_16_23_5, check_03_16_23_6, check_03_16_23_7,
      check_03_16_23_8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16_24 : search 16 61 (2,1) [(7,7), (0,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03_16 : search 17 65 (7,7) [(0,3)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,2),34), ((1,7),36), ((7,1),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45), ((4,1),45), ((0,7),49), ((7,0),49), ((0,6),50), ((2,2),50), ((6,0),50), ((1,3),52), ((3,1),52), ((0,5),53), ((5,0),53), ((0,4),58), ((4,0),58), ((1,2),61), ((2,1),61)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_16_0, check_03_16_1, check_03_16_2, check_03_16_3, check_03_16_4, check_03_16_5, check_03_16_6, check_03_16_7,
      check_03_16_8, check_03_16_9, check_03_16_10, check_03_16_11, check_03_16_12, check_03_16_13, check_03_16_14, check_03_16_15,
      check_03_16_16, check_03_16_17, check_03_16_18, check_03_16_19, check_03_16_20, check_03_16_21, check_03_16_22, check_03_16_23,
      check_03_16_24]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_03 : search 18 99 (0,3) [] = false := by
  apply search_step_false (l := [((6,3),36), ((6,2),37), ((6,4),37), ((6,1),40), ((6,5),40), ((5,7),41), ((6,0),45), ((6,6),45), ((7,3),49), ((7,2),50), ((7,4),50), ((6,7),52), ((7,1),53), ((7,5),53), ((7,0),58), ((7,6),58), ((7,7),65)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_03_0, check_03_1, check_03_2, check_03_3, check_03_4, check_03_5, check_03_6, check_03_7,
      check_03_8, check_03_9, check_03_10, check_03_11, check_03_12, check_03_13, check_03_14, check_03_15,
      check_03_16]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_0 : search 17 36 (1,7) [(1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_1 : search 17 37 (0,7) [(1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_2 : search 17 37 (2,7) [(1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_3 : search 17 40 (3,7) [(1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_4 : search 17 41 (5,6) [(1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_5 : search 17 45 (4,7) [(1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_6 : search 17 50 (6,6) [(1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_7 : search 17 52 (5,7) [(1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_0 : search 16 34 (1,4) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_1 : search 16 34 (3,2) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_2 : search 16 36 (0,7) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_3 : search 16 36 (6,1) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_4 : search 16 37 (0,6) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_5 : search 16 37 (5,1) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_6 : search 16 37 (7,1) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_7 : search 16 40 (0,5) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_8 : search 16 40 (4,1) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_9 : search 16 41 (1,3) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_10 : search 16 41 (2,2) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_11 : search 16 45 (0,4) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_12 : search 16 45 (3,1) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_13 : search 16 49 (6,0) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_14 : search 16 50 (1,2) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_15 : search 16 50 (5,0) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_16 : search 16 50 (7,0) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_17 : search 16 52 (0,3) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_18 : search 16 52 (2,1) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_19 : search 16 53 (4,0) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8_20 : search 16 58 (3,0) [(6,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_8 : search 17 61 (6,7) [(1,1)] = false := by
  apply search_step_false (l := [((1,4),34), ((3,2),34), ((0,7),36), ((6,1),36), ((0,6),37), ((5,1),37), ((7,1),37), ((0,5),40), ((4,1),40), ((1,3),41), ((2,2),41), ((0,4),45), ((3,1),45), ((6,0),49), ((1,2),50), ((5,0),50), ((7,0),50), ((0,3),52), ((2,1),52), ((4,0),53), ((3,0),58)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_11_8_0, check_11_8_1, check_11_8_2, check_11_8_3, check_11_8_4, check_11_8_5, check_11_8_6, check_11_8_7,
      check_11_8_8, check_11_8_9, check_11_8_10, check_11_8_11, check_11_8_12, check_11_8_13, check_11_8_14, check_11_8_15,
      check_11_8_16, check_11_8_17, check_11_8_18, check_11_8_19, check_11_8_20]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_0 : search 16 34 (2,4) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_1 : search 16 34 (4,2) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_2 : search 16 36 (1,7) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_3 : search 16 36 (7,1) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_4 : search 16 37 (1,6) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_5 : search 16 37 (6,1) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_6 : search 16 40 (1,5) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_7 : search 16 40 (5,1) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_8 : search 16 41 (2,3) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_9 : search 16 41 (3,2) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_10 : search 16 45 (1,4) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_11 : search 16 45 (4,1) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_12 : search 16 49 (0,7) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_13 : search 16 49 (7,0) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_14 : search 16 50 (0,6) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_15 : search 16 50 (6,0) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_16 : search 16 52 (1,3) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_17 : search 16 52 (3,1) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_18 : search 16 53 (0,5) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_19 : search 16 53 (5,0) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_20 : search 16 58 (0,4) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_21 : search 16 58 (4,0) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_22 : search 16 61 (1,2) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_23 : search 16 61 (2,1) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_24 : search 16 65 (0,3) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9_25 : search 16 65 (3,0) [(7,7), (1,1)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11_9 : search 17 72 (7,7) [(1,1)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,2),34), ((1,7),36), ((7,1),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45), ((4,1),45), ((0,7),49), ((7,0),49), ((0,6),50), ((6,0),50), ((1,3),52), ((3,1),52), ((0,5),53), ((5,0),53), ((0,4),58), ((4,0),58), ((1,2),61), ((2,1),61), ((0,3),65), ((3,0),65)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_11_9_0, check_11_9_1, check_11_9_2, check_11_9_3, check_11_9_4, check_11_9_5, check_11_9_6, check_11_9_7,
      check_11_9_8, check_11_9_9, check_11_9_10, check_11_9_11, check_11_9_12, check_11_9_13, check_11_9_14, check_11_9_15,
      check_11_9_16, check_11_9_17, check_11_9_18, check_11_9_19, check_11_9_20, check_11_9_21, check_11_9_22, check_11_9_23,
      check_11_9_24, check_11_9_25]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_11 : search 18 99 (1,1) [] = false := by
  apply search_step_false (l := [((1,7),36), ((0,7),37), ((2,7),37), ((3,7),40), ((5,6),41), ((4,7),45), ((6,6),50), ((5,7),52), ((6,7),61), ((7,7),72)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_11_0, check_11_1, check_11_2, check_11_3, check_11_4, check_11_5, check_11_6, check_11_7,
      check_11_8, check_11_9]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_0 : search 17 36 (7,2) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_1 : search 17 37 (7,1) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_2 : search 17 37 (7,3) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_3 : search 17 40 (7,0) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_4 : search 17 40 (7,4) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_5 : search 17 41 (5,7) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_6 : search 17 41 (6,6) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_7 : search 17 45 (7,5) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_8 : search 17 50 (6,7) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_9 : search 17 52 (7,6) [(1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_0 : search 16 34 (2,4) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_1 : search 16 34 (4,2) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_2 : search 16 36 (1,7) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_3 : search 16 36 (7,1) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_4 : search 16 37 (1,6) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_5 : search 16 37 (6,1) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_6 : search 16 40 (1,5) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_7 : search 16 40 (5,1) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_8 : search 16 41 (2,3) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_9 : search 16 41 (3,2) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_10 : search 16 45 (1,4) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_11 : search 16 45 (4,1) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_12 : search 16 49 (0,7) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_13 : search 16 49 (7,0) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_14 : search 16 50 (0,6) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_15 : search 16 50 (2,2) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_16 : search 16 50 (6,0) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_17 : search 16 52 (1,3) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_18 : search 16 52 (3,1) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_19 : search 16 53 (0,5) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_20 : search 16 53 (5,0) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_21 : search 16 58 (0,4) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10_22 : search 16 58 (4,0) [(7,7), (1,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12_10 : search 17 61 (7,7) [(1,2)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,2),34), ((1,7),36), ((7,1),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45), ((4,1),45), ((0,7),49), ((7,0),49), ((0,6),50), ((2,2),50), ((6,0),50), ((1,3),52), ((3,1),52), ((0,5),53), ((5,0),53), ((0,4),58), ((4,0),58)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_12_10_0, check_12_10_1, check_12_10_2, check_12_10_3, check_12_10_4, check_12_10_5, check_12_10_6, check_12_10_7,
      check_12_10_8, check_12_10_9, check_12_10_10, check_12_10_11, check_12_10_12, check_12_10_13, check_12_10_14, check_12_10_15,
      check_12_10_16, check_12_10_17, check_12_10_18, check_12_10_19, check_12_10_20, check_12_10_21, check_12_10_22]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_12 : search 18 99 (1,2) [] = false := by
  apply search_step_false (l := [((7,2),36), ((7,1),37), ((7,3),37), ((7,0),40), ((7,4),40), ((5,7),41), ((6,6),41), ((7,5),45), ((6,7),50), ((7,6),52), ((7,7),61)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_12_0, check_12_1, check_12_2, check_12_3, check_12_4, check_12_5, check_12_6, check_12_7,
      check_12_8, check_12_9, check_12_10]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_0 : search 17 36 (7,3) [(1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_1 : search 17 37 (7,2) [(1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_2 : search 17 37 (7,4) [(1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_3 : search 17 40 (7,1) [(1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_4 : search 17 40 (7,5) [(1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_5 : search 17 41 (6,7) [(1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_6 : search 17 45 (7,0) [(1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_7 : search 17 45 (7,6) [(1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_0 : search 16 34 (2,4) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_1 : search 16 34 (4,2) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_2 : search 16 36 (1,7) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_3 : search 16 36 (7,1) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_4 : search 16 37 (1,6) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_5 : search 16 37 (6,1) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_6 : search 16 40 (1,5) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_7 : search 16 40 (5,1) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_8 : search 16 41 (2,3) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_9 : search 16 41 (3,2) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_10 : search 16 45 (1,4) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_11 : search 16 45 (4,1) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_12 : search 16 49 (0,7) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_13 : search 16 49 (7,0) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_14 : search 16 50 (0,6) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_15 : search 16 50 (2,2) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8_16 : search 16 50 (6,0) [(7,7), (1,3)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13_8 : search 17 52 (7,7) [(1,3)] = false := by
  apply search_step_false (l := [((2,4),34), ((4,2),34), ((1,7),36), ((7,1),36), ((1,6),37), ((6,1),37), ((1,5),40), ((5,1),40), ((2,3),41), ((3,2),41), ((1,4),45), ((4,1),45), ((0,7),49), ((7,0),49), ((0,6),50), ((2,2),50), ((6,0),50)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_13_8_0, check_13_8_1, check_13_8_2, check_13_8_3, check_13_8_4, check_13_8_5, check_13_8_6, check_13_8_7,
      check_13_8_8, check_13_8_9, check_13_8_10, check_13_8_11, check_13_8_12, check_13_8_13, check_13_8_14, check_13_8_15,
      check_13_8_16]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_13 : search 18 99 (1,3) [] = false := by
  apply search_step_false (l := [((7,3),36), ((7,2),37), ((7,4),37), ((7,1),40), ((7,5),40), ((6,7),41), ((7,0),45), ((7,6),45), ((7,7),52)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_13_0, check_13_1, check_13_2, check_13_3, check_13_4, check_13_5, check_13_6, check_13_7,
      check_13_8]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_22_0 : search 17 41 (6,7) [(2,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_22_1 : search 17 50 (7,7) [(2,2)] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_22 : search 18 99 (2,2) [] = false := by
  apply search_step_false (l := [((6,7),41), ((7,7),50)])
  · decide +kernel
  · simp only [List.all_cons, List.all_nil, Bool.not_false, Bool.true_and,
      check_22_0, check_22_1]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_23 : search 18 99 (2,3) [] = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private def check_33 : search 18 99 (3,3) [] = false := by
  decide +kernel

private theorem search_canonical (b : P) (hb : canonical b) :
    search 18 99 b [] = false := by
  have hm : ∀ a : P, a.1.val ≤ a.2.val → a.2.val ≤ 3 →
      a ∈ ([(0,0), (0,1), (0,2), (0,3), (1,1), (1,2), (1,3), (2,2), (2,3), (3,3)] : List P) := by
    decide +kernel
  have hc := hm b hb.1 hb.2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [check_00, check_01, check_02, check_03, check_11, check_12, check_13, check_22,
    check_23, check_33]

private theorem no_eighteen (p : Fin (18 + 1) → P) (hp : Nontouching p) :
    ¬ StrictMono (fun i : Fin 18 => lengthSq (p i.castSucc) (p i.succ)) := by
  intro hm
  obtain ⟨q, hq, hqm, hcan, hroot⟩ := canonical_root p hp hm
  have ht := search_true hq hqm hroot
  have hf := search_canonical (q 18) hcan
  change search 18 99 (q 18) [] = true at ht
  rw [ht] at hf
  contradiction

private def prefixPath {k : ℕ} (p : Fin (k + 1) → P) (hk : 18 ≤ k) (i : Fin 19) : P :=
  p ⟨i.val, by omega⟩

private theorem prefix_nontouching {k : ℕ} {p : Fin (k + 1) → P}
    (hk : 18 ≤ k) (hp : Nontouching p) : Nontouching (prefixPath p hk) := by
  refine ⟨?_, ?_⟩
  · intro i j h
    exact Fin.ext (congrArg (fun z : Fin (k+1) => z.val) (hp.1 h))
  · intro i j hij
    let i' : Fin k := ⟨i.val, by omega⟩
    let j' : Fin k := ⟨j.val, by omega⟩
    exact hp.2 i' j' (show i' < j' from hij)

private theorem at_most_17 : maxSteps 8 (fun _ => StrictMono) ≤ 17 := by
  apply csSup_le
  · refine ⟨0, fun _ => (0, 0), ⟨?_, ?_⟩, ?_⟩
    · intro i j _
      exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  · intro k hk
    obtain ⟨p, hp, hm⟩ := hk
    by_contra! h
    have hk' : 18 ≤ k := by omega
    apply no_eighteen (prefixPath p hk') (prefix_nontouching hk' hp)
    intro i j hij
    let i' : Fin k := ⟨i.val, by omega⟩
    let j' : Fin k := ⟨j.val, by omega⟩
    exact hm (show i' < j' from hij)

end OMA.A272719

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272719.main) := by
  intro h
  have hu := (h 8 (by decide)).2
  have ha := A272719.at_least_27
  have hb := A272719.at_most_17
  have hc : ⌈(3 / 2 : ℚ) * (S_oeis_a272719.maxSteps 8 (fun _ => StrictMono) : ℚ)⌉ ≤
      (26 : ℤ) := by
    apply Int.ceil_le.mpr
    have hq : (S_oeis_a272719.maxSteps 8 (fun _ => StrictMono) : ℚ) ≤ 17 := by exact_mod_cast hb
    linarith
  omega
