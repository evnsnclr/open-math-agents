import OMAStatements.S_mo_506960

/-
Crux. For every natural number n and every pair of lattice points
x = (x₁,x₂) and y = (y₁,y₂), let P_n(x,y) be the n-step transition
probability of the walk with steps e = (1,0), f = (0,1), and (-1,-1)
of weights 15/32, 15/32, and 1/16, respectively. Then
(n+1)(15/32)(P_n(x+e,y) - P_n(x+f,y))
  = ((y₁-x₁) - (y₂-x₂)) P_{n+1}(x,y).
-/

open OMA.S_mo_506960
open scoped NNReal
open Filter

namespace OMA.Counter506960

noncomputable section

universe u

private abbrev Grid := ULift.{u} (Multiplicative (ℤ × ℤ))

private def pt (a b : ℤ) : Grid.{u} := ULift.up (Multiplicative.ofAdd (a, b))

private def east : Grid.{u} := pt.{u} 1 0

private def north : Grid.{u} := pt.{u} 0 1

private def back : Grid.{u} := pt.{u} (-1) (-1)

private def height (x : Grid.{u}) : ℤ :=
  x.down.toAdd.1 + x.down.toAdd.2

private def skew (x : Grid.{u}) : ℤ :=
  x.down.toAdd.1 - x.down.toAdd.2

private theorem height_mul (x y : Grid.{u}) : height.{u} (x * y) = height.{u} x + height.{u} y := by
  change (x.down.toAdd.1 + y.down.toAdd.1) + (x.down.toAdd.2 + y.down.toAdd.2) = _
  unfold height
  ring

private theorem skew_mul (x y : Grid.{u}) : skew.{u} (x * y) = skew.{u} x + skew.{u} y := by
  change (x.down.toAdd.1 + y.down.toAdd.1) - (x.down.toAdd.2 + y.down.toAdd.2) = _
  unfold skew
  ring

private def p : ℝ := 15 / 32

private def q : ℝ := 1 / 16

private def law : Grid.{u} →₀ NNReal :=
  Finsupp.single east.{u} (15 / 32) + Finsupp.single north.{u} (15 / 32) +
    Finsupp.single back.{u} (1 / 16)

private abbrev P := transition law.{u}

private theorem law_sum {R : Type*} [AddCommMonoid R] (f : Grid.{u} → NNReal → R)
    (h0 : ∀ a, f a 0 = 0) (ha : ∀ a b c, f a (b + c) = f a b + f a c) :
    law.sum f = f east.{u} (15 / 32) + f north.{u} (15 / 32) + f back.{u} (1 / 16) := by
  classical
  simp only [law, Finsupp.sum_add_index' h0 ha, Finsupp.sum_single_index (h0 _)]

private theorem mass : law.sum (fun _ s => s) = 1 := by
  rw [law_sum _ (by simp) (by simp)]
  norm_num

private theorem zero (x y : Grid.{u}) : P.{u} 0 x y = if x = y then 1 else 0 := by
  classical
  change transition law.{u} 0 x y = _
  rw [transition]
  by_cases h : x = y <;> simp [h]

private theorem step (n : ℕ) (x y : Grid.{u}) :
    P.{u} (n+1) x y = p * P.{u} n (x * east.{u}) y + p * P.{u} n (x * north.{u}) y + q * P.{u} n (x * back.{u}) y := by
  classical
  change transition law.{u} (n+1) x y = _
  rw [transition, law_sum _ (by simp) (by simp [add_mul])]
  norm_num [p, q]

private theorem nonnegative (n : ℕ) (x y : Grid.{u}) : 0 ≤ P.{u} n x y := by
  induction n generalizing x with
  | zero =>
    classical
    rw [zero.{u}]
    split <;> norm_num
  | succ n ih =>
    rw [step.{u}]
    exact add_nonneg (add_nonneg
      (mul_nonneg (by norm_num [p]) (ih _))
      (mul_nonneg (by norm_num [p]) (ih _)))
      (mul_nonneg (by norm_num [q]) (ih _))

private def displacement (x y : Grid.{u}) : ℝ := ((skew.{u} y : ℤ) : ℝ) - (skew.{u} x : ℝ)

private theorem east_displacement (x y : Grid.{u}) :
    displacement.{u} (x * east.{u}) y = displacement.{u} x y - 1 := by
  simp only [displacement, skew_mul.{u}, Int.cast_add]
  have h : skew.{u} east.{u} = 1 := by decide
  rw [h]
  push_cast
  ring

private theorem north_displacement (x y : Grid.{u}) :
    displacement.{u} (x * north.{u}) y = displacement.{u} x y + 1 := by
  simp only [displacement, skew_mul.{u}, Int.cast_add]
  have h : skew.{u} north.{u} = -1 := by decide
  rw [h]
  push_cast
  ring

private theorem back_displacement (x y : Grid.{u}) :
    displacement.{u} (x * back.{u}) y = displacement.{u} x y := by
  simp only [displacement, skew_mul.{u}, Int.cast_add]
  have h : skew.{u} back.{u} = 0 := by decide
  rw [h]
  simp

private theorem balance (n : ℕ) (x y : Grid.{u}) :
    (n + 1 : ℝ) * (p * (P.{u} n (x * east.{u}) y - P.{u} n (x * north.{u}) y)) =
      displacement.{u} x y * P.{u} (n+1) x y := by
  induction n generalizing x with
  | zero =>
    have h (z : Grid.{u}) : displacement.{u} z y * P.{u} 0 z y = 0 := by
      classical
      rw [zero.{u}]
      split
      · rename_i he
        subst z
        simp [displacement]
      · simp
    rw [step.{u}]
    have he := h (x * east.{u})
    have hn := h (x * north.{u})
    have hb := h (x * back.{u})
    rw [east_displacement.{u}] at he
    rw [north_displacement.{u}] at hn
    rw [back_displacement.{u}] at hb
    push_cast
    linear_combination -p * he - p * hn - q * hb
  | succ n ih =>
    have he := ih (x * east.{u})
    have hn := ih (x * north.{u})
    have hb := ih (x * back.{u})
    rw [east_displacement.{u}] at he
    rw [north_displacement.{u}] at hn
    rw [back_displacement.{u}] at hb
    have hc :
        P.{u} (n+1) (x * east.{u}) y - P.{u} (n+1) (x * north.{u}) y =
          p * (P.{u} n (x * east.{u} * east.{u}) y - P.{u} n (x * east.{u} * north.{u}) y) +
          p * (P.{u} n (x * north.{u} * east.{u}) y - P.{u} n (x * north.{u} * north.{u}) y) +
          q * (P.{u} n (x * back.{u} * east.{u}) y - P.{u} n (x * back.{u} * north.{u}) y) := by
      rw [step.{u} n (x * east.{u}), step.{u} n (x * north.{u})]
      simp only [mul_left_comm, mul_comm]
      ring
    have hr := congrArg (fun v : ℝ => p * v) hc
    rw [step.{u} (n+1)]
    push_cast
    linear_combination ((n : ℝ) + 1) * hr + p * he + p * hn + q * hb

private theorem pt_mul (a b c d : ℤ) : pt.{u} a b * pt.{u} c d = pt.{u} (a+c) (b+d) := rfl

private theorem pt_zpow (a b k : ℤ) : pt.{u} a b ^ k = pt.{u} (k*a) (k*b) := by
  apply ULift.down_injective
  apply Multiplicative.toAdd.injective
  change k • (a, b) = (k*a, k*b)
  simp [Prod.smul_mk]

private theorem pt_pow (a b : ℤ) (n : ℕ) : pt.{u} a b ^ n = pt.{u} (n*a) (n*b) := by
  rw [← zpow_natCast, pt_zpow.{u}]

private theorem height_one : height.{u} (1 : Grid.{u}) = 0 := rfl

private theorem height_inv (x : Grid.{u}) : height.{u} x⁻¹ = -height.{u} x := by
  change -x.down.toAdd.1 + -x.down.toAdd.2 = -(x.down.toAdd.1 + x.down.toAdd.2)
  ring

private theorem east_height : height.{u} east.{u} = 1 := by decide

private theorem north_height : height.{u} north.{u} = 1 := by decide

private theorem back_height : height.{u} back.{u} = -2 := by decide

-- The exponential weight controls the transition tail using the drift.
private def weight (x : Grid.{u}) : ℝ := (2 : ℝ) ^ height.{u} x

private theorem weight_pos (x : Grid.{u}) : 0 < weight.{u} x := by
  unfold weight
  positivity

private theorem weight_mul (x y : Grid.{u}) : weight.{u} (x*y) = weight.{u} x * weight.{u} y := by
  rw [weight, height_mul.{u}, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  rfl

private theorem moment_bound (n : ℕ) (x y : Grid.{u}) :
    P.{u} n x y * weight.{u} x ≤ weight.{u} y * (3/4 : ℝ)^n := by
  induction n generalizing x with
  | zero =>
    rw [zero.{u}, pow_zero, mul_one]
    split
    · rename_i h
      rw [h, one_mul]
    · rw [zero_mul]
      exact (weight_pos.{u} y).le
  | succ n ih =>
    have he := ih (x * east.{u})
    have hn := ih (x * north.{u})
    have hb := ih (x * back.{u})
    rw [weight_mul.{u}] at he hn hb
    have we : weight.{u} east.{u} = 2 := by norm_num [weight, east_height.{u}]
    have wn : weight.{u} north.{u} = 2 := by norm_num [weight, north_height.{u}]
    have wb : weight.{u} back.{u} = 1/4 := by norm_num [weight, back_height.{u}]
    rw [we] at he
    rw [wn] at hn
    rw [wb] at hb
    rw [step.{u}, pow_succ]
    have hpos : 0 ≤ weight.{u} y * (3/4 : ℝ)^n :=
      mul_nonneg (weight_pos.{u} y).le (pow_nonneg (by norm_num) _)
    unfold p q
    linarith only [he, hn, hb, hpos]

private theorem transition_bound (n : ℕ) (x y : Grid.{u}) :
    P.{u} n x y ≤ (weight.{u} y / weight.{u} x) * (3/4 : ℝ)^n := by
  calc
    P.{u} n x y ≤ (weight.{u} y * (3/4 : ℝ)^n) / weight.{u} x :=
      (le_div_iff₀ (weight_pos.{u} x)).mpr (moment_bound.{u} n x y)
    _ = _ := by ring

private theorem geometric : Summable (fun n : ℕ => (3/4 : ℝ)^n) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private theorem transient (x y : Grid.{u}) : Summable (fun n => P.{u} n x y) := by
  exact Summable.of_nonneg_of_le (fun n => nonnegative.{u} n x y) (fun n => transition_bound.{u} n x y)
    (geometric.mul_left _)

private theorem path_bound (r : ℝ) (hr : 0 ≤ r) (w : List Grid.{u})
    (hw : ∀ s ∈ w, (s = east.{u} ∧ r ≤ p) ∨ (s = north.{u} ∧ r ≤ p) ∨ (s = back.{u} ∧ r ≤ q))
    (x : Grid.{u}) : r ^ w.length ≤ P.{u} w.length x (x * w.prod) := by
  induction w generalizing x with
  | nil => simp [zero.{u}]
  | cons s w ih =>
    have hi := ih (fun t ht => hw t (List.mem_cons_of_mem s ht)) (x * s)
    simp only [List.length_cons, List.prod_cons, ← mul_assoc, step.{u}, pow_succ']
    rcases hw s List.mem_cons_self with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hq⟩
    · have hh := mul_le_mul hp hi (pow_nonneg hr w.length) (by norm_num [p])
      have hn := mul_nonneg (show 0 ≤ p by norm_num [p])
        (nonnegative.{u} w.length (x * north.{u}) (x * east.{u} * w.prod))
      have hb := mul_nonneg (show 0 ≤ q by norm_num [q])
        (nonnegative.{u} w.length (x * back.{u}) (x * east.{u} * w.prod))
      linarith
    · have hh := mul_le_mul hp hi (pow_nonneg hr w.length) (by norm_num [p])
      have he := mul_nonneg (show 0 ≤ p by norm_num [p])
        (nonnegative.{u} w.length (x * east.{u}) (x * north.{u} * w.prod))
      have hb := mul_nonneg (show 0 ≤ q by norm_num [q])
        (nonnegative.{u} w.length (x * back.{u}) (x * north.{u} * w.prod))
      linarith
    · have hh := mul_le_mul hq hi (pow_nonneg hr w.length) (by norm_num [q])
      have he := mul_nonneg (show 0 ≤ p by norm_num [p])
        (nonnegative.{u} w.length (x * east.{u}) (x * back.{u} * w.prod))
      have hn := mul_nonneg (show 0 ≤ p by norm_num [p])
        (nonnegative.{u} w.length (x * north.{u}) (x * back.{u} * w.prod))
      linarith

private def path (a b c : ℕ) : List Grid.{u} :=
  (List.replicate a east.{u} ++ List.replicate b north.{u}) ++ List.replicate c back.{u}

private theorem path_length (a b c : ℕ) : (path.{u} a b c).length = a+b+c := by
  simp [path, Nat.add_assoc]

private theorem path_prod (a b c : ℕ) :
    (path.{u} a b c).prod = pt.{u} ((a : ℤ)-c) ((b : ℤ)-c) := by
  simp only [path, List.prod_append, List.prod_replicate, east, north, back, pt_pow.{u}, pt_mul.{u}]
  simp [sub_eq_add_neg]

private theorem lower (a b : ℕ) : p ^ (a+b) ≤ P.{u} (a+b) 1 (pt.{u} a b) := by
  have h := path_bound.{u} p (by norm_num [p]) (path.{u} a b 0) (by
    intro s hs
    simp only [path, List.replicate_zero, List.append_nil, List.mem_append] at hs
    rcases hs with he | hn
    · exact Or.inl ⟨List.eq_of_mem_replicate he, le_rfl⟩
    · exact Or.inr (Or.inl ⟨List.eq_of_mem_replicate hn, le_rfl⟩)) 1
  simpa [path_length.{u}, path_prod.{u}] using h

private theorem irreducible (x y : Grid.{u}) : ∃ n, 0 < P.{u} n x y := by
  let a : ℤ := (x⁻¹ * y).down.toAdd.1
  let b : ℤ := (x⁻¹ * y).down.toAdd.2
  let k : ℤ := max 0 (max (-a) (-b))
  have hk : 0 ≤ k := le_max_left _ _
  have hka : -a ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hkb : -b ≤ k := (le_max_right _ _).trans (le_max_right _ _)
  let w := path.{u} (a+k).toNat (b+k).toNat k.toNat
  have hw : w.prod = x⁻¹ * y := by
    have he : (x⁻¹ * y) = pt.{u} a b := rfl
    rw [he]
    have ha : 0 ≤ a + k := by omega
    have hb : 0 ≤ b + k := by omega
    simp only [w, path_prod.{u}, Int.toNat_of_nonneg ha, Int.toNat_of_nonneg hb,
      Int.toNat_of_nonneg hk]
    simp
  have h := path_bound.{u} q (by norm_num [q]) w (by
    intro s hs
    simp only [w, path, List.mem_append] at hs
    rcases hs with (he | hn) | hb
    · exact Or.inl ⟨List.eq_of_mem_replicate he, by norm_num [p,q]⟩
    · exact Or.inr (Or.inl ⟨List.eq_of_mem_replicate hn, by norm_num [p,q]⟩)
    · exact Or.inr (Or.inr ⟨List.eq_of_mem_replicate hb, le_rfl⟩)) x
  rw [hw, mul_inv_cancel_left] at h
  exact ⟨w.length, (pow_pos (by norm_num [q]) _).trans_le h⟩

private def generators : Finset Grid.{u} := {east, north.{u}}

private theorem generates : Subgroup.closure (↑generators.{u} : Set Grid.{u}) = ⊤ := by
  apply top_unique
  intro x _
  have he : east.{u} ∈ Subgroup.closure (↑generators.{u} : Set Grid.{u}) :=
    Subgroup.subset_closure (by simp [generators])
  have hn : north.{u} ∈ Subgroup.closure (↑generators.{u} : Set Grid.{u}) :=
    Subgroup.subset_closure (by simp [generators])
  have hx : east.{u} ^ x.down.toAdd.1 * north.{u} ^ x.down.toAdd.2 = x := by
    have hx' : x = pt.{u} x.down.toAdd.1 x.down.toAdd.2 := rfl
    rw [east, north, pt_zpow.{u}, pt_zpow.{u}, pt_mul.{u}]
    simpa using hx'.symm
  rw [← hx]
  exact mul_mem (zpow_mem he _) (zpow_mem hn _)

-- Move along one axis throughout each block [4^k, 4^(k+1)).
private def direction (n : ℕ) : Grid.{u} :=
  if Nat.log 4 n % 2 = 0 then east.{u} else north.{u}

private def ray : ℕ → Grid.{u}
  | 0 => 1
  | n+1 => ray n * direction.{u} n

private theorem direction_choice (n : ℕ) : direction.{u} n = east.{u} ∨ direction.{u} n = north.{u} := by
  unfold direction
  split <;> simp

private theorem height_ray (n : ℕ) : height.{u} (ray.{u} n) = n := by
  induction n with
  | zero => exact height_one.{u}
  | succ n ih =>
    rw [ray, height_mul.{u}, ih]
    rcases direction_choice.{u} n with he | hn
    · rw [he, east_height.{u}, Nat.cast_succ]
    · rw [hn, north_height.{u}, Nat.cast_succ]

private theorem ray_coordinates (n : ℕ) :
    0 ≤ (ray.{u} n).down.toAdd.1 ∧ 0 ≤ (ray.{u} n).down.toAdd.2 := by
  induction n with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ n ih =>
    rw [ray]
    rcases direction_choice.{u} n with he | hn
    · rw [he]
      change 0 ≤ (ray.{u} n).down.toAdd.1 + 1 ∧ 0 ≤ (ray.{u} n).down.toAdd.2 + 0
      omega
    · rw [hn]
      change 0 ≤ (ray.{u} n).down.toAdd.1 + 0 ∧ 0 ≤ (ray.{u} n).down.toAdd.2 + 1
      omega

private theorem word_height (w : List Grid.{u})
    (hw : ∀ a ∈ w, a ∈ generators.{u} ∨ a⁻¹ ∈ generators.{u}) :
    height.{u} w.prod ≤ (w.length : ℤ) := by
  classical
  induction w with
  | nil => exact le_rfl
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have ht := ih (fun s hs => hw s (List.mem_cons_of_mem a hs))
    have hb : height.{u} a ≤ 1 := by
      simp only [generators, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with (he | hn) | (he | hn)
      · rw [he, east_height.{u}]
      · rw [hn, north_height.{u}]
      · have hv := congrArg height.{u} he
        rw [height_inv.{u}, east_height.{u}] at hv
        omega
      · have hv := congrArg height.{u} hn
        rw [height_inv.{u}, north_height.{u}] at hv
        omega
    simp only [List.prod_cons, List.length_cons, height_mul.{u}, Nat.cast_succ]
    omega

private theorem ray_word (m k : ℕ) : ∃ w : List Grid, w.length = k ∧
    (∀ a ∈ w, a ∈ generators.{u} ∨ a⁻¹ ∈ generators.{u}) ∧
    w.prod = (ray.{u} m)⁻¹ * ray.{u} (m+k) := by
  induction k with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨w, hw, ha, hp⟩ := ih
    refine ⟨w ++ [direction.{u} (m+k)], by simp [hw], ?_, ?_⟩
    · intro a hm
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | rfl
      · exact ha _ hm
      · rcases direction_choice.{u} (m+k) with he | hn
        · exact Or.inl (by simp [he, generators])
        · exact Or.inl (by simp [hn, generators])
    · simp [List.prod_append, hp, ray, mul_assoc]

private theorem geodesic : IsWordGeodesicRay generators.{u} ray.{u} := by
  intro m n hmn
  let U : Set ℕ := {l | ∃ w : List Grid, w.length = l ∧
      (∀ a ∈ w, a ∈ generators.{u} ∨ a⁻¹ ∈ generators.{u}) ∧ w.prod = (ray.{u} m)⁻¹ * ray.{u} n}
  have hs : n - m ∈ U := by
    simpa [U, Nat.add_sub_of_le hmn] using ray_word.{u} m (n-m)
  change sInf U = n-m
  apply le_antisymm (Nat.sInf_le hs)
  obtain ⟨w, hw, ha, hp⟩ := Nat.sInf_mem (show U.Nonempty from ⟨_, hs⟩)
  have h := word_height.{u} w ha
  rw [hp, height_mul.{u}, height_inv.{u}, height_ray.{u}, height_ray.{u}, hw] at h
  omega

private def sign (k : ℕ) : ℤ := if k % 2 = 0 then 1 else -1

private theorem block_skew (k j : ℕ) (hj : j ≤ 3 * 4^k) :
    skew.{u} (ray.{u} (4^k + j)) = skew.{u} (ray.{u} (4^k)) + (j : ℤ) * sign k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlog : Nat.log 4 (4^k+j) = k := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · omega
      · rw [pow_succ]
        omega
    have hdir : skew.{u} (direction.{u} (4^k+j)) = sign k := by
      have he : skew.{u} east.{u} = 1 := by decide
      have hn : skew.{u} north.{u} = -1 := by decide
      unfold direction sign
      rw [hlog]
      split <;> assumption
    rw [Nat.add_succ, ray, skew_mul.{u}, hdir, ih (by omega), Nat.cast_succ]
    ring

private theorem endpoint_skew (k : ℕ) :
    ((4^(k+1) : ℕ) : ℤ) ≤ 2 * sign k * skew.{u} (ray.{u} (4^(k+1))) := by
  have hb := block_skew.{u} k (3*4^k) le_rfl
  have hindex : 4^k + 3 * 4^k = (4 : ℕ)^(k+1) := by rw [pow_succ]; omega
  rw [hindex, Nat.cast_mul] at hb
  have hh := height_ray.{u} (4^k)
  have hc := ray_coordinates.{u} (4^k)
  have hlow : -((4^k : ℕ) : ℤ) ≤ skew.{u} (ray.{u} (4^k)) := by
    unfold height at hh
    unfold skew
    omega
  have hhigh : skew.{u} (ray.{u} (4^k)) ≤ ((4^k : ℕ) : ℤ) := by
    unfold height at hh
    unfold skew
    omega
  rw [hb, pow_succ, Nat.cast_mul]
  push_cast at hlow hhigh
  unfold sign
  split <;> norm_num <;> omega


private theorem weight_target (a b : ℕ) : weight.{u} (pt.{u} a b) = (2 : ℝ)^(a+b) := by
  have h : height.{u} (pt.{u} a b) = ((a+b : ℕ) : ℤ) := by
    change (a : ℤ) + (b : ℤ) = _
    norm_cast
  rw [weight, h, zpow_natCast]

private theorem bound_target (a b n : ℕ) :
    P.{u} n 1 (pt.{u} a b) ≤ (2 : ℝ)^(a+b) * (3/4 : ℝ)^n := by
  have h := transition_bound.{u} n 1 (pt.{u} a b)
  have h1 : weight.{u} (1 : Grid.{u}) = 1 := by simp [weight, height_one.{u}]
  simpa only [weight_target.{u}, h1, div_one] using h

-- At distance d, at least half the Green mass comes before this cutoff.
private def cutoff (d : ℕ) : ℕ := 16 * (d+1)

private theorem tail (a b : ℕ) :
    (∑' n : ℕ, P.{u} (n + cutoff (a+b) + 1) 1 (pt.{u} a b)) ≤ p^(a+b) / 2 := by
  let d := a+b
  let C : ℝ := (2 : ℝ)^d * (3/4 : ℝ)^cutoff d
  have hdom (n : ℕ) : P.{u} (n+cutoff d+1) 1 (pt.{u} a b) ≤ C * (3/4 : ℝ)^n := by
    apply (bound_target.{u} a b _).trans
    change (2 : ℝ)^d * (3/4 : ℝ)^(n+cutoff d+1) ≤ _
    rw [pow_succ (3/4 : ℝ) (n+cutoff d), pow_add (3/4 : ℝ) n (cutoff d)]
    dsimp only [C]
    have h : 0 ≤ (2 : ℝ)^d * ((3/4 : ℝ)^n * (3/4 : ℝ)^cutoff d) := by positivity
    linarith only [h]
  have hgeo := geometric.mul_left C
  have hsum := Summable.of_nonneg_of_le
    (fun n => nonnegative.{u} (n+cutoff d+1) 1 (pt.{u} a b)) hdom hgeo
  calc
    (∑' n : ℕ, P.{u} (n+cutoff d+1) 1 (pt.{u} a b)) ≤ ∑' n : ℕ, C * (3/4 : ℝ)^n :=
      hsum.tsum_le_tsum hdom hgeo
    _ = C * 4 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    _ ≤ p^d / 2 := by
      have h₁ : 2 * (3/4 : ℝ)^16 ≤ p := by norm_num [p]
      have h₂ : (3/4 : ℝ)^16 * 4 ≤ 1/2 := by norm_num
      have h₃ : (2 * (3/4 : ℝ)^16)^d ≤ p^d :=
        pow_le_pow_left₀ (by positivity) h₁ _
      have h₄ : 0 ≤ p^d := pow_nonneg (by norm_num [p]) _
      dsimp only [C, cutoff]
      rw [pow_mul, pow_succ]
      rw [mul_pow] at h₃
      linarith only [mul_le_mul_of_nonneg_right h₃
        (show 0 ≤ (3/4 : ℝ)^16 * 4 by positivity),
        mul_le_mul_of_nonneg_left h₂ h₄]

private theorem green_lower (a b : ℕ) : p^(a+b) ≤ green law.{u} 1 (pt.{u} a b) :=
  (lower.{u} a b).trans ((transient.{u} 1 (pt.{u} a b)).le_tsum (a+b)
    fun n _ => nonnegative.{u} n 1 (pt.{u} a b))

set_option maxHeartbeats 1000000 in
private theorem initial_mass (a b : ℕ) (hab : 0 < a+b) :
    green law.{u} 1 (pt.{u} a b) / 2 ≤
      ∑ n ∈ Finset.range (cutoff (a+b)), P.{u} (n+1) 1 (pt.{u} a b) := by
  have hy : (1 : Grid.{u}) ≠ pt.{u} a b := by
    intro he
    have hh := congrArg height.{u} he
    rw [height_one.{u}] at hh
    change (0 : ℤ) = (a : ℤ) + (b : ℤ) at hh
    omega
  have hz : P.{u} 0 1 (pt.{u} a b) = 0 := by simp [zero.{u}, hy]
  have h := (transient.{u} 1 (pt.{u} a b)).tsum_eq_zero_add
  rw [hz, zero_add] at h
  have hs : Summable (fun n : ℕ => P.{u} (n+1) 1 (pt.{u} a b)) :=
    (summable_nat_add_iff 1).mpr (transient.{u} 1 (pt.{u} a b))
  have hsplit := hs.sum_add_tsum_nat_add (cutoff (a+b))
  have hl := green_lower.{u} a b
  have ht := tail.{u} a b
  change green law.{u} 1 (pt.{u} a b) = _ at h
  have he : green law.{u} 1 (pt.{u} a b) =
      (∑ n ∈ Finset.range (cutoff (a+b)), P.{u} (n+1) 1 (pt.{u} a b)) +
        (∑' n : ℕ, P.{u} (n+cutoff (a+b)+1) 1 (pt.{u} a b)) :=
    h.trans hsplit.symm
  linarith only [he, hl, ht]

private theorem separation (a b : ℕ) (hab : 0 < a+b) (s : ℝ)
    (hsk : ((a+b : ℕ) : ℝ)/2 ≤ s * ((a : ℝ) - b)) :
    (1/128 : ℝ) ≤ s *
      (martinKernel law.{u} (pt.{u} a b) east.{u} - martinKernel law.{u} (pt.{u} a b) north.{u}) := by
  let d : ℕ := a+b
  let y := pt.{u} a b
  let D : ℕ → ℝ := fun n => s * (P.{u} n east.{u} y - P.{u} n north.{u} y)
  let δ : ℝ := s * ((a : ℝ) - b)
  have hd : 0 < (d : ℝ) := by exact_mod_cast hab
  have hδ : 0 ≤ δ := by
    change (d : ℝ)/2 ≤ δ at hsk
    linarith
  have hbal (n : ℕ) : ((n : ℝ)+1) * p * D n = δ * P.{u} (n+1) 1 y := by
    have h := balance.{u} n 1 y
    have hg : displacement.{u} 1 y = (a : ℝ) - b := by
      unfold displacement skew
      change (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) - ((0 : ℤ) : ℝ) = _
      push_cast
      ring
    rw [one_mul, one_mul, hg] at h
    dsimp only [D, δ]
    linear_combination s * h
  have hp : 0 < p := by norm_num [p]
  have hcoef (n : ℕ) : 0 < ((n : ℝ)+1) * p := by positivity
  have hD (n : ℕ) : 0 ≤ D n := by
    have h : 0 ≤ ((n : ℝ)+1) * p * D n := by
      rw [hbal]
      exact mul_nonneg hδ (nonnegative.{u} ..)
    exact nonneg_of_mul_nonneg_right h (hcoef n)
  have hshort (n : ℕ) (hn : n ∈ Finset.range (cutoff d)) :
      P.{u} (n+1) 1 y / 64 ≤ D n := by
    have hc : n+1 ≤ 32*d := by
      have hh : n < 16*(d+1) := Finset.mem_range.mp hn
      have hd' : 0 < d := hab
      omega
    have hn' : (n : ℝ)+1 ≤ 32 * (d : ℝ) := by exact_mod_cast hc
    have hnc : ((n : ℝ)+1)*p ≤ 32*(d : ℝ) := by
      have hf := mul_le_mul_of_nonneg_left (show p ≤ 1 by norm_num [p])
        (show 0 ≤ (n : ℝ)+1 by positivity)
      linarith
    have hx := mul_le_mul_of_nonneg_right hnc (hD n)
    have hy := mul_le_mul_of_nonneg_right hsk (nonnegative.{u} (n+1) 1 y)
    have hh : (d : ℝ) * (P.{u} (n+1) 1 y / 64) ≤ (d : ℝ) * D n := by
      change (d : ℝ)/2 * P.{u} (n+1) 1 y ≤ δ * P.{u} (n+1) 1 y at hy
      nlinarith only [hx, hy, hbal n]
    exact le_of_mul_le_mul_left hh hd
  have hDs : Summable D := ((transient.{u} east.{u} y).sub (transient.{u} north.{u} y)).mul_left s
  have hsum : (∑ n ∈ Finset.range (cutoff d), P.{u} (n+1) 1 y) / 64 ≤ ∑' n, D n := by
    rw [Finset.sum_div]
    exact (Finset.sum_le_sum fun n hn => hshort n hn).trans
      (hDs.sum_le_tsum _ fun n _ => hD n)
  have htsum : (∑' n, D n) = s * (green law.{u} east.{u} y - green law.{u} north.{u} y) := by
    dsimp only [D]
    rw [tsum_mul_left, (transient.{u} east.{u} y).tsum_sub (transient.{u} north.{u} y)]
    rfl
  rw [htsum] at hsum
  have hinit := initial_mass.{u} a b hab
  have hg : 0 < green law.{u} 1 y := (pow_pos hp _).trans_le (green_lower.{u} a b)
  change (1/128 : ℝ) ≤ s * (green law.{u} east.{u} y / green law.{u} 1 y -
    green law.{u} north.{u} y / green law.{u} 1 y)
  rw [← sub_div, ← mul_div_assoc, le_div_iff₀ hg]
  change green law.{u} 1 y / 2 ≤ ∑ n ∈ Finset.range (cutoff d), P.{u} (n+1) 1 y at hinit
  linarith

private theorem ray_separation (k : ℕ) :
    (1/128 : ℝ) ≤ (sign k : ℝ) *
      (martinKernel law.{u} (ray.{u} (4^(k+1))) east.{u} -
        martinKernel law.{u} (ray.{u} (4^(k+1))) north.{u}) := by
  let n : ℕ := 4^(k+1)
  let a := (ray.{u} n).down.toAdd.1.toNat
  let b := (ray.{u} n).down.toAdd.2.toNat
  obtain ⟨ha, hb⟩ := ray_coordinates.{u} n
  have ha' : (a : ℤ) = (ray.{u} n).down.toAdd.1 := Int.toNat_of_nonneg ha
  have hb' : (b : ℤ) = (ray.{u} n).down.toAdd.2 := Int.toNat_of_nonneg hb
  have he : ray.{u} n = pt.{u} a b := by
    apply ULift.down_injective
    apply Multiplicative.toAdd.injective
    change ((ray.{u} n).down.toAdd.1, (ray.{u} n).down.toAdd.2) = ((a : ℤ), (b : ℤ))
    rw [ha', hb']
  have hn : a+b = n := by
    have hh := height_ray.{u} n
    rw [he] at hh
    change (a : ℤ)+(b : ℤ) = (n : ℤ) at hh
    exact_mod_cast hh
  have hnpos : 0 < n := by dsimp [n]; positivity
  have hs : (n : ℤ) ≤ 2 * sign k * skew.{u} (ray.{u} n) := endpoint_skew.{u} k
  rw [he] at hs
  change (n : ℤ) ≤ 2 * sign k * ((a : ℤ)-(b : ℤ)) at hs
  have hs' : (n : ℝ) ≤ 2 * (sign k : ℝ) * ((a : ℝ)-(b : ℝ)) := by exact_mod_cast hs
  have hd : ((a+b : ℕ) : ℝ)/2 ≤ (sign k : ℝ) * ((a : ℝ) - b) := by
    rw [hn]
    linarith
  change (1/128 : ℝ) ≤ (sign k : ℝ) *
    (martinKernel law.{u} (ray.{u} n) east.{u} - martinKernel law.{u} (ray.{u} n) north.{u})
  rw [he]
  exact separation.{u} a b (hn.symm ▸ hnpos) _ hd

private theorem no_limit (ξ : Grid.{u} → ℝ) :
    ¬ Tendsto (fun n => martinKernel law.{u} (ray.{u} n)) atTop (nhds ξ) := by
  intro ht
  let f : ℕ → ℝ := fun n => martinKernel law.{u} (ray.{u} n) east.{u} - martinKernel law.{u} (ray.{u} n) north.{u}
  have he : Tendsto (fun n => martinKernel law.{u} (ray.{u} n) east.{u}) atTop (nhds (ξ east.{u})) :=
    ((continuous_apply east.{u}).tendsto ξ).comp ht
  have hn : Tendsto (fun n => martinKernel law.{u} (ray.{u} n) north.{u}) atTop (nhds (ξ north.{u})) :=
    ((continuous_apply north.{u}).tendsto ξ).comp ht
  have hf : Tendsto f atTop (nhds (ξ east.{u} - ξ north.{u})) := he.sub hn
  rcases le_or_gt (ξ east.{u} - ξ north.{u}) 0 with h | h
  · have hsmall : ∀ᶠ n in atTop, f n < (1/256 : ℝ) :=
      (tendsto_order.1 hf).2 _ (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
    let k := 2*N
    have hk : sign k = 1 := by
      have hm : k % 2 = 0 := by dsimp [k]; omega
      simp [sign, hm]
    have htail : N ≤ (4 : ℕ)^(k+1) := by
      have hg : k+1 < (4 : ℕ)^(k+1) := Nat.lt_pow_self (by decide)
      have hNk : N ≤ k+1 := by dsimp [k]; omega
      exact hNk.trans hg.le
    have hs : (1/128 : ℝ) ≤ (sign k : ℝ) * f (4^(k+1)) := ray_separation.{u} k
    rw [hk] at hs
    norm_num at hs
    have hf' := hN _ htail
    linarith
  · have hlarge : ∀ᶠ n in atTop, (-1/256 : ℝ) < f n :=
      (tendsto_order.1 hf).1 _ (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.1 hlarge
    let k := 2*N+1
    have hk : sign k = -1 := by
      have hm : k % 2 ≠ 0 := by dsimp [k]; omega
      simp [sign, hm]
    have htail : N ≤ (4 : ℕ)^(k+1) := by
      have hg : k+1 < (4 : ℕ)^(k+1) := Nat.lt_pow_self (by decide)
      have hNk : N ≤ k+1 := by dsimp [k]; omega
      exact hNk.trans hg.le
    have hs : (1/128 : ℝ) ≤ (sign k : ℝ) * f (4^(k+1)) := ray_separation.{u} k
    rw [hk] at hs
    norm_num at hs
    have hf' := hN _ htail
    linarith

end

end OMA.Counter506960

open OMA.Counter506960 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506960.main) := by
  intro h
  obtain ⟨ξ, _, hξ⟩ := h Grid generators generates law mass irreducible transient ray geodesic
  exact no_limit ξ hξ
