import OMAStatements.S_mo_351847

/-
Crux. For the fixed grid of all pairs p = (i,j) with 0 ≤ i < 33 and
0 ≤ j < 12, set a(p) = 2^i 3^j and
w(p) = (-1)^(i+j) min(i+1,33-i) min(j+1,12-j).
For all grid pairs p,q put r(p,q) = R(a(p),a(q)).
Then the sum over all ordered grid pairs p,q of
w(p) w(q) · (4/r(p,q)^2 - 8/r(p,q)^4) is strictly negative.
-/

open scoped BigOperators
open OMA.S_mo_351847
open UniqueFactorizationMonoid

namespace OMA.Mo351847

private abbrev Grid := Fin 33 × Fin 12
private def number (p : Grid) : ℕ := 2 ^ p.1.val * 3 ^ p.2.val
private def limit : ℕ := 2 ^ 32 * 3 ^ 11

private def tent (k i : ℕ) : ℕ := min (i + 1) (k - i)

private def sign (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

private def weight (p : Grid) : ℝ :=
  (sign (p.1.val + p.2.val) : ℝ) * tent 33 p.1.val * tent 12 p.2.val

private noncomputable def F (r : ℝ) : ℝ := 4 / r ^ 2 - 8 / r ^ 4

private def index (p : Grid) : Fin limit :=
  ⟨number p - 1, by
    have hp : 0 < number p := by unfold number; positivity
    have hx : 2 ^ p.1.val ≤ (2 : ℕ) ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    have hy : 3 ^ p.2.val ≤ (3 : ℕ) ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
    have hb : number p ≤ limit := Nat.mul_le_mul hx hy
    omega⟩

private theorem index_val (p : Grid) : (index p).val + 1 = number p := by
  have hp : 0 < number p := by unfold number; positivity
  exact Nat.sub_add_cancel hp

private theorem G_entry (p q : Grid) :
    G limit (index p) (index q) = F (R (number p) (number q)) := by
  rw [G, index_val, index_val]
  unfold F
  by_cases h : (R (number p) (number q) : ℝ) = 0
  · simp [h]
  · field_simp
    ring

-- Offsets are stored with a shift by the dimension so they are natural numbers.
private def diff {k : ℕ} (i j : Fin k) : Fin (2 * k) :=
  ⟨i.val + k - j.val, by omega⟩

private def leftFactor (d : Fin 66) (e : Fin 24) : ℕ :=
  2 ^ (d.val - 33) * 3 ^ (e.val - 12)

private def rightFactor (d : Fin 66) (e : Fin 24) : ℕ :=
  2 ^ (33 - d.val) * 3 ^ (12 - e.val)

private def reduced (d : Fin 66) (e : Fin 24) : ℕ :=
  leftFactor d e * rightFactor d e * (leftFactor d e + rightFactor d e)

private theorem reduced_ge_two (d : Fin 66) (e : Fin 24) : 2 ≤ reduced d e := by
  have hA : 0 < leftFactor d e := by unfold leftFactor; positivity
  have hB : 0 < rightFactor d e := by unfold rightFactor; positivity
  exact (show 2 ≤ leftFactor d e + rightFactor d e by omega).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hA hB))

private theorem same_base_coprime (b x y : ℕ) :
    (b ^ (x - y)).Coprime (b ^ (y - x)) := by
  rcases le_total x y with h | h
  · simp [Nat.sub_eq_zero_of_le h]
  · simp [Nat.sub_eq_zero_of_le h]

private theorem factors_coprime (d : Fin 66) (e : Fin 24) :
    (leftFactor d e).Coprime (rightFactor d e) := by
  have h : Nat.Coprime 2 3 := by decide
  exact ((same_base_coprime 2 d.val 33).mul_right (h.pow _ _)).mul_left
    ((h.symm.pow _ _).mul_right (same_base_coprime 3 e.val 12))

private theorem pow_min_diff (b k : ℕ) (i j : Fin k) :
    b ^ (min i.val j.val) * b ^ ((diff i j).val - k) = b ^ i.val := by
  rw [← pow_add]
  congr 1
  change min i.val j.val + (i.val + k - j.val - k) = i.val
  omega

private theorem pow_min_diff' (b k : ℕ) (i j : Fin k) :
    b ^ (min i.val j.val) * b ^ (k - (diff i j).val) = b ^ j.val := by
  rw [← pow_add]
  congr 1
  change min i.val j.val + (k - (i.val + k - j.val)) = j.val
  omega

private theorem radical_reduced (p q : Grid) :
    R (number p) (number q) = radical (reduced (diff p.1 q.1) (diff p.2 q.2)) := by
  let g : ℕ := 2 ^ (min p.1.val q.1.val) * 3 ^ (min p.2.val q.2.val)
  let d := diff p.1 q.1
  let e := diff p.2 q.2
  have hg : 0 < g := by dsimp [g]; positivity
  have hp : g * leftFactor d e = number p := by
    unfold g leftFactor number d e
    rw [mul_mul_mul_comm, pow_min_diff, pow_min_diff]
  have hq : g * rightFactor d e = number q := by
    unfold g rightFactor number d e
    rw [mul_mul_mul_comm, pow_min_diff', pow_min_diff']
  rw [R, ← hp, ← hq, Nat.gcd_mul_left, (factors_coprime d e).gcd_eq_one, mul_one]
  change radical ((g * leftFactor d e) * (g * rightFactor d e) *
    (g * leftFactor d e + g * rightFactor d e) / g ^ 3) = radical (reduced d e)
  have heq : (g * leftFactor d e) * (g * rightFactor d e) *
      (g * leftFactor d e + g * rightFactor d e) = g ^ 3 * reduced d e := by
    unfold reduced
    ring
  rw [heq, Nat.mul_div_cancel_left _ (pow_pos hg _)]


-- The primorial computes the small-prime part of the radical by a gcd.
private def smallProduct : ℕ := 2305567963945518424753102147331756070

private theorem smallProduct_eq : smallProduct = primorial 100 := by
  decide

private def residual (n : ℕ) : ℕ := n / n.gcd (smallProduct ^ 64)

private def lowerRad (n : ℕ) : ℕ :=
  max 2 (n.gcd smallProduct * (if 1 < residual n ∧ (residual n).Coprime smallProduct
    then 101 else 1))

private theorem lowerRad_le {n : ℕ} (hn : 2 ≤ n) : lowerRad n ≤ radical n := by
  have hn0 : n ≠ 0 := by omega
  let g := n.gcd smallProduct
  have hg : g ∣ smallProduct := Nat.gcd_dvd_right _ _
  have hgs : Squarefree g := (smallProduct_eq ▸ squarefree_primorial 100).squarefree_of_dvd hg
  have hgr : g ∣ radical n :=
    (dvd_radical_iff hgs.isRadical hn0).2 (Nat.gcd_dvd_left _ _)
  apply max_le (Nat.two_le_radical_iff.mpr hn)
  change g * (if 1 < residual n ∧ (residual n).Coprime smallProduct then 101 else 1) ≤ radical n
  split_ifs with ht
  · obtain ⟨p, pp, hpd⟩ := Nat.exists_prime_and_dvd (show residual n ≠ 1 by omega)
    have hpn : p ∣ n := hpd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have hpc : p.Coprime smallProduct := ht.2.of_dvd_left hpd
    have hlarge : 101 ≤ p := by
      have hnot : ¬ p ∣ smallProduct := (pp.coprime_iff_not_dvd).1 hpc
      rw [smallProduct_eq, pp.dvd_primorial_iff] at hnot
      omega
    have hpr : p ∣ radical n := (dvd_radical_iff pp.squarefree.isRadical hn0).2 hpn
    have hgp : g.Coprime p := hpc.symm.of_dvd_left hg
    exact (Nat.mul_le_mul_left g hlarge).trans
      (Nat.le_of_dvd (Nat.radical_pos _) (hgp.mul_dvd_of_dvd_of_dvd hgr hpr))
  · simpa using Nat.le_of_dvd (Nat.radical_pos _) hgr

-- For these reduced products a small power certifies an upper bound on the radical.
private def upperRad (n : ℕ) : ℕ :=
  if n = 6 ∨ n = 12 ∨ n = 72 then 6
  else if n = 84 ∨ n = 756 ∨ n = 2352 then 42
  else if n = 198 ∨ n = 1056 then 66
  else 0

private theorem upperRad_spec {n : ℕ} (h : upperRad n ≠ 0) :
    2 ≤ upperRad n ∧ n ∣ upperRad n ^ 8 := by
  unfold upperRad at h ⊢
  split_ifs at h ⊢ with h₁ h₂ h₃
  · rcases h₁ with rfl | rfl | rfl <;> decide
  · rcases h₂ with rfl | rfl | rfl <;> decide
  · rcases h₃ with rfl | rfl <;> decide
  · exact (h rfl).elim

private theorem radical_le_upperRad {n : ℕ} (hn : n ≠ 0) (h : upperRad n ≠ 0) :
    radical n ≤ upperRad n :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero h)
    ((exists_dvd_pow_iff_radical_dvd hn).1 ⟨8, (upperRad_spec h).2⟩)

private def offsetSign (d : Fin 66) (e : Fin 24) : ℤ :=
  sign (d.val + e.val + 45)

private theorem sign_product (p q : Grid) :
    sign (p.1.val + p.2.val) * sign (q.1.val + q.2.val) =
      offsetSign (diff p.1 q.1) (diff p.2 q.2) := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨u,v⟩
  unfold offsetSign sign
  change (if (i.val + j.val) % 2 = 0 then (1 : ℤ) else -1) *
      (if (u.val + v.val) % 2 = 0 then (1 : ℤ) else -1) =
    if (i.val + 33 - u.val + (j.val + 12 - v.val) + 45) % 2 = 0 then 1 else -1
  split_ifs <;> norm_num <;> omega

private def numerator (r : ℕ) : ℕ := 4000000 * (r ^ 2 - 2)
private def denominator (r : ℕ) : ℕ := r ^ 4

private def upper (d : Fin 66) (e : Fin 24) : ℤ :=
  let n := reduced d e
  if offsetSign d e = 1 then
    let r := lowerRad n
    Int.ofNat (numerator r / denominator r) + 1
  else
    let r := upperRad n;
    -Int.ofNat (numerator r / denominator r)

private noncomputable def scaled (d : Fin 66) (e : Fin 24) : ℝ :=
  1000000 * (offsetSign d e : ℝ) * F ((radical (reduced d e) : ℕ) : ℝ)

private theorem F_nonneg {r : ℝ} (hr : 2 ≤ r) : 0 ≤ F r := by
  unfold F
  have h : 0 < r ^ 2 := by positivity
  have h' : 0 < r ^ 4 := by positivity
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ h' h).2
  have hs : 4 ≤ r ^ 2 := by nlinarith
  nlinarith [sq_nonneg (r ^ 2 - 4)]

private theorem F_anti {r s : ℝ} (hr : 2 ≤ r) (hrs : r ≤ s) : F s ≤ F r := by
  have hri : r ≠ 0 := by linarith
  have hsi : s ≠ 0 := by linarith
  have rewriteF (t : ℝ) (ht : t ≠ 0) :
      F t = (1 - (1 - 4 / t ^ 2) ^ 2) / 2 := by
    unfold F
    field_simp
    ring
  rw [rewriteF r hri, rewriteF s hsi]
  have hr2 : (4 : ℝ) ≤ r ^ 2 := by nlinarith
  have hs2 : r ^ 2 ≤ s ^ 2 := by gcongr
  have h0 : 0 ≤ 1 - 4 / r ^ 2 := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity : 0 < r ^ 2)).2
    simpa using hr2
  have hm : 1 - 4 / r ^ 2 ≤ 1 - 4 / s ^ 2 := by
    gcongr
  have hsquare : (1 - 4 / r ^ 2) ^ 2 ≤ (1 - 4 / s ^ 2) ^ 2 := by
    gcongr
  linarith

private theorem scaled_F (r : ℕ) (hr : 2 ≤ r) :
    1000000 * F (r : ℝ) = (numerator r : ℝ) / (denominator r : ℝ) := by
  have h : 2 ≤ r ^ 2 := (show 2 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_left hr _)
  have hpos : 0 < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  unfold F numerator denominator
  push_cast [Nat.cast_sub h]
  field_simp
  ring

private theorem rounded_bounds (r : ℕ) (hr : 2 ≤ r) :
    ((numerator r / denominator r : ℕ) : ℝ) ≤ 1000000 * F (r : ℝ) ∧
    1000000 * F (r : ℝ) ≤ ((numerator r / denominator r : ℕ) : ℝ) + 1 := by
  have hd : 0 < denominator r := by unfold denominator; positivity
  rw [scaled_F r hr]
  constructor
  · apply (le_div_iff₀ (by exact_mod_cast hd)).2
    exact_mod_cast Nat.div_mul_le_self (numerator r) (denominator r)
  · apply (div_le_iff₀ (by exact_mod_cast hd)).2
    have h := (Nat.lt_mul_div_succ (numerator r) hd).le
    rw [mul_comm] at h
    exact_mod_cast h

private theorem scaled_le_upper (d : Fin 66) (e : Fin 24) : scaled d e ≤ upper d e := by
  have hn := reduced_ge_two d e
  have hr : 2 ≤ radical (reduced d e) := Nat.two_le_radical_iff.mpr hn
  unfold scaled upper
  dsimp only
  split_ifs with hs
  · rw [hs]
    simp only [Int.cast_add, Int.cast_one, Int.ofNat_eq_natCast, Int.cast_natCast, mul_one]
    have hl : 2 ≤ lowerRad (reduced d e) := le_max_left _ _
    have hm : F ((radical (reduced d e) : ℕ) : ℝ) ≤ F (lowerRad (reduced d e) : ℝ) :=
      F_anti (by exact_mod_cast hl) (by exact_mod_cast lowerRad_le hn)
    linarith [(rounded_bounds _ hl).2]
  · have hneg : offsetSign d e = -1 := by
      unfold offsetSign sign at *
      split_ifs at hs ⊢ <;> simp_all
    rw [hneg]
    simp only [Int.cast_neg, Int.cast_one, Int.ofNat_eq_natCast, Int.cast_natCast]
    by_cases h : upperRad (reduced d e) = 0
    · rw [h]
      norm_num [numerator, denominator]
      have hf : 0 ≤ F ((radical (reduced d e) : ℕ) : ℝ) := F_nonneg (by exact_mod_cast hr)
      linarith
    · have hm : F (upperRad (reduced d e) : ℝ) ≤ F ((radical (reduced d e) : ℕ) : ℝ) :=
        F_anti (by exact_mod_cast hr)
          (by exact_mod_cast radical_le_upperRad (by omega : reduced d e ≠ 0) h)
      have hf := (rounded_bounds _ (upperRad_spec h).1).1
      linarith

-- Total tent weight of pairs with the given offset in one coordinate.
private def correlation {k : ℕ} (d : Fin (2 * k)) : ℕ :=
  ∑ i : Fin k, if d.val ≤ i.val + k ∧ i.val + k - d.val < k then
    tent k i.val * tent k (i.val + k - d.val) else 0

private theorem fold_diff {k : ℕ} (f : Fin (2 * k) → ℝ) :
    (∑ i : Fin k, ∑ j : Fin k, (tent k i.val : ℝ) * tent k j.val * f (diff i j)) =
      ∑ d : Fin (2 * k), (correlation d : ℝ) * f d := by
  calc
    _ = ∑ i : Fin k, ∑ j : Fin k, ∑ d : Fin (2 * k),
        if diff i j = d then (tent k i.val : ℝ) * tent k j.val * f d else 0 := by
      simp [Finset.sum_ite_eq]
    _ = ∑ d : Fin (2 * k), ∑ i : Fin k, ∑ j : Fin k,
        if diff i j = d then (tent k i.val : ℝ) * tent k j.val * f d else 0 := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin k)))
        (t := (Finset.univ : Finset (Fin (2 * k))))]
    _ = _ := by
      simp only [correlation, Nat.cast_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : d.val ≤ i.val + k ∧ i.val + k - d.val < k
      · let a : Fin k := ⟨i.val + k - d.val, h.2⟩
        have ha : diff i a = d := by
          apply Fin.ext
          change i.val + k - (i.val + k - d.val) = d.val
          omega
        rw [Finset.sum_eq_single a]
        · simp [ha, h, a]
        · intro j _ hj
          have hne : diff i j ≠ d := by
            intro h'
            apply hj
            apply Fin.ext
            have hh := congrArg Fin.val h'
            change i.val + k - j.val = d.val at hh
            change j.val = i.val + k - d.val
            omega
          simp [hne]
        · simp
      · have hne (j : Fin k) : diff i j ≠ d := by
          intro he
          have hh := congrArg Fin.val he
          change i.val + k - j.val = d.val at hh
          exact h (by omega)
        simp [hne, h]

set_option maxHeartbeats 1200000 in
private theorem fold_grid (K : Fin 66 → Fin 24 → ℝ) :
    (∑ p : Grid, ∑ q : Grid,
        (tent 33 p.1.val : ℝ) * tent 12 p.2.val * tent 33 q.1.val * tent 12 q.2.val *
          K (diff p.1 q.1) (diff p.2 q.2)) =
      ∑ d : Fin 66, ∑ e : Fin 24, (correlation (k := 33) d : ℝ) * correlation (k := 12) e * K d e := by
  simp only [Fintype.sum_prod_type]
  calc
    _ = ∑ i : Fin 33, ∑ u : Fin 33, (tent 33 i.val : ℝ) * tent 33 u.val *
        (∑ j : Fin 12, ∑ v : Fin 12,
          (tent 12 j.val : ℝ) * tent 12 v.val * K (diff i u) (diff j v)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      congr 1
      funext u
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = ∑ d : Fin 66, (correlation (k := 33) d : ℝ) *
        (∑ e : Fin 24, (correlation (k := 12) e : ℝ) * K d e) := by
      simp_rw [fold_diff (k := 12)]
      exact fold_diff (k := 33) (fun d => ∑ e : Fin 24, (correlation (k := 12) e : ℝ) * K d e)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun e _ => (mul_assoc _ _ _).symm)

private def rowTotal (d : Fin 66) : ℤ :=
  ∑ e : Fin 24, (correlation (k := 33) d : ℤ) * (correlation (k := 12) e : ℤ) * upper d e

-- The integer certificate sums only over offsets in the two coordinates.
set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem certificate : (∑ d : Fin 66, rowTotal d) = -2010959972 := by
  decide +kernel


private theorem weighted_upper (d : Fin 66) (e : Fin 24) :
    (correlation (k := 33) d : ℝ) * correlation (k := 12) e * scaled d e ≤
      (((correlation (k := 33) d : ℤ) * correlation (k := 12) e * upper d e : ℤ) : ℝ) := by
  simp only [Int.cast_mul, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (scaled_le_upper d e)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

set_option maxHeartbeats 1500000 in
private theorem negative_grid :
    (∑ p : Grid, ∑ q : Grid, weight p * weight q * F (R (number p) (number q))) < 0 := by
  have hg : 1000000 * (∑ p : Grid, ∑ q : Grid, weight p * weight q *
      F (R (number p) (number q))) =
      ∑ d : Fin 66, ∑ e : Fin 24,
        (correlation (k := 33) d : ℝ) * correlation (k := 12) e * scaled d e := by
    rw [← fold_grid]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    rw [radical_reduced]
    unfold weight scaled
    calc
      _ = ((sign (p.1.val + p.2.val) * sign (q.1.val + q.2.val) : ℤ) : ℝ) *
          (tent 33 p.1.val * tent 12 p.2.val * tent 33 q.1.val * tent 12 q.2.val : ℝ) *
          (1000000 * F ((radical (reduced (diff p.1 q.1) (diff p.2 q.2)) : ℕ) : ℝ)) := by
        push_cast
        ring
      _ = _ := by rw [sign_product]; ring
  have hu : (∑ d : Fin 66, ∑ e : Fin 24,
      (correlation (k := 33) d : ℝ) * correlation (k := 12) e * scaled d e) ≤
        ((∑ d : Fin 66, rowTotal d : ℤ) : ℝ) := by
    simp only [rowTotal, Int.cast_sum]
    apply Finset.sum_le_sum
    intro d _
    apply Finset.sum_le_sum
    intro e _
    exact weighted_upper d e
  have hc : ((∑ d : Fin 66, rowTotal d : ℤ) : ℝ) < 0 := by
    rw [certificate]
    norm_num
  have hneg := hu.trans_lt hc
  rw [← hg] at hneg
  linarith only [hneg]

end OMA.Mo351847

open OMA.Mo351847 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351847.main) := by
  intro h
  have hp := ((h limit (by unfold limit; positivity)).posSemidef.submatrix index)
    |>.dotProduct_mulVec_nonneg weight
  have hs : (∑ p : Grid, ∑ q : Grid,
      weight p * weight q * F (R (number p) (number q))) =
      star weight ⬝ᵥ ((G limit).submatrix index index).mulVec weight := by
    symm
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum,
      Matrix.submatrix_apply, G_entry]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    ring
  rw [← hs] at hp
  exact (not_lt_of_ge hp) negative_grid
