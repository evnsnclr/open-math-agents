import OMAStatements.S_mo_369607

/- Crux: for every q : ℝ with 0 < q < 1 and every v : ℂ with ‖v‖ = 1,
   setting c_j = (-1)^j q^(2j+1) / (1 - (q^(2j+1))^4) for j : ℤ,
   ‖∑' j : ℤ, (c_j : ℂ) * v^j‖^2 =
     ∑' m : ℕ, (2m+1) * q^(4m+2) / (1 - q^(8m+4)).
   At nonzero shifts, a rational identity reduces the Fourier coefficients to
   a sum that vanishes under reflection. At zero, two geometric sums give the RHS. -/

open scoped Topology
open OMA.S_mo_369607

noncomputable section

private def oddIndex (j : ℤ) : ℤ := 2 * j + 1

private def coeff (q : ℝ) (j : ℤ) : ℝ :=
  (-1 : ℝ) ^ j * q ^ oddIndex j / (1 - (q ^ oddIndex j) ^ 4)

private def oddKernel (q : ℝ) (j : ℤ) : ℝ :=
  (q ^ oddIndex j) ^ 2 / (1 - (q ^ oddIndex j) ^ 4)

private lemma oddIndex_nat (m : ℕ) : oddIndex m = ↑(2 * m + 1 : ℕ) := by
  simp [oddIndex]

private lemma oddIndex_reflect (j : ℤ) : oddIndex (-(j + 1)) = -oddIndex j := by
  simp [oddIndex]
  omega

private lemma zpow_four_ne_one {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    {j : ℤ} (hj : j ≠ 0) : (q ^ j) ^ 4 ≠ 1 := by
  rw [← zpow_natCast, ← zpow_mul]
  exact fun h => hj (by
    have hinj : Function.Injective (fun i : ℤ => q ^ i) :=
      (zpow_right_strictAnti₀ hq hq').injective
    have hz := hinj (h.trans (zpow_zero q).symm)
    omega)

private lemma odd_denom_ne {q : ℝ} (hq : 0 < q) (hq' : q < 1) (j : ℤ) :
    1 - (q ^ oddIndex j) ^ 4 ≠ 0 :=
  sub_ne_zero.mpr (Ne.symm (zpow_four_ne_one hq hq' (by unfold oddIndex; omega)))

private lemma neg_one_zpow_sq (j : ℤ) : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm j, zpow_mul]
  norm_num

private lemma coeff_reflect {q : ℝ} (hq : 0 < q) (hq' : q < 1) (j : ℤ) :
    coeff q (-(j + 1)) =
      (-1 : ℝ) ^ j * (q ^ oddIndex j) ^ 3 / (1 - (q ^ oddIndex j) ^ 4) := by
  rw [coeff, oddIndex_reflect, zpow_neg, zpow_neg, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  have hs := neg_one_zpow_sq j
  have ht : ((-1 : ℝ) ^ j)⁻¹ = (-1 : ℝ) ^ j := by
    apply inv_eq_of_mul_eq_one_left
    simpa [pow_two] using hs
  rw [zpow_one, mul_neg_one, inv_neg, ht]
  have hqz : q ^ oddIndex j ≠ 0 := zpow_ne_zero _ hq.ne'
  have hd := odd_denom_ne hq hq' j
  rw [inv_pow]
  have hn : 1 - ((q ^ oddIndex j) ^ 4)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (fun h => hd (sub_eq_zero.mpr (by simpa using congrArg Inv.inv h)))
  rw [div_eq_iff hn]
  field_simp [hqz, hd]
  ring

private lemma oddKernel_reflect {q : ℝ} (hq : 0 < q) (hq' : q < 1) (j : ℤ) :
    oddKernel q (-(j + 1)) = -oddKernel q j := by
  rw [oddKernel, oddKernel, oddIndex_reflect, zpow_neg, inv_pow, inv_pow]
  have hqz : q ^ oddIndex j ≠ 0 := zpow_ne_zero _ hq.ne'
  have hd := odd_denom_ne hq hq' j
  have hn : 1 - ((q ^ oddIndex j) ^ 4)⁻¹ ≠ 0 :=
    sub_ne_zero.mpr (fun h => hd (sub_eq_zero.mpr (by simpa using congrArg Inv.inv h)))
  rw [div_eq_iff hn]
  field_simp [hqz, hd]
  ring

private lemma qpow_bound {q : ℝ} (hq : 0 < q) (hq' : q < 1) (m : ℕ) :
    q ^ (2 * m + 1) ≤ q := by
  simpa using pow_le_pow_of_le_one hq.le hq'.le (show 1 ≤ 2 * m + 1 by omega)

private lemma qpow_denom_bound {q : ℝ} (hq : 0 < q) (hq' : q < 1) (m : ℕ) :
    0 < 1 - q ^ 4 ∧ 1 - q ^ 4 ≤ 1 - (q ^ (2 * m + 1)) ^ 4 := by
  constructor
  · exact sub_pos.mpr (pow_lt_one₀ hq.le hq' (by decide))
  · linarith [pow_le_pow_left₀ (by positivity : 0 ≤ q ^ (2 * m + 1)) (qpow_bound hq hq' m) 4]

private lemma summable_odd_powers {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable (fun m : ℕ => q ^ (2 * m + 1)) := by
  apply (summable_geometric_of_lt_one hq.le hq').comp_injective
  intro i j h
  change 2 * i + 1 = 2 * j + 1 at h
  omega

private lemma summable_coeff_norm {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable (fun j : ℤ => ‖coeff q j‖) := by
  have hs := (summable_odd_powers hq hq').div_const (1 - q ^ 4)
  have hD (m : ℕ) := qpow_denom_bound hq hq' m
  have hsign (m : ℕ) : ‖(-1 : ℝ) ^ m‖ = 1 := by simp [norm_pow]
  apply Summable.of_nat_of_neg_add_one
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hs
    simp only [coeff, oddIndex_nat, zpow_natCast, norm_div, norm_mul, hsign, one_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ q ^ (2 * m + 1)),
      Real.norm_of_nonneg ((hD m).1.le.trans (hD m).2)]
    exact div_le_div_of_nonneg_left (by positivity) (hD m).1 (hD m).2
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hs
    simp only [coeff_reflect hq hq', oddIndex_nat, zpow_natCast, norm_div, norm_mul, hsign, one_mul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (q ^ (2 * m + 1)) ^ 3),
      Real.norm_of_nonneg ((hD m).1.le.trans (hD m).2)]
    apply (div_le_div_of_nonneg_left (by positivity) (hD m).1 (hD m).2).trans
    apply div_le_div_of_nonneg_right _ (hD m).1.le
    simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ q ^ (2 * m + 1))
      ((qpow_bound hq hq' m).trans hq'.le) (show 1 ≤ 3 by decide)

private lemma oddKernel_summable {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    Summable (oddKernel q) := by
  have hs := (summable_odd_powers hq hq').div_const (1 - q ^ 4)
  have hD (m : ℕ) := qpow_denom_bound hq hq' m
  have hnat : Summable (fun m : ℕ => oddKernel q m) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => ?_) hs
    · unfold oddKernel
      exact div_nonneg (sq_nonneg _) (by
        rw [oddIndex_nat, zpow_natCast]
        exact (hD m).1.le.trans (hD m).2)
    · rw [oddKernel, oddIndex_nat, zpow_natCast]
      apply (div_le_div_of_nonneg_left (sq_nonneg _) (hD m).1 (hD m).2).trans
      apply div_le_div_of_nonneg_right _ (hD m).1.le
      simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ q ^ (2 * m + 1))
        ((qpow_bound hq hq' m).trans hq'.le) (show 1 ≤ 2 by decide)
  apply hnat.of_nat_of_neg_add_one
  simpa only [oddKernel_reflect hq hq'] using hnat.neg

private lemma oddKernel_tsum {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    ∑' j : ℤ, oddKernel q j = 0 := by
  rw [← tsum_nat_add_neg_add_one (oddKernel_summable hq hq')]
  simp only [oddKernel_reflect hq hq', add_neg_cancel, tsum_zero]

-- At a nonzero shift, both sums reduce to oddKernel_tsum.
private lemma coeff_corr {q : ℝ} (hq : 0 < q) (hq' : q < 1) {l : ℤ} (hl : l ≠ 0) :
    ∑' j : ℤ, coeff q (j + l) * coeff q j = 0 := by
  let d := q ^ (2 * l)
  have hd : 1 - d ^ 4 ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (zpow_four_ne_one hq hq' (by omega)))
  have hp (j : ℤ) : (1 - d ^ 4) * (coeff q (j + l) * coeff q j) =
      ((-1 : ℝ) ^ l * d) * (oddKernel q j - d ^ 2 * oddKernel q (j + l)) := by
    have hx : q ^ oddIndex (j + l) = q ^ oddIndex j * d := by
      rw [show oddIndex (j + l) = oddIndex j + 2 * l by unfold oddIndex; omega,
        zpow_add₀ hq.ne']
    have h₁ := odd_denom_ne hq hq' j
    have h₂ := odd_denom_ne hq hq' (j + l)
    simp only [coeff, oddKernel, hx, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [hx, mul_pow, mul_comm] at h₂
    simp only [mul_pow, mul_comm ((q ^ oddIndex j) ^ 4) (d ^ 4)]
    field_simp [h₁, h₂]
    ring_nf
    simp only [neg_one_zpow_sq]
    ring
  have hs := oddKernel_summable hq hq'
  have ht : Summable (fun j : ℤ => oddKernel q (j + l)) :=
    (Equiv.addRight l).summable_iff.mpr hs
  have hz : (∑' j : ℤ, oddKernel q (j + l)) = 0 :=
    ((Equiv.addRight l).tsum_eq (oddKernel q)).trans (oddKernel_tsum hq hq')
  have he : (1 - d ^ 4) * (∑' j : ℤ, coeff q (j + l) * coeff q j) = 0 := by
    rw [← tsum_mul_left]
    simp_rw [hp, tsum_mul_left]
    rw [hs.tsum_sub (ht.mul_left _), tsum_mul_left, hz, oddKernel_tsum hq hq']
    ring
  exact (mul_eq_zero.mp he).resolve_left hd

private def oddWeight (q : ℝ) (m : ℕ) : ℝ :=
  (2 * (m : ℝ) + 1) * (q ^ (2 * m + 1)) ^ 2 / (1 - (q ^ (2 * m + 1)) ^ 4)

private lemma hasSum_odd_geometric {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasSum (fun n : ℕ => x ^ (2 * n + 1)) (x / (1 - x ^ 2)) := by
  have h := hasSum_geometric_of_lt_one (by positivity : 0 ≤ x ^ 2)
    (pow_lt_one₀ hx.le hx' (by decide : (2 : ℕ) ≠ 0))
  simpa only [pow_add, pow_mul, pow_one, mul_comm x, div_eq_mul_inv] using h.mul_left x

private lemma hasSum_odd_weighted_geometric {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    HasSum (fun n : ℕ => (2 * (n : ℝ) + 1) * x ^ (2 * n + 1))
      (x * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) := by
  have hx₂ := pow_lt_one₀ hx.le hx' (by decide : (2 : ℕ) ≠ 0)
  have hn : ‖x ^ 2‖ < 1 := by rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one hn
  have h₂ := hasSum_geometric_of_lt_one (sq_nonneg x) hx₂
  have H := ((h₁.mul_left 2).add h₂).mul_left x
  have he : x * (2 * (x ^ 2 / (1 - x ^ 2) ^ 2) + (1 - x ^ 2)⁻¹) =
      x * (1 + x ^ 2) / (1 - x ^ 2) ^ 2 := by
    have hd : 1 - x ^ 2 ≠ 0 := sub_ne_zero.mpr hx₂.ne'
    field_simp
    ring
  rw [← he]
  refine H.congr_fun fun n => ?_
  rw [pow_add, pow_mul, pow_one]
  ring

private lemma diagonal_hasSum {q : ℝ} (hq : 0 < q) (hq' : q < 1) :
    HasSum (fun j : ℤ => coeff q j * coeff q j) (∑' m : ℕ, oddWeight q m) := by
  let x := q ^ 2
  have hx : 0 < x := by dsimp [x]; positivity
  have hx' : x < 1 := pow_lt_one₀ hq.le hq' (by decide)
  -- Summing first over the second index gives the sum of two coefficient squares.
  let f : ℕ × ℕ → ℝ := fun p =>
    (2 * (p.2 : ℝ) + 1) * x ^ ((2 * p.1 + 1) * (2 * p.2 + 1))
  have hf : Summable f := by
    let e : ℕ × ℕ → ℕ+ × ℕ+ := fun p =>
      (⟨2 * p.1 + 1, by omega⟩, ⟨2 * p.2 + 1, by omega⟩)
    have he : Function.Injective e := by
      intro p p' h
      have h₁ := congrArg (fun t : ℕ+ × ℕ+ => (t.1 : ℕ)) h
      have h₂ := congrArg (fun t : ℕ+ × ℕ+ => (t.2 : ℕ)) h
      change 2 * p.1 + 1 = 2 * p'.1 + 1 at h₁
      change 2 * p.2 + 1 = 2 * p'.2 + 1 at h₂
      exact Prod.ext (by omega) (by omega)
    have hn : ‖x‖ < 1 := by rwa [Real.norm_of_nonneg hx.le]
    simpa [f, e, PNat.mk_coe, Function.comp_def, Nat.cast_add, Nat.cast_mul] using
      (summable_prod_mul_pow 1 hn).comp_injective he
  have hpow (m : ℕ) : x ^ (2 * m + 1) = (q ^ (2 * m + 1)) ^ 2 := by
    rw [show x = q ^ 2 from rfl, ← pow_mul, ← pow_mul, Nat.mul_comm 2]
  have hl (m : ℕ) : HasSum (fun n : ℕ => f (m, n))
      (coeff q (m : ℤ) * coeff q (m : ℤ) +
        coeff q (-((m : ℤ) + 1)) * coeff q (-((m : ℤ) + 1))) := by
    have hy : 0 < x ^ (2 * m + 1) := pow_pos hx _
    have hy' : x ^ (2 * m + 1) < 1 := pow_lt_one₀ hx.le hx' (by omega)
    have H := hasSum_odd_weighted_geometric hy hy'
    have he : x ^ (2 * m + 1) * (1 + (x ^ (2 * m + 1)) ^ 2) /
        (1 - (x ^ (2 * m + 1)) ^ 2) ^ 2 =
        coeff q (m : ℤ) * coeff q (m : ℤ) +
          coeff q (-((m : ℤ) + 1)) * coeff q (-((m : ℤ) + 1)) := by
      rw [hpow, coeff_reflect hq hq']
      simp only [coeff, oddIndex_nat, zpow_natCast]
      let t := q ^ (2 * m + 1)
      let s := (-1 : ℝ) ^ m
      change t ^ 2 * (1 + (t ^ 2) ^ 2) / (1 - (t ^ 2) ^ 2) ^ 2 =
        (s * t / (1 - t ^ 4)) * (s * t / (1 - t ^ 4)) +
        (s * t ^ 3 / (1 - t ^ 4)) * (s * t ^ 3 / (1 - t ^ 4))
      have hs : s ^ 2 = 1 := by simpa only [s, zpow_natCast] using neg_one_zpow_sq (m : ℤ)
      rw [← sq, ← sq, div_pow, div_pow, mul_pow, mul_pow, hs, one_mul, one_mul]
      norm_num [← pow_mul]
      ring
    rw [← he]
    exact H.congr_fun fun n => by simp [f, pow_mul]
  have hr (n : ℕ) : HasSum (fun m : ℕ => f (m, n)) (oddWeight q n) := by
    have hy : 0 < x ^ (2 * n + 1) := pow_pos hx _
    have hy' : x ^ (2 * n + 1) < 1 := pow_lt_one₀ hx.le hx' (by omega)
    have he : (2 * (n : ℝ) + 1) * (x ^ (2 * n + 1) / (1 - (x ^ (2 * n + 1)) ^ 2)) =
        oddWeight q n := by
      rw [hpow, oddWeight, mul_div_assoc]
      simp only [← pow_mul, Nat.mul_assoc, show (2 : ℕ) * 2 = 4 by rfl]
    rw [← he]
    refine ((hasSum_odd_geometric hy hy').mul_left _).congr_fun fun m => ?_
    simp [f, ← pow_mul, Nat.mul_comm (2 * m + 1)]
  have hc := summable_coeff_norm hq hq'
  have hp : Summable (fun p : ℤ × ℤ => coeff q p.1 * coeff q p.2) :=
    summable_mul_of_summable_norm (R := ℝ) (f := coeff q) (g := coeff q) hc hc
  have hd : Function.Injective (fun j : ℤ => (j, j)) :=
    fun _ _ h => congrArg Prod.fst h
  have hs := Summable.comp_injective
    (f := fun p : ℤ × ℤ => coeff q p.1 * coeff q p.2)
    (i := fun j : ℤ => (j, j)) hp hd
  change Summable (fun j : ℤ => coeff q j * coeff q j) at hs
  have he : (∑' j : ℤ, coeff q j * coeff q j) = ∑' m : ℕ, oddWeight q m := by
    rw [← tsum_nat_add_neg_add_one hs]
    calc
      _ = ∑' m, ∑' n, f (m, n) := tsum_congr fun m => (hl m).tsum_eq.symm
      _ = ∑' n, ∑' m, f (m, n) :=
        (Summable.tsum_comm (f := fun m n => f (m, n)) hf).symm
      _ = _ := tsum_congr fun n => (hr n).tsum_eq
  exact he ▸ hs.hasSum

private lemma fourier_norm_sq {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    {v : ℂ} (hv : ‖v‖ = 1) :
    ‖∑' j : ℤ, (coeff q j : ℂ) * v ^ j‖ ^ 2 = ∑' m : ℕ, oddWeight q m := by
  let f : ℤ → ℂ := fun j => (coeff q j : ℂ) * v ^ j
  have hv₀ : v ≠ 0 := by intro he; simp [he] at hv
  have hf : Summable fun j => ‖f j‖ := by
    simpa [f, norm_mul, norm_zpow, hv] using summable_coeff_norm hq hq'
  have hg : Summable fun j => ‖starRingEnd ℂ (f j)‖ := by simpa using hf
  -- Reindex the product with the Fourier shift as the first coordinate.
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2 + p.1, p.2)
      invFun := fun p => (p.1 - p.2, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hprod := summable_mul_of_summable_norm hf hg
  have heq (l j : ℤ) :
      f (j + l) * starRingEnd ℂ (f j) =
        v ^ l * ((coeff q (j + l) * coeff q j : ℝ) : ℂ) := by
    simp only [f, map_mul, map_zpow₀, Complex.conj_ofReal, ← Complex.inv_eq_conj hv,
      inv_zpow, Complex.ofReal_mul, zpow_add₀ hv₀]
    have hne : v ^ j ≠ 0 := zpow_ne_zero _ hv₀
    field_simp
  change ‖∑' j, f j‖ ^ 2 = _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow, ← Complex.mul_conj', Complex.conj_tsum, tsum_mul_tsum_of_summable_norm hf hg,
    ← e.tsum_eq (fun p => f p.1 * starRingEnd ℂ (f p.2))]
  have ht : Summable (fun p : ℤ × ℤ => f (p.2 + p.1) * starRingEnd ℂ (f p.2)) :=
    e.summable_iff.mpr hprod
  change (∑' p : ℤ × ℤ, f (p.2 + p.1) * starRingEnd ℂ (f p.2)) = _
  rw [ht.tsum_prod]
  simp_rw [heq, tsum_mul_left, ← Complex.ofReal_tsum]
  rw [tsum_eq_single 0 (fun l hl => by rw [coeff_corr hq hq' hl]; simp)]
  simpa only [add_zero, zpow_zero, one_mul] using
    congrArg Complex.ofReal (diagonal_hasSum hq hq').tsum_eq

open Set Metric

private def joukowski (w : ℂ) : ℂ := (w + w⁻¹) / 2

private lemma exists_joukowski (z : ℂ) :
    ∃ w : ℂ, 1 ≤ ‖w‖ ∧ joukowski w = z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 1) zero_lt_two
  have hprod : (z + s) * (z - s) = 1 := by linear_combination -hs
  have hInv := inv_eq_of_mul_eq_one_right hprod
  have hJ : joukowski (z + s) = z := by
    unfold joukowski
    rw [hInv]
    ring
  by_cases h : 1 ≤ ‖z + s‖
  · exact ⟨z + s, h, hJ⟩
  · have hn : 0 < ‖z + s‖ := norm_pos_iff.mpr (by intro he; simp [he] at hprod)
    exact ⟨(z + s)⁻¹, by rw [norm_inv, one_le_inv₀ hn]; exact le_of_lt (lt_of_not_ge h),
      by simpa [joukowski, add_comm] using hJ⟩

private lemma cheb_joukowski {w : ℂ} (hw : w ≠ 0) (n : ℤ) :
    (Polynomial.Chebyshev.T ℂ n).eval (joukowski w) = (w ^ n + (w ^ n)⁻¹) / 2 := by
  have h : Complex.cosh (Complex.log w) = joukowski w := by
    rw [Complex.cosh, Complex.exp_neg, Complex.exp_log hw, joukowski]
  rw [← h, Polynomial.Chebyshev.T_complex_cosh, Complex.cosh, Complex.exp_neg,
    Complex.exp_int_mul, Complex.exp_log hw]

private def ellipseGauge (a b : ℝ) (z : ℂ) : ℝ := z.re ^ 2 / a ^ 2 + z.im ^ 2 / b ^ 2

private lemma ellipse_radius {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 - b ^ 2 = 1) (hρ : 1 < ρ) (hρa : ρ + ρ⁻¹ = 2 * a)
    {w : ℂ} (hw : 1 ≤ ‖w‖) :
    ∃ K : ℝ, 0 < K ∧ ellipseGauge a b (joukowski w) = 1 + (‖w‖ - ρ) * K := by
  let r := ‖w‖
  have hr : 0 < r := zero_lt_one.trans_le hw
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  let A := (r + r⁻¹) / 2
  let B := (r - r⁻¹) / 2
  let u := w / (r : ℂ)
  have hu : ‖u‖ = 1 := by
    simp [u, r, hr.ne']
  have hunit : u.re ^ 2 + u.im ^ 2 = 1 := by
    simpa only [Complex.normSq_apply, ← sq, hu, one_pow] using (Complex.normSq_eq_norm_sq u)
  have huw : w = (r : ℂ) * u := by
    dsimp [u]
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    field_simp
  have hwi : w⁻¹ = (r⁻¹ : ℝ) * starRingEnd ℂ u := by
    rw [huw, mul_inv, Complex.inv_eq_conj hu, Complex.ofReal_inv]
  have hre : (joukowski w).re = A * u.re := by
    unfold joukowski A
    rw [show w + w⁻¹ = (r : ℂ) * u + ((r⁻¹ : ℝ) : ℂ) * starRingEnd ℂ u by
      rw [hwi, ← huw]]
    simp [div_eq_mul_inv, Complex.mul_re]
    field_simp [hr.ne']
  have him : (joukowski w).im = B * u.im := by
    unfold joukowski B
    rw [show w + w⁻¹ = (r : ℂ) * u + ((r⁻¹ : ℝ) : ℂ) * starRingEnd ℂ u by
      rw [hwi, ← huw]]
    simp [div_eq_mul_inv, Complex.mul_im]
    field_simp [hr.ne']
    ring
  have hAB : A ^ 2 - B ^ 2 = 1 := by
    dsimp [A, B]
    field_simp [hr.ne']
    ring
  have hmul : 1 < r * ρ := by
    exact hρ.trans_le (by simpa using mul_le_mul_of_nonneg_right hw hρ₀.le)
  have hAa : A - a = (r - ρ) * ((1 - (r * ρ)⁻¹) / 2) := by
    rw [← show (ρ + ρ⁻¹) / 2 = a by linarith]
    dsimp [A]
    field_simp [hr.ne', hρ₀.ne']
    ring
  let c := (1 - (r * ρ)⁻¹) / 2 * (A + a)
  have hc : 0 < c := by
    have h := inv_lt_one_of_one_lt₀ hmul
    have hA : 0 < A := by dsimp [A]; positivity
    dsimp [c]
    positivity
  have hAA : A ^ 2 = a ^ 2 + (r - ρ) * c := by
    calc
      A ^ 2 = a ^ 2 + (A - a) * (A + a) := by ring
      _ = _ := by rw [hAa]; unfold c; ring
  have hBB : B ^ 2 = b ^ 2 + (r - ρ) * c := by linarith
  have hu_pos : 0 < u.re ^ 2 / a ^ 2 + u.im ^ 2 / b ^ 2 := by
    by_cases h : u.re = 0
    · have hio : u.im ^ 2 = 1 := by simpa [h] using hunit
      rw [h, hio]
      positivity
    · have hro : 0 < u.re ^ 2 := pow_pos (abs_pos.mpr h) 2 |>.trans_eq (sq_abs _)
      positivity
  refine ⟨c * (u.re ^ 2 / a ^ 2 + u.im ^ 2 / b ^ 2), mul_pos hc hu_pos, ?_⟩
  rw [ellipseGauge, hre, him, mul_pow, mul_pow, hAA, hBB]
  change _ = 1 + (r - ρ) * _
  rw [← hunit]
  field_simp [ha.ne', hb.ne']
  ring

private lemma ellipseGauge_continuous (a b : ℝ) : Continuous (ellipseGauge a b) := by
  unfold ellipseGauge
  fun_prop

private lemma ellipse_convex (a b : ℝ) : Convex ℝ (ellipseInterior a b) := by
  let f : ℂ → ℂ := fun z => ((z.re / a : ℝ) : ℂ) + ((z.im / b : ℝ) : ℂ) * Complex.I
  have hlin : IsLinearMap ℝ f := by
    constructor
    · intro x y
      simp [f, Complex.add_re, Complex.add_im, add_div, add_mul]
      ring
    · intro t z
      simp [f, Complex.real_smul, Complex.mul_re, Complex.mul_im, mul_div_assoc]
      ring
  have heq : ellipseInterior a b = f ⁻¹' ball (0 : ℂ) 1 := by
    ext z
    change ellipseGauge a b z < 1 ↔ f z ∈ ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1),
      ← Complex.normSq_eq_norm_sq]
    norm_num [ellipseGauge, Complex.normSq_apply, f, Complex.mul_re, Complex.mul_im]
    simp only [← sq, div_pow]
  rw [heq]
  exact (convex_ball (0 : ℂ) 1).is_linear_preimage hlin

private lemma ellipse_bounded {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Bornology.IsBounded (ellipseInterior a b) := by
  refine (isBounded_closedBall (x := (0 : ℂ)) (r := a + b)).subset ?_
  intro z hz
  change ellipseGauge a b z < 1 at hz
  have hr : z.re ^ 2 / a ^ 2 < 1 :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ z.im ^ 2 / b ^ 2)).trans_lt hz
  have hi : z.im ^ 2 / b ^ 2 < 1 :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ z.re ^ 2 / a ^ 2)).trans_lt hz
  have hr' : |z.re| ≤ a := by
    rw [← sq_le_sq₀ (abs_nonneg _) ha.le, sq_abs]
    exact (lt_of_lt_of_le ((div_lt_iff₀ (sq_pos_of_pos ha)).mp hr) (by simp)).le
  have hi' : |z.im| ≤ b := by
    rw [← sq_le_sq₀ (abs_nonneg _) hb.le, sq_abs]
    exact (lt_of_lt_of_le ((div_lt_iff₀ (sq_pos_of_pos hb)).mp hi) (by simp)).le
  rw [mem_closedBall_zero_iff]
  exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add hr' hi')

private def ellipseTerm (ρ : ℝ) (m : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ) ^ m * (Polynomial.Chebyshev.T ℂ (2 * (m : ℤ) + 1)).eval z /
    (chebyshevDenominator ρ m : ℂ)

private lemma denom_inv {ρ : ℝ} (hρ : 1 < ρ) (m : ℕ) :
    (chebyshevDenominator ρ m)⁻¹ =
      ((ρ⁻¹) ^ (2 * m + 1)) ^ 2 / (1 - ((ρ⁻¹) ^ (2 * m + 1)) ^ 4) := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  rw [chebyshevDenominator, show 4 * m + 2 = (2 * m + 1) * 2 by omega, pow_mul, inv_pow]
  let p := ρ ^ (2 * m + 1)
  change (p ^ 2 - (p ^ 2)⁻¹)⁻¹ = p⁻¹ ^ 2 / (1 - p⁻¹ ^ 4)
  have hp : 1 < p := one_lt_pow₀ hρ (by omega)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hd : 0 < 1 - p⁻¹ ^ 4 :=
    sub_pos.mpr (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp) (by decide))
  apply inv_eq_of_mul_eq_one_right
  rw [← mul_div_assoc, div_eq_iff hd.ne']
  field_simp [hp₀.ne']

private lemma normalization_sq {ρ : ℝ} (hρ : 1 < ρ) :
    normalization ρ ^ 2 = 4 * ∑' m : ℕ, oddWeight ρ⁻¹ m := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hq : 0 < ρ⁻¹ := inv_pos.mpr hρ₀
  have hq' : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have he : (∑' m : ℕ, (2 * (m : ℝ) + 1) / chebyshevDenominator ρ m) =
      ∑' m : ℕ, oddWeight ρ⁻¹ m := by
    apply tsum_congr
    intro m
    rw [div_eq_mul_inv, denom_inv hρ, oddWeight, mul_div_assoc]
  unfold normalization
  rw [he, Real.sq_sqrt]
  apply mul_nonneg (by norm_num)
  apply tsum_nonneg
  intro m
  have hd := qpow_denom_bound hq hq' m
  exact div_nonneg (by positivity) (hd.1.le.trans hd.2)

private lemma boundary_fourier {ρ : ℝ} (hρ : 1 < ρ) {w : ℂ} (hw : ‖w‖ = ρ) :
    ‖2 * (∑' m : ℕ, ellipseTerm ρ m (joukowski w))‖ ^ 2 =
      ∑' m : ℕ, oddWeight ρ⁻¹ m := by
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hw₀ : w ≠ 0 := norm_pos_iff.mp (hw ▸ hρ₀)
  let q := ρ⁻¹
  have hq : 0 < q := inv_pos.mpr hρ₀
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ hρ
  let u := w / (ρ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, hw, Real.norm_of_nonneg hρ₀.le, hρ₀.ne']
  have hu₀ : u ≠ 0 := by intro h; simp [h] at hu
  let v := u ^ 2
  have hv : ‖v‖ = 1 := by simp [v, norm_pow, hu]
  have hu_mul : (ρ : ℂ) * u = w := by
    dsimp [u]
    have hρC : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ₀.ne'
    field_simp
  let f : ℤ → ℂ := fun j => (coeff q j : ℂ) * v ^ j
  have hf : Summable f := by
    apply Summable.of_norm
    simpa [f, norm_mul, norm_zpow, hv] using summable_coeff_norm hq hq'
  have he (m : ℕ) : 2 * ellipseTerm ρ m (joukowski w) =
      u * (f m + f (-((m : ℤ) + 1))) := by
    rw [ellipseTerm, ← show oddIndex (m : ℤ) = 2 * (m : ℤ) + 1 by rfl,
      cheb_joukowski hw₀, oddIndex_nat, zpow_natCast]
    simp only [f]
    rw [coeff_reflect hq hq']
    simp only [coeff, oddIndex_nat, zpow_natCast,
      zpow_neg, zpow_add₀ (show v ≠ 0 from pow_ne_zero _ hu₀), zpow_one,
      Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_neg]
    rw [div_eq_mul_inv ((-1 : ℂ) ^ m * _), ← Complex.ofReal_inv, denom_inv hρ,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow]
    have hpow : w ^ (2 * m + 1) = (ρ : ℂ) ^ (2 * m + 1) * (u * v ^ m) := by
      rw [← hu_mul, mul_pow]
      congr 1
      dsimp only [v]
      rw [← pow_mul, pow_add, pow_one, mul_comm]
    rw [hpow]
    have ht : (q ^ (2 * m + 1) : ℝ) = (ρ ^ (2 * m + 1))⁻¹ := inv_pow _ _
    have htC : ((q ^ (2 * m + 1) : ℝ) : ℂ) = ((ρ : ℂ) ^ (2 * m + 1))⁻¹ := by
      rw [ht, Complex.ofReal_inv, Complex.ofReal_pow]
    simp only [q, Complex.ofReal_pow, Complex.ofReal_inv, inv_pow (ρ : ℂ) (2 * m + 1)]
    rw [show v ^ m * v = (u * v ^ m) * u by dsimp only [v]; ring]
    let p : ℂ := (ρ : ℂ) ^ (2 * m + 1)
    let U : ℂ := u * v ^ m
    have hp : p ≠ 0 := pow_ne_zero _ (by exact_mod_cast hρ₀.ne')
    have hU : U ≠ 0 := mul_ne_zero hu₀ (pow_ne_zero _ (pow_ne_zero _ hu₀))
    have hd : 1 - p⁻¹ ^ 4 ≠ 0 := by
      have hh := (qpow_denom_bound hq hq' m).1.trans_le (qpow_denom_bound hq hq' m).2
      rw [← htC, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact_mod_cast hh.ne'
    change 2 * ((-1 : ℂ) ^ m * ((p * U + (p * U)⁻¹) / 2) *
      (p⁻¹ ^ 2 / (1 - p⁻¹ ^ 4))) =
      u * (((-1 : ℂ) ^ m * p⁻¹ / (1 - p⁻¹ ^ 4)) * v ^ m +
        ((-1 : ℂ) ^ m * p⁻¹ ^ 3 / (1 - p⁻¹ ^ 4)) * (U * u)⁻¹)
    rw [mul_inv p U, mul_inv U u]
    field_simp [hp, hu₀, hU, hd, pow_ne_zero _ hu₀]
    simp [U]
    ring
  have H : 2 * (∑' m : ℕ, ellipseTerm ρ m (joukowski w)) = u * (∑' j, f j) := by
    rw [← tsum_mul_left]
    simp_rw [he, tsum_mul_left, tsum_nat_add_neg_add_one hf]
  rw [H, norm_mul, hu, one_mul]
  exact fourier_norm_sq hq hq' hv

private lemma ellipseTerm_bound {a b ρ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ^ 2 - b ^ 2 = 1) (hρ : 1 < ρ) (hρa : ρ + ρ⁻¹ = 2 * a)
    (m : ℕ) {z : ℂ} (hz : ellipseGauge a b z ≤ 1) :
    ‖ellipseTerm ρ m z‖ ≤ (ρ⁻¹) ^ (2 * m + 1) / (1 - (ρ⁻¹) ^ 4) := by
  obtain ⟨w, hw, rfl⟩ := exists_joukowski z
  obtain ⟨K, hK, h⟩ := ellipse_radius ha hb hab hρ hρa hw
  have hwρ : ‖w‖ ≤ ρ := by rw [h] at hz; nlinarith
  have hwpos : 0 < ‖w‖ := zero_lt_one.trans_le hw
  have hw₀ : w ≠ 0 := norm_pos_iff.mp hwpos
  have hρ₀ : 0 < ρ := zero_lt_one.trans hρ
  have hq : 0 < ρ⁻¹ := inv_pos.mpr hρ₀
  have hq' : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hD := qpow_denom_bound hq hq' m
  let t := (ρ⁻¹) ^ (2 * m + 1)
  have ht : 0 < t := pow_pos hq _
  have hT : ‖(Polynomial.Chebyshev.T ℂ (2 * (m : ℤ) + 1)).eval (joukowski w)‖ ≤
      ρ ^ (2 * m + 1) := by
    rw [cheb_joukowski hw₀, ← show oddIndex (m : ℤ) = 2 * (m : ℤ) + 1 by rfl,
      oddIndex_nat, zpow_natCast, ← inv_pow, norm_div]
    have hb₁ : ‖w ^ (2 * m + 1)‖ ≤ ρ ^ (2 * m + 1) := by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hwρ _
    have hb₂ : ‖w⁻¹ ^ (2 * m + 1)‖ ≤ ρ ^ (2 * m + 1) := by
      rw [norm_pow, norm_inv]
      exact pow_le_pow_left₀ (by positivity) ((inv_le_one₀ hwpos).mpr hw |>.trans hρ.le) _
    simp only [Complex.norm_ofNat]
    linarith [norm_add_le (w ^ (2 * m + 1)) (w⁻¹ ^ (2 * m + 1))]
  have htn : 0 ≤ t ^ 2 / (1 - t ^ 4) := div_nonneg (sq_nonneg _) (hD.1.le.trans hD.2)
  calc
    ‖ellipseTerm ρ m (joukowski w)‖ =
      ‖(Polynomial.Chebyshev.T ℂ (2 * (m : ℤ) + 1)).eval (joukowski w)‖ *
        (t ^ 2 / (1 - t ^ 4)) := by
          rw [ellipseTerm, div_eq_mul_inv, ← Complex.ofReal_inv, denom_inv hρ,
            norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg htn]
          simp [norm_pow]
    _ ≤ ρ ^ (2 * m + 1) * (t ^ 2 / (1 - t ^ 4)) :=
      mul_le_mul_of_nonneg_right hT htn
    _ = t / (1 - t ^ 4) := by
      rw [← mul_div_assoc]
      congr 1
      rw [show t = (ρ ^ (2 * m + 1))⁻¹ by exact inv_pow _ _]
      field_simp [hρ₀.ne']
    _ ≤ _ := div_le_div_of_nonneg_left ht.le hD.1 hD.2

private lemma normalization_pos {ρ : ℝ} (hρ : 1 < ρ) : 0 < normalization ρ := by
  have hq : 0 < ρ⁻¹ := inv_pos.mpr (zero_lt_one.trans hρ)
  have hq' : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have H := diagonal_hasSum hq hq'
  have h0 : coeff ρ⁻¹ 0 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (zpow_ne_zero _ (by norm_num))
      (zpow_ne_zero _ hq.ne')) (odd_denom_ne hq hq' _)
  have hsum : 0 < ∑' m : ℕ, oddWeight ρ⁻¹ m := by
    rw [← H.tsum_eq]
    have hle := H.summable.sum_le_tsum ({0} : Finset ℤ)
      (fun j _ => mul_self_nonneg (coeff ρ⁻¹ j))
    simp only [Finset.sum_singleton] at hle
    exact (mul_self_pos.mpr h0).trans_le hle
  have hsq := normalization_sq hρ
  have hn : 0 ≤ normalization ρ := Real.sqrt_nonneg _
  by_contra! h
  have hzero := le_antisymm h hn
  rw [hzero] at hsq
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_369607.main := by
  intro a b ρ ha hb hab hρ hρa z hz
  let E := ellipseInterior a b
  let F : ℂ → ℂ := fun w => ∑' m : ℕ, ellipseTerm ρ m w
  have hE : E = ellipseGauge a b ⁻¹' Set.Iio 1 := rfl
  have ho : IsOpen E := hE ▸ isOpen_Iio.preimage (ellipseGauge_continuous a b)
  have hcl : closure E ⊆ ellipseGauge a b ⁻¹' Set.Iic 1 :=
    closure_minimal (fun w hw => show ellipseGauge a b w ≤ 1 from
      le_of_lt (show ellipseGauge a b w < 1 from hw))
      (isClosed_Iic.preimage (ellipseGauge_continuous a b))
  have hdiff (m : ℕ) : Differentiable ℂ (ellipseTerm ρ m) := by
    unfold ellipseTerm
    fun_prop
  have hu := (summable_odd_powers (inv_pos.mpr (zero_lt_one.trans hρ))
    (inv_lt_one_of_one_lt₀ hρ)).div_const (1 - (ρ⁻¹) ^ 4)
  have hbound (m : ℕ) (w : ℂ) (hw : w ∈ closure E) :=
    ellipseTerm_bound ha hb hab hρ hρa m (hcl hw)
  have hd : DiffContOnCl ℂ F E :=
    ⟨Complex.differentiableOn_tsum_of_summable_norm hu (fun m => (hdiff m).differentiableOn)
        ho (fun m w hw => hbound m w (subset_closure hw)),
      continuousOn_tsum (fun m => (hdiff m).continuous.continuousOn) hu hbound⟩
  have hN := normalization_pos hρ
  have hfront (w : ℂ) (hw : w ∈ frontier E) : ‖F w‖ ≤ normalization ρ / 4 := by
    rw [hE] at hw
    have hg := (ellipseGauge_continuous a b).frontier_preimage_subset (Set.Iio 1) hw
    rw [frontier_Iio] at hg
    have hgw : ellipseGauge a b w = 1 := hg
    obtain ⟨v, hv, rfl⟩ := exists_joukowski w
    obtain ⟨K, hK, he⟩ := ellipse_radius ha hb hab hρ hρa hv
    have hvρ : ‖v‖ = ρ := by rw [he] at hgw; nlinarith
    have H := boundary_fourier hρ hvρ
    change ‖2 * F (joukowski v)‖ ^ 2 = _ at H
    rw [norm_mul, Complex.norm_ofNat] at H
    have heq : ‖F (joukowski v)‖ ^ 2 = (normalization ρ / 4) ^ 2 := by
      nlinarith [normalization_sq hρ]
    exact ((sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp heq).le
  have hl (w : ℂ) (hw : w ∈ E) : ‖F w‖ ≤ normalization ρ / 4 :=
    Complex.norm_le_of_forall_mem_frontier_norm_le (ellipse_bounded ha hb)
      hd hfront (subset_closure hw)
  -- An interior equality would force the same positive modulus at the origin.
  have hstrict : ‖F z‖ < normalization ρ / 4 := by
    by_contra! hn
    have hm : IsMaxOn (norm ∘ F) E z := fun w hw => (hl w hw).trans hn
    have he := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (ellipse_convex a b).isPreconnected ho hd.differentiableOn hz hm
    have hzero : (0 : ℂ) ∈ E := by
      change ellipseGauge a b 0 < 1
      norm_num [ellipseGauge]
    have hFz : F 0 = 0 := by
      have hterm (m : ℕ) : ellipseTerm ρ m 0 = 0 := by
        rw [ellipseTerm, Polynomial.Chebyshev.T_eval_zero_of_odd]
        · simp
        · exact ⟨(m : ℤ), by ring⟩
      simp [F, hterm]
    have heq : ‖F 0‖ = ‖F z‖ := he hzero
    rw [hFz, norm_zero] at heq
    linarith
  change ‖(4 / (normalization ρ : ℂ)) * F z‖ < 1
  rw [norm_mul, norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg hN.le, div_mul_eq_mul_div₀, div_lt_iff₀ hN]
  linarith
