import OMAStatements.S_mo_434445

/- Crux: let (P₀, M₀, W₀) = (0, 0, 0). For every integer 1 ≤ n ≤ 9529,
   let cₙ be the product of the Legendre symbols of n at 13 and 733.
   Set Pₙ = Pₙ₋₁ + cₙ, Mₙ = min Mₙ₋₁ Pₙ, and set Wₙ to Wₙ₋₁ plus
   floor(100000000 * cₙ / n) + floor(100000000 * cₙ / (n + 9529)).
   Then (P₉₅₂₉, M₉₅₂₉, W₉₅₂₉) = (0, -53, 395119880). -/

open OMA.S_mo_434445
open Finset Filter Topology

private def legCode (p n : ℕ) : ℤ :=
  if n % p = 0 then 0
  else if (n % p) ^ (p / 2) % p = 1 then 1 else -1

private def coeff (n : ℕ) : ℤ := legCode 13 n * legCode 733 n

private def rounded (c : ℤ) (n : ℕ) : ℤ := (100000000 * c) / (n : ℤ)

private structure Scan where
  prefixSum : ℤ
  minimum : ℤ
  weighted : ℤ
  deriving DecidableEq

private def Scan.step (s : Scan) (n : ℕ) : Scan :=
  let c := coeff n
  let next := s.prefixSum + c
  ⟨next, min s.minimum next, s.weighted + (rounded c n + rounded c (n + 9529))⟩

private def scan (a : ℕ) (s : Scan) : ℕ → Scan
  | 0 => s
  | n + 1 => (scan a s n).step (a + n + 1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem scan_certificate : scan 0 ⟨0, 0, 0⟩ 9529 = ⟨0, -53, 395119880⟩ := by
  decide +kernel

private def characterSum (n : ℕ) : ℤ := ∑ i ∈ range n, coeff (i + 1)

private theorem characterSum_succ (n : ℕ) :
    characterSum (n + 1) = characterSum n + coeff (n + 1) :=
  sum_range_succ _ n

private theorem scan_prefix (n : ℕ) : (scan 0 ⟨0, 0, 0⟩ n).prefixSum = characterSum n := by
  induction n with
  | zero => simp [scan, characterSum]
  | succ n ih =>
    simp only [characterSum_succ, scan, Scan.step, ih, Nat.zero_add]

private theorem scan_minimum {n m : ℕ} (hm : m ≤ n) :
    (scan 0 ⟨0, 0, 0⟩ n).minimum ≤ characterSum m := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst m
    simp [scan, characterSum]
  | succ n ih =>
    by_cases h : m ≤ n
    · exact (min_le_left _ _).trans (ih h)
    · have he : m = n + 1 := by omega
      subst m
      rw [← scan_prefix (n + 1)]
      exact min_le_right _ _

private theorem prefix_period_zero : characterSum 9529 = 0 := by
  rw [← scan_prefix, scan_certificate]

private theorem coeff_period (n : ℕ) : coeff (n + 9529) = coeff n := by
  norm_num [coeff, legCode, Nat.add_mod n 9529 13, Nat.add_mod n 9529 733]

private theorem prefix_period (n : ℕ) : characterSum (9529 + n) = characterSum n := by
  induction n with
  | zero => simpa [characterSum] using prefix_period_zero
  | succ n ih =>
    change characterSum (9529 + n + 1) = characterSum (n + 1)
    rw [characterSum_succ (9529 + n), characterSum_succ n, ih,
      show 9529 + n + 1 = n + 1 + 9529 by omega, coeff_period]

private theorem prefix_lower (n : ℕ) : -53 ≤ characterSum n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ 9529
    · simpa only [scan_certificate] using scan_minimum h
    · have he : 9529 + (n - 9529) = n := by omega
      rw [← he, prefix_period]
      exact ih _ (by omega)

private def initialWeight (n : ℕ) : ℤ :=
  ∑ i ∈ range n, (rounded (coeff (i + 1)) (i + 1) +
    rounded (coeff (i + 1)) (i + 1 + 9529))

private theorem scan_weighted (n : ℕ) : (scan 0 ⟨0, 0, 0⟩ n).weighted = initialWeight n := by
  induction n with
  | zero => simp [scan, initialWeight]
  | succ n ih =>
    rw [initialWeight, sum_range_succ]
    change (scan 0 ⟨0, 0, 0⟩ n).weighted + _ = initialWeight n + _
    simp only [ih, Nat.zero_add]

private theorem initialWeight_value : initialWeight 9529 = 395119880 := by
  rw [← scan_weighted, scan_certificate]

private instance : Fact (Nat.Prime 13) := ⟨by norm_num⟩
private instance : Fact (Nat.Prime 733) := ⟨by norm_num⟩

private theorem legCode_eq (p n : ℕ) [hp : Fact p.Prime]
    (hneg : (-1 : ZMod p) ≠ 1) : legCode p n = legendreSym p n := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  have hz : ((n : ℤ) : ZMod p) = 0 ↔ n % p = 0 := by
    rw [Int.cast_natCast, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  unfold legCode
  split_ifs with hzero hone
  · exact ((legendreSym.eq_zero_iff p n).2 (hz.2 hzero)).symm
  all_goals
    have hc : ((n % p : ℕ) : ZMod p) = (n : ZMod p) := by
      rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
    have hv : ((n % p) ^ (p / 2)) % p = ((legendreSym p n : ℤ) : ZMod p).val := by
      rw [← ZMod.val_natCast, Nat.cast_pow, hc, legendreSym.eq_pow, Int.cast_natCast]
    have hv₁ : (1 : ZMod p).val = 1 := by
      rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hp.out.one_lt]
    have hv₂ : (-1 : ZMod p).val ≠ 1 := by
      intro h
      apply hneg
      rw [← ZMod.natCast_zmod_val (-1 : ZMod p), h, Nat.cast_one]
    rcases legendreSym.eq_one_or_neg_one p (mt hz.1 hzero) with h | h
    · rw [h, Int.cast_one, hv₁] at hv
      first | exact h.symm | exact (hone hv).elim
    · rw [h, Int.cast_neg, Int.cast_one] at hv
      first | exact h.symm | exact (hv₂ (hv.symm.trans hone)).elim

private theorem chi_eq_coeff (n : ℕ) : chi9529 (n : ZMod 9529) = (coeff n : ℂ) := by
  by_cases h : n.Coprime 9529
  · have h' : IsCoprime (n : ℤ) (9529 : ℤ) := Nat.isCoprime_iff_coprime.mpr h
    rw [← Int.cast_natCast, chi9529, MulChar.mul_apply,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ h',
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ h']
    simp only [MulChar.ringHomComp_apply, coeff, Int.cast_mul,
      legCode_eq 13 n (by decide), legCode_eq 733 n (by decide)]
    rfl
  · rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n 9529).1 h)]
    have hd : 13 ∣ n ∨ 733 ∣ n := by
      by_contra! hn
      apply h
      exact Nat.coprime_mul_iff_right.mpr
        ⟨((Fact.out : Nat.Prime 13).coprime_iff_not_dvd.mpr hn.1).symm,
          ((Fact.out : Nat.Prime 733).coprime_iff_not_dvd.mpr hn.2).symm⟩
    rcases hd with hd | hd
    · simp [coeff, legCode, Nat.mod_eq_zero_of_dvd hd]
    · simp [coeff, legCode, Nat.mod_eq_zero_of_dvd hd]

private theorem chi_nontrivial : chi9529 ≠ 1 := by
  intro h
  have hu : IsUnit ((19 : ℕ) : ZMod 9529) := (ZMod.isUnit_iff_coprime 19 9529).2 (by decide)
  have he := chi_eq_coeff 19
  rw [h, MulChar.one_apply hu, show coeff 19 = -1 by decide +kernel] at he
  norm_num at he

private noncomputable def weight (s : ℝ) (i : ℕ) : ℝ :=
  Real.exp (-s * Real.log ((i + 1 : ℕ) : ℝ))

private noncomputable def seriesPartial (s : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (coeff (i + 1) : ℝ) * weight s i

private theorem weight_one (i : ℕ) : weight 1 i = (((i + 1 : ℕ) : ℝ))⁻¹ := by
  rw [weight, neg_mul, one_mul, Real.exp_neg, Real.exp_log (by positivity)]

private theorem weight_antitone {s : ℝ} (hs : 0 ≤ s) : Antitone (weight s) := by
  intro i j hij
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hs)
  exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)

private theorem rounded_le (c : ℤ) (n : ℕ) (hn : 0 < n) :
    (rounded c n : ℝ) ≤ 100000000 * ((c : ℝ) / n) := by
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by exact_mod_cast hn)).2
  exact_mod_cast Int.ediv_mul_le (100000000 * c) (by exact_mod_cast hn.ne' : (n : ℤ) ≠ 0)

private theorem initial_bound : (3.9511988 : ℝ) ≤ seriesPartial 1 19058 := by
  have hval : (initialWeight 9529 : ℝ) = 395119880 := by
    exact_mod_cast initialWeight_value
  have hh : (initialWeight 9529 : ℝ) ≤ 100000000 * seriesPartial 1 19058 := by
    rw [seriesPartial, show (19058 : ℕ) = 9529 + 9529 by rfl, sum_range_add, initialWeight]
    push_cast
    rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [weight_one, weight_one, ← div_eq_mul_inv, ← div_eq_mul_inv]
    rw [show 9529 + i + 1 = i + 1 + 9529 by omega, coeff_period]
    exact add_le_add (rounded_le _ _ (by omega)) (rounded_le _ _ (by omega))
  linarith

private theorem characterSum_cutoff : characterSum 19058 = 0 := by
  rw [show (19058 : ℕ) = 9529 + 9529 by rfl, prefix_period, prefix_period_zero]

-- Discrete summation by parts with a lower bound for the character sums.
private theorem partial_invariant {s : ℝ} (hs : 0 ≤ s) {k : ℕ} (hk : 19058 ≤ k) :
    seriesPartial s 19058 - 53 * weight s 19058 +
      ((characterSum k : ℝ) + 53) * weight s k ≤ seriesPartial s k := by
  induction k, hk using Nat.le_induction with
  | base => simp [characterSum_cutoff]
  | succ k hk ih =>
    have hnonneg : 0 ≤ (characterSum (k + 1) : ℝ) + 53 := by
      have hb : (-53 : ℝ) ≤ (characterSum (k + 1) : ℝ) := by
        exact_mod_cast prefix_lower (k + 1)
      linarith
    have hw := mul_le_mul_of_nonneg_left (weight_antitone hs (Nat.le_succ k)) hnonneg
    rw [show seriesPartial s (k + 1) =
      seriesPartial s k + (coeff (k + 1) : ℝ) * weight s k from sum_range_succ _ k]
    calc
      _ ≤ seriesPartial s 19058 - 53 * weight s 19058 +
          ((characterSum (k + 1) : ℝ) + 53) * weight s k := add_le_add le_rfl hw
      _ = (seriesPartial s 19058 - 53 * weight s 19058 +
          ((characterSum k : ℝ) + 53) * weight s k) +
          (coeff (k + 1) : ℝ) * weight s k := by
            rw [characterSum_succ, Int.cast_add]
            ring
      _ ≤ _ := add_le_add ih le_rfl

private theorem seriesPartial_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (seriesPartial s) atTop (𝓝 (chi9529.LFunction (s : ℂ)).re) := by
  have hc : 1 < (s : ℂ).re := hs
  rw [DirichletCharacter.LFunction_eq_LSeries _ hc]
  have hsum := (DirichletCharacter.LSeriesSummable_of_one_lt_re chi9529 hc).hasSum.tendsto_sum_nat
  have ht := Complex.continuous_re.continuousAt.tendsto.comp
    (hsum.comp (tendsto_add_atTop_nat 1))
  convert ht using 1
  · ext n
    change (∑ i ∈ range n, (coeff (i + 1) : ℝ) * weight s i) =
      (∑ i ∈ range (n + 1), LSeries.term (fun m : ℕ => chi9529 (m : ZMod 9529)) (s : ℂ) i).re
    rw [sum_range_succ', LSeries.term_zero, add_zero, Complex.re_sum]
    apply sum_congr rfl
    intro i hi
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero i), chi_eq_coeff, div_eq_mul_inv,
      ← Complex.cpow_neg, ← Complex.ofReal_intCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul,
      Complex.ofReal_re, weight, Real.rpow_def_of_pos (by positivity),
      mul_comm (Real.log ((i + 1 : ℕ) : ℝ)) (-s)]
  · rfl

private theorem L_at_one_lower :
    seriesPartial 1 19058 - 53 * weight 1 19058 ≤ (chi9529.LFunction 1).re := by
  have hL : ContinuousAt (fun s : ℝ => (chi9529.LFunction (s : ℂ)).re) 1 :=
    Complex.continuous_re.continuousAt.comp
      ((chi9529.differentiable_LFunction chi_nontrivial).continuous.continuousAt.comp
        Complex.continuous_ofReal.continuousAt)
  have hpartial : ContinuousAt (fun s : ℝ => seriesPartial s 19058 - 53 * weight s 19058) 1 := by
    unfold seriesPartial weight
    fun_prop
  have hlim := le_of_tendsto_of_tendsto
    hpartial.continuousWithinAt.tendsto hL.continuousWithinAt.tendsto
    (show ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
        seriesPartial s 19058 - 53 * weight s 19058 ≤ (chi9529.LFunction (s : ℂ)).re from by
      filter_upwards [eventually_mem_nhdsWithin] with s hs
      have hs' : 1 < s := hs
      refine le_of_tendsto_of_tendsto
        (f := fun _ : ℕ => seriesPartial s 19058 - 53 * weight s 19058)
        tendsto_const_nhds (seriesPartial_tendsto hs') ?_
      filter_upwards [eventually_ge_atTop 19058] with k hk
      have hp : (-53 : ℝ) ≤ (characterSum k : ℝ) := by exact_mod_cast prefix_lower k
      have hw : 0 ≤ weight s k := (Real.exp_pos _).le
      exact (le_add_of_nonneg_right (mul_nonneg (by linarith) hw)).trans
        (partial_invariant (by linarith) hk))
  simpa only [Complex.ofReal_one] using hlim

private theorem L_lower : (3.9484 : ℝ) < (chi9529.LFunction 1).re := by
  have h := L_at_one_lower
  rw [weight_one] at h
  norm_num at h
  linarith [initial_bound]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem harmonic_bound : harmonic 1024 < (7509177 / 1000000 : ℚ) := by
  decide +kernel

private theorem gamma_upper : Real.eulerMascheroniConstant < 0.57772 := by
  have hh : (harmonic 1024 : ℝ) < 7.509177 := by
    have hc : (harmonic 1024 : ℝ) < ((7509177 / 1000000 : ℚ) : ℝ) :=
      (Rat.cast_lt (K := ℝ) (p := harmonic 1024) (q := 7509177 / 1000000)).mpr harmonic_bound
    have hr : ((7509177 / 1000000 : ℚ) : ℝ) = 7.509177 := by norm_num
    exact hc.trans_le hr.le
  have hl : (6.931471803 : ℝ) < Real.log 1024 := by
    rw [show (1024 : ℝ) = 2 ^ (10 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have hg := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 1024
  simp only [Real.eulerMascheroniSeq', OfNat.ofNat_ne_zero, if_false, Nat.cast_ofNat] at hg
  linarith

private theorem exp_gamma_upper : Real.exp Real.eulerMascheroniConstant < 1.782 := by
  apply (Real.exp_lt_exp.mpr gamma_upper).trans
  have he := Real.exp_bound' (x := 0.57772) (n := 10) (by norm_num) (by norm_num) (by norm_num)
  apply he.trans_lt
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem loglog_pos : 0 < Real.log (Real.log 9529) := by
  apply Real.log_pos
  exact (lt_trans (by norm_num) Real.log_three_gt_d9).trans_le
    (Real.log_le_log (by norm_num) (by norm_num))

private theorem loglog_upper : Real.log (Real.log 9529) < 2.2154 := by
  have h₁ : Real.log 9529 ≤ 9.1633 := by
    rw [show (9529 : ℝ) = (9529 / 10000) * (10 ^ (4 : ℕ)) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_ten_eq]
    have hh := Real.log_le_sub_one_of_pos (x := 9529 / 10000) (by norm_num)
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  apply (Real.log_le_log (Real.log_pos (by norm_num)) h₁).trans_lt
  rw [show (9.1633 : ℝ) = (9.1633 / 9) * (3 ^ (2 : ℕ)) by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have hh := Real.log_le_sub_one_of_pos (x := 9.1633 / 9) (by norm_num)
  linarith [Real.log_three_lt_d9]

theorem OMA.solution : type_of% @OMA.S_mo_434445.main := by
  change Real.exp Real.eulerMascheroniConstant <
    (chi9529.LFunction 1).re / Real.log (Real.log 9529)
  apply (lt_div_iff₀ loglog_pos).2
  have h := mul_le_mul exp_gamma_upper.le loglog_upper.le loglog_pos.le (by norm_num : (0 : ℝ) ≤ 1.782)
  linarith [L_lower]
