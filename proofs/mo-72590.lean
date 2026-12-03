import OMAStatements.S_mo_72590

/- Crux: For every pair of real radii 0 < r < s < 1, every sequence m : ℕ → ℂ
with ∑ₖ ‖m k‖ / r^(k+1) finite, every finite set F of forbidden complex
points and every finite set G of forbidden real weights, and every positive
ε, η, there exist N : ℕ and injective functions w : Fin N → ℂ and
b : Fin N → ℝ such that, for every i, w i has rational coordinates,
0 < ‖w i‖ < s, w i ∉ F, 0 < b i and b i ∉ G. The total weight is at most
3 * (∑ₖ ‖m k‖ / r^(k+1)) + η. The corrected moments
m k + ∑ᵢ (b i : ℂ) * (w i)^(k+1) have summable s-weighted norms with sum
less than ε. -/

namespace OMA.S_mo_72590

open Filter Finset Complex
open scoped Topology ComplexConjugate

private lemma sum_root_mode {N : ℕ} {u : ℂ} (hu : IsPrimitiveRoot u N)
    (hN : 0 < N) (e : ℤ) (he : e.natAbs < N) :
    (∑ i ∈ range N, (u ^ i) ^ e) = if e = 0 then (N : ℂ) else 0 := by
  by_cases h : e = 0
  · simp [h]
  have huz : u ≠ 0 := hu.ne_zero hN.ne'
  have hne : u ^ e ≠ 1 := by
    intro heq
    have hd := (hu.zpow_eq_one_iff_dvd e).mp heq
    have hdn : N ∣ e.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact (not_le_of_gt he) (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hdn)
  simp only [if_neg h]
  calc
    (∑ i ∈ range N, (u ^ i) ^ e) = ∑ i ∈ range N, (u ^ e) ^ i := by
      apply sum_congr rfl
      intro i _
      simp only [← zpow_natCast, ← zpow_mul]
      rw [mul_comm]
    _ = 0 := by
      rw [geom_sum_eq hne, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, hu.pow_eq_one, one_zpow, sub_self, zero_div]

private noncomputable def polygonWeight {K : ℕ} (d : ℕ → ℂ) (B : ℝ)
    (u : ℂ) (N i : ℕ) : ℝ :=
  (B + ∑ j ∈ range K, 2 * (d j * conj ((u ^ i) ^ (j + 1))).re) / N

private lemma polygon_weight_pos_bound {K N : ℕ} {d : ℕ → ℂ} {B : ℝ} {u : ℂ}
    (hN : 0 < N) (hu : ‖u‖ = 1) (hB : 2 * (∑ j ∈ range K, ‖d j‖) < B) (i : ℕ) :
    0 < polygonWeight (K := K) d B u N i ∧ polygonWeight (K := K) d B u N i < 2 * B / N := by
  let f (j : ℕ) := d j * conj ((u ^ i) ^ (j + 1))
  have hnorm (j : ℕ) : ‖f j‖ = ‖d j‖ := by
    simp [f, norm_mul, norm_pow, hu]
  have hlow : -(2 * ∑ j ∈ range K, ‖d j‖) ≤ ∑ j ∈ range K, 2 * (f j).re := by
    rw [mul_sum, ← sum_neg_distrib]
    apply sum_le_sum
    intro j _
    have h := (abs_le.mp (Complex.abs_re_le_norm (f j))).1
    rw [hnorm] at h
    linarith
  have hhigh : ∑ j ∈ range K, 2 * (f j).re ≤ 2 * ∑ j ∈ range K, ‖d j‖ := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have h := Complex.re_le_norm (f j)
    rw [hnorm] at h
    linarith
  have hNR : 0 < (N : ℝ) := by exact_mod_cast hN
  change 0 < (B + ∑ j ∈ range K, 2 * (f j).re) / (N : ℝ) ∧
    (B + ∑ j ∈ range K, 2 * (f j).re) / (N : ℝ) < 2 * B / (N : ℝ)
  exact ⟨div_pos (by linarith) hNR, (div_lt_div_iff_of_pos_right hNR).2 (by linarith)⟩

private lemma polygon_weight_moment {K N : ℕ} {d : ℕ → ℂ} {B : ℝ} {u : ℂ}
    (hN : 2 * K < N) (hu : IsPrimitiveRoot u N) (hun : ‖u‖ = 1)
    {k : ℕ} (hk : k ≤ K) :
    (∑ i ∈ range N, (polygonWeight (K := K) d B u N i : ℂ) * (u ^ i) ^ k) =
      if k = 0 then (B : ℂ) else d (k - 1) := by
  have hN0 : 0 < N := by omega
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0.ne'
  have hz (i : ℕ) : u ^ i ≠ 0 := pow_ne_zero _ (hu.ne_zero hN0.ne')
  have hn (i : ℕ) : ‖u ^ i‖ = 1 := by simp [norm_pow, hun]
  have hdiff (j : ℕ) (hj : j ∈ range K) :
      (∑ i ∈ range N, ((u ^ i) ^ (-((j : ℤ) + 1)) * (u ^ i) ^ k)) =
        if k = j + 1 then (N : ℂ) else 0 := by
    have hj' := mem_range.mp hj
    have he : (-( (j : ℤ) + 1) + (k : ℤ)).natAbs < N := by omega
    simp_rw [← zpow_natCast (u ^ _) k, ← zpow_add₀ (hz _)]
    rw [sum_root_mode hu hN0 _ he]
    have hm : -( (j : ℤ) + 1) + (k : ℤ) = 0 ↔ k = j + 1 := by omega
    simp only [hm]
  have hadd (j : ℕ) (hj : j ∈ range K) :
      (∑ i ∈ range N, ((u ^ i) ^ (j + 1) * (u ^ i) ^ k)) = 0 := by
    have hj' := mem_range.mp hj
    have he : ((j + 1 + k : ℕ) : ℤ).natAbs < N := by
      simp only [Int.natAbs_natCast]
      omega
    simp_rw [← pow_add, ← zpow_natCast (u ^ _) (j + 1 + k)]
    rw [sum_root_mode hu hN0 _ he, if_neg]
    exact_mod_cast (show j + 1 + k ≠ 0 by omega)
  have hmain : (∑ i ∈ range N, (u ^ i) ^ k) = if k = 0 then (N : ℂ) else 0 := by
    have he : (k : ℤ).natAbs < N := by simp only [Int.natAbs_natCast]; omega
    simp_rw [← zpow_natCast (u ^ _) k]
    rw [sum_root_mode hu hN0 _ he]
    simp
  have hre (i j : ℕ) :
      ((2 * (d j * conj ((u ^ i) ^ (j + 1))).re : ℝ) : ℂ) =
        d j * (u ^ i) ^ (-((j : ℤ) + 1)) + conj (d j) * (u ^ i) ^ (j + 1) := by
    rw [← Complex.add_conj, map_mul, starRingEnd_self_apply, map_pow,
      ← Complex.inv_eq_conj (hn i), inv_pow, show (-(↑j + 1) : ℤ) = -((j + 1 : ℕ) : ℤ) by norm_cast,
      zpow_neg, zpow_natCast]
  conv_lhs =>
    enter [2, i]
    rw [polygonWeight, ofReal_div, ofReal_add, ofReal_sum, ofReal_natCast, div_mul_eq_mul_div,
      add_mul, sum_mul]
    simp only [hre, add_mul, mul_assoc]
  rw [← sum_div, sum_add_distrib, ← mul_sum, hmain, sum_comm]
  have hinner (j : ℕ) (hj : j ∈ range K) :
      (∑ i ∈ range N, (d j * ((u ^ i) ^ (-((j : ℤ) + 1)) * (u ^ i) ^ k) +
        conj (d j) * ((u ^ i) ^ (j + 1) * (u ^ i) ^ k))) =
        if k = j + 1 then (N : ℂ) * d j else 0 := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hdiff j hj, hadd j hj]
    split_ifs <;> ring
  rw [sum_congr rfl hinner]
  by_cases h : k = 0
  · subst k
    simp [hNC]
  have hj : k - 1 ∈ range K := mem_range.mpr (by omega)
  rw [sum_eq_single (k - 1)]
  · have hk' : k = k - 1 + 1 := by omega
    simp only [if_neg h, if_pos hk', mul_zero, zero_add]
    field_simp
  · intro j _ hj'
    rw [if_neg (by omega)]
  · exact fun hn' => (hn' hj).elim

private noncomputable def moment (p : ℂ × ℝ) (k : ℕ) : ℂ :=
  (p.2 : ℂ) * p.1 ^ (k + 1)

private noncomputable def weighted (r : ℝ) (m : ℕ → ℂ) (k : ℕ) : ℝ :=
  ‖m k‖ / r ^ (k + 1)

private noncomputable def momentSize (r : ℝ) (m : ℕ → ℂ) : ℝ :=
  ∑' k, weighted r m k

private noncomputable def tupleMoments {N : ℕ} (w : Fin N → ℂ) (b : Fin N → ℝ)
    (k : ℕ) : ℂ :=
  ∑ i, moment (w i, b i) k

private lemma weighted_mono {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (m : ℕ → ℂ) (k : ℕ) :
    weighted s m k ≤ weighted r m k := by
  unfold weighted
  exact div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hr _) (pow_le_pow_left₀ hr.le hrs _)

private lemma weighted_add_le (r : ℝ) (hr : 0 < r) (m v : ℕ → ℂ) (k : ℕ) :
    weighted r (m + v) k ≤ weighted r m k + weighted r v k := by
  unfold weighted
  rw [← add_div]
  exact (div_le_div_iff_of_pos_right (pow_pos hr _)).mpr (norm_add_le _ _)

private lemma weighted_tuple_le {N : ℕ} {w : Fin N → ℂ} {b : Fin N → ℝ} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 < s) (hw : ∀ i, ‖w i‖ ≤ r) (k : ℕ) :
    weighted s (tupleMoments w b) k ≤ (∑ i, |b i|) * (r / s) ^ (k + 1) := by
  rw [weighted, div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos hs _), tupleMoments]
  apply (norm_sum_le _ _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  simp only [moment, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hw i) _) (abs_nonneg _)

private lemma summable_geom_succ {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    Summable (fun k : ℕ => (r / s) ^ (k + 1)) := by
  have h : ‖r / s‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr (hr.trans hrs.le))]
    exact (div_lt_one (hr.trans_lt hrs)).2 hrs
  simpa only [pow_succ] using (summable_geometric_of_norm_lt_one h).mul_right (r / s)

-- The constant Fourier coefficient makes all weights positive, and the
-- remaining coefficients cancel the low moments at the smaller radius.
private lemma real_repair {r s ε η : ℝ} (hr : 0 < r) (hrs : r < s)
    (hε : 0 < ε) (hη : 0 < η) (m : ℕ → ℂ) (hm : Summable (weighted r m)) :
    ∃ (N : ℕ) (w : Fin N → ℂ) (b : Fin N → ℝ),
      (∀ i, ‖w i‖ = r) ∧ (∀ i, 0 < b i) ∧
      (∑ i, b i) < 3 * momentSize r m + η ∧
      momentSize s (m + tupleMoments w b) < ε := by
  let B : ℝ := 2 * momentSize r m + η / 2
  have hsize : 0 ≤ momentSize r m :=
    tsum_nonneg (fun k => div_nonneg (norm_nonneg _) (by positivity))
  let d (k : ℕ) : ℂ := -m k / (r : ℂ) ^ (k + 1)
  have hd (k : ℕ) : ‖d k‖ = weighted r m k := by
    simp [d, weighted, norm_div, norm_pow, Real.norm_eq_abs, abs_of_pos hr]
  let N (K : ℕ) : ℕ := 2 * K + 1
  let u (K : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (N K : ℂ))
  have hN (K : ℕ) : 0 < N K := by dsimp [N]; omega
  have hu (K : ℕ) : IsPrimitiveRoot (u K) (N K) :=
    Complex.isPrimitiveRoot_exp _ (hN K).ne'
  have hun (K : ℕ) : ‖u K‖ = 1 := by
    unfold u
    rw [mul_div_right_comm]
    simpa only [ofReal_div, ofReal_mul, ofReal_ofNat, ofReal_natCast] using
      norm_exp_ofReal_mul_I (2 * Real.pi / (N K : ℝ))
  let w (K : ℕ) (i : Fin (N K)) : ℂ := (r : ℂ) * u K ^ i.val
  let b (K : ℕ) (i : Fin (N K)) : ℝ := polygonWeight (K := K) d B (u K) (N K) i.val
  have hw (K : ℕ) (i : Fin (N K)) : ‖w K i‖ = r := by
    simp [w, norm_mul, norm_pow, hun K, Real.norm_eq_abs, abs_of_pos hr]
  have hb (K : ℕ) (i : Fin (N K)) : 0 < b K i := by
    apply (polygon_weight_pos_bound (hN K) (hun K) ?_ i.val).1
    simp_rw [hd]
    have h := hm.sum_le_tsum (range K) (fun k _ => by unfold weighted; positivity)
    change _ ≤ momentSize r m at h
    dsimp [B]
    linarith
  have hmass (K : ℕ) : ∑ i, b K i = B := by
    have h := polygon_weight_moment (d := d) (B := B) (k := 0)
      (show 2 * K < N K by dsimp [N]; omega) (hu K) (hun K) (Nat.zero_le K)
    rw [← Fin.sum_univ_eq_sum_range] at h
    exact Complex.ofReal_injective (by simpa [ofReal_sum, b] using h)
  have hcancel (k K : ℕ) (hk : k + 1 ≤ K) :
      (m + tupleMoments (w K) (b K)) k = 0 := by
    have h := polygon_weight_moment (d := d) (B := B) (k := k + 1)
      (show 2 * K < N K by dsimp [N]; omega) (hu K) (hun K) hk
    rw [← Fin.sum_univ_eq_sum_range] at h
    simp only [if_neg (Nat.succ_ne_zero k), Nat.add_sub_cancel] at h
    have hw' : tupleMoments (w K) (b K) k =
        (r : ℂ) ^ (k + 1) *
          ∑ i : Fin (N K), (b K i : ℂ) * (u K ^ i.val) ^ (k + 1) := by
      rw [tupleMoments, mul_sum]
      apply sum_congr rfl
      intro i _
      unfold moment w
      rw [mul_pow]
      ring
    rw [Pi.add_apply, hw', h]
    dsimp only [d]
    have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
    field_simp
    <;> ring
  let q (K k : ℕ) : ℝ := weighted s (m + tupleMoments (w K) (b K)) k
  let bound (k : ℕ) : ℝ := weighted r m k + B * (r / s) ^ (k + 1)
  have hbound : Summable bound := hm.add ((summable_geom_succ hr.le hrs).mul_left B)
  have hle (K k : ℕ) : ‖q K k‖ ≤ bound k := by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ q K k from div_nonneg (norm_nonneg _) (pow_nonneg (hr.trans hrs).le _))]
    apply (weighted_add_le s (hr.trans hrs) _ _ _).trans
    apply add_le_add (weighted_mono hr hrs.le _ _)
    have h := weighted_tuple_le (b := b K) hr.le (hr.trans hrs) (fun i => (hw K i).le) k
    simpa only [abs_of_pos (hb K _), hmass] using h
  have ht (k : ℕ) : Tendsto (fun K => q K k) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (k + 1)] with K hK
    simp only [q, weighted, hcancel k K hK, norm_zero, zero_div]
  have hlim := tendsto_tsum_of_dominated_convergence hbound ht (Eventually.of_forall hle)
  simp only [tsum_zero] at hlim
  obtain ⟨K, hK⟩ := ((tendsto_order.1 hlim).2 _ hε).exists
  refine ⟨N K, w K, b K, hw K, hb K, ?_, hK⟩
  rw [hmass]
  dsimp [B]
  linarith

private def gaussian : Set ℂ :=
  Set.range (fun p : ℚ × ℚ => (⟨(p.1 : ℝ), (p.2 : ℝ)⟩ : ℂ))

private lemma mem_gaussian (z : ℂ) :
    z ∈ gaussian ↔ ∃ p q : ℚ, z.re = (p : ℝ) ∧ z.im = (q : ℝ) := by
  constructor
  · rintro ⟨⟨p, q⟩, rfl⟩
    exact ⟨p, q, rfl, rfl⟩
  · rintro ⟨p, q, hp, hq⟩
    exact ⟨(p, q), Complex.ext hp.symm hq.symm⟩

private lemma dense_gaussian : Dense gaussian := by
  let f := Complex.equivRealProdCLM.symm
  have h : DenseRange (fun x : ℚ => (x : ℝ)) := Rat.isDenseEmbedding_coe_real.dense
  have hh := (h.prodMap h)
  exact (f.surjective.denseRange.comp hh f.continuous : DenseRange
    (f ∘ Prod.map (fun x : ℚ => (x : ℝ)) (fun x : ℚ => (x : ℝ))))

private lemma near_injective {X : Type*} [MetricSpace X] [∀ x : X, NeBot (𝓝[≠] x)]
    {S : Set X} (hS : Dense S) (N : ℕ) (f : Fin N → X) (F : Finset X)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : Fin N → X, Function.Injective g ∧
      ∀ i, g i ∈ S ∧ g i ∉ F ∧ dist (g i) (f i) < δ := by
  classical
  induction N generalizing F with
  | zero =>
    exact ⟨f, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ N ih =>
    obtain ⟨x, hxd, hx⟩ := (hS.sdiff_finset F).inter_open_nonempty
      (Metric.ball (f 0) δ) Metric.isOpen_ball ⟨f 0, Metric.mem_ball_self hδ⟩
    obtain ⟨g, hg, hnear⟩ := ih (fun i => f i.succ) (insert x F)
    have hne (i : Fin N) : g i ≠ x := by
      intro he
      exact (hnear i).2.1 (by simp [he])
    refine ⟨Fin.cons x g, ?_, ?_⟩
    · intro i j
      induction i using Fin.cases <;> induction j using Fin.cases
      · intro _
        rfl
      · intro hij
        exact False.elim (hne _ (by simpa using hij.symm))
      · intro hij
        exact False.elim (hne _ (by simpa using hij))
      · intro hij
        exact congrArg Fin.succ (hg (by simpa using hij))
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact ⟨hx.1, hx.2, hxd⟩
      · exact ⟨(hnear i).1, fun hi => (hnear i).2.1 (mem_insert_of_mem hi), (hnear i).2.2⟩

private abbrev Tuples (N : ℕ) := (Fin N → ℂ) × (Fin N → ℝ)

-- The estimate at the larger radius is continuous in the finite block
-- of points and weights. Perturb them to enforce rationality and injectivity.
private lemma repair {r s ε η : ℝ} (hr : 0 < r) (hrs : r < s)
    (hε : 0 < ε) (hη : 0 < η) (m : ℕ → ℂ) (hm : Summable (weighted r m))
    (F : Finset ℂ) (G : Finset ℝ) :
    ∃ (N : ℕ) (w : Fin N → ℂ) (b : Fin N → ℝ),
      Function.Injective w ∧ Function.Injective b ∧
      (∀ i, w i ∈ gaussian ∧ 0 < ‖w i‖ ∧ ‖w i‖ < s ∧ w i ∉ F ∧ 0 < b i ∧ b i ∉ G) ∧
      (∑ i, b i) ≤ 3 * momentSize r m + η ∧
      Summable (weighted s (m + tupleMoments w b)) ∧
      momentSize s (m + tupleMoments w b) < ε := by
  classical
  obtain ⟨N, w, b, hw, hb, hmass, herror⟩ := real_repair hr hrs hε hη m hm
  let p : Tuples N := (w, b)
  let t := (r + s) / 2
  have hrt : r < t := by dsimp [t]; linarith
  have hts : t < s := by dsimp [t]; linarith
  have ht : 0 < t := hr.trans hrt
  have hs : 0 < s := hr.trans hrs
  let v (x : Tuples N) := m + tupleMoments x.1 x.2
  have hcont (k : ℕ) : Continuous (fun x : Tuples N => weighted s (v x) k) := by
    simp only [weighted, v, Pi.add_apply, tupleMoments, moment]
    fun_prop
  have hlocal : ∀ᶠ x : Tuples N in 𝓝 p, ∀ i, 0 < ‖x.1 i‖ ∧ ‖x.1 i‖ < t ∧
      0 < x.2 i ∧ |x.2 i| < |b i| + 1 := by
    rw [eventually_all]
    intro i
    have h₁ : Continuous (fun x : Tuples N => ‖x.1 i‖) := by fun_prop
    have h₂ : Continuous (fun x : Tuples N => x.2 i) := by fun_prop
    have h₃ : Continuous (fun x : Tuples N => |x.2 i|) := by fun_prop
    have h₄ : ∀ᶠ x in 𝓝 p, 0 < ‖x.1 i‖ := h₁.continuousAt.tendsto.eventually_const_lt (by change 0 < ‖w i‖; rw [hw]; exact hr)
    have h₅ : ∀ᶠ x in 𝓝 p, ‖x.1 i‖ < t := h₁.continuousAt.tendsto.eventually_lt_const (by change ‖w i‖ < t; rw [hw]; exact hrt)
    have h₆ : ∀ᶠ x in 𝓝 p, 0 < x.2 i := h₂.continuousAt.tendsto.eventually_const_lt (hb i)
    have h₇ : ∀ᶠ x in 𝓝 p, |x.2 i| < |b i| + 1 := h₃.continuousAt.tendsto.eventually_lt_const (lt_add_one _)
    filter_upwards [h₄, h₅, h₆, h₇] with x h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  let C := ∑ i, (|b i| + 1)
  let bound (k : ℕ) := weighted r m k + C * (t / s) ^ (k + 1)
  have hsum : Summable bound := hm.add ((summable_geom_succ ht.le hts).mul_left C)
  have hbound : ∀ᶠ x : Tuples N in 𝓝 p, ∀ k, ‖weighted s (v x) k‖ ≤ bound k := by
    filter_upwards [hlocal] with x hx k
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weighted s (v x) k from div_nonneg (norm_nonneg _) (pow_nonneg hs.le _))]
    apply (weighted_add_le s hs _ _ _).trans
    apply add_le_add (weighted_mono hr hrs.le _ _)
    apply (weighted_tuple_le (b := x.2) ht.le hs (fun i => (hx i).2.1.le) k).trans
    exact mul_le_mul_of_nonneg_right (sum_le_sum fun i _ => (hx i).2.2.2.le)
      (pow_nonneg (div_nonneg ht.le hs.le) _)
  have hlim : ContinuousAt (fun x : Tuples N => momentSize s (v x)) p :=
    tendsto_tsum_of_dominated_convergence hsum (fun k => (hcont k).continuousAt) hbound
  have hlim' := hlim.tendsto.eventually_lt_const herror
  have hmass' : ∀ᶠ x : Tuples N in 𝓝 p, (∑ i, x.2 i) < 3 * momentSize r m + η :=
    (show Continuous (fun x : Tuples N => ∑ i, x.2 i) by fun_prop).continuousAt.tendsto.eventually_lt_const hmass
  have hgood : {x : Tuples N | (∀ i, 0 < ‖x.1 i‖ ∧ ‖x.1 i‖ < t ∧ 0 < x.2 i ∧ |x.2 i| < |b i| + 1) ∧
      (∀ k, ‖weighted s (v x) k‖ ≤ bound k) ∧
      momentSize s (v x) < ε ∧ (∑ i, x.2 i) < 3 * momentSize r m + η} ∈ 𝓝 p := by
    filter_upwards [hlocal, hbound, hlim', hmass'] with x h₁ h₂ h₃ h₄
    exact ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hgood
  obtain ⟨w', hwi, hwd⟩ := near_injective dense_gaussian N w F hδ
  obtain ⟨b', hbi, hbd⟩ := near_injective (dense_univ : Dense (Set.univ : Set ℝ)) N b G hδ
  have hp : (w', b') ∈ Metric.ball p δ := by
    apply Metric.mem_ball.mpr
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff hδ).2 (fun i => (hwd i).2.2),
      (dist_pi_lt_iff hδ).2 (fun i => (hbd i).2.2)⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hball hp
  exact ⟨N, w', b', hwi, hbi,
    fun i => ⟨(hwd i).1, (h₁ i).1, (h₁ i).2.1.trans hts, (hwd i).2.1,
      (h₁ i).2.2.1, (hbd i).2.1⟩, h₄.le, hsum.of_norm_bounded h₂, h₃⟩

private def interiorRationals : Set ℂ :=
  {w | w ∈ gaussian ∧ 0 < ‖w‖ ∧ ‖w‖ < 1}

private lemma gaussian_inv {w : ℂ} (hw : w ∈ gaussian) : w⁻¹ ∈ gaussian := by
  obtain ⟨p, q, hp, hq⟩ := (mem_gaussian w).mp hw
  refine (mem_gaussian _).mpr ⟨p / (p * p + q * q), -q / (p * p + q * q), ?_, ?_⟩
  · simp [Complex.inv_re, Complex.normSq_apply, hp, hq]
  · simp [Complex.inv_im, Complex.normSq_apply, hp, hq]

private lemma inv_exterior_iff {w : ℂ} : w⁻¹ ∈ exteriorRationals ↔ w ∈ interiorRationals := by
  change (1 < ‖w⁻¹‖ ∧ _) ↔ (w ∈ gaussian ∧ 0 < ‖w‖ ∧ ‖w‖ < 1)
  rw [← mem_gaussian, norm_inv]
  constructor
  · rintro ⟨h, hg⟩
    have hpos : 0 < ‖w‖ := by
      refine lt_of_le_of_ne (norm_nonneg _) ?_
      intro he
      rw [← he, inv_zero] at h
      exact (by norm_num : ¬ (1 : ℝ) < 0) h
    exact ⟨by simpa using gaussian_inv hg, hpos, (one_lt_inv₀ hpos).mp h⟩
  · rintro ⟨hg, hpos, hlt⟩
    exact ⟨(one_lt_inv₀ hpos).mpr hlt, gaussian_inv hg⟩

private abbrev Config := Finset (ℂ × ℝ)

private noncomputable def configMoments (A : Config) (k : ℕ) : ℂ :=
  ∑ p ∈ A, moment p k

private noncomputable def majorant (p : ℂ × ℝ) : ℝ :=
  p.2 / (1 - ‖p.1‖)

private noncomputable def configMass (A : Config) : ℝ :=
  ∑ p ∈ A, majorant p

private def Valid (r : ℝ) (A : Config) : Prop :=
  (∀ p ∈ A, p.1 ∈ gaussian ∧ 0 < ‖p.1‖ ∧ ‖p.1‖ < r ∧ 0 < p.2) ∧
  Set.InjOn Prod.fst (↑A : Set (ℂ × ℝ)) ∧ Set.InjOn Prod.snd (↑A : Set (ℂ × ℝ))

private lemma valid_mono {A : Config} {r s : ℝ} (h : Valid r A) (hrs : r ≤ s) : Valid s A :=
  ⟨fun p hp => let ⟨h₁, h₂, h₃, h₄⟩ := h.1 p hp
    ⟨h₁, h₂, h₃.trans_le hrs, h₄⟩, h.2⟩

private lemma valid_union {r : ℝ} {A C : Config}
    (hA : Valid r A) (hC : Valid r C)
    (h₁ : Disjoint (A.image Prod.fst) (C.image Prod.fst))
    (h₂ : Disjoint (A.image Prod.snd) (C.image Prod.snd)) :
    Valid r (A ∪ C) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    exact (mem_union.mp hp).elim (hA.1 p) (hC.1 p)
  all_goals
    intro p hp q hq he
    simp only [coe_union, Set.mem_union, mem_coe] at hp hq
    rcases hp with hp | hp <;> rcases hq with hq | hq
    · first | exact hA.2.1 hp hq he | exact hA.2.2 hp hq he
    · exfalso
      first
      | exact disjoint_left.mp h₁ (mem_image_of_mem _ hp) (he ▸ mem_image_of_mem _ hq)
      | exact disjoint_left.mp h₂ (mem_image_of_mem _ hp) (he ▸ mem_image_of_mem _ hq)
    · exfalso
      first
      | exact disjoint_left.mp h₁ (mem_image_of_mem _ hq) (he ▸ mem_image_of_mem _ hp)
      | exact disjoint_left.mp h₂ (mem_image_of_mem _ hq) (he ▸ mem_image_of_mem _ hp)
    · first | exact hC.2.1 hp hq he | exact hC.2.2 hp hq he

private lemma config_union_disjoint {A C : Config}
    (h : Disjoint (A.image Prod.fst) (C.image Prod.fst)) : Disjoint A C := by
  classical
  exact disjoint_left.mpr (fun p hp hq =>
    disjoint_left.mp h (mem_image_of_mem _ hp) (mem_image_of_mem _ hq))

private lemma weighted_single {r : ℝ} (hr : 0 < r) (p : ℂ × ℝ) (k : ℕ) :
    weighted r (moment p) k = |p.2| * (‖p.1‖ / r) ^ (k + 1) := by
  simp only [weighted, moment, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, div_pow]
  rw [mul_div_assoc]

private lemma size_add_le {r : ℝ} (hr : 0 < r) {m v : ℕ → ℂ}
    (hm : Summable (weighted r m)) (hv : Summable (weighted r v)) :
    Summable (weighted r (m + v)) ∧
      momentSize r (m + v) ≤ momentSize r m + momentSize r v := by
  have hs := (hm.add hv).of_nonneg_of_le
    (fun k => div_nonneg (norm_nonneg _) (pow_nonneg hr.le _))
    (weighted_add_le r hr m v)
  refine ⟨hs, ?_⟩
  simpa only [momentSize, hm.tsum_add hv] using
    hs.tsum_le_tsum (weighted_add_le r hr m v) (hm.add hv)

private lemma insert_forced {A : Config} {r s E : ℝ} {w : ℂ}
    (hA : Valid r A) (hr : 0 < r) (hrs : r < s) (hs : s < 1) (hE : 0 < E)
    (hw : w ∈ gaussian ∧ 0 < ‖w‖ ∧ ‖w‖ < r)
    (hm : Summable (weighted r (configMoments A))) (hM : momentSize r (configMoments A) < E) :
    ∃ B : Config, A ⊆ B ∧ Valid r B ∧ w ∈ B.image Prod.fst ∧
      configMass B ≤ configMass A + E / (1 - s) ∧
      Summable (weighted r (configMoments B)) ∧ momentSize r (configMoments B) ≤ 2 * E := by
  classical
  by_cases hwa : w ∈ A.image Prod.fst
  · exact ⟨A, Subset.rfl, hA, hwa, le_add_of_nonneg_right (by positivity), hm, by linarith⟩
  let C := ∑' k : ℕ, (‖w‖ / r) ^ (k + 1)
  have hC : 0 ≤ C := tsum_nonneg (fun _ => pow_nonneg (div_nonneg (norm_nonneg _) hr.le) _)
  have hδ : 0 < E / (1 + C) := div_pos hE (by linarith)
  obtain ⟨b, hb, havoid⟩ :=
    ((dense_univ : Dense (Set.univ : Set ℝ)).sdiff_finset (A.image Prod.snd)).inter_open_nonempty
      (Set.Ioo 0 (E / (1 + C))) isOpen_Ioo ⟨E / (1 + C) / 2, by constructor <;> linarith⟩
  have hb' : 0 < b := hb.1
  have hbE : b * (1 + C) < E := (lt_div_iff₀ (by linarith)).mp hb.2
  have hb₁ : b ≤ E := by nlinarith
  have hbm : b * C ≤ E := by nlinarith
  let P : ℂ × ℝ := (w, b)
  have hF : Disjoint (A.image Prod.fst) (({P} : Config).image Prod.fst) := by
    simpa [P, disjoint_singleton_right] using hwa
  have hG : Disjoint (A.image Prod.snd) (({P} : Config).image Prod.snd) := by
    simpa [P, disjoint_singleton_right] using havoid.2
  have hv : Valid r ({P} : Config) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain rfl := mem_singleton.mp hp
      exact ⟨hw.1, hw.2.1, hw.2.2, hb'⟩
    all_goals
      intro p hp q hq _
      exact (mem_singleton.mp hp).trans (mem_singleton.mp hq).symm
  have hdisj := config_union_disjoint hF
  have hsum : Summable (weighted r (moment P)) := by
    have hseq : weighted r (moment P) = fun k => |b| * (‖w‖ / r) ^ (k + 1) :=
      funext (weighted_single hr P)
    rw [hseq]
    exact (summable_geom_succ (norm_nonneg _) hw.2.2).mul_left _
  have hsize : momentSize r (moment P) ≤ E := by
    simpa only [momentSize, weighted_single hr, P, abs_of_pos hb', tsum_mul_left, C] using hbm
  have hmom : configMoments (A ∪ {P}) = configMoments A + moment P := by
    funext k
    rw [configMoments, sum_union hdisj, sum_singleton, Pi.add_apply]
    rfl
  have hmass : majorant P ≤ E / (1 - s) := by
    apply (div_le_div_of_nonneg_left hb'.le (sub_pos.mpr hs) _).trans
      ((div_le_div_iff_of_pos_right (sub_pos.mpr hs)).2 hb₁)
    exact sub_le_sub_left (hw.2.2.trans hrs).le _
  have htotal := size_add_le hr hm hsum
  refine ⟨A ∪ {P}, subset_union_left, valid_union hA hv hF hG, ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨P, mem_union_right _ (mem_singleton_self _), rfl⟩
  · simpa only [configMass, sum_union hdisj, sum_singleton] using add_le_add_right hmass (configMass A)
  · rw [hmom]
    exact ⟨htotal.1, by linarith [htotal.2]⟩

private lemma config_step {A : Config} {r s E ε : ℝ} {w : ℂ}
    (hA : Valid r A) (hr : 0 < r) (hrs : r < s) (hs : s < 1) (hE : 0 < E) (hε : 0 < ε)
    (hw : w ∈ gaussian ∧ 0 < ‖w‖ ∧ ‖w‖ < r)
    (hm : Summable (weighted r (configMoments A))) (hM : momentSize r (configMoments A) < E) :
    ∃ B : Config, A ⊆ B ∧ Valid s B ∧ w ∈ B.image Prod.fst ∧
      configMass B ≤ configMass A + 8 * E / (1 - s) ∧
      Summable (weighted s (configMoments B)) ∧ momentSize s (configMoments B) < ε := by
  classical
  obtain ⟨D, hAD, hD, hDw, hDmass, hDsum, hDsize⟩ := insert_forced hA hr hrs hs hE hw hm hM
  obtain ⟨N, a, b, hai, hbi, hab, hmass, hsum, hsize⟩ :=
    repair hr hrs hε hE (configMoments D) hDsum (D.image Prod.fst) (D.image Prod.snd)
  let f (i : Fin N) : ℂ × ℝ := (a i, b i)
  have hfi : Function.Injective f := fun _ _ h => hai (congrArg Prod.fst h)
  let C : Config := univ.map ⟨f, hfi⟩
  have hCmem {p : ℂ × ℝ} : p ∈ C ↔ ∃ i, f i = p := by simp [C]
  have hC : Valid s C := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, rfl⟩ := hCmem.mp hp
      exact ⟨(hab i).1, (hab i).2.1, (hab i).2.2.1, (hab i).2.2.2.2.1⟩
    · intro p hp q hq he
      obtain ⟨i, rfl⟩ := hCmem.mp hp
      obtain ⟨j, rfl⟩ := hCmem.mp hq
      exact congrArg f (hai he)
    · intro p hp q hq he
      obtain ⟨i, rfl⟩ := hCmem.mp hp
      obtain ⟨j, rfl⟩ := hCmem.mp hq
      exact congrArg f (hbi he)
  have hF : Disjoint (D.image Prod.fst) (C.image Prod.fst) := by
    refine disjoint_left.mpr ?_
    intro w hwD hwC
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hwC
    obtain ⟨i, rfl⟩ := hCmem.mp hp
    exact (hab i).2.2.2.1 hwD
  have hG : Disjoint (D.image Prod.snd) (C.image Prod.snd) := by
    refine disjoint_left.mpr ?_
    intro w hwD hwC
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hwC
    obtain ⟨i, rfl⟩ := hCmem.mp hp
    exact (hab i).2.2.2.2.2 hwD
  have hdisj := config_union_disjoint hF
  have hmom : configMoments (D ∪ C) = configMoments D + tupleMoments a b := by
    funext k
    simp [configMoments, sum_union hdisj, C, tupleMoments, f]
  have hCb : configMass C ≤ (∑ i, b i) / (1 - s) := by
    dsimp only [configMass, C]
    rw [sum_map, sum_div]
    refine sum_le_sum (fun i _ => ?_)
    exact div_le_div_of_nonneg_left (hab i).2.2.2.2.1.le (sub_pos.mpr hs)
      (sub_le_sub_left (hab i).2.2.1.le _)
  refine ⟨D ∪ C, hAD.trans subset_union_left, valid_union (valid_mono hD hrs.le) hC hF hG,
    image_mono (f := Prod.fst) subset_union_left hDw, ?_, ?_⟩
  · rw [configMass, sum_union hdisj]
    change configMass D + configMass C ≤ _
    have hB : (∑ i, b i) ≤ 7 * E := by linarith
    have hC' := hCb.trans ((div_le_div_iff_of_pos_right (sub_pos.mpr hs)).2 hB)
    linarith only [hDmass, hC', show E / (1 - s) + 7 * E / (1 - s) = 8 * E / (1 - s) by ring]
  · rw [hmom]
    exact ⟨hsum, hsize⟩

private noncomputable def kernel (p : ℂ × ℝ) (z : ℂ) : ℂ :=
  (p.2 : ℂ) / (z - p.1⁻¹)

private lemma kernel_bound {p : ℂ × ℝ} {z : ℂ} (hw : 0 < ‖p.1‖)
    (hw' : ‖p.1‖ < 1) (hb : 0 < p.2) (hz : ‖z‖ ≤ 1) :
    ‖kernel p z‖ ≤ majorant p := by
  have h₁ : (1 - ‖p.1‖) / ‖p.1‖ ≤ ‖z - p.1⁻¹‖ := by
    have h := norm_sub_norm_le p.1⁻¹ z
    rw [norm_inv, norm_sub_rev] at h
    rw [sub_div, div_self hw.ne', one_div]
    linarith
  have h₂ : 1 - ‖p.1‖ ≤ (1 - ‖p.1‖) / ‖p.1‖ := by
    apply (le_div_iff₀ hw).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hw'.le) (sub_nonneg.mpr hw'.le)]
  rw [kernel, majorant, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
  exact div_le_div_of_nonneg_left hb.le (sub_pos.mpr hw') (h₂.trans h₁)

private lemma kernel_hasSum {p : ℂ × ℝ} (hw : 0 < ‖p.1‖) (hw' : ‖p.1‖ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    HasSum (fun k => -(moment p k) * z ^ k) (kernel p z) := by
  have hzw : ‖z * p.1‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans_lt hw'
  have hw₀ : p.1 ≠ 0 := norm_pos_iff.mp hw
  have hcoeff :
      (fun k : ℕ => -(moment p k) * z ^ k) =
        (fun k : ℕ => (-(p.2 : ℂ) * p.1) * (z * p.1) ^ k) := by
    funext k
    rw [moment, mul_pow, pow_succ]
    ring
  have hval : kernel p z = (-(p.2 : ℂ) * p.1) * (1 - z * p.1)⁻¹ := by
    have hd : z - p.1⁻¹ = (z * p.1 - 1) / p.1 := by
      field_simp [hw₀]
      <;> ring
    rw [kernel, hd, div_div_eq_mul_div, show z * p.1 - 1 = -(1 - z * p.1) by ring,
      div_neg, div_eq_mul_inv]
    ring
  rw [hcoeff, hval]
  exact (hasSum_geometric_of_norm_lt_one hzw).mul_left _

private lemma config_kernel_le {A : Config} {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hA : Valid r A) (hm : Summable (weighted r (configMoments A))) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖∑ p ∈ A, kernel p z‖ ≤ momentSize r (configMoments A) := by
  have h (p : ℂ × ℝ) (hp : p ∈ A) :=
    kernel_hasSum (hA.1 p hp).2.1 ((hA.1 p hp).2.2.1.trans hr') hz
  have hh : HasSum (fun k => -(configMoments A k) * z ^ k) (∑ p ∈ A, kernel p z) := by
    convert hasSum_sum h using 1
    funext k
    simp [configMoments, neg_mul, sum_neg_distrib, sum_mul]
  have hb (k : ℕ) : ‖-(configMoments A k) * z ^ k‖ ≤ weighted r (configMoments A) k := by
    rw [norm_mul, norm_neg, norm_pow, weighted]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)).trans ?_
    exact (le_div_iff₀ (pow_pos hr _)).2
      (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr'.le))
  have hs := hm.of_nonneg_of_le (fun _ => norm_nonneg _) hb
  rw [← hh.tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hb hm)

private lemma interior_countable : interiorRationals.Countable :=
  (Set.countable_range _ : gaussian.Countable).mono (fun _ h => h.1)

private lemma interior_infinite : Infinite interiorRationals := by
  let f (n : ℕ) : ℂ := ((n + 2 : ℕ) : ℂ)
  have hf (n : ℕ) : f n ∈ exteriorRationals := by
    refine ⟨?_, (n + 2 : ℚ), 0, ?_, ?_⟩
    · change 1 < ‖((n + 2 : ℕ) : ℂ)‖
      rw [Complex.norm_natCast]
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · simp [f]
    · simp [f]
  refine Infinite.of_injective (fun n : ℕ => (⟨(f n)⁻¹, inv_exterior_iff.mp (by simpa using hf n)⟩ :
    interiorRationals)) ?_
  intro n m h
  have h' := inv_injective (congrArg Subtype.val h)
  exact Nat.add_right_cancel (Nat.cast_injective (R := ℂ) h')

private lemma approximate_configs :
    ∃ (A : ℕ → Config) (r E : ℕ → ℝ),
      Monotone A ∧ (∀ n, 0 < r n ∧ r n < 1 ∧ Valid (r n) (A n)) ∧
      (∀ w ∈ interiorRationals, ∃ n, w ∈ (A n).image Prod.fst) ∧
      (∃ C : ℝ, ∀ n, configMass (A n) ≤ C) ∧
      (∀ n, Summable (weighted (r n) (configMoments (A n))) ∧
        momentSize (r n) (configMoments (A n)) < E n) ∧
      Tendsto E atTop (𝓝 0) := by
  classical
  letI : Countable interiorRationals := interior_countable.to_subtype
  letI : Infinite interiorRationals := interior_infinite
  obtain ⟨q, hq⟩ := exists_surjective_nat interiorRationals
  let r : ℕ → ℝ := Nat.rec ((‖(q 0 : ℂ)‖ + 1) / 2)
    (fun n v => (max v ‖(q (n + 1) : ℂ)‖ + 1) / 2)
  have hr0 (n : ℕ) : 0 < r n ∧ r n < 1 ∧ ‖(q n : ℂ)‖ < r n := by
    induction n with
    | zero =>
      have hn := (q 0).property.2
      change 0 < (‖(q 0 : ℂ)‖ + 1) / 2 ∧ (‖(q 0 : ℂ)‖ + 1) / 2 < 1 ∧ _
      exact ⟨by linarith [hn.1], by linarith [hn.2], by dsimp [r]; linarith [hn.2]⟩
    | succ n ih =>
      have hn := (q (n + 1)).property.2
      have h₁ := le_max_left (r n) ‖(q (n + 1) : ℂ)‖
      have h₂ := le_max_right (r n) ‖(q (n + 1) : ℂ)‖
      have h₃ := max_lt ih.2.1 hn.2
      change 0 < (max (r n) ‖(q (n + 1) : ℂ)‖ + 1) / 2 ∧ _ ∧ _
      change _ ∧ (max (r n) ‖(q (n + 1) : ℂ)‖ + 1) / 2 < 1 ∧
        ‖(q (n + 1) : ℂ)‖ < (max (r n) ‖(q (n + 1) : ℂ)‖ + 1) / 2
      exact ⟨by linarith [ih.1], by linarith, by linarith⟩
  have hrstep (n : ℕ) : r n < r (n + 1) := by
    change _ < (max (r n) ‖(q (n + 1) : ℂ)‖ + 1) / 2
    linarith [le_max_left (r n) ‖(q (n + 1) : ℂ)‖, (hr0 n).2.1]
  let d (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n
  let E (n : ℕ) : ℝ := (1 - r (n + 1)) * d n
  have hE (n : ℕ) : 0 < E n := mul_pos (sub_pos.mpr (hr0 (n + 1)).2.1) (by dsimp [d]; positivity)
  have hEd (n : ℕ) : E n ≤ d n :=
    mul_le_of_le_one_left (by dsimp [d]; positivity) (by linarith [(hr0 (n + 1)).1])
  have hdt : Tendsto d atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
  -- The decreasing error budget also pays for each new block's majorant.
  let Good (n : ℕ) (A : Config) := Valid (r n) A ∧
    Summable (weighted (r n) (configMoments A)) ∧ momentSize (r n) (configMoments A) < E n
  have hstart : Good 0 ∅ := by
    refine ⟨?_, ?_⟩
    · simp [Valid]
    · have h0 : weighted (r 0) (configMoments ∅) = (fun _ : ℕ => (0 : ℝ)) := by
        funext k
        simp [weighted, configMoments]
      simpa [h0, momentSize] using hE 0
  have hnext (n : ℕ) (A : Config) (h : Good n A) :
      ∃ B : Config, Good (n + 1) B ∧
        A ⊆ B ∧ (q n : ℂ) ∈ B.image Prod.fst ∧
        configMass B ≤ configMass A + 8 * d n := by
    obtain ⟨B, hAB, hb, hq', hmass, hsum, hsize⟩ := config_step h.1 (hr0 n).1
      (hrstep n) (hr0 (n + 1)).2.1 (hE n) (hE (n + 1))
      ⟨(q n).property.1, (q n).property.2.1, (hr0 n).2.2⟩ h.2.1 h.2.2
    refine ⟨B, ⟨hb, hsum, hsize⟩, hAB, hq', ?_⟩
    have heq : 8 * E n / (1 - r (n + 1)) = 8 * d n := by
      dsimp [E]
      field_simp [(sub_pos.mpr (hr0 (n + 1)).2.1).ne']
    exact heq ▸ hmass
  let B : (n : ℕ) → {A : Config // Good n A} :=
    Nat.rec ⟨∅, hstart⟩ (fun n A => ⟨(hnext n A.1 A.2).choose, (hnext n A.1 A.2).choose_spec.1⟩)
  let A (n : ℕ) := (B n).1
  have hA (n : ℕ) : A n ⊆ A (n + 1) ∧
      (q n : ℂ) ∈ (A (n + 1)).image Prod.fst ∧
      configMass (A (n + 1)) ≤ configMass (A n) + 8 * d n :=
    (hnext n (B n).1 (B n).2).choose_spec.2
  refine ⟨A, r, E, monotone_nat_of_le_succ (fun n => (hA n).1),
    fun n => ⟨(hr0 n).1, (hr0 n).2.1, (B n).2.1⟩, ?_, ?_,
    fun n => (B n).2.2, ?_⟩
  · intro w hw
    obtain ⟨n, hn⟩ := hq ⟨w, hw⟩
    have heq : (q n : ℂ) = w := congrArg Subtype.val hn
    exact ⟨n + 1, heq ▸ (hA n).2.1⟩
  · have hmass (n : ℕ) : configMass (A n) ≤ ∑ j ∈ range n, 8 * d j := by
      induction n with
      | zero => simp [A, B, configMass]
      | succ n ih =>
        rw [sum_range_succ]
        exact (hA n).2.2.trans (add_le_add_left ih _)
    have hdS : Summable fun n => 8 * d n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8
    exact ⟨∑' n, 8 * d n, fun n => (hmass n).trans
      (hdS.sum_le_tsum _ (fun j _ => by dsimp [d]; positivity))⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdt
      (fun n => (hE n).le) hEd

private lemma sorted_equiv {I : Type*} [Infinite I] (b : I → ℝ)
    (hb : ∀ i, 0 < b i) (hi : Function.Injective b) (hs : Summable b) :
    ∃ e : ℕ ≃ I, StrictAnti (b ∘ e) := by
  classical
  have hf (i : I) : Set.Finite {j | b i < b j} := by
    let U := {j | b i < b j}
    have hS : Summable (fun _ : U => b i) := (hs.subtype U).of_nonneg_of_le
      (fun _ => (hb i).le) (fun j => j.property.le)
    letI : Finite U := Finite.of_summable_const (hb i) hS
    exact Set.toFinite _
  -- The number of strictly larger weights gives a finite, injective rank.
  let R (i : I) := (hf i).toFinset.card
  have hR {i j : I} (h : b j < b i) : R i < R j := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      exact (hf j).mem_toFinset.mpr (h.trans ((hf i).mem_toFinset.mp hx))
    · intro he
      have hmem : i ∈ (hf j).toFinset := (hf j).mem_toFinset.mpr h
      rw [← he] at hmem
      exact (lt_irrefl (b i)) ((hf i).mem_toFinset.mp hmem)
  have hRi : Function.Injective R := by
    intro i j he
    apply hi
    rcases lt_trichotomy (b i) (b j) with h | h | h
    · exact ((hR h).ne he.symm).elim
    · exact h
    · exact ((hR h).ne he).elim
  let f := Equiv.ofInjective R hRi
  letI : Infinite (Set.range R) := Infinite.of_injective f f.injective
  let g := Nat.Subtype.orderIsoOfNat (Set.range R)
  let e := g.toEquiv.trans f.symm
  refine ⟨e, ?_⟩
  intro n m h
  have h' : R (e n) < R (e m) := by
    change (f (e n) : ℕ) < (f (e m) : ℕ)
    simpa [e] using g.strictMono h
  change b (e m) < b (e n)
  by_contra! hnm
  rcases hnm.eq_or_lt with he | he
  · exact h'.ne (congrArg R (hi he))
  · exact (not_lt_of_ge (hR he).le) h'

end OMA.S_mo_72590

open OMA.S_mo_72590 Filter Finset
open scoped Topology

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_72590.main := by
  classical
  obtain ⟨A, r, E, hmon, hvalid, hcover, ⟨C, hC⟩, hsmall, hEt⟩ := approximate_configs
  let S : Set (ℂ × ℝ) := {p | ∃ n, p ∈ A n}
  have hS (p : S) : p.val.1 ∈ interiorRationals ∧ 0 < p.val.2 := by
    obtain ⟨n, hn⟩ := p.property
    obtain ⟨hG, hp, hlt, hb⟩ := (hvalid n).2.2.1 p.val hn
    exact ⟨⟨hG, hp, hlt.trans (hvalid n).2.1⟩, hb⟩
  have hpair (p q : S) : ∃ n, p.val ∈ A n ∧ q.val ∈ A n := by
    obtain ⟨n, hn⟩ := p.property
    obtain ⟨m, hm⟩ := q.property
    exact ⟨max n m, hmon (le_max_left _ _) hn, hmon (le_max_right _ _) hm⟩
  let f (p : S) : interiorRationals := ⟨p.val.1, (hS p).1⟩
  have hfi : Function.Injective (fun p : S => p.val.1) := by
    intro p q h
    obtain ⟨n, hp, hq⟩ := hpair p q
    exact Subtype.ext ((hvalid n).2.2.2.1 hp hq h)
  have hfs : Function.Surjective f := by
    intro w
    obtain ⟨n, hn⟩ := hcover w.val w.property
    obtain ⟨p, hp, he⟩ := mem_image.mp hn
    exact ⟨⟨p, n, hp⟩, Subtype.ext he⟩
  letI : Infinite interiorRationals := interior_infinite
  letI : Infinite S := Infinite.of_surjective f hfs
  let b (p : S) : ℝ := p.val.2
  have hbi : Function.Injective b := by
    intro p q h
    obtain ⟨n, hp, hq⟩ := hpair p q
    exact Subtype.ext ((hvalid n).2.2.2.2 hp hq h)
  have hnonneg (p : S) : 0 ≤ majorant p.val :=
    div_nonneg (hS p).2.le (sub_nonneg.mpr (hS p).1.2.2.le)
  let F (n : ℕ) : Finset S := (A n).preimage Subtype.val Subtype.val_injective.injOn
  have hFm : Monotone F := (monotone_preimage Subtype.val_injective).comp hmon
  have hFt : Tendsto F atTop atTop := hFm.tendsto_atTop_finset fun p => by
    obtain ⟨n, hn⟩ := p.property
    exact ⟨n, by simpa [F] using hn⟩
  have hFimg (n : ℕ) : (F n).image Subtype.val = A n := by
    ext p
    constructor
    · intro hp
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
      simpa [F] using hq
    · intro hp
      exact mem_image.mpr ⟨⟨p, n, hp⟩, by simpa [F] using hp, rfl⟩
  have hFsum {D : Type} [AddCommMonoid D] (g : ℂ × ℝ → D) (n : ℕ) :
      (∑ p ∈ F n, g p.val) = ∑ p ∈ A n, g p := by
    rw [← hFimg n, sum_image Subtype.val_injective.injOn]
  have hm : Summable (fun p : S => majorant p.val) := by
    refine summable_of_sum_le hnonneg (c := C) ?_
    intro T
    obtain ⟨n, hn⟩ := (hFt.eventually (eventually_ge_atTop T)).exists
    refine (sum_le_sum_of_subset_of_nonneg hn (fun p _ _ => hnonneg p)).trans ?_
    calc
      (∑ p ∈ F n, majorant p.val) = ∑ p ∈ A n, majorant p := hFsum majorant n
      _ ≤ C := hC n
  have hbs : Summable b := hm.of_nonneg_of_le (fun p => (hS p).2.le) fun p => by
    refine (le_div_iff₀ (sub_pos.mpr (hS p).1.2.2)).2 ?_
    exact mul_le_of_le_one_right (hS p).2.le (by linarith [norm_nonneg p.val.1])
  have hzero (z : ℂ) (hz : ‖z‖ ≤ 1) : HasSum (fun p : S => kernel p.val z) 0 := by
    have hK := hm.of_norm_bounded (fun p =>
      kernel_bound (hS p).1.2.1 (hS p).1.2.2 (hS p).2 hz)
    have hlim : Tendsto (fun n => ∑ p ∈ A n, kernel p z) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hEt
        (fun n => norm_nonneg _)
        (fun n => (config_kernel_le (hvalid n).1 (hvalid n).2.1 (hvalid n).2.2
          (hsmall n).1 hz).trans (hsmall n).2.le)
    have hlim' := hK.hasSum.comp hFt
    have hlimF : Tendsto (fun n => ∑ p ∈ F n, kernel p.val z) atTop (𝓝 0) :=
      hlim.congr (fun n => (hFsum (fun p : ℂ × ℝ => kernel p z) n).symm)
    have heq : (∑' p : S, kernel p.val z) = 0 := tendsto_nhds_unique hlim' hlimF
    rw [← heq]
    exact hK.hasSum
  obtain ⟨e, he⟩ := sorted_equiv b (fun p => (hS p).2) hbi hbs
  let a (n : ℕ) : ℂ := (e n).val.1⁻¹
  let c (n : ℕ) : ℝ := (e n).val.2
  have hcs : Summable c := e.summable_iff.mpr hbs
  have hsEq (z : ℂ) (hz : z ∈ closedDisk) : HasSum (fun n => term a c n z) 0 := by
    exact e.hasSum_iff.mpr (hzero z (by simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hz))
  have hm' : Summable (fun n => majorant (e n).val) := e.summable_iff.mpr hm
  have hu := tendstoUniformlyOn_tsum_nat hm'
    (f := fun n z => term a c n z) (s := closedDisk) fun n z hz =>
    kernel_bound (hS (e n)).1.2.1 (hS (e n)).1.2.2 (hS (e n)).2
      (by simpa [closedDisk, Metric.mem_closedBall, dist_zero_right] using hz)
  have hlim (z : ℂ) (hz : z ∈ closedDisk) : series a c z = 0 := (hsEq z hz).tendsto_sum_nat.limUnder_eq
  have hu' : TendstoUniformlyOn (partialSum a c) (series a c) atTop closedDisk := by
    refine hu.congr_right ?_
    intro z hz
    exact ((hsEq z hz).tsum_eq.trans (hlim z hz).symm)
  refine ⟨a, c, inv_injective.comp (hfi.comp e.injective), ?_, he, hcs.tendsto_atTop_zero, hcs,
    hu', Set.univ, fun _ => 0, isOpen_univ, isConnected_univ, ?_, differentiableOn_const (0 : ℂ), ?_⟩
  · ext z
    constructor
    · rintro ⟨n, rfl⟩
      exact inv_exterior_iff.mpr (hS (e n)).1
    · intro hz
      have hz' : z⁻¹ ∈ interiorRationals := inv_exterior_iff.mp (by simpa using hz)
      obtain ⟨p, hp⟩ := hfs ⟨z⁻¹, hz'⟩
      obtain ⟨n, hn⟩ := e.surjective p
      refine ⟨n, ?_⟩
      change (e n).val.1⁻¹ = z
      rw [hn, show p.val.1 = z⁻¹ from congrArg Subtype.val hp, inv_inv]
  · refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, ?_⟩
    intro heq
    have h : (1 : ℂ) ∈ openDisk := heq.symm ▸ Set.mem_univ _
    simpa [openDisk, Metric.mem_ball, dist_zero_right] using h
  · intro z hz
    have hz' : z ∈ closedDisk := Metric.ball_subset_closedBall hz
    exact (hlim z hz').symm
