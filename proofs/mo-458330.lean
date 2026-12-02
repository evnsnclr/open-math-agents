import OMAStatements.S_mo_458330
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.Holder

/- Crux. For every real Banach space E and every F,G : ℝ → E locally integrable
with respect to Lebesgue measure, assume that for every smooth compactly
supported φ : ℝ → ℝ with topological support contained in (0,∞),
∫ t, φ'(t) • F(t) = -∫ t, φ(t) • G(t).
Then there exists C : E such that for Lebesgue-almost every t : ℝ,
if 0 < t then F(t) = C + ∫ s in 0..t, G(s). -/

open Set MeasureTheory Filter Function
open scoped ContDiff Topology Interval ENNReal
open OMA.S_mo_458330

private theorem smooth_test_primitive {k : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (hks : tsupport k ⊆ Ioi 0) (hk0 : ∫ x, k x = 0) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ Ioi 0 ∧ deriv φ = k := by
  let K := insert (1 : ℝ) (tsupport k)
  have hK : IsCompact K := hkc.insert 1
  obtain ⟨a, ha⟩ := hK.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b, hb⟩ := hK.bddAbove
  have ha0 : 0 < a := by
    rcases ha.1 with h | h
    · simp [h]
    · exact hks h
  have hs : tsupport k ⊆ Icc a b := fun x hx =>
    ⟨ha.2 (mem_insert_of_mem _ hx), hb (mem_insert_of_mem _ hx)⟩
  let φ : ℝ → ℝ := fun x => ∫ t in 0..x, k t
  have hd (x : ℝ) : HasDerivAt φ (k x) x :=
    intervalIntegral.integral_hasDerivAt_right (hk.continuous.intervalIntegrable 0 x)
      hk.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hk.continuous.continuousAt
  have hd' : deriv φ = k := funext fun x => (hd x).deriv
  have hp : ContDiff ℝ ∞ φ := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt, hd' ▸ hk⟩
  have hsφ : tsupport φ ⊆ Icc a (b + 1) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra h
    apply hx
    by_cases hxa : x < a
    · change (∫ t in 0..x, k t) = 0
      calc
        (∫ t in 0..x, k t) = ∫ _ in 0..x, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          apply image_eq_zero_of_notMem_tsupport
          intro htk
          have ht' : t ≤ max 0 x := ht.2
          exact (not_lt_of_ge (hs htk).1) (ht'.trans_lt (max_lt ha0 hxa))
        _ = 0 := intervalIntegral.integral_zero
    · have hbx : b + 1 < x := lt_of_not_ge fun h' => h ⟨le_of_not_gt hxa, h'⟩
      change (∫ t in 0..x, k t) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hk0]
      exact fun t ht => ⟨ha0.trans_le (hs (subset_tsupport _ ht)).1,
        (hs (subset_tsupport _ ht)).2.trans (by linarith)⟩
  exact ⟨φ, hp, isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) hsφ,
    fun x hx => ha0.trans_le (hsφ hx).1, hd'⟩

private theorem weakly_constant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : ℝ → E} (hH : LocallyIntegrable H volume)
    (hh : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ t, deriv φ t • H t) = 0) :
    ∃ C : E, ∀ᵐ t : ℝ, t ∈ Ioi 0 → H t = C := by
  let bump : ContDiffBump (1 : ℝ) :=
    { rIn := 1 / 4, rOut := 1 / 2, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  let η := bump.normed volume
  have hη : ContDiff ℝ ∞ η := bump.contDiff_normed
  have hηc : HasCompactSupport η := bump.hasCompactSupport_normed
  have hηs : tsupport η ⊆ Ioi 0 := by
    rw [bump.tsupport_normed_eq]
    intro x hx
    have hx' := Metric.mem_closedBall.mp hx
    change dist x 1 ≤ 1 / 2 at hx'
    rw [Real.dist_eq, abs_le] at hx'
    show 0 < x
    linarith [hx'.1]
  let C : E := ∫ t, η t • H t
  refine ⟨C, ?_⟩
  have hzero : ∀ᵐ t : ℝ, t ∈ Ioi 0 → H t - C = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hH.sub continuous_const.locallyIntegrable).locallyIntegrableOn _)
    intro ψ hψ hψc hψs
    let m : ℝ := ∫ t, ψ t
    let k : ℝ → ℝ := fun t => ψ t - m * η t
    have hmc : HasCompactSupport (fun t => m * η t) :=
      HasCompactSupport.mul_left (f := fun _ => m) hηc
    have hms : tsupport (fun t => m * η t) ⊆ tsupport η :=
      tsupport_mul_subset_right (f := fun _ => m) (g := η)
    have hkc : HasCompactSupport k := hψc.sub hmc
    have hks : tsupport k ⊆ Ioi 0 :=
      (tsupport_binop_subset (· - ·) (sub_self (0 : ℝ)) ψ (fun t => m * η t)).trans
        (union_subset hψs (hms.trans hηs))
    have hk0 : ∫ t, k t = 0 := by
      change (∫ t, ψ t - m * η t) = 0
      rw [integral_sub (hψ.continuous.integrable_of_hasCompactSupport hψc)
        (bump.integrable_normed.const_mul m), integral_const_mul, bump.integral_normed, mul_one]
      exact sub_self _
    obtain ⟨φ, hφ, hφc, hφs, hd⟩ :=
      smooth_test_primitive (hψ.sub (contDiff_const.mul hη)) hkc hks hk0
    have h := hh φ hφ hφc hφs
    rw [hd] at h
    have hψH := hH.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
    have hηH := hH.integrable_smul_left_of_hasCompactSupport hη.continuous hηc
    have hψC := (hψ.continuous.integrable_of_hasCompactSupport (μ := volume) hψc).smul_const C
    simp only [sub_smul, mul_smul] at h
    have hηm : Integrable (fun t => m • η t • H t) volume := hηH.smul m
    rw [integral_sub hψH hηm] at h
    rw [integral_smul (μ := volume) m (fun t => η t • H t)] at h
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hψH hψC, integral_smul_const]
    exact h
  filter_upwards [hzero] with t ht hpos using sub_eq_zero.mp (ht hpos)

private theorem weak_primitive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F G : ℝ → E} (hF : LocallyIntegrable F volume)
    (hG : LocallyIntegrable G volume)
    (hw : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ t, deriv φ t • F t) = -(∫ t, φ t • G t)) :
    ∃ C : E, ∀ᵐ t : ℝ, t ∈ Ioi 0 → F t = C + ∫ s in 0..t, G s := by
  let U : ℝ → E := fun t => ∫ s in 0..t, G s
  have hGi (a b : ℝ) : IntervalIntegrable G volume a b :=
    (hG.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hU : Continuous U := intervalIntegral.continuous_primitive hGi 0
  have hibp (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφs : tsupport φ ⊆ Ioi 0) :
      (∫ t, deriv φ t • U t) = -(∫ t, φ t • G t) := by
    apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2
    intro L
    have hdφ := hφ.continuous_deriv (by simp)
    have h1 := hU.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      (μ := volume) hdφ hφc.deriv
    have h2 := hG.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc
    rw [map_neg, ← L.integral_comp_comm h1, ← L.integral_comp_comm h2]
    simp only [map_smul, smul_eq_mul]
    obtain ⟨b₀, hb₀⟩ := hφc.bddAbove
    let b := max b₀ 0 + 1
    have hb : 0 < b := by dsimp [b]; linarith [le_max_right b₀ (0 : ℝ)]
    have hbound : tsupport φ ⊆ Ioo 0 b := fun t ht =>
      ⟨hφs ht, (hb₀ ht).trans_lt (by dsimp [b]; linarith [le_max_left b₀ (0 : ℝ)])⟩
    have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl (0 : ℝ)) (hbound h).1)
    have hφb : φ b = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => (lt_irrefl b) (hbound h).2)
    have hs1 : support (fun t => deriv φ t * L (U t)) ⊆ Ioc 0 b :=
      (support_mul_subset_left _ _).trans (support_deriv_subset.trans
        (hbound.trans Ioo_subset_Ioc_self))
    have hs2 : support (fun t => φ t * L (G t)) ⊆ Ioc 0 b :=
      (support_mul_subset_left _ _).trans ((subset_tsupport φ).trans
        (hbound.trans Ioo_subset_Ioc_self))
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hs1,
      ← intervalIntegral.integral_eq_integral_of_support_subset hs2]
    let V : ℝ → ℝ := fun t => ∫ s in 0..t, L (G s)
    have hLV (t : ℝ) : L (U t) = V t := (L.intervalIntegral_comp_comm (hGi 0 t)).symm
    have hVi : IntervalIntegrable (fun t => L (G t)) volume 0 b :=
      ⟨L.integrable_comp (hGi 0 b).1, L.integrable_comp (hGi 0 b).2⟩
    have hVac : AbsolutelyContinuousOnInterval V 0 b :=
      hVi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hφac : AbsolutelyContinuousOnInterval φ 0 b :=
      (hφ.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn.absolutelyContinuousOnInterval
    have hvd : ∀ᵐ t : ℝ, deriv V t = L (G t) := by
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hG] with t ht
      have h := L.hasFDerivAt.comp_hasDerivAt t (ht 0)
      have he : (fun x => L (U x)) = V := funext hLV
      have hh : deriv (fun x => L (U x)) t = L (G t) := h.deriv
      rwa [he] at hh
    have h := hVac.integral_mul_deriv_eq_deriv_mul hφac
    simp only [hφb, hφ0, mul_zero, sub_self, zero_sub] at h
    calc
      (∫ t in 0..b, deriv φ t * L (U t)) = ∫ t in 0..b, V t * deriv φ t := by
        simp_rw [hLV, mul_comm (deriv φ _)]
      _ = -(∫ t in 0..b, deriv V t * φ t) := h
      _ = -(∫ t in 0..b, φ t * L (G t)) := by
        congr 1
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hvd] with t ht _
        rw [ht, mul_comm]
  obtain ⟨C, hC⟩ := weakly_constant (hF.sub hU.locallyIntegrable)
    (fun φ hφ hφc hφs => by
      simp only [Pi.sub_apply, smul_sub]
      rw [integral_sub
        (hF.integrable_smul_left_of_hasCompactSupport (hφ.continuous_deriv (by simp)) hφc.deriv)
        (hU.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
          (hφ.continuous_deriv (by simp)) hφc.deriv),
        hw φ hφ hφc hφs, hibp φ hφ hφc hφs, sub_self])
  refine ⟨C, ?_⟩
  filter_upwards [hC] with t ht hpos
  exact sub_eq_iff_eq_add.mp (ht hpos)

private theorem locallyIntegrable_time_extension {E : Type*}
    [NormedAddCommGroup E] {F : ℝ → E} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hF : MemLp F q timeMeasure) :
    LocallyIntegrable ((Ici (0 : ℝ)).indicator F) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
    Measure.restrict_comm measurableSet_Ici]
  change Integrable F (timeMeasure.restrict K)
  haveI : IsFiniteMeasure (timeMeasure.restrict K) :=
    isFiniteMeasure_restrict.mpr
      ((Measure.restrict_le_self (s := Ici (0 : ℝ)) K).trans_lt hK.measure_lt_top).ne
  exact (hF.restrict K).integrable hq

private theorem halfline_ac_interval {u : ℝ → ℝ} (hu : AbsolutelyContinuousOnHalfLine u)
    {r : ℝ} (hr : 0 ≤ r) : AbsolutelyContinuousOnInterval u 0 r := by
  rw [absolutelyContinuousOnInterval_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨n, c⟩ hc hlen
  let a (i : ℕ) := min (c i).1 (c i).2
  let b (i : ℕ) := max (c i).1 (c i).2
  have hc' : (∀ i ∈ Finset.range n, (c i).1 ∈ Icc 0 r ∧ (c i).2 ∈ Icc 0 r) ∧
      Set.PairwiseDisjoint (Finset.range n : Set ℕ) (fun i => uIoc (c i).1 (c i).2) := by
    simpa only [AbsolutelyContinuousOnInterval.disjWithin, mem_ofPred_eq, uIcc_of_le hr] using hc
  have ha (i : ℕ) (hi : i ∈ Finset.range n) : 0 ≤ a i ∧ a i ≤ b i :=
    ⟨le_min (hc'.1 i hi).1.1 (hc'.1 i hi).2.1,
      (min_le_left _ _).trans (le_max_left _ _)⟩
  have hdist (i : ℕ) : dist (c i).1 (c i).2 = b i - a i := by
    rcases le_total (c i).1 (c i).2 with hle | hle
    · simp [a, b, min_eq_left hle, max_eq_right hle, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hle)]
    · simp [a, b, min_eq_right hle, max_eq_left hle, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hle)]
  have hudist (i : ℕ) : dist (u (c i).1) (u (c i).2) = |u (b i) - u (a i)| := by
    rcases le_total (c i).1 (c i).2 with hle | hle
    · simp [a, b, min_eq_left hle, max_eq_right hle, Real.dist_eq, abs_sub_comm]
    · simp [a, b, min_eq_right hle, max_eq_left hle, Real.dist_eq]
  simp only [hdist] at hlen
  simp only [hudist]
  exact h n a b ha hc'.2 hlen

theorem OMA.solution : type_of% @OMA.S_mo_458330.main := by
  intro p p' q q' hp' _ h₂p hpp' _ hq' _ f g hmix hweak hL2 hac
  have hp : 1 < p := lt_trans one_lt_two h₂p
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp.le⟩
  letI : Fact (1 ≤ ENNReal.ofReal p') := ⟨by simpa using ENNReal.ofReal_le_ofReal hp'.le⟩
  have hpq : p.HolderConjugate p' :=
    Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using hpp'⟩
  letI : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal p') := hpq.ennrealOfReal
  obtain ⟨P, hP, _⟩ := hmix
  obtain ⟨F, G, hF, hG, hFm, hGm, hw⟩ := hweak
  have htime : timeMeasure = volume.restrict (Ioi (0 : ℝ)) :=
    restrict_Ioi_eq_restrict_Ici.symm
  have hpos : ∀ᵐ t ∂timeMeasure, t ∈ Ioi (0 : ℝ) := by
    rw [htime]
    exact ae_restrict_mem measurableSet_Ioi
  let F₀ := (Ici (0 : ℝ)).indicator F
  let G₀ := (Ici (0 : ℝ)).indicator G
  have hq₁ : 1 ≤ ENNReal.ofReal q' := by simpa using ENNReal.ofReal_le_ofReal hq'.le
  have hF₀ : LocallyIntegrable F₀ volume := locallyIntegrable_time_extension hq₁ hFm
  have hG₀ : LocallyIntegrable G₀ volume := locallyIntegrable_time_extension hq₁ hGm
  have hcut (φ : ℝ → ℝ) (V : ℝ → SpatialLp p') :
      (∫ t, φ t • (Ici (0 : ℝ)).indicator V t) = ∫ t, φ t • V t ∂timeMeasure := by
    rw [timeMeasure, ← integral_indicator measurableSet_Ici]
    congr 1
    funext t
    exact (indicator_smul_apply (Ici (0 : ℝ)) φ V t).symm
  obtain ⟨C, hC⟩ := weak_primitive hF₀ hG₀ (fun φ hφ hφc hφs => by
    change (∫ t, deriv φ t • (Ici (0 : ℝ)).indicator F t) =
      -(∫ t, φ t • (Ici (0 : ℝ)).indicator G t)
    rw [hcut, hcut]
    exact hw φ hφ hφc hφs)
  let U : ℝ → SpatialLp p' := fun t => C + ∫ s in 0..t, G₀ s
  have hUF : U =ᵐ[timeMeasure] F := by
    change ∀ᵐ t ∂timeMeasure, U t = F t
    rw [htime, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hC] with t ht htpos
    simpa only [U, F₀, indicator_of_mem (Ioi_subset_Ici_self htpos)] using (ht htpos).symm
  have hU : ∀ᵐ t ∂timeMeasure, (fun x => U t x) =ᵐ[volume] fun x => f x t := by
    filter_upwards [hUF, hF] with t ht hft
    rw [ht]
    exact hft
  have hUc : Continuous U := continuous_const.add (intervalIntegral.continuous_primitive
    (fun _ _ => (hG₀.integrableOn_isCompact isCompact_uIcc).intervalIntegrable) 0)
  have hUd : ∀ᵐ t ∂timeMeasure, HasDerivAt U (G t) t := by
    have h := ae_mono (Measure.restrict_le_self (s := Ici (0 : ℝ)))
      (LocallyIntegrable.ae_hasDerivAt_integral hG₀)
    filter_upwards [hpos, h] with t ht hdt
    have hd := (hdt 0).const_add C
    simpa only [U, G₀, indicator_of_mem (Ioi_subset_Ici_self ht)] using hd
  have hec : ContinuousOn (energy f) (Ioi (0 : ℝ)) := by
    intro t ht
    have ha := halfline_ac_interval hac (r := t + 1) (by
      change 0 < t at ht
      linarith)
    have hn : uIcc 0 (t + 1) ∈ 𝓝 t :=
      mem_of_superset (Ioo_mem_nhds ht (show t < t + 1 by linarith))
        (Ioo_subset_Icc_self.trans Icc_subset_uIcc)
    exact (ha.continuousOn.continuousAt hn).continuousWithinAt
  have hed : ∀ᵐ t ∂timeMeasure, DifferentiableAt ℝ (energy f) t := by
    rw [htime, ae_restrict_iff' measurableSet_Ioi]
    have h : ∀ᵐ t : ℝ, ∀ n : ℕ, t ∈ uIcc 0 (n : ℝ) → DifferentiableAt ℝ (energy f) t :=
      ae_all_iff.mpr fun n => (halfline_ac_interval hac (Nat.cast_nonneg n)).ae_differentiableAt
    filter_upwards [h] with t ht htpos
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ht n (mem_uIcc_of_le (le_of_lt htpos) hn.le)
  filter_upwards [hpos, hP, hU, hG, hUd, hed] with t ht htP htU htG htUd htEd
  let B : SpatialLp p' →L[ℝ] ℝ :=
    (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume (ENNReal.ofReal p) (ENNReal.ofReal p') (P t)
  have hB (V : SpatialLp p') {v : SpatialCircle → ℝ} (hv : (fun x => V x) =ᵐ[volume] v) :
      B V = ∫ x, f x t * v x := by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing volume _ _ (P t) V = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [htP, hv] with x hx hx'
    simp only [ContinuousLinearMap.mul_apply', hx, hx']
  have hBt : B (U t) = energy f t := by
    rw [hB (U t) htU]
    simp [energy, pow_two]
  let w : ℝ → ℝ := fun y => energy f y - 2 * B (U y)
  have hwc : ContinuousOn w (Ioi (0 : ℝ)) :=
    hec.sub ((B.continuous.comp hUc).const_mul 2).continuousOn
  have hwle : ∀ᵐ y ∂timeMeasure, w t ≤ w y := by
    filter_upwards [hpos, hU] with y hy hyU
    have hfy := (hL2 y (Ioi_subset_Ici_self hy)).integrable_sq
    have hft := (hL2 t (Ioi_subset_Ici_self ht)).integrable_sq
    have hprod : Integrable (fun x => f x t * f x y) volume :=
      (hL2 t (Ioi_subset_Ici_self ht)).integrable_mul (hL2 y (Ioi_subset_Ici_self hy))
    have hi : (∫ x, 2 * (f x t * f x y) - (f x t)^2) ≤ ∫ x, (f x y)^2 :=
      integral_mono ((hprod.const_mul 2).sub hft) hfy
        (fun x => by nlinarith [sq_nonneg (f x y - f x t)])
    rw [integral_sub (hprod.const_mul 2) hft, integral_const_mul] at hi
    change energy f t - 2 * B (U t) ≤ energy f y - 2 * B (U y)
    rw [hBt, hB (U y) hyU]
    unfold energy
    linarith
  have hmax : (fun y => max (w t) (w y)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] w := by
    rw [← htime]
    exact hwle.mono fun _ h => max_eq_right h
  have hmaxc : ContinuousOn (fun y => max (w t) (w y)) (Ioi (0 : ℝ)) :=
    ContinuousOn.sup continuousOn_const hwc
  have hs := Measure.eqOn_open_of_ae_eq hmax isOpen_Ioi hmaxc hwc
  have hwmin : IsLocalMin w t := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact (le_max_left (w t) (w y)).trans_eq (hs hy)
  have hBd : HasDerivAt (B ∘ U) (B (G t)) t :=
    B.hasFDerivAt.comp_hasDerivAt t htUd
  have hwd : HasDerivAt w (deriv (energy f) t - 2 * B (G t)) t :=
    htEd.hasDerivAt.sub (hBd.const_mul 2)
  have hEq := sub_eq_zero.mp (hwmin.hasDerivAt_eq_zero hwd)
  rw [hB (G t) htG] at hEq
  rw [← hEq]
  exact htEd.hasDerivAt.hasDerivWithinAt
