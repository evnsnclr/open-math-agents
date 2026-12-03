import OMAStatements.S_mo_243689

/-
Crux. For every n : ℕ, every 𝕜 : Type* with RCLike 𝕜, and every sequence
u : ℕ → (Space n → 𝕜), if for every ε : ℝ≥0∞ with ε ≠ 0 there exists N : ℕ
such that for every i, j : ℕ with N ≤ i and N ≤ j,
  weakL1Quasinorm (fun x => u i x - u j x) ≤ ε,
then there exist σ : ℕ → ℕ and v : Space n → 𝕜 such that σ is strictly
monotone and for volume-almost every x : Space n,
  Tendsto (fun k : ℕ => u (σ k) x) atTop (𝓝 (v x)).
-/

open OMA.S_mo_243689 MeasureTheory Filter
open scoped ENNReal NNReal Topology

private theorem weak_level_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (u : Space n → 𝕜) (t : ℝ≥0) :
    (t : ℝ≥0∞) * volume {x | (t : ℝ) < ‖u x‖} ≤ weakL1Quasinorm u :=
  le_iSup (fun s : ℝ≥0 => (s : ℝ≥0∞) * volume {x | (s : ℝ) < ‖u x‖}) t

private theorem weak_ae_congr {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {u v : Space n → 𝕜} (h : u =ᵐ[volume] v) :
    weakL1Quasinorm u = weakL1Quasinorm v := by
  unfold weakL1Quasinorm
  apply iSup_congr
  intro t
  congr 1
  apply measure_congr
  filter_upwards [h] with x hx
  change ((t : ℝ) < ‖u x‖) = ((t : ℝ) < ‖v x‖)
  rw [hx]

private theorem weak_cauchy_ae_subseq {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (u : ℕ → Space n → 𝕜)
    (h : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
      weakL1Quasinorm (fun x => u i x - u j x) ≤ ε) :
    ∃ (σ : ℕ → ℕ) (v : Space n → 𝕜), StrictMono σ ∧
      ∀ᵐ x ∂volume, Tendsto (fun k => u (σ k) x) atTop (𝓝 (v x)) := by
  classical
  let r : ℕ → ℝ≥0 := fun k => (2 : ℝ≥0)⁻¹ ^ k
  have hr (k : ℕ) : (r k : ℝ≥0∞) ≠ 0 := by simp [r]
  choose N hN using fun k => h ((r k : ℝ≥0∞) ^ 2) (pow_ne_zero _ (hr k))
  let σ : ℕ → ℕ := Nat.rec (N 0) fun k s => max (N (k + 1)) (s + 1)
  have hσN (k : ℕ) : N k ≤ σ k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self (σ k)).trans_le (le_max_right (N (k + 1)) (σ k + 1))
  let S (k : ℕ) := {x | (r k : ℝ) < ‖u (σ k) x - u (σ (k + 1)) x‖}
  have hS (k : ℕ) : volume (S k) ≤ (r k : ℝ≥0∞) := by
    apply (ENNReal.mul_le_mul_iff_right (hr k) ENNReal.coe_ne_top).mp
    rw [← pow_two]
    exact (weak_level_le _ (r k)).trans
      (hN k (σ k) (hσN k) (σ (k + 1)) ((hσN k).trans (hσ (Nat.lt_succ_self k)).le))
  have hsum : (∑' k, volume (S k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hS)
    simpa only [r, ENNReal.coe_pow, ENNReal.coe_inv_two, ENNReal.tsum_geometric,
      ENNReal.one_sub_inv_two, inv_inv] using ENNReal.ofNat_ne_top (n := 2)
  have hex : ∀ᵐ x ∂volume, ∃ a : 𝕜, Tendsto (fun k => u (σ k) x) atTop (𝓝 a) := by
    filter_upwards [ae_eventually_notMem hsum] with x hx
    obtain ⟨M, hM⟩ := eventually_atTop.1 hx
    have hstep (k : ℕ) :
        dist (u (σ (k + M)) x) (u (σ ((k + 1) + M)) x) ≤
          ((2 : ℝ)⁻¹ ^ M) * (2 : ℝ)⁻¹ ^ k := by
      have hk : ‖u (σ (k + M)) x - u (σ ((k + M) + 1)) x‖ ≤ (r (k + M) : ℝ) :=
        le_of_not_gt (hM (k + M) (by omega))
      rw [dist_eq_norm, show k + 1 + M = k + M + 1 by omega]
      simpa [r, pow_add, mul_comm] using hk
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric ((2 : ℝ)⁻¹) ((2 : ℝ)⁻¹ ^ M) (by norm_num) hstep)
    exact ⟨a, (tendsto_add_atTop_iff_nat (f := fun k => u (σ k) x) M).mp ha⟩
  let v (x : Space n) : 𝕜 :=
    if hx : ∃ a : 𝕜, Tendsto (fun k => u (σ k) x) atTop (𝓝 a) then hx.choose else 0
  refine ⟨σ, v, hσ, hex.mono fun x hx => ?_⟩
  simpa only [v, dif_pos hx] using hx.choose_spec

private theorem weak_le_of_ae_tendsto {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {u : ℕ → Space n → 𝕜} {v : Space n → 𝕜} {B : ℝ≥0∞}
    (h : ∀ᵐ x ∂volume, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hB : ∀ᶠ j in atTop, weakL1Quasinorm (u j) ≤ B) :
    weakL1Quasinorm v ≤ B := by
  unfold weakL1Quasinorm
  refine iSup_le fun t => ?_
  let E (j : ℕ) := {x | (t : ℝ) < ‖u j x‖}
  let S (N : ℕ) := ⋂ j ≥ N, E j
  have hS : Monotone S := by
    intro N M hNM x hx
    exact Set.mem_iInter₂.2 fun j hj => Set.mem_iInter₂.1 hx j (hNM.trans hj)
  have hsub : {x | (t : ℝ) < ‖v x‖} ≤ᵐ[volume] ⋃ N, S N := by
    filter_upwards [h] with x hx hxt
    have ht : (t : ℝ) < ‖v x‖ := hxt
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_order.1 hx.norm).1 _ ht)
    exact Set.mem_iUnion.2 ⟨N, Set.mem_iInter₂.2 hN⟩
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hB
  calc
    (t : ℝ≥0∞) * volume {x | (t : ℝ) < ‖v x‖}
        ≤ (t : ℝ≥0∞) * volume (⋃ N, S N) :=
      mul_le_mul_of_nonneg_left (measure_mono_ae hsub) bot_le
    _ = ⨆ N, (t : ℝ≥0∞) * volume (S N) := by
      rw [hS.measure_iUnion, ENNReal.mul_iSup]
    _ ≤ B := by
      refine iSup_le fun N => ?_
      have hNj : S N ⊆ E (max N J) := fun x hx =>
        Set.mem_iInter₂.1 hx (max N J) (le_max_left _ _)
      calc
        _ ≤ (t : ℝ≥0∞) * volume (E (max N J)) := by gcongr
        _ ≤ weakL1Quasinorm (u (max N J)) := weak_level_le _ t
        _ ≤ B := hJ _ (le_max_right _ _)

private theorem weak_le_of_ae_tendsto_of_bounds {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {u : ℕ → Space n → 𝕜} {v : Space n → 𝕜} {B : ℕ → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ᵐ x ∂volume, Tendsto (fun j => u j x) atTop (𝓝 (v x)))
    (hB : Tendsto B atTop (𝓝 b)) (hub : ∀ j, weakL1Quasinorm (u j) ≤ B j) :
    weakL1Quasinorm v ≤ b := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro c hc
  apply weak_le_of_ae_tendsto h
  filter_upwards [(tendsto_order.1 hB).2 c hc] with j hj
  exact (hub j).trans hj.le

private theorem exists_approx {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (f : L1 n 𝕜) :
    ∃ a : ℕ → A n 𝕜, Tendsto (fun j => (a j).toL1) atTop (𝓝 f) ∧
      ∀ h : L2 n 𝕜, f =ᵐ[volume] h → Tendsto (fun j => (a j).val) atTop (𝓝 h) := by
  classical
  let s (j : ℕ) : Set (Space n) :=
    Metric.closedBall 0 (j : ℝ) ∩ {x | ‖f x‖ ≤ (j : ℝ)}
  let g (j : ℕ) := (s j).indicator (f : Space n → 𝕜)
  have hs (j : ℕ) : MeasurableSet (s j) :=
    Metric.isClosed_closedBall.measurableSet.inter
      (measurableSet_le (Lp.stronglyMeasurable f).measurable.norm measurable_const)
  have hsfin (j : ℕ) : volume (s j) ≠ ∞ :=
    ((measure_mono Set.inter_subset_left).trans_lt
      (isCompact_closedBall (0 : Space n) (j : ℝ)).measure_lt_top).ne
  have hg (p : ℝ≥0∞) (j : ℕ) : MemLp (g j) p volume := by
    apply (memLp_indicator_const p (hs j) (j : ℝ) (Or.inr (hsfin j))).mono'
      (((Lp.stronglyMeasurable f).indicator (hs j)).aestronglyMeasurable)
    apply ae_of_all
    intro x
    by_cases hx : x ∈ s j
    · simpa [g, Set.indicator_of_mem hx] using hx.2
    · simp [Set.indicator_of_notMem hx]
  have hcompact (j : ℕ) : HasCompactSupport (g j) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space n) (j : ℝ))
    intro x hx
    by_contra hn
    exact hx (Set.indicator_of_notMem (fun h : x ∈ s j => hn h.1) _)
  have hcover (x : Space n) : ∀ᶠ j in atTop, x ∈ s j := by
    obtain ⟨J, hJ⟩ := exists_nat_ge (max ‖x‖ ‖f x‖)
    refine eventually_atTop.2 ⟨J, fun j hj => ?_⟩
    have hj' : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hx : max ‖x‖ ‖f x‖ ≤ (j : ℝ) := hJ.trans hj'
    exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using (le_max_left _ _).trans hx,
      (le_max_right _ _).trans hx⟩
  have hconv {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hpt : p ≠ ∞)
      (h : Lp 𝕜 p (volume : Measure (Space n))) (he : f =ᵐ[volume] h) :
      Tendsto (fun j => (hg p j).toLp (g j)) atTop (𝓝 h) := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have hf : MemLp (f : Space n → 𝕜) p volume := MemLp.ae_eq he.symm (Lp.memLp h)
    have hfh : hf.toLp f = h := Lp.ext (hf.coeFn_toLp.trans he)
    rw [← hfh]
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g (hg p) f hf).2
    let loss (j : ℕ) (x : Space n) := ‖g j x - f x‖ₑ ^ p.toReal
    let bound (x : Space n) := ‖f x‖ₑ ^ p.toReal
    have hfin : (∫⁻ x, bound x ∂volume) ≠ ∞ :=
      (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt hf.2).ne
    have hmeas (j : ℕ) : AEMeasurable (loss j) volume :=
      (((hg p j).aestronglyMeasurable.sub (Lp.aestronglyMeasurable f)).enorm.pow_const _)
    have hbound (j : ℕ) : loss j ≤ᵐ[volume] bound := by
      apply ae_of_all
      intro x
      by_cases hx : x ∈ s j <;>
        simp [loss, bound, g, Set.indicator_of_mem, Set.indicator_of_notMem, hx,
          ENNReal.zero_rpow_of_pos hpr]
    have hlim : ∀ᵐ x ∂volume, Tendsto (fun j => loss j x) atTop (𝓝 0) := by
      apply ae_of_all
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [hcover x] with j hj
      simp [loss, g, Set.indicator_of_mem hj, ENNReal.zero_rpow_of_pos hpr]
    have hint : Tendsto (fun j => ∫⁻ x, loss j x ∂volume) atTop (𝓝 0) := by
      simpa only [lintegral_zero] using
        tendsto_lintegral_of_dominated_convergence' bound hmeas hbound hfin hlim
    simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt]
    simpa only [loss, Pi.sub_apply,
      ENNReal.zero_rpow_of_pos (div_pos zero_lt_one hpr)] using
      hint.ennrpow_const (1 / p.toReal)
  let a (j : ℕ) : A n 𝕜 :=
    ⟨(hg 2 j).toLp (g j),
      MemLp.ae_eq (hg 2 j).coeFn_toLp.symm (hg 1 j),
      ⟨g j, hcompact j, (hg 2 j).coeFn_toLp.symm⟩⟩
  refine ⟨a, ?_, fun h he => hconv (by simp) h he⟩
  have ha (j : ℕ) : (a j).toL1 = (hg 1 j).toLp (g j) :=
    Lp.ext ((a j).property.1.coeFn_toLp.trans
      ((hg 2 j).coeFn_toLp.trans (hg 1 j).coeFn_toLp.symm))
  simpa only [ha] using hconv (by simp) f (EventuallyEq.rfl)

private theorem weak_sub_bound {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : L2 n 𝕜 →ₗ[𝕜] L2 n 𝕜) (C : ℝ≥0)
    (hw : ∀ h : A n 𝕜,
      weakL1Quasinorm (T h.val) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖h.toL1‖)
    (a b : A n 𝕜) :
    weakL1Quasinorm (fun x => T a.val x - T b.val x) ≤
      (C : ℝ≥0∞) * ENNReal.ofReal ‖a.toL1 - b.toL1‖ := by
  obtain ⟨u, hu, hua⟩ := a.property.2
  obtain ⟨v, hv, hvb⟩ := b.property.2
  let d : A n 𝕜 :=
    ⟨a.val - b.val,
      MemLp.ae_eq (Lp.coeFn_sub a.val b.val).symm (a.property.1.sub b.property.1),
      ⟨u - v, hu.sub hv, (hua.sub hvb).trans (Lp.coeFn_sub a.val b.val).symm⟩⟩
  have hdL : d.toL1 = a.toL1 - b.toL1 := by
    apply Lp.ext
    exact d.property.1.coeFn_toLp.trans ((Lp.coeFn_sub a.val b.val).trans
      ((a.property.1.coeFn_toLp.sub b.property.1.coeFn_toLp).symm.trans
        (Lp.coeFn_sub a.toL1 b.toL1).symm))
  have hTd : (fun x => T a.val x - T b.val x) =ᵐ[volume] (T d.val : Space n → 𝕜) := by
    change _ =ᵐ[volume] (T (a.val - b.val) : Space n → 𝕜)
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).symm
  rw [weak_ae_congr hTd, ← hdL]
  exact hw d

theorem OMA.solution : type_of% @OMA.S_mo_243689.main := by
  classical
  intro n 𝕜 inst T C hstrong hweak K hkernel
  let B (r : ℝ) := (C : ℝ≥0∞) * ENNReal.ofReal r
  have hB : Continuous B :=
    (ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp ENNReal.continuous_ofReal
  have hB0 : B 0 = 0 := by simp [B]
  have small (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ B (δ + δ) ≤ ε := by
    let d (k : ℕ) := (2 : ℝ)⁻¹ ^ k
    have hd : Tendsto d atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num)
    have hlim : Tendsto (fun k => B (d k + d k)) atTop (𝓝 0) := by
      simpa only [add_zero, hB0, Function.comp_def] using (hB.tendsto (0 + 0)).comp (hd.add hd)
    obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 hlim ε hε
    exact ⟨d N, by dsimp [d]; positivity, hN N le_rfl⟩
  have exists_limit (f : L1 n 𝕜) :
      ∃ w : WeakL1 n 𝕜,
        (∀ h : L2 n 𝕜, f =ᵐ[volume] h → w.val =ᵐ[volume] T h) ∧
        ∀ a : ℕ → A n 𝕜, Tendsto (fun j => (a j).toL1) atTop (𝓝 f) →
          Tendsto (fun j => weakL1Quasinorm (fun x => T (a j).val x - w.val x))
            atTop (𝓝 0) := by
    obtain ⟨a, ha1, ha2⟩ := exists_approx f
    have hCauchy : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N,
        weakL1Quasinorm (fun x => T (a i).val x - T (a j).val x) ≤ ε := by
      intro ε hε
      obtain ⟨δ, hδ, hδε⟩ := small ε (pos_iff_ne_zero.2 hε)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ha1 δ hδ
      refine ⟨N, fun i hi j hj => (weak_sub_bound T C hweak (a i) (a j)).trans ?_⟩
      have hd : ‖(a i).toL1 - (a j).toL1‖ ≤ δ + δ := by
        rw [← dist_eq_norm]
        exact (dist_triangle _ f _).trans (add_le_add (hN i hi).le
          (by rw [dist_comm]; exact (hN j hj).le))
      exact (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hd) bot_le).trans hδε
    obtain ⟨σ, v, hσ, hv⟩ :=
      weak_cauchy_ae_subseq (fun j => (T (a j).val : Space n → 𝕜)) hCauchy
    have haσ := ha1.comp hσ.tendsto_atTop
    have hvm : AEStronglyMeasurable v volume :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun j => Lp.aestronglyMeasurable (T (a (σ j)).val)) hv
    have hvbound : weakL1Quasinorm v ≤ B ‖f‖ :=
      weak_le_of_ae_tendsto_of_bounds hv ((hB.tendsto ‖f‖).comp haσ.norm)
        (fun j => hweak (a (σ j)))
    let w := AEEqFun.mk v hvm
    have hwe : w =ᵐ[volume] v := AEEqFun.coeFn_mk v hvm
    have hwfin : weakL1Quasinorm w < ∞ := by
      rw [weak_ae_congr hwe]
      exact hvbound.trans_lt (by dsimp [B]; finiteness)
    refine ⟨⟨w, hwfin⟩, ?_, ?_⟩
    · intro h he
      have hTlim : Tendsto (fun j => T (a (σ j)).val) atTop (𝓝 (T h)) :=
        ((T.mkContinuous (C : ℝ) hstrong).continuous.tendsto h).comp
          ((ha2 h he).comp hσ.tendsto_atTop)
      obtain ⟨τ, hτ, hτlim⟩ :=
        (tendstoInMeasure_of_tendsto_Lp hTlim).exists_seq_tendsto_ae
      filter_upwards [hwe, hv, hτlim] with x hx hvx hτx
      exact hx.trans (tendsto_nhds_unique (hvx.comp hτ.tendsto_atTop) hτx)
    · intro b hb
      have hdiff (d : A n 𝕜) :
          weakL1Quasinorm (fun x => T d.val x - w x) ≤ B ‖d.toL1 - f‖ := by
        have hsub : (fun x => T d.val x - w x) =ᵐ[volume] (fun x => T d.val x - v x) := by
          filter_upwards [hwe] with x hx
          rw [hx]
        rw [weak_ae_congr hsub]
        refine weak_le_of_ae_tendsto_of_bounds ?_
          ((hB.tendsto ‖d.toL1 - f‖).comp (tendsto_const_nhds.sub haσ).norm)
          (fun j => weak_sub_bound T C hweak d (a (σ j)))
        filter_upwards [hv] with x hx
        exact tendsto_const_nhds.sub hx
      have hbB : Tendsto (fun j => B ‖(b j).toL1 - f‖) atTop (𝓝 0) := by
        simpa only [hB0, Function.comp_def] using
          (hB.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.1 hb)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbB
        (fun _ => bot_le) (fun j => hdiff (b j))
  choose T₁ hT₁ using exists_limit
  exact ⟨T₁, fun f => (hT₁ f).1, fun f => (hT₁ f).2⟩
