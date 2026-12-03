import OMAStatements.S_mo_321160

/- Crux. For every continuous complex-linear functional u on RapidSequences,
let e_j be the rapid sequence with value 1 at j and 0 elsewhere. As N tends
to infinity, the continuous functionals a ↦ ∑_{j<N} u(e_j) * a_j converge
to u in the strong dual topology, i.e. uniformly on every von Neumann
bounded subset of RapidSequences. -/

open OMA.S_mo_321160
open Set Filter Bornology
open scoped Topology UniformConvergence Pointwise BigOperators

noncomputable section

private def unitSeq (j : ℕ) : RapidSequences :=
  ⟨fun n => if n = j then 1 else 0, by
    intro k
    refine ⟨‖sequenceWeight k j‖, fun n => ?_⟩
    by_cases h : n = j
    · subst n
      simp
    · simp [h]⟩

private def weighted (k : ℕ) (a : RapidSequences) : ℕ →ᵤ ℂ :=
  UniformFun.ofFun (fun n => sequenceWeight k n * a.val n)

private theorem continuous_weighted (k : ℕ) : Continuous (weighted k) := by
  apply continuous_iInf_dom (i := k)
  exact continuous_induced_dom

private def coord (j : ℕ) : StrongDual ℂ RapidSequences where
  toFun a := a.val j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    simpa [weighted, sequenceWeight, Function.comp_def] using
      (UniformFun.uniformContinuous_eval ℂ j).continuous.comp (continuous_weighted 0)

private def tailSeq (N : ℕ) (a : RapidSequences) : RapidSequences :=
  ⟨fun n => if n < N then 0 else a.val n, by
    intro k
    obtain ⟨C, hC⟩ := a.property k
    refine ⟨C, fun n => ?_⟩
    have hC₀ := (norm_nonneg _).trans (hC 0)
    by_cases h : n < N
    · simpa [h] using hC₀
    · simpa [h] using hC n⟩

private theorem weighted_bound {S : Set RapidSequences}
    (hS : IsVonNBounded ℂ S) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ S, ∀ n, ‖sequenceWeight k n * a.val n‖ ≤ C := by
  let V : Set (ℕ →ᵤ ℂ) := {a | ∀ n, ‖UniformFun.toFun a n‖ < 1}
  have hV : V ∈ 𝓝 (weighted k 0) := by
    have h : ∀ᶠ v in 𝓝 (weighted k 0), ∀ n,
        dist (UniformFun.toFun (weighted k 0) n) (UniformFun.toFun v n) < 1 :=
      (Metric.tendstoUniformly_iff.mp (UniformFun.tendsto_iff_tendstoUniformly.mp
        (tendsto_id : Tendsto id (𝓝 (weighted k 0)) (𝓝 (weighted k 0))))) 1 zero_lt_one
    change ∀ᶠ v in 𝓝 (weighted k 0), ∀ n, ‖UniformFun.toFun v n‖ < 1
    simpa [weighted, dist_zero_left] using h
  obtain ⟨c, hc⟩ := (hS ((continuous_weighted k).continuousAt.preimage_mem_nhds hV)).eventually.exists
  refine ⟨‖c‖, norm_nonneg _, fun a ha n => ?_⟩
  obtain ⟨b, hb, rfl⟩ := Set.mem_smul_set.mp (hc ha)
  have hb' : ‖sequenceWeight k n * b.val n‖ < 1 := hb n
  change ‖sequenceWeight k n * (c * b.val n)‖ ≤ ‖c‖
  rw [mul_left_comm, norm_mul]
  simpa using mul_le_mul_of_nonneg_left hb'.le (norm_nonneg c)

private theorem tails_tendsto {S : Set RapidSequences} (hS : IsVonNBounded ℂ S) :
    Tendsto (fun p : ℕ × RapidSequences => tailSeq p.1 p.2)
      (atTop ×ˢ 𝓟 S) (𝓝 0) := by
  change Tendsto _ _ (@nhds _ (⨅ k : ℕ, TopologicalSpace.induced (weighted k) _) 0)
  simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]
  intro k
  rw [UniformFun.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨C, hC₀, hC⟩ := weighted_bound hS (k + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ε)
  rw [eventually_prod_principal_iff]
  filter_upwards [eventually_ge_atTop N] with m hm a ha n
  change dist (sequenceWeight k n * (0 : RapidSequences).val n)
    (sequenceWeight k n * (tailSeq m a).val n) < ε
  change dist (sequenceWeight k n * 0)
    (sequenceWeight k n * (if n < m then 0 else a.val n)) < ε
  simp only [mul_zero, dist_zero_left]
  split_ifs with hn
  · simpa using hε
  · have hnm : m ≤ n := Nat.le_of_not_gt hn
    have hc : C < ε * (1 + (n : ℝ)) := by
      have hN' := (div_lt_iff₀ hε).mp hN
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hm.trans hnm
      nlinarith [mul_le_mul_of_nonneg_right hn' hε.le]
    have hb := hC a ha n
    rw [sequenceWeight, pow_succ, mul_right_comm, ← sequenceWeight, norm_mul] at hb
    have hnorm : ‖(1 : ℂ) + (n : ℂ)‖ = 1 + (n : ℝ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hnorm] at hb
    by_contra! h
    have := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + (n : ℝ) by positivity)
    linarith

private def dualTrunc (u : StrongDual ℂ RapidSequences) (N : ℕ) :
    StrongDual ℂ RapidSequences :=
  ∑ j ∈ Finset.range N, u (unitSeq j) • coord j

private def truncCoeffs (u : StrongDual ℂ RapidSequences) (N : ℕ) : RapidSequences :=
  ∑ j ∈ Finset.range N, u (unitSeq j) • unitSeq j

private theorem truncCoeffs_val (u : StrongDual ℂ RapidSequences) (N n : ℕ) :
    (truncCoeffs u N).val n = if n < N then u (unitSeq n) else 0 := by
  simp [truncCoeffs, unitSeq, Finset.mem_range]

private theorem dualTrunc_pairing (u : StrongDual ℂ RapidSequences) (N : ℕ)
    (a : RapidSequences) : dualTrunc u N a = ∑' n, (truncCoeffs u N).val n * a.val n := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · simp [dualTrunc, coord, truncCoeffs_val]
    exact Finset.sum_congr rfl fun n hn => by simp [Finset.mem_range.mp hn]
  · intro n hn
    simp [truncCoeffs_val, Finset.mem_range] at hn ⊢
    simp [hn]

private theorem sub_dualTrunc_apply (u : StrongDual ℂ RapidSequences) (N : ℕ)
    (a : RapidSequences) : (u - dualTrunc u N) a = u (tailSeq N a) := by
  have h : a - tailSeq N a = ∑ j ∈ Finset.range N, a.val j • unitSeq j := by
    apply Subtype.ext
    funext n
    by_cases hn : n < N <;>
      simp [tailSeq, unitSeq, hn, Finset.mem_range]
  have h' := congrArg u h
  have h'' : u a - u (tailSeq N a) = dualTrunc u N a := by
    simpa [dualTrunc, coord, mul_comm] using h'
  exact sub_eq_iff_eq_add.mpr (sub_eq_iff_eq_add.mp h'' |>.trans (add_comm _ _))

private theorem dualTrunc_tendsto (u : StrongDual ℂ RapidSequences) :
    Tendsto (dualTrunc u) atTop (𝓝 u) := by
  apply (UniformConvergenceCLM.tendsto_iff_tendstoUniformlyOn
    (RingHom.id ℂ) ℂ {S | IsVonNBounded ℂ (E := RapidSequences) S}).2
  intro S hS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht := (u.continuous.continuousAt (x := 0)).tendsto.comp (tails_tendsto hS)
  have hu : Metric.ball (u 0) ε ∈ 𝓝 (u 0) := Metric.ball_mem_nhds _ hε
  have he : ∀ᶠ p : ℕ × RapidSequences in atTop ×ˢ 𝓟 S,
      u (tailSeq p.1 p.2) ∈ Metric.ball (u 0) ε := ht.eventually hu
  rw [eventually_prod_principal_iff] at he
  filter_upwards [he] with N hN a ha
  change dist (u a) (dualTrunc u N a) < ε
  rw [dist_eq_norm]
  change ‖(u - dualTrunc u N) a‖ < ε
  rw [sub_dualTrunc_apply]
  simpa only [Metric.mem_ball, map_zero, dist_zero_right] using hN a ha

open MeasureTheory
open scoped ContDiff Manifold

private abbrev Line := Model 1

universe u

private abbrev LiftedLine := ULift.{u} Line

private def lineChart : OpenPartialHomeomorph LiftedLine Line :=
  Homeomorph.ulift.toOpenPartialHomeomorph

local instance : ChartedSpace Line LiftedLine :=
  lineChart.singletonChartedSpace rfl

local instance : IsManifold (𝓘(ℝ, Line)) ∞ LiftedLine :=
  lineChart.isManifold_singleton rfl

local instance : ConnectedSpace LiftedLine :=
  Homeomorph.ulift.connectedSpace_iff.mpr inferInstance

private theorem contMDiff_lifted_iff {f : LiftedLine.{u} → ℂ} :
    ContMDiff 𝓘(ℝ, Line) 𝓘(ℝ, ℂ) ∞ f ↔ ContDiff ℝ ∞ (fun x : Line => f (ULift.up x)) := by
  rw [contMDiff_iff]
  have h₁ (x : LiftedLine.{u}) : (extChartAt (𝓘(ℝ, Line)) x).target = univ := by
    change (lineChart.extend (𝓘(ℝ, Line))).target = univ
    rw [OpenPartialHomeomorph.extend_target']
    change id '' (univ : Set Line) = univ
    exact image_id _
  have h₂ (y : ℂ) : (extChartAt (𝓘(ℝ, ℂ)) y).source = univ := by
    simp [chartAt_self_eq]
  simp only [h₁, h₂, preimage_univ, inter_univ, contDiffOn_univ]
  change (Continuous f ∧ ∀ (_ : LiftedLine.{u}) (_ : ℂ), ContDiff ℝ ∞
    (fun x : Line => f (ULift.up x))) ↔ _
  constructor
  · exact fun h => h.2 ⟨0⟩ 0
  · intro h
    exact ⟨h.continuous.comp continuous_uliftDown, fun _ _ => h⟩

private def compactSets : Set (Set Line) := {L | IsCompact L}

private def jet (k : ℕ) (f : SmoothFunctions 1 LiftedLine) :
    Line →ᵤ[compactSets] ContinuousMultilinearMap ℝ (fun _ : Fin k => Line) ℂ :=
  UniformOnFun.ofFun compactSets (iteratedFDeriv ℝ k fun z : Line => f.val (ULift.up z))

private theorem smoothTopology :
    (inferInstance : TopologicalSpace (SmoothFunctions 1 LiftedLine)) =
      ⨅ k, TopologicalSpace.induced (jet k) inferInstance := by
  change (⨅ _ : LiftedLine, ⨅ k : ℕ,
    TopologicalSpace.induced (fun f : SmoothFunctions 1 LiftedLine =>
      UniformOnFun.ofFun {L : Set Line | IsCompact L ∧ L ⊆ univ}
        (iteratedFDeriv ℝ k (fun z : Line => f.val (ULift.up z)))) inferInstance) = _
  have hsets : {L : Set Line | IsCompact L ∧ L ⊆ univ} = compactSets := by
    ext L
    simp [compactSets]
  rw [hsets]
  change (⨅ _ : LiftedLine, ⨅ k, TopologicalSpace.induced (jet k) inferInstance) = _
  exact iInf_const

private def pointEval (x : Line) : StrongDual ℂ (SmoothFunctions 1 LiftedLine) where
  toFun f := f.val (ULift.up x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    have hj : Continuous (jet 0) := by
      change @Continuous _ _ (inferInstance : TopologicalSpace (SmoothFunctions 1 LiftedLine)) _ _
      rw [smoothTopology]
      exact continuous_iInf_dom (i := 0) continuous_induced_dom
    have hx : ({x} : Set Line) ∈ compactSets := isCompact_singleton
    have he := (UniformOnFun.uniformContinuous_eval_of_mem
      (𝔖 := compactSets) (β := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Line) ℂ)
      (Set.mem_singleton x) hx).continuous.comp hj
    have hm : Continuous (fun m : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Line) ℂ =>
        m (fun _ => 0)) := continuous_eval_const _
    simpa [jet, Function.comp_def, iteratedFDeriv_zero_apply] using hm.comp he

private theorem smooth_singleton_bounded (f : SmoothFunctions 1 LiftedLine) :
    IsVonNBounded ℂ ({f} : Set (SmoothFunctions 1 LiftedLine)) := by
  have h : Tendsto (fun c : ℂ => c • f) (𝓝 0) (𝓝 0) := by
    change Tendsto _ _ (@nhds _ (inferInstance : TopologicalSpace (SmoothFunctions 1 LiftedLine)) 0)
    rw [smoothTopology]
    simp only [nhds_iInf, nhds_induced, tendsto_iInf, tendsto_comap_iff]
    intro k
    rw [UniformOnFun.tendsto_iff_tendstoUniformlyOn]
    intro L hL
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hL' : IsCompact L := hL
    let F : Line → ℂ := fun z => f.val (ULift.up z)
    have hf : ContDiff ℝ ∞ F := contMDiff_lifted_iff.mp f.property
    have hk : (k : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    obtain ⟨C, hC⟩ := (hL'.bddAbove_image
      ((hf.continuous_iteratedFDeriv hk).norm.continuousOn))
    have hpos : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hpos)] with c hc x hx
    change dist (iteratedFDeriv ℝ k (0 : Line → ℂ) x)
      (iteratedFDeriv ℝ k (c • F) x) < ε
    rw [iteratedFDeriv_const_smul_apply ((hf.of_le hk).contDiffAt)]
    simp only [iteratedFDeriv_zero, Pi.zero_apply, dist_zero_left, norm_smul]
    have hc' : ‖c‖ < ε / max C 1 := by simpa [Metric.mem_ball, dist_zero_right] using hc
    calc
      ‖c‖ * ‖iteratedFDeriv ℝ k F x‖ ≤ ‖c‖ * max C 1 :=
        mul_le_mul_of_nonneg_left ((hC (Set.mem_image_of_mem _ hx)).trans (le_max_left _ _))
          (norm_nonneg _)
      _ < ε := (lt_div_iff₀ hpos).mp hc'
  intro V hV
  rw [absorbs_iff_eventually_nhds_zero (mem_of_mem_nhds hV)]
  simp only [mapsTo_singleton]
  exact h.eventually hV

private theorem continuous_dual_eval (f : SmoothFunctions 1 LiftedLine) :
    Continuous (fun u : StrongDual ℂ (SmoothFunctions 1 LiftedLine) => u f) := by
  let S : Set (Set (SmoothFunctions 1 LiftedLine)) := {s | IsVonNBounded ℂ s}
  have h₁ : ({f} : Set (SmoothFunctions 1 LiftedLine)) ∈ S := smooth_singleton_bounded f
  exact (UniformOnFun.uniformContinuous_eval_of_mem (𝔖 := S)
    (β := ℂ) (Set.mem_singleton f) h₁).continuous.comp
    ContinuousLinearMap.isUniformEmbedding_toUniformOnFun.uniformContinuous.continuous

private def liftedVolume : Measure LiftedLine :=
  Measure.map ULift.up (volume : Measure Line)

private theorem lineVolume : OrientedSmoothVolume (d := 1) liftedVolume := by
  let e : OpenPartialHomeomorph LiftedLine Line := lineChart
  refine ⟨{e}, ?_, ?_, ?_, ?_⟩
  · intro e' he'
    obtain rfl : e' = e := he'
    exact IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Line)) (n := ∞) (⟨0⟩ : LiftedLine)
  · intro x
    exact ⟨e, rfl, Set.mem_univ x⟩
  · intro e₁ h₁ e₂ h₂ x hx
    obtain rfl : e₁ = e := h₁
    obtain rfl : e₂ = e := h₂
    change 0 < LinearMap.det (fderiv ℝ (fun z : Line => z) x.down).toLinearMap
    rw [fderiv_fun_id]
    simp
  · intro e' he'
    obtain rfl : e' = e := he'
    refine ⟨fun _ => 1, contDiffOn_const, fun _ _ => zero_lt_one, ?_⟩
    change Measure.map ULift.down (liftedVolume.restrict univ) =
      (volume.restrict univ).withDensity (fun _ => ENNReal.ofReal 1)
    rw [Measure.restrict_univ, Measure.restrict_univ]
    change Measure.map MeasurableEquiv.ulift (Measure.map MeasurableEquiv.ulift.symm volume) = _
    rw [MeasurableEquiv.map_map_symm]
    simp

private def ballCenter : Line := PiLp.single 2 (0 : Fin 1) (3 : ℝ)

private def exampleK : Set Line := Metric.closedBall ballCenter 1 ∪ {0}

private def liftedK : Set LiftedLine := ULift.down ⁻¹' exampleK

private theorem ballCenter_norm : ‖ballCenter‖ = 3 := by
  change ‖PiLp.single 2 (β := fun _ : Fin 1 => ℝ) 0 3‖ = 3
  rw [PiLp.norm_single]
  norm_num

private theorem liftedK_compact : IsCompact liftedK :=
  Homeomorph.ulift.isCompact_preimage.mpr
    ((isCompact_closedBall ballCenter 1).union isCompact_singleton)

private theorem liftedK_interior : (interior liftedK).Nonempty := by
  change (interior (Homeomorph.ulift ⁻¹' exampleK)).Nonempty
  rw [← Homeomorph.preimage_interior]
  refine ⟨⟨ballCenter⟩, ?_⟩
  change ballCenter ∈ interior exampleK
  have hb : Metric.ball ballCenter 1 ⊆ exampleK :=
    Metric.ball_subset_closedBall.trans Set.subset_union_left
  exact (Metric.isOpen_ball.subset_interior_iff.mpr hb) (Metric.mem_ball_self zero_lt_one)

private theorem small_of_mem_exampleK {x : Line}
    (hx : x ∈ exampleK) (hn : ‖x‖ ≤ 1) : x = 0 := by
  rcases hx with hx | hx
  · have hdist : dist x ballCenter ≤ 1 := hx
    have hc' : ‖ballCenter‖ ≤ ‖ballCenter - x‖ + ‖x‖ := by
      simpa only [sub_add_cancel] using (norm_add_le (ballCenter - x) x)
    rw [← dist_eq_norm, dist_comm ballCenter x, ballCenter_norm] at hc'
    linarith
  · exact hx

private def separatingBump : ContDiffBump (0 : Line) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def separatingTest : SmoothFunctions 1 LiftedLine :=
  ⟨fun x => (separatingBump x.down : ℂ),
    contMDiff_lifted_iff.mpr (Complex.ofRealCLM.contDiff.comp separatingBump.contDiff)⟩

private theorem separatingTest_zero {x : LiftedLine} (hx : 1 < ‖x.down‖) :
    separatingTest.val x = 0 := by
  have h : x.down ∉ Function.support separatingBump := by
    rw [separatingBump.support_eq]
    simpa [separatingBump, Metric.mem_ball, dist_zero_right] using (not_lt_of_ge hx.le)
  simp [separatingTest, Function.notMem_support.mp h]

private theorem separatingBump_at_zero : (separatingBump (0 : Line) : ℂ) = 1 := by
  have h : separatingBump (0 : Line) = 1 :=
    separatingBump.one_of_mem_closedBall (Metric.mem_closedBall_self separatingBump.rIn_pos.le)
  simp [h]

private def pointMass : supportedDistributions (d := 1) liftedK :=
  ⟨pointEval 0, by
    intro g hg
    change g.val (ULift.up 0) = 0
    by_contra h
    exact hg (subset_closure h) (Or.inr rfl)⟩

private theorem example_integral_zero (f : testFunctions (d := 1) liftedK) :
    (∫ x, f.val.val x * separatingTest.val x ∂liftedVolume) = 0 := by
  let F : Line → ℂ := fun z => f.val.val (ULift.up z)
  have hf : Continuous F := (contMDiff_lifted_iff.mp f.val.property).continuous
  have hz : F 0 = 0 := by
    have he : EqOn F (fun _ => 0) (Metric.ball 0 1 ∩ ({0} : Set Line)ᶜ) := by
      intro x hx
      apply f.property
      intro hxK
      have hn : ‖x‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hx.1 : ‖x‖ < 1).le
      exact hx.2 (small_of_mem_exampleK (show x ∈ exampleK from hxK) hn)
    apply he.closure hf continuous_const
    exact mem_closure_iff_nhdsWithin_neBot.mpr
      (by
        rw [inter_comm, ← nhdsWithin_restrict' ({0}ᶜ : Set Line)
          (Metric.ball_mem_nhds (0 : Line) (zero_lt_one : (0 : ℝ) < 1))]
        infer_instance)
  have hprod : (fun x => f.val.val x * separatingTest.val x) = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ liftedK
    · by_cases hn : ‖x.down‖ ≤ 1
      · have hx₀ : x = ULift.up 0 := ULift.ext x _ (small_of_mem_exampleK hx hn)
        rw [hx₀]
        change F 0 * _ = _
        rw [hz, zero_mul]
      · rw [separatingTest_zero (lt_of_not_ge hn), mul_zero]
    · rw [f.property x hx, zero_mul]
  rw [hprod, integral_zero]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321160.main) := by
  intro h
  obtain ⟨Φ, Ψ, hpair⟩ := h 1 Nat.zero_lt_one LiftedLine liftedVolume lineVolume liftedK
    liftedK_compact liftedK_interior
  let eval : StrongDual ℂ RapidSequences → ℂ := fun v => (Ψ.symm v).val separatingTest
  have heval : Continuous eval :=
    (continuous_dual_eval separatingTest).comp (continuous_subtype_val.comp Ψ.symm.continuous)
  let v := Ψ pointMass
  have hzero (N : ℕ) : eval (dualTrunc v N) = 0 := by
    let f := Φ.symm (truncCoeffs v N)
    obtain ⟨u, hu, hp⟩ := hpair f
    have huv : Ψ u = dualTrunc v N := by
      ext a
      rw [hp, dualTrunc_pairing]
      change (∑' n, (Φ (Φ.symm (truncCoeffs v N))).val n * a.val n) =
        ∑' n, (truncCoeffs v N).val n * a.val n
      rw [Φ.apply_symm_apply]
    change (Ψ.symm (dualTrunc v N)).val separatingTest = 0
    rw [← huv, Ψ.symm_apply_apply, hu, example_integral_zero]
  have hlim : Tendsto (eval ∘ dualTrunc v) atTop (𝓝 (eval v)) :=
    heval.continuousAt.tendsto.comp (dualTrunc_tendsto v)
  have hlim₀ : Tendsto (eval ∘ dualTrunc v) atTop (𝓝 0) := by
    have hh : eval ∘ dualTrunc v = fun _ => 0 := funext hzero
    rw [hh]
    exact tendsto_const_nhds
  have hone : eval v = 1 := by
    change (Ψ.symm (Ψ pointMass)).val separatingTest = 1
    rw [Ψ.symm_apply_apply]
    exact separatingBump_at_zero
  exact one_ne_zero (hone.symm.trans (tendsto_nhds_unique hlim hlim₀))
