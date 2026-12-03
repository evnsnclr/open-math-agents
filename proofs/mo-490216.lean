import OMAStatements.S_mo_490216

/-
Crux
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ≥0 → Ω → Space 2) (U K : Set (Space 2)),
      IsStandardBrownian P B ∧ IsOpen U ∧ Bornology.IsBounded U ∧ 0 ∈ U ∧
      IsClosed K ∧ K ⊆ U ∧ (∀ z ∈ K, ∀ i : Fin 2, Irrational (z i)) ∧
      RegularBoundary P B (U \ K) ∧ NullMeasurableSet (firstHit B (U \ K) K) P ∧
      0 < P (firstHit B (U \ K) K)

The obstacle is the square of a translated fat Cantor set that avoids the rationals.
Each rational-mesh walk segment has a constant rational coordinate.
-/

open OMA.S_mo_490216 MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

private def firstHit {Ω : Type*} (B : ℝ≥0 → Ω → Space 2)
    (R K : Set (Space 2)) : Set Ω :=
  {ω | ∃ t : ℝ≥0, hittingAfter B Rᶜ 0 ω = (t : WithTop ℝ≥0) ∧ B t ω ∈ K}

/- Projective extension for the finite-dimensional Brownian laws. -/

private theorem compact_projective {ι E : Type*} [TopologicalSpace E] [CompactSpace E]
    [T2Space E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (P : ∀ I : Finset ι, Measure (I → E)) [∀ I, IsFiniteMeasure (P I)]
    [∀ I, (P I).InnerRegularCompactLTTop]
    (hp : IsProjectiveMeasureFamily (α := fun _ ↦ E) P) :
    ∃ μ : Measure (ι → E), IsProjectiveLimit (α := fun _ ↦ E) μ P := by
  classical
  let m := projectiveFamilyContent hp
  have hfin (s : Set (ι → E)) : m s ≠ ∞ :=
    projectiveFamilyContent_ne_top hp
  have hzero : ∀ ⦃s : ℕ → Set (ι → E)⦄
      (_ : ∀ n, s n ∈ measurableCylinders (fun _ ↦ E)),
      Antitone s → (⋂ n, s n) = ∅ → Tendsto (fun n ↦ m (s n)) atTop (𝓝 0) := by
    intro s hs hanti hempty
    apply ENNReal.tendsto_nhds_zero.mpr
    intro ε hε
    obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
    choose I S hSm hS using fun n ↦ (mem_measurableCylinders (s n)).mp (hs n)
    choose C hCsub hCcomp hCerr using fun n ↦
      (hSm n).exists_isCompact_sdiff_lt (measure_ne_top (P (I n)) (S n)) (hδ n).ne'
    let T (n : ℕ) := cylinder (α := fun _ ↦ E) (I n) (C n)
    have hTclosed (n) : IsClosed (T n) :=
      (hCcomp n).isClosed.preimage (Finset.continuous_restrict (I n))
    have hTmeas (n) : T n ∈ measurableCylinders (fun _ ↦ E) :=
      cylinder_mem_measurableCylinders _ _ (hCcomp n).isClosed.measurableSet
    have hTsub (n) : T n ⊆ s n := by
      rw [hS n]
      exact preimage_mono (hCsub n)
    have herr (n) : m (s n \ T n) < δ n := by
      rw [hS n]
      change m (cylinder (α := fun _ ↦ E) (I n) (S n \ C n)) < δ n
      rw [projectiveFamilyContent_cylinder hp (MeasurableSet.diff (hSm n) (hCcomp n).isClosed.measurableSet)]
      exact hCerr n
    have hTempty : (⋂ n, T n) = ∅ :=
      eq_empty_of_subset_empty (hempty ▸ iInter_mono hTsub)
    obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, ¬ (⋂ j ∈ J, T j).Nonempty := by
      by_contra! hc
      exact (CompactSpace.iInter_nonempty hTclosed hc).ne_empty hTempty
    let N := J.sup id
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcover : s n ⊆ ⋃ j ≤ n, s j \ T j := by
      intro x hx
      have hex : ∃ j ∈ J, x ∉ T j := by
        by_contra! ha
        exact hJ ⟨x, mem_iInter₂.mpr ha⟩
      obtain ⟨j, hj, hxt⟩ := hex
      have hjn : j ≤ n := (Finset.le_sup (f := id) hj).trans hn
      exact mem_iUnion₂.mpr ⟨j, hjn, hanti hjn hx, hxt⟩
    have hdiff (j) := sdiff_mem_measurableCylinders (hs j) (hTmeas j)
    have hub : (⋃ j ≤ n, s j \ T j) ∈ measurableCylinders (fun _ ↦ E) := by
      simp_rw [← Finset.mem_range_succ_iff]
      exact isSetRing_measurableCylinders.biUnion_mem _ (fun j _ ↦ hdiff j)
    calc
      m (s n) ≤ m (⋃ j ≤ n, s j \ T j) :=
        projectiveFamilyContent_mono hp (hs n) hub hcover
      _ ≤ ∑ j ∈ Finset.range (n + 1), m (s j \ T j) :=
        projectiveFamilyContent_iUnion_le hp hdiff n
      _ ≤ ∑ j ∈ Finset.range (n + 1), δ j :=
        Finset.sum_le_sum fun j _ ↦ (herr j).le
      _ ≤ ∑' j, δ j := ENNReal.sum_le_tsum _
      _ ≤ ε := hδsum.le
  have hadd := addContent_iUnion_eq_sum_of_tendsto_zero isSetRing_measurableCylinders
    m (fun s _ ↦ hfin s) hzero
  have hσ := isSigmaSubadditive_of_addContent_iUnion_eq_tsum
    isSetRing_measurableCylinders hadd
  have hgen : (inferInstance : MeasurableSpace (ι → E)) =
      MeasurableSpace.generateFrom (measurableCylinders (fun _ ↦ E)) :=
    generateFrom_measurableCylinders.symm
  refine ⟨m.measure isSetSemiring_measurableCylinders hgen.le hσ, fun I ↦ ?_⟩
  ext S hS
  rw [Measure.map_apply (Finset.measurable_restrict I) hS]
  change m.measure isSetSemiring_measurableCylinders hgen.le hσ (cylinder (α := fun _ ↦ E) I S) = P I S
  rw [m.measure_eq isSetSemiring_measurableCylinders hgen hσ
    (cylinder_mem_measurableCylinders I S hS)]
  exact projectiveFamilyContent_cylinder hp hS

private theorem real_projective {ι : Type*} (P : ∀ I : Finset ι, Measure (I → ℝ))
    [∀ I, IsProbabilityMeasure (P I)]
    (hp : IsProjectiveMeasureFamily (α := fun _ ↦ ℝ) P) :
    ∃ μ : Measure (ι → ℝ), IsProjectiveLimit (α := fun _ ↦ ℝ) μ P := by
  let Q (I : Finset ι) : Measure (I → EReal) := (P I).map fun f i ↦ (f i : EReal)
  have hm (I : Finset ι) : Measurable (fun (f : I → ℝ) i ↦ (f i : EReal)) :=
    measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i).coe_real_ereal
  haveI (I : Finset ι) : IsProbabilityMeasure (Q I) :=
    Measure.isProbabilityMeasure_map (hm I).aemeasurable
  have hq : IsProjectiveMeasureFamily (α := fun _ ↦ EReal) Q := by
    intro I J hJI
    change (P J).map _ = ((P I).map _).map _
    rw [Measure.map_map (Finset.measurable_restrict₂ (X := fun _ ↦ EReal) hJI) (hm I), hp I J hJI,
      Measure.map_map (hm J) (Finset.measurable_restrict₂ (X := fun _ ↦ ℝ) hJI)]
    rfl
  obtain ⟨ν, hν⟩ := compact_projective Q hq
  let G (f : ι → EReal) (i : ι) := (f i).toReal
  have hg : Measurable G :=
    measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i).ereal_toReal
  have hg' (I : Finset ι) : Measurable (fun (f : I → EReal) i ↦ (f i).toReal) :=
    measurable_pi_lambda _ fun i ↦ (measurable_pi_apply i).ereal_toReal
  refine ⟨ν.map G, fun I ↦ ?_⟩
  rw [Measure.map_map (Finset.measurable_restrict I) hg]
  have he :
      I.restrict ∘ G = (fun (f : I → EReal) i ↦ (f i).toReal) ∘ I.restrict := rfl
  rw [he, ← Measure.map_map (hg' I) (Finset.measurable_restrict I), hν I]
  change ((P I).map _).map _ = P I
  rw [Measure.map_map (hg' I) (hm I)]
  simp [Function.comp_def, Measure.map_id']

private theorem exists_preBrownian :
    ∃ P : Measure (ℝ≥0 → ℝ), IsProbabilityMeasure P ∧
      IsPreBrownianReal (fun t ω ↦ ω t) P := by
  obtain ⟨P, hp⟩ := real_projective BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  exact ⟨P, hp.isProbabilityMeasure, ⟨fun I ↦
    ⟨(Finset.measurable_restrict I).aemeasurable, hp I⟩⟩⟩

/- A translated fat Cantor set with a uniform lower bound on local length. -/

private noncomputable def len (n : ℕ) : ℝ := (1 / 2) ^ n + (1 / 4) ^ n

private theorem len_pos (n : ℕ) : 0 < len n := by unfold len; positivity

private theorem len_gap (n : ℕ) : len (n + 1) + len (n + 1) < len n := by
  have h : 0 < (1 / 4 : ℝ) ^ n := by positivity
  unfold len
  simp only [pow_succ]
  linarith

private theorem len_le (n : ℕ) : len n ≤ 2 * (1 / 2 : ℝ) ^ n := by
  unfold len
  have h : (1 / 4 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := by
    gcongr <;> norm_num
  linarith

private theorem len_tendsto : Tendsto len atTop (𝓝 0) := by
  rw [← add_zero (0 : ℝ)]
  exact
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : (1 / 2 : ℝ) < 1)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
      (by norm_num : (1 / 4 : ℝ) < 1))

private noncomputable def rightEnd (n : ℕ) (a : ℝ) : ℝ := a + len n - len (n + 1)

private noncomputable def stage (n : ℕ) (a : ℝ) : ℕ → Set ℝ
  | 0 => Icc a (a + len n)
  | m + 1 => stage (n + 1) a m ∪ stage (n + 1) (rightEnd n a) m

private theorem stage_subset (n m : ℕ) (a : ℝ) :
    stage n a m ⊆ Icc a (a + len n) := by
  induction m generalizing n a with
  | zero => exact Subset.rfl
  | succ m ih =>
    have hg := len_gap n
    have hp := len_pos (n + 1)
    refine union_subset ((ih _ _).trans (Icc_subset_Icc le_rfl (by linarith))) ?_
    apply (ih _ _).trans
    unfold rightEnd
    exact Icc_subset_Icc (by linarith) (by linarith)

private theorem stage_closed (n m : ℕ) (a : ℝ) : IsClosed (stage n a m) := by
  induction m generalizing n a with
  | zero => exact isClosed_Icc
  | succ m ih => exact (ih _ _).union (ih _ _)

private theorem stage_anti (n : ℕ) (a : ℝ) : Antitone (stage n a) := by
  apply antitone_nat_of_succ_le
  intro m
  induction m generalizing n a with
  | zero => exact stage_subset _ _ _
  | succ m ih => exact union_subset_union (ih _ _) (ih _ _)

private theorem stage_disjoint (n m k : ℕ) (a : ℝ) :
    Disjoint (stage (n + 1) a m) (stage (n + 1) (rightEnd n a) k) := by
  apply Disjoint.mono (stage_subset _ _ _) (stage_subset _ _ _)
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hl := hx.2
  have hr := hy.1
  unfold rightEnd at hr
  have hg := len_gap n
  linarith

private theorem stage_measure (n m : ℕ) (a : ℝ) :
    volume (stage n a m) = ENNReal.ofReal ((2 : ℝ) ^ m * len (n + m)) := by
  induction m generalizing n a with
  | zero => simp [stage, Real.volume_Icc]
  | succ m ih =>
    rw [stage, measure_union (stage_disjoint _ _ _ _) (stage_closed _ _ _).measurableSet,
      ih, ih, ← ENNReal.ofReal_add (mul_nonneg (by positivity) (len_pos _).le)
        (mul_nonneg (by positivity) (len_pos _).le)]
    congr 1
    rw [show n + (m + 1) = (n + 1) + m by omega, pow_succ]
    ring

private noncomputable def fat (n : ℕ) (a : ℝ) : Set ℝ := ⋂ m, stage n a m

private theorem fat_subset (n : ℕ) (a : ℝ) : fat n a ⊆ Icc a (a + len n) :=
  (iInter_subset (stage n a) 0)

private theorem fat_closed (n : ℕ) (a : ℝ) : IsClosed (fat n a) :=
  isClosed_iInter fun m ↦ stage_closed n m a

private theorem fat_measure (n : ℕ) (a : ℝ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ volume (fat n a) := by
  unfold fat
  rw [(stage_anti n a).measure_iInter (fun m ↦ (stage_closed n m a).measurableSet.nullMeasurableSet)
    ⟨0, by rw [stage_measure]; exact ENNReal.ofReal_ne_top⟩]
  refine le_iInf fun m ↦ ?_
  rw [stage_measure]
  apply ENNReal.ofReal_le_ofReal
  unfold len
  have h : (0 : ℝ) ≤ (1 / 4) ^ (n + m) := by positivity
  calc
    (1 / 2 : ℝ) ^ n = 2 ^ m * (1 / 2 : ℝ) ^ (n + m) := by
      rw [pow_add, mul_left_comm, ← mul_pow]
      norm_num
    _ ≤ _ := by gcongr; linarith

private theorem fat_split (n : ℕ) (a : ℝ) :
    fat n a = fat (n + 1) a ∪ fat (n + 1) (rightEnd n a) := by
  ext x
  constructor
  · intro hx
    have hmem (m : ℕ) :
        x ∈ stage (n + 1) a m ∪ stage (n + 1) (rightEnd n a) m :=
      mem_iInter.mp hx (m + 1)
    rcases hmem 0 with h | h
    · exact Or.inl (mem_iInter.mpr fun m ↦ (hmem m).resolve_right
        (fun h' ↦ Set.disjoint_left.mp (stage_disjoint _ _ _ _) h h'))
    · exact Or.inr (mem_iInter.mpr fun m ↦ (hmem m).resolve_left
        (fun h' ↦ Set.disjoint_left.mp (stage_disjoint _ _ _ _) h' h))
  · intro hx
    apply mem_iInter.mpr
    intro m
    cases m with
    | zero =>
      apply stage_anti n a (Nat.zero_le 1)
      rcases hx with hx | hx
      · exact Or.inl (mem_iInter.mp hx 0)
      · exact Or.inr (mem_iInter.mp hx 0)
    | succ m =>
      rcases hx with hx | hx
      · exact Or.inl (mem_iInter.mp hx m)
      · exact Or.inr (mem_iInter.mp hx m)

private theorem fat_branch (n m : ℕ) (a x : ℝ) (hx : x ∈ fat n a) :
    ∃ b, x ∈ fat (n + m) b ∧ fat (n + m) b ⊆ fat n a := by
  induction m generalizing n a with
  | zero => exact ⟨a, hx, Subset.rfl⟩
  | succ m ih =>
    rw [fat_split] at hx ⊢
    rw [show n + (m + 1) = (n + 1) + m by omega]
    rcases hx with hx | hx
    · obtain ⟨b, hb, hs⟩ := ih (n + 1) a hx
      exact ⟨b, hb, hs.trans subset_union_left⟩
    · obtain ⟨b, hb, hs⟩ := ih (n + 1) (rightEnd n a) hx
      exact ⟨b, hb, hs.trans subset_union_right⟩

private theorem fat_local_measure {x : ℝ} (hx : x ∈ fat 0 0) (n : ℕ) :
    ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤
      volume (fat 0 0 ∩ Icc (x - len n) (x + len n)) := by
  obtain ⟨a, ha, hs⟩ := fat_branch 0 n 0 x hx
  simp only [zero_add] at ha hs
  have hxa := fat_subset _ _ ha
  refine (fat_measure n a).trans (measure_mono fun y hy ↦ ⟨hs hy, ?_⟩)
  have hya := fat_subset _ _ hy
  exact ⟨by linarith [hxa.2, hya.1], by linarith [hxa.1, hya.2]⟩

private theorem connected_stage (n m : ℕ) (a : ℝ) {J : Set ℝ}
    (hc : OrdConnected J) (hJ : J ⊆ stage n a m) :
    ∃ b, J ⊆ Icc b (b + len (n + m)) := by
  induction m generalizing n a with
  | zero => exact ⟨a, hJ⟩
  | succ m ih =>
    rw [show n + (m + 1) = (n + 1) + m by omega]
    by_cases hleft : ∃ x ∈ J, x ∈ stage (n + 1) a m
    · obtain ⟨x, hxJ, hx⟩ := hleft
      refine ih _ _ fun y hyJ ↦ (hJ hyJ).resolve_right fun hy ↦ ?_
      have hgap := len_gap n
      have hxl := (stage_subset _ _ _ hx).2
      have hyr := (stage_subset _ _ _ hy).1
      unfold rightEnd at hyr
      let z := (a + len n / 2)
      have hzJ : z ∈ J := hc.out hxJ hyJ ⟨by dsimp [z]; linarith, by dsimp [z]; linarith⟩
      rcases hJ hzJ with hz | hz
      · have hz' := (stage_subset _ _ _ hz).2
        dsimp [z] at hz'
        linarith
      · have hz' := (stage_subset _ _ _ hz).1
        dsimp [z, rightEnd] at hz'
        linarith
    · exact ih _ _ fun y hy ↦ (hJ hy).resolve_left fun hy' ↦ hleft ⟨y, hy, hy'⟩

private theorem fat_emptyInterior : interior (fat 0 0) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨m, hm⟩ := (len_tendsto.eventually (gt_mem_nhds hε)).exists
  have hJ : Icc (x - ε / 2) (x + ε / 2) ⊆ stage 0 0 m := by
    intro y hy
    have hy' : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact mem_iInter.mp (interior_subset (he hy')) m
  obtain ⟨b, hb⟩ := connected_stage _ _ _ ordConnected_Icc hJ
  have h1 := (hb ⟨le_rfl, by linarith⟩).1
  have h2 := (hb ⟨by linarith, le_rfl⟩).2
  simp only [zero_add] at h2
  linarith

private theorem irrational_translate :
    ∃ c : ℝ, ∀ x, x + c ∈ fat 0 0 → Irrational x := by
  let V (q : ℚ) : Set ℝ := (fun c : ℝ ↦ (q : ℝ) + c) ⁻¹' (fat 0 0)ᶜ
  have hopen (q : ℚ) : IsOpen (V q) :=
    (fat_closed 0 0).isOpen_compl.preimage (continuous_const.add continuous_id)
  have hdense (q : ℚ) : Dense (V q) := by
    have hd := interior_eq_empty_iff_dense_compl.mp fat_emptyInterior
    exact (Homeomorph.addLeft (q : ℝ)).isOpenQuotientMap.dense_preimage_iff.mpr hd
  obtain ⟨c, hc⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  refine ⟨c, fun x hx h ↦ ?_⟩
  obtain ⟨q, rfl⟩ := h
  exact (mem_iInter.mp hc q) hx

private theorem fat_irrational :
    ∃ C : Set ℝ, IsCompact C ∧ (∀ x ∈ C, Irrational x) ∧
      1 ≤ volume C ∧
      ∀ x ∈ C, ∀ n : ℕ,
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ volume (C ∩ Icc (x - len n) (x + len n)) := by
  obtain ⟨c, hc⟩ := irrational_translate
  let F := fun x : ℝ ↦ x + c
  let C := F ⁻¹' fat 0 0
  have hpres : MeasurePreserving F volume volume := measurePreserving_add_right volume c
  have hclosed := (fat_closed 0 0).preimage (show Continuous F by fun_prop)
  have hcompact : IsCompact C := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -c) (b := len 0 - c)) hclosed
    intro x hx
    have h := fat_subset 0 0 hx
    change 0 ≤ x + c ∧ x + c ≤ 0 + len 0 at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  refine ⟨C, hcompact, fun x hx ↦ hc x hx, ?_, ?_⟩
  · rw [show C = F ⁻¹' fat 0 0 from rfl, hpres.measure_preimage (fat_closed 0 0).nullMeasurableSet]
    simpa using fat_measure 0 0
  · intro x hx n
    have he : C ∩ Icc (x - len n) (x + len n) =
        F ⁻¹' (fat 0 0 ∩ Icc (F x - len n) (F x + len n)) := by
      ext y
      simp [C, F, mem_Icc]
      intro h
      constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [he, hpres.measure_preimage ((fat_closed 0 0).inter isClosed_Icc).nullMeasurableSet]
    exact fat_local_measure hx n



/- Almost-sure continuity from dyadic increment estimates. -/

private noncomputable def grid (n k : ℕ) : ℝ≥0 := k / 2 ^ n
private noncomputable def index (n : ℕ) (t : ℝ≥0) : ℕ := ⌊t * 2 ^ n⌋₊
private noncomputable def rounded (n : ℕ) (t : ℝ≥0) : ℝ≥0 := grid n (index n t)

private theorem rounded_le (n : ℕ) (t : ℝ≥0) : rounded n t ≤ t :=
  (div_le_iff₀ (by positivity)).2 <| Nat.floor_le (by positivity)

private theorem rounded_gap (n : ℕ) (t : ℝ≥0) : t < rounded n t + grid n 1 := by
  rw [rounded, grid, grid, ← add_div, lt_div_iff₀ (by positivity)]
  simpa only [index, Nat.cast_one] using Nat.lt_floor_add_one (t * 2 ^ n)

private theorem index_bound (n N : ℕ) {t : ℝ≥0} (ht : t ≤ N) :
    index n t ≤ N * 2 ^ n := by
  change ⌊t * 2 ^ n⌋₊ ≤ _
  apply Nat.floor_le_of_le
  push_cast
  gcongr

private theorem index_succ (n : ℕ) (t : ℝ≥0) :
    index (n + 1) t = 2 * index n t ∨ index (n + 1) t = 2 * index n t + 1 := by
  have h1 : (index n t : ℝ≥0) ≤ t * 2 ^ n := Nat.floor_le (by positivity)
  have h2 : t * 2 ^ n < (index n t : ℝ≥0) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * index n t ≤ index (n + 1) t := by
    change 2 * index n t ≤ ⌊t * 2 ^ (n + 1)⌋₊
    rw [Nat.le_floor_iff (show 0 ≤ t * 2 ^ (n + 1) by positivity)]
    push_cast
    rw [pow_succ]
    nlinarith
  have hhi : index (n + 1) t < 2 * index n t + 2 := by
    change ⌊t * 2 ^ (n + 1)⌋₊ < 2 * index n t + 2
    rw [Nat.floor_lt (show 0 ≤ t * 2 ^ (n + 1) by positivity)]
    push_cast
    rw [pow_succ]
    nlinarith
  omega

private theorem grid_two_mul (n k : ℕ) : grid (n + 1) (2 * k) = grid n k := by
  unfold grid
  push_cast
  rw [pow_succ]
  ring

private theorem grid_succ (n k : ℕ) : grid n (k + 1) = grid n k + grid n 1 := by
  simp only [grid, Nat.cast_add, Nat.cast_one, add_div]

private theorem step_bound {X : ℝ≥0 → ℝ} {N n : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k ≤ N * 2 ^ (n + 1), dist (X (grid (n + 1) (k + 1))) (X (grid (n + 1) k)) ≤ b)
    {t : ℝ≥0} (ht : t ≤ N) :
    dist (X (rounded (n + 1) t)) (X (rounded n t)) ≤ b := by
  have hk := index_bound n N ht
  have hh : 2 * index n t ≤ N * 2 ^ (n + 1) := by
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm (N * 2 ^ n)]
    omega
  rcases index_succ n t with he | he
  · rw [rounded, he, grid_two_mul, ← rounded, dist_self]
    exact hb
  · rw [rounded, he, rounded, ← grid_two_mul n (index n t)]
    exact h _ hh

private theorem grid_near {n : ℕ} {s t : ℝ≥0} (hst : s ≤ t) (h : t < s + grid n 1) :
    index n t = index n s ∨ index n t = index n s + 1 := by
  have hmono : index n s ≤ index n t := Nat.floor_mono (mul_le_mul_of_nonneg_right hst (by positivity))
  have hgap : t * 2 ^ n < (index n s : ℝ≥0) + 2 := by
    have hlt := mul_lt_mul_of_pos_right h (show 0 < (2 : ℝ≥0) ^ n by positivity)
    rw [add_mul, grid, div_mul_cancel₀ _ (by positivity)] at hlt
    have hs : s * 2 ^ n < (index n s : ℝ≥0) + 1 := Nat.lt_floor_add_one _
    linarith
  have hle := (Nat.floor_lt (show 0 ≤ t * 2 ^ n by positivity)).2
    (show t * 2 ^ n < ((index n s + 2 : ℕ) : ℝ≥0) by exact_mod_cast hgap)
  change index n t < index n s + 2 at hle
  omega

private theorem deterministic_continuous {X : ℝ≥0 → ℝ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ N : ℕ, ∀ᶠ n in atTop, ∀ k ≤ N * 2 ^ n,
      dist (X (grid n (k + 1))) (X (grid n k)) ≤ r ^ n) :
    ∃ Y : ℝ≥0 → ℝ, Continuous Y ∧ ∀ t, Tendsto (fun n ↦ X (rounded n t)) atTop (𝓝 (Y t)) := by
  have hsum : Summable fun n : ℕ ↦ r ^ n := summable_geometric_of_lt_one hr0 hr1
  have hpow : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  let u (t : ℝ≥0) (n : ℕ) := X (rounded n t)
  have hstep (N : ℕ) : ∃ L, ∀ n ≥ L, ∀ t ≤ (N : ℝ≥0),
      dist (u t (n + 1)) (u t n) ≤ r ^ (n + 1) := by
    obtain ⟨L, hL⟩ := eventually_atTop.mp (h N)
    exact ⟨L, fun n hn t ht ↦ step_bound (pow_nonneg hr0 _) (hL _ (by omega)) ht⟩
  have htel (N L : ℕ)
      (hL : ∀ n ≥ L, ∀ t ≤ (N : ℝ≥0), dist (u t (n+1)) (u t n) ≤ r ^ (n+1))
      (t : ℝ≥0) (ht : t ≤ N) (n m : ℕ) (hn : L ≤ n) (hnm : n ≤ m) :
      dist (u t m) (u t n) ≤ (r ^ n) / (1 - r) := by
    have haux : dist (u t m) (u t n) ≤ (r ^ n - r ^ m) / (1 - r) := by
      induction m, hnm using Nat.le_induction with
      | base => simp
      | succ m hnm ih =>
        calc
          dist (u t (m + 1)) (u t n) ≤ dist (u t (m + 1)) (u t m) + dist (u t m) (u t n) :=
            dist_triangle _ _ _
          _ ≤ r ^ (m + 1) + (r ^ n - r ^ m) / (1 - r) :=
            add_le_add (hL m (hn.trans hnm) t ht) ih
          _ ≤ (r ^ n - r ^ (m + 1)) / (1 - r) := by
            apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
            have he : (1 - r) ≠ 0 := (sub_pos.mpr hr1).ne'
            rw [add_mul, div_mul_cancel₀ _ he, pow_succ]
            have hpos := mul_nonneg (pow_nonneg hr0 m) (mul_nonneg
              (sub_nonneg.mpr hr1.le) (sub_nonneg.mpr hr1.le))
            nlinarith
    exact haux.trans (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr0 _))
      (sub_nonneg.mpr hr1.le))
  have hlim (t : ℝ≥0) : ∃ y, Tendsto (u t) atTop (𝓝 y) := by
    obtain ⟨N, hNt⟩ := exists_nat_ge t
    obtain ⟨L, hL⟩ := hstep N
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have hh : Tendsto (fun n : ℕ ↦ r ^ n / (1 - r)) atTop (𝓝 0) := by
      simpa using hpow.div_const (1 - r)
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hh).2 ε hε)
    refine ⟨max M L, fun n hn ↦ ?_⟩
    exact (htel N L hL t hNt _ _ (le_max_right _ _) hn).trans_lt (hM _ (le_max_left _ _))
  choose Y hY using hlim
  refine ⟨Y, ?_, hY⟩
  apply continuous_iff_continuousAt.mpr
  intro t
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨N, hNt⟩ := exists_nat_gt (t + 1)
  obtain ⟨L, hL⟩ := hstep N
  have hh : Tendsto (fun n : ℕ ↦ 2 * (r ^ n / (1 - r)) + r ^ n) atTop (𝓝 0) := by
    simpa using ((hpow.div_const (1 - r)).const_mul 2).add hpow
  have hp := (tendsto_order.mp hh).2 ε hε
  obtain ⟨n, hn⟩ := (hp.and ((h N).and (eventually_ge_atTop L))).exists
  refine ⟨min 1 (grid n 1 : ℝ), lt_min one_pos (by unfold grid; positivity), ?_⟩
  intro s hs
  have hs1 := hs.trans_le (min_le_left _ _)
  have hs2 := hs.trans_le (min_le_right _ _)
  have htN : t ≤ (N : ℝ≥0) := (le_add_right (by norm_num)).trans hNt.le
  have hsN : s ≤ (N : ℝ≥0) := by
    change |(s : ℝ) - (t : ℝ)| < 1 at hs1
    have hh := abs_lt.mp hs1
    exact_mod_cast (show (s : ℝ) ≤ (N : ℝ) by
      exact le_trans (by linarith only [hh.2] : (s : ℝ) ≤ ↑t + 1) (by exact_mod_cast hNt.le))
  have happrox (a : ℝ≥0) (ha : a ≤ N) :
      dist (Y a) (u a n) ≤ r ^ n / (1 - r) :=
    le_of_tendsto ((hY a).dist tendsto_const_nhds)
      ((eventually_ge_atTop n).mono fun m hm ↦ htel N L hL a ha n m hn.2.2 hm)
  have hnear (a b : ℝ≥0) (ha : a ≤ N) (hab : a ≤ b) (hg : b < a + grid n 1) :
      dist (u b n) (u a n) ≤ r ^ n := by
    rcases grid_near hab hg with he | he
    · simp [u, rounded, he, pow_nonneg hr0]
    · simpa [u, rounded, he] using hn.2.1 _ (index_bound n N ha)
  have hst : dist (u s n) (u t n) ≤ r ^ n := by
    change |(s : ℝ) - (t : ℝ)| < (grid n 1 : ℝ) at hs2
    have hab := abs_lt.mp hs2
    rcases le_total t s with hts | hst
    · apply hnear t s htN hts
      exact_mod_cast (show (s : ℝ) < ↑t + ↑(grid n 1) by linarith [hab.2])
    · rw [dist_comm]
      apply hnear s t hsN hst
      exact_mod_cast (show (t : ℝ) < ↑s + ↑(grid n 1) by linarith [hab.1])
  calc
    dist (Y s) (Y t) ≤ dist (Y s) (u s n) + dist (u s n) (u t n) + dist (u t n) (Y t) :=
      dist_triangle4 _ _ _ _
    _ ≤ 2 * (r ^ n / (1 - r)) + r ^ n := by
      rw [dist_comm (u t n)]
      linarith [happrox s hsN, happrox t htN]
    _ < ε := hn.1

private noncomputable def gaussianFourth : ℝ≥0∞ :=
  eLpNorm (id : ℝ → ℝ) 4 (gaussianReal 0 1) ^ (4 : ℕ)

private theorem gaussianFourth_ne_top : gaussianFourth ≠ ∞ := by
  unfold gaussianFourth
  apply ENNReal.pow_ne_top
  exact (memLp_id_gaussianReal (μ := 0) (v := 1) 4).eLpNorm_ne_top

private theorem gaussian_tail (v a : ℝ≥0) (ha : a ≠ 0) :
    (gaussianReal 0 v) {x | (a : ℝ≥0∞) ≤ ‖x‖ₑ} ≤
      (a : ℝ≥0∞)⁻¹ ^ (4 : ℕ) * (v : ℝ≥0∞) ^ (2 : ℕ) * gaussianFourth := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, ha]
  let s : ℝ≥0 := NNReal.sqrt v
  have hs : s ≠ 0 := by
    intro he
    have hh : s ^ 2 = v := NNReal.sq_sqrt _
    apply hv
    simpa only [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hh.symm
  have hsq : (s : ℝ≥0∞) ^ (2 : ℕ) = v := by exact_mod_cast NNReal.sq_sqrt v
  have hscale : (gaussianReal 0 1).map (fun x ↦ (s : ℝ) * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · simp only [mul_one]
      exact NNReal.eq (congrArg NNReal.toReal (NNReal.sq_sqrt v))
  rw [← hscale, Measure.map_apply (by fun_prop) (measurableSet_le measurable_const (by fun_prop))]
  have he : (fun x ↦ (s : ℝ) * x) ⁻¹' {x : ℝ | (a : ℝ≥0∞) ≤ ‖x‖ₑ} =
      {x : ℝ | (↑(a / s) : ℝ≥0∞) ≤ ‖x‖ₑ} := by
    ext x
    change (↑a : ℝ≥0∞) ≤ ‖(s : ℝ) * x‖ₑ ↔ (↑(a / s) : ℝ≥0∞) ≤ ‖x‖ₑ
    rw [← smul_eq_mul, enorm_smul]
    have hse : ‖(s : ℝ)‖ₑ = (s : ℝ≥0∞) := by simp
    rw [hse,
      ENNReal.coe_div, ENNReal.div_le_iff (by exact_mod_cast hs) ENNReal.coe_ne_top,
      mul_comm]
    exact hs
  rw [he]
  have hLp := meas_ge_le_mul_pow_eLpNorm_enorm
    (μ := gaussianReal 0 1) (p := 4) (f := (id : ℝ → ℝ))
    (by norm_num) (by simp) aemeasurable_id.aestronglyMeasurable
    (ε := (a / s : ℝ≥0)) (by exact_mod_cast div_ne_zero ha hs)
    (fun h ↦ (ENNReal.coe_ne_top h).elim)
  have hpow (z : ℝ≥0∞) : z ^ (4 : ℝ≥0∞).toReal = z ^ (4 : ℕ) := by
    rw [show (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  simp only [hpow, id_eq] at hLp
  refine hLp.trans_eq ?_
  unfold gaussianFourth
  rw [ENNReal.coe_div, ENNReal.inv_div, div_eq_mul_inv, mul_pow,
    mul_comm ((s : ℝ≥0∞) ^ (4 : ℕ)),
    show (s : ℝ≥0∞) ^ (4 : ℕ) = (v : ℝ≥0∞) ^ (2 : ℕ) by rw [← hsq, ← pow_mul]]
  · exact Or.inl ENNReal.coe_ne_top
  · exact Or.inl (by exact_mod_cast hs)
  · exact hs


private noncomputable def modulusRatio : ℝ≥0 := 9 / 10

private theorem grid_one (n : ℕ) : grid n 1 = (1 / 2 : ℝ≥0) ^ n := by
  simp [grid]

private theorem continuous_brownian_modification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} (hX : IsPreBrownianReal X P)
    (hm : ∀ t, Measurable (X t)) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsBrownianReal Y P ∧ ∀ t, Measurable (Y t) := by
  have rpos : 0 < modulusRatio := by norm_num [modulusRatio]
  have rlt : modulusRatio < 1 := by norm_num [modulusRatio]
  let α : ℝ≥0 := (modulusRatio ^ 4 * 2)⁻¹
  have hα : α < 1 := by
    rw [← NNReal.coe_lt_coe]
    norm_num [α, modulusRatio]
  have hbad (N : ℕ) (a b : ℕ → ℕ → ℝ≥0)
      (hab : ∀ n k, nndist (a n k : ℝ) (b n k : ℝ) ≤ grid n 1) :
      ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ k ≤ N * 2 ^ n,
        dist (X (a n k) ω) (X (b n k) ω) ≤ (modulusRatio : ℝ) ^ n := by
    let D (n k : ℕ) : Set Ω :=
      (fun ω ↦ X (a n k) ω - X (b n k) ω) ⁻¹'
        {z | ((modulusRatio ^ n : ℝ≥0) : ℝ≥0∞) ≤ ‖z‖ₑ}
    let E (n : ℕ) : Set Ω := ⋃ k : Fin (N * 2 ^ n + 1), D n k
    have hD (n k : ℕ) :
        P (D n k) ≤ (↑((modulusRatio ^ n)⁻¹ ^ 4 * (grid n 1) ^ 2) : ℝ≥0∞) *
          gaussianFourth := by
      have h : HasLaw (fun ω ↦ X (a n k) ω - X (b n k) ω)
          (gaussianReal 0 (nndist (a n k : ℝ) (b n k : ℝ))) P :=
        hX.hasLaw_sub (a n k) (b n k)
      have hd : P (D n k) = gaussianReal 0 (nndist (a n k : ℝ) (b n k : ℝ))
          {z | ((modulusRatio ^ n : ℝ≥0) : ℝ≥0∞) ≤ ‖z‖ₑ} := by
        rw [← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable
          (measurableSet_le measurable_const (by fun_prop))]
      rw [hd]
      apply (gaussian_tail _ _ (pow_ne_zero _ rpos.ne')).trans
      simp only [ENNReal.coe_mul, ENNReal.coe_pow,
        ENNReal.coe_inv (pow_ne_zero n rpos.ne')]
      exact mul_le_mul_left (mul_le_mul_right
        (pow_le_pow_left' (ENNReal.coe_le_coe.mpr (hab n k)) 2) _) _
    have hE (n : ℕ) :
        P (E n) ≤ ((N + 1 : ℕ) : ℝ≥0∞) * gaussianFourth * (α : ℝ≥0∞)^n := by
      have hcard : N * 2 ^ n + 1 ≤ (N + 1) * 2 ^ n := by
        rw [Nat.add_mul, one_mul]
        have : 1 ≤ (2 : ℕ) ^ n := Nat.one_le_pow _ _ (by decide)
        omega
      calc
        P (E n) ≤ ∑ k : Fin (N * 2 ^ n + 1), P (D n k) := measure_iUnion_fintype_le _ _
        _ ≤ ∑ _ : Fin (N * 2 ^ n + 1),
            (↑((modulusRatio ^ n)⁻¹ ^ 4 * (grid n 1) ^ 2) : ℝ≥0∞) * gaussianFourth :=
          Finset.sum_le_sum fun k _ ↦ hD n k
        _ ≤ (((N + 1) * 2 ^ n : ℕ) : ℝ≥0∞) *
            ((↑((modulusRatio ^ n)⁻¹ ^ 4 * (grid n 1) ^ 2) : ℝ≥0∞) * gaussianFourth) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          gcongr
        _ = _ := by
          have he : (2 : ℝ≥0)^n * ((modulusRatio ^ n)⁻¹ ^ 4 * (grid n 1) ^ 2) = α ^ n := by
            have hr : ((modulusRatio ^ n)⁻¹) ^ (4 : ℕ) = (modulusRatio⁻¹ ^ 4) ^ n := by
              simp only [← inv_pow, ← pow_mul]
              rw [Nat.mul_comm n 4]
            have hg : (grid n 1) ^ (2 : ℕ) = ((1 / 2 : ℝ≥0) ^ 2) ^ n := by
              rw [grid_one, ← pow_mul, Nat.mul_comm n 2, pow_mul]
            rw [hr, hg, ← mul_pow, ← mul_pow]
            congr 1
            rw [show α = (modulusRatio ^ 4 * 2)⁻¹ from rfl, mul_inv, ← inv_pow]
            ring
          rw [← ENNReal.coe_natCast, Nat.cast_mul, Nat.cast_pow]
          push_cast
          calc
            _ = ((↑(N + 1) : ℝ≥0∞) * gaussianFourth) *
                (↑((2 : ℝ≥0) ^ n * ((modulusRatio ^ n)⁻¹ ^ 4 * (grid n 1) ^ 2)) : ℝ≥0∞) := by
              push_cast
              ac_rfl
            _ = _ := by rw [he, ENNReal.coe_pow, Nat.cast_add, Nat.cast_one]
    have hfin : (∑' n, P (E n)) ≠ ∞ := by
      apply ne_top_of_le_ne_top _ (ENNReal.tsum_le_tsum hE)
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) gaussianFourth_ne_top)
      rw [ENNReal.inv_ne_top, Ne, tsub_eq_zero_iff_le]
      exact not_le.mpr (by exact_mod_cast hα)
    filter_upwards [ae_eventually_notMem hfin] with ω hω
    filter_upwards [hω] with n hn k hk
    have hh : ω ∉ D n k :=
      fun h ↦ hn (mem_iUnion.mpr ⟨⟨k, Nat.lt_succ_of_le hk⟩, h⟩)
    have he : ‖X (a n k) ω - X (b n k) ω‖ₑ <
        ((modulusRatio ^ n : ℝ≥0) : ℝ≥0∞) := lt_of_not_ge hh
    have hd : dist (X (a n k) ω) (X (b n k) ω) <
        ((modulusRatio ^ n : ℝ≥0) : ℝ) := by
      rw [Real.dist_eq, ← Real.coe_nnabs, NNReal.coe_lt_coe, ← ENNReal.coe_lt_coe]
      exact he
    simpa using hd.le
  have hgrid : ∀ᵐ ω ∂P, ∀ N : ℕ, ∀ᶠ n in atTop, ∀ k ≤ N * 2 ^ n,
      dist (X (grid n (k + 1)) ω) (X (grid n k) ω) ≤ (modulusRatio : ℝ) ^ n := by
    apply ae_all_iff.mpr
    intro N
    apply hbad N (fun n k ↦ grid n (k + 1)) grid
    intro n k
    rw [grid_succ]
    apply le_of_eq
    apply NNReal.eq
    rw [coe_nndist, NNReal.coe_add, Real.dist_eq, add_sub_cancel_left]
    exact abs_of_nonneg (grid n 1).2
  let Y (t : ℝ≥0) (ω : Ω) := limUnder atTop fun n ↦ X (rounded n t) ω
  have hY : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) ∧
      ∀ t, Tendsto (fun n ↦ X (rounded n t) ω) atTop (𝓝 (Y t ω)) := by
    filter_upwards [hgrid] with ω hω
    obtain ⟨Z, hZ, hz⟩ := deterministic_continuous (X := fun t ↦ X t ω)
      (by exact_mod_cast rpos.le) (by exact_mod_cast rlt) hω
    have he : ∀ t, Y t ω = Z t := fun t ↦ (hz t).limUnder_eq
    simpa only [he] using And.intro hZ hz
  refine ⟨Y, ⟨hX.congr ?_, hY.mono fun _ h ↦ h.1⟩, ?_⟩
  · intro t
    have ha := hbad 0 (fun n _ ↦ rounded n t) (fun _ _ ↦ t) (by
      intro n k
      apply NNReal.coe_le_coe.mp
      show dist (rounded n t : ℝ) t ≤ (grid n 1 : ℝ)
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast rounded_le n t)), neg_sub]
      exact sub_le_iff_le_add.mpr (by exact_mod_cast (show t ≤ grid n 1 + rounded n t from (rounded_gap n t).le.trans_eq (add_comm _ _))))
    filter_upwards [hY, ha] with ω hω ha
    apply tendsto_nhds_unique _ (hω.2 t)
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    have hp := (tendsto_order.mp (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by exact_mod_cast rpos.le) (show (modulusRatio : ℝ) < 1 by exact_mod_cast rlt))).2 ε hε
    exact eventually_atTop.mp ((ha.and hp).mono fun n h ↦ (h.1 0 (Nat.zero_le _)).trans_lt h.2)
  · intro t
    exact (StronglyMeasurable.limUnder (l := atTop)
      (fun n ↦ (hm (rounded n t)).stronglyMeasurable)).measurable


/- Two independent real Brownian motions on the product sample space. -/

universe v

private theorem planar_of_scalar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX : IsBrownianReal X P) (hm : ∀ t, Measurable (X t)) :
    ∃ Q : Measure (Fin 2 → ULift.{v} Ω), ∃ _ : IsProbabilityMeasure Q,
      ∃ B : ℝ≥0 → (Fin 2 → ULift.{v} Ω) → Space 2,
        IsStandardBrownian Q B ∧ (∀ t, Measurable (B t)) ∧
        ∀ᵐ ω ∂Q, Continuous (fun t ↦ B t ω) := by
  let P' : Measure (ULift.{v} Ω) := P.map ULift.up
  letI : IsProbabilityMeasure P' := Measure.isProbabilityMeasure_map measurable_up.aemeasurable
  have hP' : MeasurePreserving (ULift.down : ULift.{v} Ω → Ω) P' P := by
    refine ⟨measurable_down, ?_⟩
    rw [show P' = Measure.map ULift.up P from rfl, Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  let Q : Measure (Fin 2 → ULift.{v} Ω) := Measure.infinitePi (fun _ ↦ P')
  letI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let B (t : ℝ≥0) (ω : Fin 2 → ULift.{v} Ω) : Space 2 :=
    WithLp.toLp 2 (fun i ↦ X t (ω i).down)
  have heval (i : Fin 2) : MeasurePreserving (fun ω : Fin 2 → ULift.{v} Ω ↦ (ω i).down) Q P :=
    hP'.comp (measurePreserving_eval_infinitePi (fun _ : Fin 2 ↦ P') i)
  have hc : ∀ᵐ ω ∂Q, ∀ i : Fin 2, Continuous (fun t ↦ X t (ω i).down) := by
    apply ae_all_iff.mpr
    intro i
    refine ae_of_ae_map (μ := Q) (p := fun ω ↦ Continuous (fun t ↦ X t ω))
      (heval i).measurable.aemeasurable ?_
    rw [(heval i).map_eq]
    exact hX.cont
  refine ⟨Q, inferInstance, B, ⟨fun i ↦ ⟨⟨fun I ↦ ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact (hX.hasLaw I).comp (heval i).hasLaw
  · exact ae_all_iff.mp hc i
  · exact iIndepFun_infinitePi (P := fun _ : Fin 2 ↦ P')
      (X := fun _ ω t ↦ X t ω.down)
      (fun _ ↦ measurable_pi_lambda _ fun t ↦ (hm t).comp measurable_down)
  · intro t
    exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_lambda _
      fun i ↦ (hm t).comp (heval i).measurable)
  · filter_upwards [hc] with ω hω
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hω)

/- Geometry of the box and the closed obstacle. -/

private def box (m : ℝ) : Set (Space 2) :=
  {z | ∀ i, |z i| < m}

private def square (C : Set ℝ) : Set (Space 2) :=
  {z | ∀ i, z i ∈ C}

private theorem box_open (m : ℝ) : IsOpen (box m) := by
  rw [show box m = ⋂ i : Fin 2, {z : Space 2 | |z i| < m} by
    ext z
    simp [box]]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt (by fun_prop) continuous_const

private theorem square_closed {C : Set ℝ} (hC : IsClosed C) : IsClosed (square C) := by
  rw [show square C = ⋂ i : Fin 2, (fun z : Space 2 ↦ z i) ⁻¹' C by
    ext z
    simp [square]]
  exact isClosed_iInter fun i ↦ hC.preimage (by fun_prop)

private theorem square_compact {C : Set ℝ} (hC : IsCompact C) : IsCompact (square C) := by
  let e := PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)
  have h := isCompact_univ_pi (fun _ : Fin 2 ↦ hC)
  convert h.image e.symm.continuous using 1
  ext z
  constructor
  · intro hz
    exact ⟨e z, fun i _ ↦ hz i, e.symm_apply_apply _⟩
  · rintro ⟨w, hw, rfl⟩ i
    exact hw i (mem_univ i)

private theorem box_bounded (m : ℝ) : Bornology.IsBounded (box m) := by
  apply (square_compact (isCompact_Icc (a := -m) (b := m))).isBounded.subset
  intro z hz i
  have h := abs_lt.mp (hz i)
  exact ⟨h.1.le, h.2.le⟩

private theorem abs_le_of_mem_closure_box {m : ℝ} {z : Space 2}
    (hz : z ∈ closure (box m)) (i : Fin 2) : |z i| ≤ m := by
  apply closure_minimal (t := {w : Space 2 | |w i| ≤ m}) _ (isClosed_le (by fun_prop) continuous_const) hz
  exact fun w hw ↦ (hw i).le

private theorem obstacle_frontier {m : ℝ} {K : Set (Space 2)} (hK : IsClosed K)
    {z : Space 2} (hz : z ∈ frontier (box m \ K)) :
    z ∈ K ∨ (∃ i : Fin 2, z i = m ∨ z i = -m) := by
  by_cases hk : z ∈ K
  · exact Or.inl hk
  right
  have hc := closure_mono (show box m \ K ⊆ box m from sdiff_subset) hz.1
  have hnot : z ∉ box m := by
    intro hu
    apply hz.2
    rw [((box_open m).sdiff hK).interior_eq]
    exact ⟨hu, hk⟩
  rw [box, mem_ofPred_eq, not_forall] at hnot
  obtain ⟨i, hi⟩ := hnot
  refine ⟨i, ?_⟩
  have him := le_antisymm (abs_le_of_mem_closure_box hc i) (le_of_not_gt hi)
  by_cases hzi : 0 ≤ z i
  · exact Or.inl ((abs_of_nonneg hzi).symm.trans him)
  · exact Or.inr (by linarith [abs_of_neg (lt_of_not_ge hzi)])

private theorem compact_subset_box {K : Set (Space 2)} (hK : IsCompact K) :
    ∃ N : ℕ, 0 < N ∧ K ⊆ box N := by
  have hrange : IsCompact (⋃ i : Fin 2, (fun z : Space 2 ↦ |z i|) '' K) :=
    isCompact_iUnion fun i ↦ hK.image (by fun_prop)
  obtain ⟨m, hm⟩ := hrange.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max m 0)
  refine ⟨N, by exact_mod_cast (le_max_right m 0).trans_lt hN, fun z hz i ↦ ?_⟩
  exact (hm (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hz⟩)).trans_lt
    ((le_max_left m 0).trans_lt hN)


/- Lower bounds for the Gaussian probabilities used at the boundary. -/

private noncomputable def normalLower : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2))

private theorem normalLower_pos : 0 < normalLower := by
  unfold normalLower
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.2 (mul_pos (by norm_num) Real.pi_pos)))
    (Real.exp_pos _)

private theorem gaussian_local_lower (y : ℝ) {s : ℝ≥0} (hs : 0 < s)
    {C : Set ℝ} (hC : MeasurableSet C) (hsub : C ⊆ Icc (y - s) (y + s)) :
    ENNReal.ofReal (normalLower / s) * volume C ≤ gaussianReal y (s ^ 2) C := by
  have hv : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  rw [gaussianReal_apply _ hv]
  rw [← Measure.restrict_apply_univ C (μ := volume), ← lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hC] with x hx
  have h := hsub hx
  have hsq : (x - y) ^ 2 ≤ (s : ℝ) ^ 2 := by
    have h₁ : 0 ≤ (s : ℝ) + (x - y) := by linarith [h.1]
    have h₂ : 0 ≤ (s : ℝ) - (x - y) := by linarith [h.2]
    nlinarith [mul_nonneg h₁ h₂]
  have he : -(1 / 2 : ℝ) ≤ -(x - y) ^ 2 / (2 * (s : ℝ) ^ 2) := by
    apply (le_div_iff₀ (by positivity)).2
    linarith
  rw [gaussianPDF]
  apply ENNReal.ofReal_le_ofReal
  rw [ gaussianPDFReal, NNReal.coe_pow, Real.sqrt_mul (by positivity :
    0 ≤ 2 * Real.pi), Real.sqrt_sq hs'.le, mul_inv]
  unfold normalLower
  rw [mul_comm (Real.sqrt (2 * Real.pi))⁻¹ ((s : ℝ)⁻¹)]
  calc
    _ = ((s : ℝ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) * Real.exp (-(1 / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

private theorem gaussian_prob_product {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space 2} (hB : IsStandardBrownian P B) (t : ℝ≥0)
    (C : Fin 2 → Set ℝ) (hC : ∀ i, MeasurableSet (C i)) :
    P {ω | ∀ i, B t ω i ∈ C i} = ∏ i, gaussianReal 0 t (C i) := by
  classical
  have hi := hB.2.comp (fun _ f ↦ f t) (fun _ ↦ measurable_pi_apply t)
  have he := hi.measure_inter_preimage_eq_mul Finset.univ (sets := C) (fun i _ ↦ hC i)
  have hl (i : Fin 2) : P ((fun ω ↦ B t ω i) ⁻¹' C i) = gaussianReal 0 t (C i) := by
    have h := (hB.1 i).hasLaw_eval t
    rw [← h.map_eq, Measure.map_apply_of_aemeasurable h.aemeasurable (hC i)]
  have hs : (⋂ i ∈ (Finset.univ : Finset (Fin 2)), ((fun f : ℝ≥0 → ℝ ↦ f t) ∘
      fun ω s ↦ B s ω i) ⁻¹' C i) = {ω | ∀ i, B t ω i ∈ C i} := by ext ω; simp
  rw [hs] at he
  exact he.trans (Finset.prod_congr rfl fun i _ ↦ hl i)

private theorem gaussian_translate (y : ℝ) (t : ℝ≥0) {C : Set ℝ} (hC : MeasurableSet C) :
    gaussianReal 0 t {x | y + x ∈ C} = gaussianReal y t C := by
  rw [← zero_add y, ← gaussianReal_map_const_add, Measure.map_apply (by fun_prop) hC]
  simp [preimage]


/- The tail zero-one law upgrades a uniform lower bound to arbitrarily early visits. -/

private theorem reverse_increments {Ω T : Type*} [MeasurableSpace Ω] [Preorder T]
    {P : Measure Ω} {B : T → Ω → ℝ} (hB : HasIndepIncrements B P)
    {t : ℕ → T} (ht : Antitone t) :
    iIndepFun (fun n ω ↦ B (t n) ω - B (t (n + 1)) ω) P := by
  have hdual : HasIndepIncrements (T := Tᵒᵈ) B P := by
    intro n u hu
    let v (i : Fin (n + 1)) : T := u i.rev
    have hv : Monotone v := fun _ _ h ↦ hu (Fin.rev_anti h)
    have h := (hB n v hv).precomp Fin.rev_injective
    simpa [v, Fin.rev_succ, Fin.rev_castSucc, Function.comp_def, neg_sub] using
      h.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)
  have h := hdual.nat (t := t) ht
  simpa [Function.comp_def, neg_sub] using h.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg)

private theorem brownian_ae_frequently {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Space 2} (hB : IsStandardBrownian P B)
    (hm : ∀ t, Measurable (B t)) {t : ℕ → ℝ≥0} (ht : Antitone t)
    (ht0 : Tendsto t atTop (𝓝 0)) {A : Set (Space 2)} (hA : MeasurableSet A)
    {p : ℝ≥0∞} (hp : 0 < p) (hprob : ∀ n, p ≤ P (B (t n) ⁻¹' A)) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, B (t n) ω ∈ A := by
  classical
  let X (i : Fin 2) (n : ℕ) (ω : Ω) := B (t n) ω i - B (t (n + 1)) ω i
  have hmX (i : Fin 2) (n : ℕ) : Measurable (X i n) := by
    apply Measurable.sub <;> exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable.comp (hm _)
  have hind : iIndepFun (fun (p : Fin 2 × ℕ) ω ↦ X p.1 p.2 ω) P := by
    apply iIndepFun_uncurry' hmX
    · exact hB.2.comp (fun _ f n ↦ f (t n) - f (t (n + 1))) (fun _ ↦ by fun_prop)
    · exact fun i ↦ reverse_increments (hB.1 i).toIsPreBrownianReal.hasIndepIncrements ht
  let q (k : ℕ) : Fin 2 × ℕ := (⟨k % 2, Nat.mod_lt _ (by decide)⟩, k / 2)
  have hq : Function.Injective q := by
    intro a b h
    have h1 := congrArg (fun x : Fin 2 × ℕ ↦ x.1.val) h
    have h2 := congrArg Prod.snd h
    change a % 2 = b % 2 at h1
    change a / 2 = b / 2 at h2
    omega
  let Z (k : ℕ) := X (q k).1 (q k).2
  let S (k : ℕ) := (borel ℝ).comap (Z k)
  have hZ (k) : Measurable (Z k) := hmX _ _
  have hZS (k) : S k ≤ (inferInstance : MeasurableSpace Ω) := (hZ k).comap_le
  have hSZ : iIndep S P := (hind.precomp hq).iIndep
  let L (n k : ℕ) (ω : Ω) : Space 2 :=
    WithLp.toLp 2 (fun i ↦ ∑ j ∈ Finset.range k, X i (n + j) ω)
  let Y (n : ℕ) (ω : Ω) := limUnder atTop fun k ↦ L n k ω
  have htail (N n : ℕ) (hNn : N ≤ n) :
      @Measurable Ω (Space 2) (⨆ k ≥ N, S k) _ (Y n) := by
    let : MeasurableSpace Ω := ⨆ k ≥ N, S k
    change Measurable (Y n)
    refine (StronglyMeasurable.limUnder (l := atTop) (f := L n) ?_).measurable
    intro k
    apply Measurable.stronglyMeasurable
    have hcoord (i : Fin 2) :
        @Measurable Ω ℝ (⨆ k ≥ N, S k) _ (fun ω ↦ ∑ j ∈ Finset.range k, X i (n + j) ω) := by
      apply Finset.measurable_sum
      intro j _
      let a := 2 * (n + j) + i.val
      have ha : N ≤ a := by dsimp [a]; omega
      have hza : Z a = X i (n + j) := by
        have hia := i.isLt
        have he : q a = (i, n + j) := by
          apply Prod.ext
          · apply Fin.ext
            change a % 2 = i.val
            dsimp [a]
            omega
          · change a / 2 = n + j
            dsimp [a]
            omega
        change X (q a).1 (q a).2 = _
        rw [he]
      rw [← hza]
      exact (Measurable.of_comap_le le_rfl).mono
        (le_iSup₂ (f := fun k (_ : N ≤ k) ↦ S k) a ha) le_rfl
    exact Measurable.comp (PiLp.continuous_toLp 2 _).measurable
      (measurable_pi_lambda _ hcoord)
  have hY : ∀ᵐ ω ∂P, ∀ n, Y n ω = B (t n) ω := by
    have hc : ∀ᵐ ω ∂P, ∀ i, Continuous (fun s ↦ B s ω i) :=
      ae_all_iff.mpr fun i ↦ (hB.1 i).cont
    have hz : ∀ᵐ ω ∂P, ∀ i, B 0 ω i = 0 :=
      ae_all_iff.mpr fun i ↦ (hB.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
    filter_upwards [hc, hz] with ω hc hz n
    have htel (k : ℕ) (i : Fin 2) :
        (L n k ω) i = B (t n) ω i - B (t (n + k)) ω i := by
      change ∑ j ∈ Finset.range k, X i (n + j) ω = _
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        unfold X
        rw [show n + (k + 1) = n + k + 1 by omega]
        ring
    apply Tendsto.limUnder_eq
    change Tendsto (fun k ↦ WithLp.toLp 2 (fun i ↦ (L n k ω) i)) atTop
      (𝓝 (WithLp.toLp 2 (fun i ↦ B (t n) ω i)))
    apply (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp
    apply tendsto_pi_nhds.mpr
    intro i
    simp_rw [htel]
    have h : Tendsto (fun k ↦ B (t (n + k)) ω i) atTop (𝓝 0) := by
      rw [← hz i]
      exact (hc i).continuousAt.tendsto.comp (ht0.comp (by exact (tendsto_add_atTop_nat n).congr fun k ↦ Nat.add_comm k n))
    simpa using tendsto_const_nhds.sub h
  let E : Set Ω := ⋂ N, ⋃ n ≥ N, Y n ⁻¹' A
  have hEtail : MeasurableSet[limsup S atTop] E := by
    rw [limsup_eq_iInf_iSup_of_nat]
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro N
    have he : E = ⋂ k : ℕ, ⋃ n ≥ max N k, Y n ⁻¹' A := by
      ext ω
      simp only [E, mem_iInter, mem_iUnion, mem_preimage]
      exact ⟨fun h k ↦ h (max N k), fun h k ↦
        let ⟨n, hn, ha⟩ := h k
        ⟨n, (le_max_right N k).trans hn, ha⟩⟩
    rw [he]
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.biUnion (to_countable _)
    intro n hn
    exact (htail N n ((le_max_left _ _).trans hn)) hA
  have hE0 := measure_zero_or_one_of_measurableSet_limsup_atTop hZS hSZ hEtail
  let F (N : ℕ) : Set Ω := ⋃ n ≥ N, B (t n) ⁻¹' A
  have hF (N : ℕ) : MeasurableSet (F N) :=
    MeasurableSet.biUnion (to_countable _) fun n _ ↦ hm _ hA
  have hFA : (⋂ N, F N) =ᵐ[P] E := by
    filter_upwards [hY] with ω hω
    apply propext
    change (ω ∈ ⋂ N, F N) ↔ ω ∈ E
    simp only [F, E, mem_iInter, mem_iUnion, mem_preimage, hω]
  have hFanti : Antitone F := fun n m hnm ↦ iUnion_mono fun k ↦ iUnion_mono' fun hk ↦
    ⟨hnm.trans hk, Subset.rfl⟩
  have hpositive : p ≤ P E := by
    rw [← measure_congr hFA, hFanti.measure_iInter (fun n ↦ (hF n).nullMeasurableSet) ⟨0, measure_ne_top P _⟩]
    exact le_iInf fun N ↦ (hprob N).trans (measure_mono
      fun ω hω ↦ mem_iUnion₂.mpr ⟨N, le_rfl, hω⟩)
  have hone : P (⋂ N, F N) = 1 := by
    rw [measure_congr hFA]
    exact hE0.resolve_left (ne_of_gt (hp.trans_le hpositive))
  have hae : ∀ᵐ ω ∂P, ω ∈ ⋂ N, F N :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iInter hF)).mpr hone
  filter_upwards [hae] with ω hω
  simpa [F, frequently_atTop] using hω

private noncomputable def localScale (n : ℕ) : ℝ≥0 := 2 * (1 / 2) ^ n

private theorem localScale_pos (n : ℕ) : 0 < localScale n := by
  unfold localScale
  positivity

private theorem localTime_antitone : Antitone (fun n ↦ localScale n ^ 2) := by
  intro a b hab
  have hpow : (1 / 2 : ℝ≥0) ^ b ≤ (1 / 2 : ℝ≥0) ^ a :=
    pow_le_pow_right_of_le_one' (by norm_num) hab
  exact pow_le_pow_left' (mul_le_mul_right hpow 2) 2

private theorem localTime_tendsto : Tendsto (fun n ↦ localScale n ^ 2) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ≥0) < 1)
  simpa [localScale] using (h.const_mul (2 : ℝ≥0)).pow 2

private theorem gaussian_fat_lower {C : Set ℝ} (hC : IsClosed C)
    (hloc : ∀ x ∈ C, ∀ n : ℕ,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ volume (C ∩ Icc (x - len n) (x + len n)))
    {x : ℝ} (hx : x ∈ C) (n : ℕ) :
    ENNReal.ofReal (normalLower / 2) ≤ gaussianReal x (localScale n ^ 2) C := by
  let D := C ∩ Icc (x - len n) (x + len n)
  have hD : MeasurableSet D := hC.measurableSet.inter measurableSet_Icc
  have hlen : len n ≤ (localScale n : ℝ) := by
    push_cast [localScale]
    exact len_le n
  have hsub : D ⊆ Icc (x - (localScale n : ℝ)) (x + (localScale n : ℝ)) := by
    intro a ha
    exact ⟨(sub_le_sub_left hlen x).trans ha.2.1,
      ha.2.2.trans (add_le_add_right hlen x)⟩
  have hp : (0 : ℝ) < (localScale n : ℝ) := by exact_mod_cast localScale_pos n
  calc
    ENNReal.ofReal (normalLower / 2) =
        ENNReal.ofReal (normalLower / localScale n) * ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
      rw [← ENNReal.ofReal_mul (div_nonneg normalLower_pos.le hp.le)]
      congr 1
      push_cast [localScale]
      field_simp
    _ ≤ ENNReal.ofReal (normalLower / localScale n) * volume D :=
      mul_le_mul_right (hloc x hx n) _
    _ ≤ gaussianReal x (localScale n ^ 2) D :=
      gaussian_local_lower x (localScale_pos n) hD hsub
    _ ≤ gaussianReal x (localScale n ^ 2) C := measure_mono inter_subset_left

private theorem gaussian_sign_lower (s : ℝ≥0) (hs : 0 < s) (positive : Bool) :
    ENNReal.ofReal normalLower ≤
      gaussianReal 0 (s ^ 2) (if positive then Ici 0 else Iic 0) := by
  let D : Set ℝ := if positive then Icc 0 s else Icc (-(s : ℝ)) 0
  have hD : MeasurableSet D := by cases positive <;> exact measurableSet_Icc
  have hsub : D ⊆ Icc (0 - (s : ℝ)) (0 + (s : ℝ)) := by
    have h : (0 : ℝ) ≤ s := s.2
    cases positive
    · intro a ha
      simp only [D, Bool.false_eq_true, if_false, mem_Icc] at ha
      simpa using And.intro ha.1 (ha.2.trans h)
    · intro a ha
      simp only [D, if_true, mem_Icc] at ha
      simpa using And.intro ((neg_nonpos.mpr h).trans ha.1) ha.2
  have hvol : volume D = ENNReal.ofReal s := by
    cases positive <;> simp [D, Real.volume_Icc]
  have hp : (0 : ℝ) < s := by exact_mod_cast hs
  calc
    ENNReal.ofReal normalLower = ENNReal.ofReal (normalLower / s) * volume D := by
      rw [hvol, ← ENNReal.ofReal_mul (div_nonneg normalLower_pos.le hp.le),
        div_mul_cancel₀ _ hp.ne']
    _ ≤ gaussianReal 0 (s ^ 2) D := gaussian_local_lower 0 hs hD hsub
    _ ≤ gaussianReal 0 (s ^ 2) (if positive then Ici 0 else Iic 0) := by
      apply measure_mono
      cases positive
      · intro a ha
        exact ha.2
      · intro a ha
        exact ha.1

private theorem regular_square_in_box {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Space 2}
    (hB : IsStandardBrownian P B) (hm : ∀ t, Measurable (B t)) {C : Set ℝ}
    (hC : IsClosed C)
    (hloc : ∀ x ∈ C, ∀ n : ℕ,
      ENNReal.ofReal ((1 / 2 : ℝ) ^ n) ≤ volume (C ∩ Icc (x - len n) (x + len n)))
    (m : ℝ) : RegularBoundary P B (box m \ square C) := by
  classical
  intro y hy
  have hfreq (A : Set (Space 2)) (hA : MeasurableSet A)
      (hsub : ∀ z ∈ A, y + z ∉ box m \ square C)
      {p : ℝ≥0∞} (hp : 0 < p)
      (hprob : ∀ n, p ≤ P (B (localScale n ^ 2) ⁻¹' A)) :
      ∀ᵐ ω ∂P, ∀ δ : ℝ≥0, 0 < δ →
        ∃ t ∈ Ioo 0 δ, y + B t ω ∉ box m \ square C := by
    filter_upwards [brownian_ae_frequently hB hm localTime_antitone localTime_tendsto hA hp hprob]
      with ω hω δ hδ
    have hev := (tendsto_order.mp localTime_tendsto).2 δ hδ
    obtain ⟨n, hn, hsmall⟩ := (hω.and_eventually hev).exists
    exact ⟨localScale n ^ 2, ⟨pow_pos (localScale_pos n) _, hsmall⟩, hsub _ hn⟩
  rcases obstacle_frontier (square_closed hC) hy with hyK | ⟨i, hi⟩
  · let C' (i : Fin 2) := {a : ℝ | y i + a ∈ C}
    have hC' (i : Fin 2) : MeasurableSet (C' i) :=
      hC.measurableSet.preimage (by fun_prop : Measurable ((y i) + ·))
    let A : Set (Space 2) := {z | ∀ i, z i ∈ C' i}
    have hA : MeasurableSet A := by
      rw [show A = ⋂ i : Fin 2, (fun z : Space 2 ↦ z i) ⁻¹' C' i by
        ext z
        simp [A]]
      exact MeasurableSet.iInter fun i ↦ (hC' i).preimage (by fun_prop)
    let p := ENNReal.ofReal (normalLower / 2)
    refine hfreq A hA (fun z hz h ↦ h.2 hz) (p := ∏ _ : Fin 2, p) ?_ ?_
    · apply pos_iff_ne_zero.mpr
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi
      exact (ENNReal.ofReal_pos.mpr (div_pos normalLower_pos (by norm_num))).ne'
    · intro n
      change _ ≤ P {ω | ∀ i, B (localScale n ^ 2) ω i ∈ C' i}
      rw [gaussian_prob_product hB _ C' hC']
      apply Finset.prod_le_prod'
      intro i hi
      rw [show gaussianReal 0 (localScale n ^ 2) (C' i) =
        gaussianReal (y i) (localScale n ^ 2) C from gaussian_translate _ _ hC.measurableSet]
      exact gaussian_fat_lower hC hloc (hyK i) n
  · let positive := decide (y i = m)
    let D : Set ℝ := if positive then Ici 0 else Iic 0
    have hD : MeasurableSet D := by
      unfold D
      split <;> [exact measurableSet_Ici; exact measurableSet_Iic]
    let A : Set (Space 2) := (fun z : Space 2 ↦ z i) ⁻¹' D
    have hA : MeasurableSet A := hD.preimage (by fun_prop)
    refine hfreq A hA ?_ (ENNReal.ofReal_pos.mpr normalLower_pos) ?_
    · intro z hz h
      have hbox := abs_lt.mp (h.1 i)
      change (z i) ∈ D at hz
      rcases hi with hi | hi
      · simp [D, positive, hi] at hz
        have hright := hbox.2
        change y i + z i < m at hright
        linarith
      · by_cases he : y i = m
        · simp [D, positive, he] at hz
          have hright := hbox.2
          change y i + z i < m at hright
          linarith
        · simp [D, positive, he] at hz
          have hleft := hbox.1
          change -m < y i + z i at hleft
          linarith
    · intro n
      have h := (hB.1 i).hasLaw_eval (localScale n ^ 2)
      change _ ≤ P ((fun ω ↦ B (localScale n ^ 2) ω i) ⁻¹' D)
      rw [← Measure.map_apply_of_aemeasurable h.aemeasurable hD, h.map_eq]
      exact gaussian_sign_lower _ (localScale_pos n) positive

/- First-exit measurability and a box with positive probability of hitting the obstacle first. -/

private def hitBy {Ω E : Type*} (B : ℝ≥0 → Ω → E) (F : Set E) (q : ℝ≥0) : Set Ω :=
  {ω | ∃ t ∈ Iic q, B t ω ∈ F}

private theorem hitBy_nullMeasurable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {B : ℝ≥0 → Ω → E} (hm : ∀ t, AEMeasurable (B t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω)) {F : Set E} (hF : IsClosed F) (q : ℝ≥0) :
    NullMeasurableSet (hitBy B F q) P := by
  have hq : (Iic q).Nonempty := ⟨0, by exact mem_Iic.mpr (show 0 ≤ q from bot_le)⟩
  letI : Nonempty (Iic q) := hq.to_subtype
  let D := TopologicalSpace.denseSeq (Iic q)
  have hD : DenseRange D := TopologicalSpace.denseRange_denseSeq _
  let e (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have hel : Tendsto e atTop (𝓝 0) := by
    simpa [e, Function.comp_def] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
  let A : Set Ω := ⋂ n, ⋃ k, {ω | Metric.infEDist (B (D k) ω) F < e n}
  have hA : NullMeasurableSet A P := by
    apply NullMeasurableSet.iInter
    intro n
    apply NullMeasurableSet.iUnion
    intro k
    have hf : Continuous fun x ↦ Metric.infEDist x F := Metric.continuous_infEDist
    exact (hf.measurable.comp_aemeasurable (hm _)).nullMeasurable measurableSet_Iio
  apply hA.congr
  filter_upwards [hc] with ω hω
  change (ω ∈ A) = (ω ∈ hitBy B F q)
  apply propext
  have hb : Continuous fun t : Iic q ↦ Metric.infEDist (B t ω) F :=
    Metric.continuous_infEDist.comp (hω.comp continuous_subtype_val)
  constructor
  · intro ha
    obtain ⟨t, ht, hmin⟩ := (show IsCompact (Iic q) by
      rw [← Icc_bot]; exact isCompact_Icc).exists_isMinOn hq
        (Metric.continuous_infEDist.comp hω).continuousOn
    refine ⟨t, ht, (Metric.mem_iff_infEDist_zero_of_closed hF).mpr ?_⟩
    apply le_antisymm _ bot_le
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds hel fun n ↦ ?_
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp ha n)
    exact (hmin (D k).property).trans (le_of_lt hk)
  · rintro ⟨t, ht, hFt⟩
    apply mem_iInter.mpr
    intro n
    obtain ⟨k, hk⟩ := hD.exists_mem_open (hb.isOpen_preimage _ isOpen_Iio)
      (show ((fun t : Iic q ↦ Metric.infEDist (B t ω) F) ⁻¹' Iio (e n)).Nonempty from
        ⟨⟨t, ht⟩, by simpa [Metric.infEDist_zero_of_mem hFt] using he n⟩)
    exact mem_iUnion.mpr ⟨k, hk⟩

private theorem firstHit_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space 2} (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    {U K : Set (Space 2)} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    firstHit B (U \ K) K =ᵐ[P]
      (⋃ n, hitBy B K (TopologicalSpace.denseSeq ℝ≥0 n) \
        hitBy B Uᶜ (TopologicalSpace.denseSeq ℝ≥0 n) : Set Ω) := by
  classical
  filter_upwards [hc] with ω hω
  apply propext
  constructor
  · rintro ⟨t, htt, ht⟩
    have hopen : IsOpen ((fun s ↦ B s ω) ⁻¹' U) := hU.preimage hω
    have hut : t ∈ (fun s ↦ B s ω) ⁻¹' U := hKU ht
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hut)
    have hn : (Ioo t (t + ⟨r, le_of_lt hr⟩)).Nonempty :=
      nonempty_Ioo.mpr (lt_add_of_pos_right t hr)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo hn
    refine mem_iUnion.mpr ⟨n, ⟨⟨t, hn.1.le, ht⟩, ?_⟩⟩
    rintro ⟨s, hs, hsU⟩
    apply hsU
    by_cases hst : s < t
    · have hh : (s : WithTop ℝ≥0) < hittingAfter B (U \ K)ᶜ 0 ω := by
        rw [htt]; exact WithTop.coe_lt_coe.mpr hst
      exact (not_not.mp (notMem_of_lt_hittingAfter hh (show 0 ≤ s from bot_le))).1
    · apply hsub
      rw [Metric.mem_ball]
      change |(s : ℝ) - (t : ℝ)| < r
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast not_lt.mp hst))]
      have hh := hs.trans_lt hn.2
      change (s : ℝ) < (t : ℝ) + r at hh
      linarith
  · intro h
    obtain ⟨n, ⟨t, ht, hKt⟩, hno⟩ := mem_iUnion.mp h
    let A : Set ℝ≥0 := (fun s ↦ B s ω) ⁻¹' (U \ K)ᶜ
    have hAt : t ∈ A := fun h ↦ h.2 hKt
    have hA : IsClosed A := ((hU.sdiff hK).isClosed_compl).preimage hω
    have hmem : sInf A ∈ A := hA.csInf_mem ⟨t, hAt⟩ (OrderBot.bddBelow A)
    have hle : sInf A ≤ t := csInf_le (OrderBot.bddBelow A) hAt
    have hhit : hittingAfter B (U \ K)ᶜ 0 ω = ↑(sInf A) := by
      change hittingAfter B (U \ K)ᶜ ⊥ ω = ↑(sInf A)
      rw [hittingAfter_def]
      have he : ∃ j : ℝ≥0, ⊥ ≤ j ∧ B j ω ∈ (U \ K)ᶜ := ⟨t, bot_le, hAt⟩
      dsimp only
      rw [if_pos he]
      congr 1
      ext
      simp only [bot_le, true_and]
      rfl
    refine ⟨sInf A, hhit, ?_⟩
    by_contra hk
    apply hno
    exact ⟨sInf A, hle.trans ht, fun hu ↦ hmem ⟨hu, hk⟩⟩

private theorem firstHit_nullMeasurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space 2} (hm : ∀ t, AEMeasurable (B t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    {U K : Set (Space 2)} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    NullMeasurableSet (firstHit B (U \ K) K) P := by
  refine NullMeasurableSet.congr (NullMeasurableSet.iUnion fun n ↦ ?_)
    (firstHit_ae_eq hc hU hK hKU).symm
  exact NullMeasurableSet.diff (hitBy_nullMeasurable hm hc hK _)
    (hitBy_nullMeasurable hm hc hU.isClosed_compl _)

private theorem firstHit_positive_box {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → Space 2}
    (hc : ∀ᵐ ω ∂P, Continuous (B · ω))
    {K : Set (Space 2)} (hK : IsClosed K) {N : ℕ} (hKN : K ⊆ box N)
    (hpos : 0 < P (B 1 ⁻¹' K)) :
    ∃ M : ℕ, N ≤ M ∧ 0 < P (firstHit B (box M \ K) K) := by
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    (s := Ioo 1 2) isOpen_Ioo (nonempty_Ioo.mpr (by norm_num))
  let q := TopologicalSpace.denseSeq ℝ≥0 k
  let H (n : ℕ) := hitBy B K q \ hitBy B (box (N + n : ℕ))ᶜ q
  have hcover : P (B 1 ⁻¹' K) ≤ P (⋃ n, H n) := by
    apply measure_mono_ae
    filter_upwards [hc] with ω hω hωK
    have him : IsCompact ((B · ω) '' Iic q) :=
      (show IsCompact (Iic q) by rw [← Icc_bot]; exact isCompact_Icc).image hω
    obtain ⟨n, _, hn⟩ := compact_subset_box him
    refine mem_iUnion.mpr ⟨n, ⟨⟨1, hk.1.le, hωK⟩, ?_⟩⟩
    rintro ⟨s, hs, hs'⟩
    apply hs'
    intro i
    have hi := hn (mem_image_of_mem _ hs) i
    exact hi.trans_le (Nat.cast_le.mpr (Nat.le_add_left n N))
  have hsome : ∃ n, 0 < P (H n) := by
    by_contra! h
    have hzero : P (⋃ n, H n) = 0 :=
      measure_iUnion_null_iff.mpr fun n ↦ le_antisymm (h n) bot_le
    exact (ne_of_gt (hpos.trans_le hcover)) hzero
  obtain ⟨n, hn⟩ := hsome
  have hsub : K ⊆ box (↑(N + n : ℕ)) := by
    intro z hz i
    exact (hKN hz i).trans_le (Nat.cast_le.mpr (Nat.le_add_right N n))
  refine ⟨N + n, Nat.le_add_right N n, hn.trans_le ?_⟩
  rw [measure_congr (firstHit_ae_eq hc (box_open _) hK hsub)]
  exact measure_mono (subset_iUnion (fun k ↦
    hitBy B K (TopologicalSpace.denseSeq ℝ≥0 k) \
      hitBy B (box (↑(N + n : ℕ)))ᶜ (TopologicalSpace.denseSeq ℝ≥0 k)) k)

private theorem brownian_square_positive {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → Space 2} (hB : IsStandardBrownian P B)
    {C : Set ℝ} (hC : MeasurableSet C) (hvol : 0 < volume C) :
    0 < P (B 1 ⁻¹' square C) := by
  change 0 < P {ω | ∀ i, B 1 ω i ∈ C}
  rw [gaussian_prob_product hB 1 (fun _ ↦ C) (fun _ ↦ hC)]
  apply pos_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact fun h ↦
    hvol.ne' (gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 : ℝ≥0) ≠ 0) h)

universe u

private theorem brownian_obstacle :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (B : ℝ≥0 → Ω → Space 2) (U K : Set (Space 2)),
      IsStandardBrownian P B ∧ IsOpen U ∧ Bornology.IsBounded U ∧ 0 ∈ U ∧
      IsClosed K ∧ K ⊆ U ∧ (∀ z ∈ K, ∀ i : Fin 2, Irrational (z i)) ∧
      RegularBoundary P B (U \ K) ∧ NullMeasurableSet (firstHit B (U \ K) K) P ∧
      0 < P (firstHit B (U \ K) K) := by
  obtain ⟨P, hP, hX⟩ := exists_preBrownian
  letI := hP
  obtain ⟨X, hX, hmX⟩ := continuous_brownian_modification hX measurable_pi_apply
  obtain ⟨Q, hQ, B, hB, hm, hc⟩ := planar_of_scalar.{u} hX hmX
  letI := hQ
  obtain ⟨C, hC, hiC, hvC, hlC⟩ := fat_irrational
  let K := square C
  have hK : IsCompact K := square_compact hC
  obtain ⟨N, hN, hKN⟩ := compact_subset_box hK
  obtain ⟨M, hNM, hpos⟩ := firstHit_positive_box hc hK.isClosed hKN
    (brownian_square_positive hB hC.measurableSet (zero_lt_one.trans_le hvC))
  have hKM : K ⊆ box M := by
    intro z hz i
    exact (hKN hz i).trans_le (Nat.cast_le.mpr hNM)
  refine ⟨_, inferInstance, Q, hQ, B, box M, K, hB, box_open _, box_bounded _, ?_,
    hK.isClosed, hKM, fun z hz i ↦ hiC _ (hz i), ?_, ?_, hpos⟩
  · intro i
    simpa using (show (0 : ℝ) < M by exact_mod_cast hN.trans_le hNM)
  · exact regular_square_in_box hB hm hC.isClosed hlC M
  · exact firstHit_nullMeasurable (fun t ↦ (hm t).aemeasurable) hc (box_open _) hK.isClosed hKM

/- Rational meshes yield zero payoff along a sequence tending to zero. -/

private theorem vertex_rational (q : ℚ) (a : ℕ → Direction 2)
    (i : Fin 2) (n : ℕ) :
    ∃ r : ℚ, ((∑ k ∈ Finset.range n, walkStep (q : ℝ) (a k)) : Space 2) i = (r : ℝ) := by
  classical
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    have hk : ∃ s : ℚ, walkStep (q : ℝ) (a n) i = (s : ℝ) := by
      refine ⟨if (a n).1 = i then (if (a n).2 then q else -q) else 0, ?_⟩
      by_cases hi : (a n).1 = i <;> cases hb : (a n).2 <;>
        simp [walkStep, hi, Ne.symm, hb]
    obtain ⟨s, hs⟩ := hk
    exact ⟨r + s, by simpa [Finset.sum_range_succ, hr, hs]⟩

private theorem walk_misses (q : ℚ) (a : ℕ → Direction 2) (t : ℝ≥0)
    {K : Set (Space 2)} (hK : ∀ z ∈ K, ∀ i : Fin 2, Irrational (z i)) :
    walkPath (q : ℝ) (0 : Space 2) t a ∉ K := by
  classical
  intro hz
  let n := ⌊(t : ℝ)⌋₊
  let i : Fin 2 := if (a n).1 = 0 then 1 else 0
  have hi : (a n).1 ≠ i := by
    by_cases h : (a n).1 = 0 <;> simp [i, h]
  obtain ⟨r, hr⟩ := vertex_rational q a i n
  have hstep : walkStep (q : ℝ) (a n) i = 0 := by
    simp [walkStep, Ne.symm hi]
  have hcoord : walkPath (q : ℝ) (0 : Space 2) t a i = (r : ℝ) := by
    unfold walkPath
    change ((0 : Space 2) + (∑ k ∈ Finset.range n, walkStep (q : ℝ) (a k)) +
      ((t : ℝ) - n) • walkStep (q : ℝ) (a n)) i = (r : ℝ)
    simp [hstep, hr]
  exact r.not_irrational (hcoord ▸ hK _ hz i)

private theorem k_subset_frontier {U K : Set (Space 2)} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U)
    (hirr : ∀ z ∈ K, ∀ i : Fin 2, Irrational (z i)) : K ⊆ frontier (U \ K) := by
  have hd : Dense (Kᶜ) := by
    have hd' : DenseRange (fun q : Fin 2 → ℚ ↦
        WithLp.toLp 2 (fun i ↦ (q i : ℝ))) :=
      (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.surjective.denseRange.comp
        (DenseRange.piMap (fun _ : Fin 2 ↦ Rat.denseRange_cast))
        (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℝ)).symm.continuous
    apply hd'.mono
    rintro z ⟨q, rfl⟩ hz
    exact (q 0).not_irrational (hirr _ hz 0)
  intro z hz
  rw [frontier, (hU.sdiff hK).interior_eq]
  exact ⟨hd.open_subset_closure_inter hU (hKU hz), fun h ↦ h.2 hz⟩

private noncomputable def obstacleData (U K : Set (Space 2)) :
    frontier (U \ K) → ℝ :=
  Set.indicator (Subtype.val ⁻¹' K) (fun _ ↦ 1)

private theorem obstacleData_continuous {U K : Set (Space 2)}
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    Continuous (obstacleData U K) := by
  have heq : (Subtype.val : frontier (U \ K) → Space 2) ⁻¹' K = Subtype.val ⁻¹' U := by
    ext ⟨z, hz⟩
    simp only [Set.mem_preimage]
    refine ⟨fun hzK ↦ hKU hzK, fun hzU ↦ ?_⟩
    by_contra hzK
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr (hU.sdiff hK)) hz ⟨hzU, hzK⟩
  have hc : IsClopen ((Subtype.val : frontier (U \ K) → Space 2) ⁻¹' K) :=
    ⟨hK.preimage continuous_subtype_val, heq.symm ▸ hU.preimage continuous_subtype_val⟩
  exact hc.continuous_indicator continuous_const

private theorem exitPayoff_eq_indicator {Ω : Type*} (B : ℝ≥0 → Ω → Space 2)
    {U K : Set (Space 2)} (hK : K ⊆ frontier (U \ K)) (ω : Ω) :
    exitPayoff (U \ K) (obstacleData U K) B ω =
      (firstHit B (U \ K) K).indicator (fun _ ↦ (1 : ℝ)) ω := by
  classical
  rw [Set.indicator_apply]
  cases h : hittingAfter B (U \ K)ᶜ 0 ω with
  | top =>
    have hn : ω ∉ firstHit B (U \ K) K := by
      rintro ⟨t, ht, _⟩
      rw [h] at ht
      cases ht
    simp [exitPayoff, h, hn]
  | coe t =>
    have hm : ω ∈ firstHit B (U \ K) K ↔ B t ω ∈ K := by
      constructor
      · rintro ⟨s, hs, hK'⟩
        rw [h] at hs
        have : t = s := WithTop.coe_injective hs
        exact this.symm ▸ hK'
      · exact fun hk ↦ ⟨t, h, hk⟩
    by_cases hk : B t ω ∈ K
    · simp [exitPayoff, h, obstacleData, hK hk, hm, hk]
    · by_cases hfr : B t ω ∈ frontier (U \ K) <;>
        simp [exitPayoff, h, obstacleData, hfr, hm, hk]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_490216.main) := by
  classical
  intro h
  obtain ⟨Ω, m, P, hP, B, U, K, hB, hU, hUb, h0, hK, hKU, hirr, hreg, hm, hpos⟩ :=
    brownian_obstacle
  letI := m
  letI := hP
  have hx : (0 : Space 2) ∈ U \ K :=
    ⟨h0, fun hz ↦ not_irrational_zero (by simpa using hirr _ hz 0)⟩
  specialize h 2 (by decide) (U \ K) (hU.sdiff hK) (hUb.subset sdiff_subset)
    (obstacleData U K) (obstacleData_continuous hU hK hKU) P B hB hreg 0 hx
  simp only [zero_add] at h
  have hneq : (∫ ω, exitPayoff (U \ K) (obstacleData U K) B ω ∂P) ≠ 0 := by
    rw [integral_congr_ae (Eventually.of_forall (exitPayoff_eq_indicator B
      (k_subset_frontier hU hK hKU hirr)))]
    obtain ⟨A, _, hAm, hA⟩ := hm.exists_measurable_superset_ae_eq
    have heq : (firstHit B (U \ K) K).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        A.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hA] with ω hω
      change (ω ∈ A) = (ω ∈ firstHit B (U \ K) K) at hω
      rw [Set.indicator_apply, Set.indicator_apply, hω]
    rw [integral_congr_ae heq, integral_indicator_const 1 hAm, measureReal_def, smul_eq_mul,
      mul_one, measure_congr hA]
    exact (ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top P _)).ne'
  let mesh : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hmesh : Tendsto mesh atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦ by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  have hz (n : ℕ) :
      (∫ a, exitPayoff (U \ K) (obstacleData U K) (walkPath (mesh n) 0) a ∂walkMeasure 2) = 0 := by
    have he : mesh n = ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) := by norm_num [mesh]
    rw [he]
    simp_rw [exitPayoff_eq_indicator _ (k_subset_frontier hU hK hKU hirr)]
    have hs : firstHit (walkPath (↑(1 / ((n : ℚ) + 1) : ℚ)) 0) (U \ K) K = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro a ⟨t, _, ht⟩
      exact walk_misses _ a t hirr ht
    rw [integral_congr_ae (Eventually.of_forall fun a ↦
      show _ = (0 : ℝ) by rw [hs]; simp), integral_zero]
  have hconst := (h.comp hmesh).congr (fun n ↦ hz n)
  exact hneq (tendsto_nhds_unique hconst tendsto_const_nhds)
