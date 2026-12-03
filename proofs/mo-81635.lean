import OMAStatements.S_mo_81635

-- Crux: For every index type ι, every algebraic real linear functional L on ℝ^ι,
-- and every finite set s of points of ℝ^ι, there exists a continuous real linear
-- functional f on ℝ^ι with its product topology such that ∀ x ∈ s, f x = L x.

open OMA.S_mo_81635
open scoped TensorProduct Topology
open Filter UniformSpace

universe u v

private abbrev RealSequences (ι : Type*) := ι → ℝ

private theorem interpolate {ι : Type*} (L : RealSequences ι →ₗ[ℝ] ℝ) (s : Finset (RealSequences ι)) :
    ∃ f : RealSequences ι →L[ℝ] ℝ, ∀ x ∈ s, f x = L x := by
  classical
  let S := Submodule.span ℝ (s : Set (RealSequences ι))
  haveI : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  let R : (RealSequences ι →L[ℝ] ℝ) →ₗ[ℝ] (S →ₗ[ℝ] ℝ) :=
    { toFun := fun f => f.toLinearMap.comp S.subtype
      map_add' := fun f g => by ext z; rfl
      map_smul' := fun c f => by ext z; rfl }
  -- Coordinate evaluations separate points of the finite-dimensional span.
  have hr : LinearMap.range R = ⊤ := by
    rw [← Submodule.span_eq (LinearMap.range R)]
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    have hz' : (z : RealSequences ι) ≠ 0 := fun h => hz (Subtype.ext h)
    obtain ⟨i, hi⟩ : ∃ i, z.val i ≠ 0 := by
      by_contra! h
      exact hz' (funext h)
    let f : RealSequences ι →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact ⟨R f, ⟨f, rfl⟩, hi⟩
  obtain ⟨f, hf⟩ : L.comp S.subtype ∈ LinearMap.range R := by rw [hr]; trivial
  exact ⟨f, fun x hx => LinearMap.congr_fun hf ⟨x, Submodule.subset_span hx⟩⟩

private theorem exists_discontinuous_dual {ι : Type*} [Infinite ι] :
    ∃ L : RealSequences ι →ₗ[ℝ] ℝ, ¬ Continuous L := by
  classical
  let P : Submodule ℝ (RealSequences ι) := LinearMap.range Finsupp.lcoeFun
  let one : RealSequences ι := fun _ => 1
  have hone : one ∉ P := by
    rintro ⟨f, hf⟩
    obtain ⟨i, hi⟩ := f.support.exists_notMem
    have hi0 := Finsupp.notMem_support_iff.1 hi
    have h1 : f i = 1 := congrFun hf i
    exact one_ne_zero (h1.symm.trans hi0)
  obtain ⟨L, hn, hP⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hone inferInstance
  refine ⟨L, fun hL => hn ?_⟩
  -- The finite truncations converge to the constant one function.
  let a (s : Finset ι) : RealSequences ι := Finsupp.indicator s (fun _ _ => 1)
  have az (s : Finset ι) : L (a s) = 0 := by
    have hz : L (a s) ∈ P.map L := ⟨a s, ⟨Finsupp.indicator s (fun _ _ => 1), rfl⟩, rfl⟩
    simpa [hP] using hz
  have ha : Tendsto a atTop (𝓝 one) := by
    apply tendsto_pi_nhds.2
    intro i
    apply (tendsto_congr' ?_).2 (tendsto_const_nhds (x := one i))
    filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with s hs
    have hi : i ∈ s := hs (Finset.mem_singleton_self i)
    simp [a, Finsupp.indicator_apply, hi, one]
  exact tendsto_nhds_unique ((hL.tendsto one).comp ha)
    ((tendsto_congr (fun s => az s)).2 tendsto_const_nhds)

private theorem completed_pure {ι : Type u} (x : RealSequences ι)
    (f : WeakDual ℝ (RealSequences ι)) :
    (completedEvaluation ℝ (RealSequences ι) (ULift.{v} ℝ) x
      (↑(f ⊗ₜ[ℝ] (1 : ULift.{v} ℝ)))).down = f x := by
  let ev := tensorEvaluation ℝ (RealSequences ι) (ULift.{v} ℝ) x
  calc
    _ = (ev (f ⊗ₜ[ℝ] 1)).down := congrArg ULift.down
      (AddMonoidHom.extension_coe ev.toLinearMap.toAddMonoidHom ev.continuous (f ⊗ₜ[ℝ] 1))
    _ = _ := by
      simp [ev, tensorEvaluation, LinearMap.lsmul]
      rfl

set_option maxHeartbeats 800000 in
private theorem realizes_dual {ι : Type u} (L : RealSequences ι →ₗ[ℝ] ℝ) :
    ∃ t : Completion (WeakDual ℝ (RealSequences ι) ⊗[ℝ] ULift.{v} ℝ),
      ∀ x, (completedEvaluation ℝ (RealSequences ι) (ULift.{v} ℝ) x t).down = L x := by
  classical
  let E := RealSequences ι
  let W := ULift.{v} ℝ
  let A := WeakDual ℝ E
  let T := A ⊗[ℝ] W
  letI : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  letI : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  let φ : A →+ (E → ℝ) :=
    { toFun := fun f x => f x
      map_zero' := rfl
      map_add' := fun f g => rfl }
  have hφ : IsUniformInducing φ := AddMonoidHom.isUniformInducing_of_isInducing ⟨rfl⟩
  -- Order the test sets by inclusion to make the interpolants converge pointwise.
  have hex (s : Finset E) : ∃ f : A, ∀ x ∈ s, f x = L x := interpolate L s
  choose f hf using hex
  have hlim : Tendsto (φ ∘ f) atTop (𝓝 (L : E → ℝ)) := by
    apply tendsto_pi_nhds.2
    intro x
    apply (tendsto_congr' ?_).2 (tendsto_const_nhds (x := L x))
    filter_upwards [eventually_ge_atTop ({x} : Finset E)] with s hs
    exact hf s x (hs (Finset.mem_singleton_self x))
  have hcf : Cauchy (map f atTop) := hφ.cauchy_map_iff.1 (by simpa [map_map] using hlim.cauchy_map)
  let j : A →ₗ[ℝ] T := (TensorProduct.mk ℝ A W).flip 1
  have hj : Continuous j := by
    have h : WithSeminorms (projectiveSeminorms ℝ E W) := ⟨rfl⟩
    apply h.continuous_of_continuous_comp j
    intro p
    exact p.property.comp (continuous_id.prodMk (continuous_const (y := (1 : W))))
  have hju : UniformContinuous j :=
    uniformContinuous_addMonoidHom_of_continuous (f := j.toAddMonoidHom) hj
  let g : Finset E → Completion T := fun s => (j (f s) : T)
  have hcg : Cauchy (map g atTop) := by
    simpa only [g, map_map, Function.comp_def] using
      hcf.map ((Completion.uniformContinuous_coe T).comp hju)
  obtain ⟨t, ht⟩ := cauchy_map_iff_exists_tendsto.1 hcg
  refine ⟨t, fun x => ?_⟩
  let ev := completedEvaluation ℝ E W x
  have hev : Continuous ev := AddMonoidHom.continuous_extension _ _
  have heval (s : Finset E) : (ev (g s)).down = f s x := completed_pure x (f s)
  have ht' : Tendsto (fun s => (ev (g s)).down) atTop (𝓝 ((ev t).down)) :=
    ((continuous_uliftDown.comp hev).tendsto t).comp ht
  have hx : Tendsto (fun s => f s x) atTop (𝓝 (L x)) := (tendsto_pi_nhds.1 hlim) x
  exact tendsto_nhds_unique ht' ((tendsto_congr heval).2 hx)

private theorem nuclear_of_finite_sums {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E]
    (h : ∀ (B : Type u) [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
      (T : E →L[ℝ] B), ∃ (s : Finset ℕ) (f : ℕ → E →L[ℝ] ℝ) (y : ℕ → B),
        ∀ x, T x = ∑ n ∈ s, f n x • y n) : IsNuclear ℝ E := by
  intro B _ _ _ T
  obtain ⟨s, f, y, hT⟩ := h B T
  let m (n : ℕ) : ℝ := max 1 ‖y n‖
  have hm (n : ℕ) : 0 < m n := zero_lt_one.trans_le (le_max_left _ _)
  let a (n : ℕ) : ℝ := if n ∈ s then m n else 0
  let g (n : ℕ) : E →L[ℝ] ℝ := if n ∈ s then f n else 0
  let z (n : ℕ) : B := (m n)⁻¹ • y n
  let q (n : ℕ) : Seminorm ℝ E := (normSeminorm ℝ ℝ).comp (f n).toLinearMap
  let p : Seminorm ℝ E := ∑ n ∈ s, q n
  refine ⟨a, g, z, p, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hasSum_sum_of_ne_finset_zero (s := s) (f := fun n => ‖a n‖)
      (fun n hn => by simp [a, hn])).summable
  · exact Seminorm.continuous_finsetSum (fun n _ => (f n).continuous.norm)
  · intro n x
    by_cases hn : n ∈ s
    · simp only [g, if_pos hn]
      change q n x ≤ FunLike.coeAddMonoidHom _ _ _ (∑ i ∈ s, q i) x
      rw [map_sum, Finset.sum_apply]
      exact Finset.single_le_sum (fun i _ => apply_nonneg (q i) x) hn
    · simpa [g, hn] using apply_nonneg p x
  · intro n
    rw [show z n = (m n)⁻¹ • y n from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hm n).le), ← div_eq_inv_mul]
    exact (div_le_one (hm n)).2 (le_max_right _ _)
  · intro x
    have hzero : ∀ n ∉ s, (a n * g n x) • z n = 0 := fun n hn => by simp [a, hn]
    have hs : HasSum (fun n => (a n * g n x) • z n)
        (∑ n ∈ s, (a n * g n x) • z n) := hasSum_sum_of_ne_finset_zero hzero
    convert hs using 1
    rw [hT x]
    apply Finset.sum_congr rfl
    intro n hn
    rw [show a n = m n by simp [a, hn], show g n = f n by simp [g, hn],
      show z n = (m n)⁻¹ • y n from rfl, smul_smul, mul_comm (m n), mul_assoc,
      mul_inv_cancel₀ (hm n).ne', mul_one]

private theorem nuclear_sequences : IsNuclear ℝ (RealSequences (ULift.{u} ℕ)) := by
  apply nuclear_of_finite_sums
  intro B _ _ _ T
  classical
  have hball : T ⁻¹' Metric.ball (0 : B) 1 ∈ 𝓝 (0 : RealSequences (ULift.{u} ℕ)) :=
    T.continuous.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds (0 : B) zero_lt_one)
  rw [nhds_pi] at hball
  obtain ⟨s, U, hU, hsub⟩ := Filter.mem_pi'.1 hball
  -- Arbitrary scaling of a vector vanishing on s stays inside the chosen cylinder.
  have hz (z : RealSequences (ULift.{u} ℕ)) (h : ∀ n ∈ s, z n = 0) : T z = 0 := by
    by_contra hne
    let c := ‖T z‖⁻¹
    have hcz : c • z ∈ (s : Set (ULift.{u} ℕ)).pi U := by
      intro i hi
      have hUi := mem_of_mem_nhds (hU i)
      simpa [Pi.smul_apply, h i hi] using hUi
    have hlt : ‖T (c • z)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hsub hcz
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)] at hlt
    exact (lt_irrefl 1 hlt)
  let t : Finset ℕ := s.image ULift.down
  have ht (n : ℕ) : n ∈ t ↔ ULift.up n ∈ s := by simp [t, Finset.mem_image, ULift.down_inj]
  refine ⟨t, (fun n => ContinuousLinearMap.proj (ULift.up n)),
    (fun n => T (Pi.single (ULift.up n) 1)), fun x => ?_⟩
  let x' : RealSequences (ULift.{u} ℕ) := ∑ n ∈ t, x (ULift.up n) • Pi.single (ULift.up n) 1
  have hx' (i : ULift.{u} ℕ) (hi : i ∈ s) : x' i = x i := by
    have hit : i.down ∈ t := (ht _).2 (by simpa using hi)
    dsimp [x']
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i.down hit]
    · simp
    · intro j hj hji
      have hne : i ≠ ULift.up j := fun h => hji ((congrArg ULift.down h).symm)
      simp [Pi.single_eq_of_ne hne]
  have hdiff := hz (x - x') (fun i hi => by simp [hx' i hi])
  rw [map_sub, sub_eq_zero] at hdiff
  rw [hdiff]
  simp [x', map_sum]

private theorem nuclear_scalar_lift : IsNuclear ℝ (ULift.{v} ℝ) := by
  apply nuclear_of_finite_sums
  intro B _ _ _ T
  refine ⟨{0}, (fun _ => ContinuousLinearEquiv.ulift.toContinuousLinearMap),
    (fun _ => T (ULift.up 1)), fun x => ?_⟩
  simp only [Finset.sum_singleton]
  change T x = x.down • T (ULift.up 1)
  rw [← map_smul]
  congr 1
  exact ULift.ext _ _ (by simp)

private theorem evaluation_obstruction {ι : Type u} [Infinite ι]
    (e : Completion (WeakDual ℝ (RealSequences ι) ⊗[ℝ] ULift.{v} ℝ) →
      (RealSequences ι →L[ℝ] ULift.{v} ℝ))
    (he : ∀ t x, e t x = completedEvaluation ℝ (RealSequences ι) (ULift.{v} ℝ) x t) : False := by
  obtain ⟨L, hL⟩ := exists_discontinuous_dual (ι := ι)
  obtain ⟨t, ht⟩ := realizes_dual.{u,v} L
  refine hL ((continuous_uliftDown.comp (e t).continuous).congr fun x => ?_)
  exact (congrArg ULift.down (he t x)).trans (ht x)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_81635.main) := by
  intro h
  obtain ⟨e, he⟩ := h ℝ (RealSequences (ULift ℕ)) (ULift ℝ) nuclear_sequences nuclear_scalar_lift
  exact evaluation_obstruction (fun t => e t) he
