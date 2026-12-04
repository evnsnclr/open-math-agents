import OMAStatements.S_mo_237668

/-
Crux. For every complex Banach space E, every complex-linear map T : E → E,
all bounded complex-linear maps L, R : E → E, and all nonnegative constants
kL, kR, suppose that for every x, x' ∈ E,
dist x x' ≤ kL * dist (L x) (L x') and dist x x' ≤ kR * dist (R x) (R x').
Suppose also that T (L a) = R (T a) for every a ∈ E. For every sequence
u : ℕ → E and every y ∈ E, if u tends to zero and n ↦ T (u n) tends to y,
then there exists z ∈ E with R z = y.
-/

open scoped Topology NNReal TensorProduct InnerProductSpace
open Filter

private lemma pow_antilipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : E →L[ℂ] E) {k : ℝ≥0} (hS : AntilipschitzWith k S) (n : ℕ) :
    AntilipschitzWith (k ^ n) (S ^ n : E →L[ℂ] E) := by
  induction n with
  | zero =>
    intro x y
    simp
  | succ n ih =>
    intro x y
    simpa only [pow_succ', mul_apply_eq_comp, Function.comp_def, mul_comm k] using
      (hS.comp ih) x y

private lemma exists_small_input_large_output {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →ₗ[ℂ] E) (P : E →L[ℂ] E) (Q : E →L[ℂ] F)
    (u : ℕ → E) (y : E) (hu : Tendsto u atTop (𝓝 0))
    (hy : Tendsto (fun i => T (u i)) atTop (𝓝 y))
    (hne : Q y ≠ 0) (ε M : ℝ) (hε : 0 < ε) :
    ∃ a, ‖P a‖ ≤ ε ∧ M < ‖Q (T a)‖ := by
  let c : ℝ := (max M 0 + 1) / ‖Q y‖
  have hd : 0 < ‖Q y‖ := norm_pos_iff.mpr hne
  have hc : 0 < c := div_pos (by linarith [le_max_right M 0]) hd
  have hbig : M < ‖Q ((c : ℂ) • y)‖ := by
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    change M < (max M 0 + 1) / ‖Q y‖ * ‖Q y‖
    rw [div_mul_cancel₀ _ hd.ne']
    linarith [le_max_left M 0]
  have hzero : Tendsto (fun i => P ((c : ℂ) • u i)) atTop (𝓝 0) := by
    have h := (P.continuous.tendsto ((c : ℂ) • (0 : E))).comp
      (tendsto_const_nhds.smul hu : Tendsto (fun i => (c : ℂ) • u i) atTop (𝓝 ((c : ℂ) • (0 : E))))
    simpa only [smul_zero, map_zero, Function.comp_def] using h
  have hout : Tendsto (fun i => ‖Q (T ((c : ℂ) • u i))‖) atTop (𝓝 ‖Q ((c : ℂ) • y)‖) := by
    have h := ((Q.continuous.tendsto _).comp (tendsto_const_nhds.smul hy :
      Tendsto (fun i => (c : ℂ) • T (u i)) atTop (𝓝 ((c : ℂ) • y)))).norm
    simpa only [map_smul, Function.comp_def] using h
  have hsmall := hzero.norm.eventually_lt_const (by simpa using hε : ‖(0 : E)‖ < ε)
  obtain ⟨i, hi, hi'⟩ := (hsmall.and (hout.eventually_const_lt hbig)).exists
  exact ⟨(c : ℂ) • u i, hi.le, hi'⟩

private lemma separating_mem_range {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →ₗ[ℂ] E) (L R : E →L[ℂ] E) (kL kR : ℝ≥0)
    (hL : AntilipschitzWith kL L) (hR : AntilipschitzWith kR R)
    (hcomm : ∀ a : E, T (L a) = R (T a))
    (u : ℕ → E) (y : E) (hu : Tendsto u atTop (𝓝 0))
    (hy : Tendsto (fun i => T (u i)) atTop (𝓝 y)) :
    y ∈ Set.range R := by
  classical
  by_contra hnot
  have hcomm_pow (n : ℕ) (a : E) : T ((L ^ n) a) = (R ^ n) (T a) := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ', mul_apply_eq_comp, hcomm, ih]
  let S (n : ℕ) : Submodule ℂ E := (R ^ (n + 1) : E →L[ℂ] E).toLinearMap.range
  let Q (n : ℕ) : E →L[ℂ] E ⧸ S n := (S n).mkQL
  have hchoose (n : ℕ) (p : E) :
      ∃ a, ‖(L ^ n) a‖ ≤ (1 / 2 : ℝ) ^ n ∧
        (n : ℝ) + ‖p‖ < ‖Q n ((R ^ n) (T a))‖ := by
    let : IsClosed (S n : Set E) :=
      (pow_antilipschitz R hR (n + 1)).isClosed_range (R ^ (n + 1)).uniformContinuous
    have hne : Q n ((R ^ n) y) ≠ 0 := by
      intro hz
      have hm : (R ^ n) y ∈ S n := (Submodule.Quotient.mk_eq_zero (S n)).mp hz
      obtain ⟨z, hz⟩ := hm
      change (R ^ (n + 1)) z = (R ^ n) y at hz
      rw [pow_succ, mul_apply_eq_comp] at hz
      exact hnot ⟨z, (pow_antilipschitz R hR n).injective hz⟩
    exact exists_small_input_large_output T (L ^ n) ((Q n).comp (R ^ n)) u y hu hy hne _ _ (by positivity)
  -- Each term dominates the image of the preceding partial sum in the corresponding quotient.
  choose a ha using hchoose
  let p : ℕ → E := Nat.rec 0 fun n p => p + (L ^ n) (a n (T p))
  let f (n : ℕ) : E := (L ^ n) (a n (T (p n)))
  have hp (n : ℕ) : p n = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp [p]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
  have hs : Summable f := by
    apply Summable.of_norm_bounded (g := fun n => (1 / 2 : ℝ) ^ n)
    · apply summable_geometric_of_norm_lt_one
      norm_num
    · exact fun n => (ha n (T (p n))).1
  let x : E := ∑' n, f n
  have hout (n : ℕ) : (n : ℝ) < ‖T x‖ := by
    -- The tail stays in the closed range of the input shift.
    have htail : (∑' i : ℕ, f (i + (n + 1))) ∈
        (L ^ (n + 1) : E →L[ℂ] E).toLinearMap.range := by
      apply tsum_mem
      · exact (pow_antilipschitz L hL (n + 1)).isClosed_range (L ^ (n + 1)).uniformContinuous
      · intro i
        refine ⟨(L ^ i) (a (i + (n + 1)) (T (p (i + (n + 1))))), ?_⟩
        change (L ^ (n + 1)) ((L ^ i) _) = (L ^ (i + (n + 1))) _
        rw [← mul_apply_eq_comp, ← pow_add, Nat.add_comm (n + 1) i]
    obtain ⟨z, hz⟩ := htail
    change (L ^ (n + 1)) z = _ at hz
    have hx : x = p n + f n + (L ^ (n + 1)) z := by
      rw [hz, hp n]
      rw [← Finset.sum_range_succ]
      exact (hs.sum_add_tsum_nat_add (n + 1)).symm
    have hz' : Q n ((R ^ (n + 1)) (T z)) = 0 :=
      (Submodule.Quotient.mk_eq_zero (S n)).mpr ⟨T z, rfl⟩
    have heq : Q n (T x) = Q n (T (p n)) + Q n ((R ^ n) (T (a n (T (p n))))) := by
      rw [hx, map_add, map_add, map_add, map_add]
      simp only [f, hcomm_pow, hz', add_zero]
    have hbound (v : E) : ‖Q n v‖ ≤ ‖v‖ := Submodule.Quotient.norm_mk_le (S n) v
    have htri : ‖Q n ((R ^ n) (T (a n (T (p n)))))‖ ≤ ‖T x‖ + ‖T (p n)‖ := by
      rw [eq_sub_of_add_eq' heq.symm]
      exact (norm_sub_le _ _).trans (add_le_add (hbound _) (hbound _))
    linarith [(ha n (T (p n))).2]
  obtain ⟨n, hn⟩ := exists_nat_gt ‖T x‖
  exact (not_lt_of_ge hn.le) (hout n)

private lemma spatial_sections {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
    (j : (A ⊗[ℂ] A) →⋆ₙₐ[ℂ] B) (hj : OMA.S_mo_237668.IsSpatialTensorSquare A B j)
    (e : B →⋆ₙₐ[ℂ] A) (he : Function.Injective e) :
    ∃ F : A →L[ℂ] (A →L[ℂ] A),
      (∀ b a, F b a = e (j (a ⊗ₜ[ℂ] b))) ∧
      ∀ b : A, b ≠ 0 → ∃ k : ℝ≥0, AntilipschitzWith k (F b) := by
  obtain ⟨-, -, H, K, instH, instIH, instCH, instK, instIK, instCK,
    π, σ, v, hπ, hσ, hv, hi, hact⟩ := hj
  have hπi := NonUnitalStarAlgHom.isometry π hπ
  have hσi := NonUnitalStarAlgHom.isometry σ hσ
  have hei := NonUnitalStarAlgHom.isometry e he
  have hvnorm (x y : H) : ‖v (x ⊗ₜ[ℂ] y)‖ = ‖x‖ * ‖y‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow]
    apply Complex.ofReal_injective
    push_cast
    simpa only [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] using hi x y x y
  let V₁ (y : H) : H →L[ℂ] K :=
    (v.comp ((TensorProduct.mk ℂ H H).flip y)).mkContinuous ‖y‖
      (fun x => by
        change ‖v (x ⊗ₜ[ℂ] y)‖ ≤ ‖y‖ * ‖x‖
        rw [hvnorm, mul_comm])
  let V₂ (x : H) : H →L[ℂ] K :=
    (v.comp (TensorProduct.mk ℂ H H x)).mkContinuous ‖x‖ (fun y => (hvnorm x y).le)
  have hdet (s t : B)
      (hh : ∀ x y : H, σ s (v (x ⊗ₜ[ℂ] y)) = σ t (v (x ⊗ₜ[ℂ] y))) : s = t := by
    apply hσ
    apply ContinuousLinearMap.ext
    have h : (σ s : K → K) ∘ v = (σ t : K → K) ∘ v := by
      funext z
      change σ s (v z) = σ t (v z)
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => exact hh x y
      | add z w hz hw => simp only [map_add, hz, hw]
    exact congrFun (hv.equalizer (σ s).continuous (σ t).continuous h)
  let J : A →ₗ[ℂ] A →ₗ[ℂ] B := (TensorProduct.mk ℂ A A).compr₂ (j : (A ⊗[ℂ] A) →ₗ[ℂ] B)
  have hc₁ (b : A) : Continuous (J.flip b) := by
    apply (J.flip b).continuous_of_seq_closed_graph
    intro u a w hu hw
    apply hdet
    intro x y
    have h₁ : Tendsto (fun n => σ (J.flip b (u n)) (v (x ⊗ₜ[ℂ] y))) atTop
        (𝓝 (σ w (v (x ⊗ₜ[ℂ] y)))) :=
      ((ContinuousLinearMap.apply ℂ K (v (x ⊗ₜ[ℂ] y))).continuous.tendsto (σ w)).comp
        ((hσi.continuous.tendsto w).comp hw)
    have h₂ : Tendsto (fun n => σ (J.flip b (u n)) (v (x ⊗ₜ[ℂ] y))) atTop
        (𝓝 (σ (J.flip b a) (v (x ⊗ₜ[ℂ] y)))) := by
      change Tendsto (fun n => σ (j (u n ⊗ₜ[ℂ] b)) (v (x ⊗ₜ[ℂ] y))) atTop
        (𝓝 (σ (j (a ⊗ₜ[ℂ] b)) (v (x ⊗ₜ[ℂ] y))))
      simp only [hact]
      exact ((V₁ (π b y)).continuous.tendsto (π a x)).comp
        (((ContinuousLinearMap.apply ℂ H x).continuous.tendsto (π a)).comp
          ((hπi.continuous.tendsto a).comp hu))
    exact tendsto_nhds_unique h₁ h₂
  have hc₂ (a : A) : Continuous (J a) := by
    apply (J a).continuous_of_seq_closed_graph
    intro u b w hu hw
    apply hdet
    intro x y
    have h₁ : Tendsto (fun n => σ (J a (u n)) (v (x ⊗ₜ[ℂ] y))) atTop
        (𝓝 (σ w (v (x ⊗ₜ[ℂ] y)))) :=
      ((ContinuousLinearMap.apply ℂ K (v (x ⊗ₜ[ℂ] y))).continuous.tendsto (σ w)).comp
        ((hσi.continuous.tendsto w).comp hw)
    have h₂ : Tendsto (fun n => σ (J a (u n)) (v (x ⊗ₜ[ℂ] y))) atTop
        (𝓝 (σ (J a b) (v (x ⊗ₜ[ℂ] y)))) := by
      change Tendsto (fun n => σ (j (a ⊗ₜ[ℂ] u n)) (v (x ⊗ₜ[ℂ] y))) atTop
        (𝓝 (σ (j (a ⊗ₜ[ℂ] b)) (v (x ⊗ₜ[ℂ] y))))
      simp only [hact]
      exact ((V₂ (π a x)).continuous.tendsto (π b y)).comp
        (((ContinuousLinearMap.apply ℂ H y).continuous.tendsto (π b)).comp
          ((hπi.continuous.tendsto b).comp hu))
    exact tendsto_nhds_unique h₁ h₂
  let U : A →ₗ[ℂ] (A →L[ℂ] B) :=
    { toFun := fun b => ⟨J.flip b, hc₁ b⟩
      map_add' := fun b c => ContinuousLinearMap.ext fun a => by
        change J.flip (b + c) a = J.flip b a + J.flip c a
        simp
      map_smul' := fun c b => ContinuousLinearMap.ext fun a => by
        change J.flip (c • b) a = c • J.flip b a
        simp }
  -- Evaluation at each vector detects the graph of the operator-valued map.
  have hU : Continuous U := by
    apply U.continuous_of_seq_closed_graph
    intro u b w hu hw
    apply ContinuousLinearMap.ext
    intro a
    have h₁ : Tendsto (fun n => U (u n) a) atTop (𝓝 (w a)) :=
      ((ContinuousLinearMap.apply ℂ B a).continuous.tendsto w).comp hw
    have h₂ : Tendsto (fun n => U (u n) a) atTop (𝓝 (U b a)) := (hc₂ a).tendsto b |>.comp hu
    exact tendsto_nhds_unique h₁ h₂
  let eL : B →L[ℂ] A := ⟨(e : B →ₗ[ℂ] A), hei.continuous⟩
  let F : A →L[ℂ] (A →L[ℂ] A) :=
    (ContinuousLinearMap.compL ℂ A B A eL).comp ⟨U, hU⟩
  refine ⟨F, fun b a => rfl, ?_⟩
  intro b hb
  have hπb : π b ≠ 0 := fun h => hb (hπ (h.trans (map_zero π).symm))
  obtain ⟨y, hy⟩ : ∃ y : H, π b y ≠ 0 := by
    by_contra! hh
    exact hπb (ContinuousLinearMap.ext fun y => hh y)
  let k : ℝ≥0 := ‖y‖₊ / ‖π b y‖₊
  have hlower (a : A) : ‖a‖ ≤ (k : ℝ) * ‖F b a‖ := by
    have hh : ‖π a‖ ≤ (k : ℝ) * ‖j (a ⊗ₜ[ℂ] b)‖ := by
      apply (π a).opNorm_le_bound (by positivity)
      intro x
      have hvec := (σ (j (a ⊗ₜ[ℂ] b))).le_opNorm (v (x ⊗ₜ[ℂ] y))
      rw [hact, hvnorm, hvnorm, NonUnitalStarAlgHom.norm_map σ hσ] at hvec
      change ‖π a x‖ ≤ (‖y‖ / ‖π b y‖) * ‖j (a ⊗ₜ[ℂ] b)‖ * ‖x‖
      have hd : 0 < ‖π b y‖ := norm_pos_iff.mpr hy
      calc
        ‖π a x‖ ≤ ‖j (a ⊗ₜ[ℂ] b)‖ * (‖x‖ * ‖y‖) / ‖π b y‖ :=
          (le_div_iff₀ hd).2 hvec
        _ = _ := by ring
    change ‖a‖ ≤ (k : ℝ) * ‖e (j (a ⊗ₜ[ℂ] b))‖
    rwa [NonUnitalStarAlgHom.norm_map π hπ, ← NonUnitalStarAlgHom.norm_map e he] at hh
  refine ⟨k, AntilipschitzWith.of_le_mul_dist ?_⟩
  intro a a'
  simpa only [dist_eq_norm, map_sub] using hlower (a - a')

private lemma rank_one_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : E →ₗ[ℂ] E) (F : E →L[ℂ] (E →L[ℂ] E))
    (hcomm : ∀ b a : E, T (F b a) = F (T b) (T a))
    (c : E) (hc : T c ≠ 0) (hrank : ∀ a : E, ∃ t : ℂ, T a = t • T c) (b : E) :
    ‖F (T b) (T c)‖ ≤ ‖F b‖ * ‖T c‖ := by
  obtain ⟨r, hr⟩ := hrank (F b c)
  rw [hcomm] at hr
  have heig (a : E) : T (F b a) = r • T a := by
    obtain ⟨t, ht⟩ := hrank a
    rw [hcomm, ht, map_smul, hr, smul_smul, smul_smul, mul_comm t r]
  -- An eigenvalue on the range of T is bounded by the norm of the input operator.
  have hle : ‖r‖ ≤ ‖F b‖ := by
    by_contra! hgt
    have hn : 0 < ‖r‖ := (norm_nonneg _).trans_lt hgt
    have hsmall : ‖r⁻¹ • F b‖ < 1 := by
      rw [norm_smul, norm_inv, ← div_eq_inv_mul]
      exact (div_lt_one hn).2 hgt
    obtain ⟨v, hv⟩ := isUnit_one_sub_of_norm_lt_one hsmall
    have hkill (a : E) : T ((1 - r⁻¹ • F b : E →L[ℂ] E) a) = 0 := by
      rw [sub_apply, one_apply_eq_self,
        smul_apply, map_sub, map_smul, heig, smul_smul,
        inv_mul_cancel₀ (norm_pos_iff.mp hn), one_smul, sub_self]
    have hvc : (1 - r⁻¹ • F b : E →L[ℂ] E) ((↑v⁻¹ : E →L[ℂ] E) c) = c := by
      rw [← hv, ← mul_apply_eq_comp, Units.mul_inv, one_apply_eq_self]
    exact hc (hvc ▸ hkill ((↑v⁻¹ : E →L[ℂ] E) c))
  rw [hr, norm_smul]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

theorem OMA.solution : type_of% @OMA.S_mo_237668.main := by
  intro A B _ _ j hj e he T hT _
  obtain ⟨F, hF, hanti⟩ := spatial_sections j hj e he.1
  have hcomm (b a : A) : T (F b a) = F (T b) (T a) := by
    simp only [hF, hT]
  have hzero (u : ℕ → A) (y : A) (hu : Tendsto u atTop (𝓝 0))
      (hy : Tendsto (fun n => T (u n)) atTop (𝓝 y)) : y = 0 := by
    by_contra hyne
    have hmem (b : A) (hb : T b ≠ 0) : y ∈ Set.range (F (T b)) := by
      have hb' : b ≠ 0 := fun h => hb (h ▸ map_zero T)
      obtain ⟨kL, hL⟩ := hanti b hb'
      obtain ⟨kR, hR⟩ := hanti (T b) hb
      exact separating_mem_range T (F b) (F (T b)) kL kR hL hR (hcomm b) u y hu hy
    obtain ⟨c, hc⟩ : ∃ c : A, T c ≠ 0 := by
      by_contra! h
      apply hyne
      exact tendsto_nhds_unique hy (by simpa only [h] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : A)) atTop (𝓝 0)))
    obtain ⟨a, ha⟩ := hmem c hc
    have hane : a ≠ 0 := by
      intro h
      apply hyne
      exact ha.symm.trans (h ▸ map_zero (F (T c)))
    -- Slicing the common output tensor forces the range of T to be one-dimensional.
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hane
    have hrank (b : A) : ∃ t : ℂ, T b = t • T c := by
      by_cases hb : T b = 0
      · exact ⟨0, by simpa using hb⟩
      obtain ⟨a', ha'⟩ := hmem b hb
      have hrel : a ⊗ₜ[ℂ] T c = a' ⊗ₜ[ℂ] T b := by
        apply hj.1
        apply he.1
        simpa only [← hF] using ha.trans ha'.symm
      have hh : T c = φ a' • T b := by
        have h := congrArg (fun z : A ⊗[ℂ] A =>
          TensorProduct.lid ℂ A (TensorProduct.map φ LinearMap.id z)) hrel
        simpa only [TensorProduct.map_tmul, TensorProduct.lid_tmul, LinearMap.id_apply, hφ,
          one_smul] using h
      have hne : φ a' ≠ 0 := fun h => hc (hh.trans (h ▸ zero_smul ℂ (T b)))
      refine ⟨(φ a')⁻¹, ?_⟩
      rw [hh, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hbound (b : A) : ‖F (T b) (T c)‖ ≤ ‖F b‖ * ‖T c‖ :=
      rank_one_bound T F hcomm c hc hrank b
    have hleft : Tendsto (fun n => ‖F (T (u n)) (T c)‖) atTop (𝓝 ‖F y (T c)‖) :=
      (((ContinuousLinearMap.apply ℂ A (T c)).continuous.tendsto (F y)).comp
        ((F.continuous.tendsto y).comp hy)).norm
    have hright : Tendsto (fun n => ‖F (u n)‖ * ‖T c‖) atTop (𝓝 0) := by
      simpa only [map_zero, norm_zero, zero_mul, Function.comp_def] using
        (((F.continuous.tendsto 0).comp hu).norm.mul_const ‖T c‖)
    have hz : F y (T c) = 0 :=
      norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' hleft hright (fun n => hbound (u n)))
    obtain ⟨k, hk⟩ := hanti y hyne
    exact hc (hk.injective (hz.trans (map_zero (F y)).symm))
  have hcont : Continuous T := by
    apply T.continuous_of_seq_closed_graph
    intro u a y hu hy
    have h₁ : Tendsto (fun n => u n - a) atTop (𝓝 0) := by
      simpa only [sub_self] using hu.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => a) atTop (𝓝 a))
    have h₂ : Tendsto (fun n => T (u n - a)) atTop (𝓝 (y - T a)) := by
      simpa only [map_sub, Function.comp_def] using hy.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => T a) atTop (𝓝 (T a)))
    exact sub_eq_zero.mp (hzero _ _ h₁ h₂)
  let U : A →L[ℂ] A := ⟨T, hcont⟩
  exact ⟨‖U‖, norm_nonneg _, fun a => U.le_opNorm a⟩
