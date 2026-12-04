import OMAStatements.S_mo_96308

/-
Crux (analytic spectral splitting). For every pair of finite index types ι, κ,
every a : ℝ, every d : ι ⊕ κ → ℂ satisfying d (Sum.inl i) ≠ d (Sum.inr j)
for all i : ι and j : κ, and every H : ℝ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ
analytic at a with H a = Matrix.diagonal d, there exists a matrix curve V
analytic at a, with V a = 1 and V t unitary for every t : ℝ, such that
for all t in some neighborhood of a and all i : ι and j : κ,
(star (V t) * H t * V t) (Sum.inl i) (Sum.inr j) = 0.
-/

open scoped Matrix Matrix.Norms.Operator ContDiff Topology BigOperators
open Matrix Filter Set
open NormedSpace

noncomputable section

local instance matrixTopology {ι κ : Type} [Fintype ι] [Fintype κ] :
    TopologicalSpace (Matrix ι κ ℂ) :=
  (Matrix.linftyOpNormedAddCommGroup (m := ι) (n := κ) (α := ℂ)).toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

private def entryCLM {ι κ : Type} [Fintype ι] [Fintype κ]
    (i : ι) (j : κ) : Matrix ι κ ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

private theorem analyticEntry {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] {f : E → Matrix ι κ ℂ} {a : E}
    (hf : AnalyticAt ℝ f a) (i : ι) (j : κ) :
    AnalyticAt ℝ (fun t => f t i j) a :=
  ((entryCLM i j).analyticAt _).comp hf

private theorem analyticMatrix {E ι κ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {f : E → Matrix ι κ ℂ} {a : E}
    (hf : ∀ i j, AnalyticAt ℝ (fun t => f t i j) a) :
    AnalyticAt ℝ f a := by
  have h : AnalyticAt ℝ (fun t => ∑ i : ι, ∑ j : κ, f t i j •
      (Matrix.single i j (1 : ℂ))) a :=
    Finset.univ.analyticAt_fun_sum fun i _ =>
      Finset.univ.analyticAt_fun_sum fun j _ => (hf i j).smul analyticAt_const
  convert h using 1
  funext t
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, ite_and]
  simp

private theorem analyticStar {ι : Type} [Fintype ι] [DecidableEq ι]
    {f : ℝ → Matrix ι ι ℂ} {a : ℝ} (hf : AnalyticAt ℝ f a) :
    AnalyticAt ℝ (fun t => star (f t)) a := by
  refine analyticMatrix fun i j => ?_
  exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp (analyticEntry hf j i)

local instance matrixContinuousStar {ι : Type} [Fintype ι] [DecidableEq ι] :
    ContinuousStar (Matrix ι ι ℂ) where
  continuous_star := continuous_iff_continuousAt.mpr fun A => by
    have h : AnalyticAt ℝ (fun M : Matrix ι ι ℂ => star M) A := by
      refine analyticMatrix fun i j => ?_
      exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).analyticAt _).comp ((entryCLM j i).analyticAt A)
    exact h.continuousAt

private def skewBlocks {ι κ : Type} [Fintype ι] [Fintype κ] :
    Matrix ι κ ℂ →L[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => fromBlocks 0 X (-Xᴴ) 0
      map_add' := by
        intro X Y
        ext i j
        cases i <;> cases j <;> simp [add_comm]
      map_smul' := by
        intro r X
        ext i j
        cases i <;> cases j <;> simp }

private theorem skewBlocks_apply {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℂ) : skewBlocks X = fromBlocks 0 X (-Xᴴ) 0 := rfl

private theorem skewBlocks_star {ι κ : Type} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℂ) : star (skewBlocks X) = -skewBlocks X := by
  rw [Matrix.star_eq_conjTranspose, skewBlocks_apply]
  ext i j
  cases i <;> cases j <;> simp

private def upperBlock {ι κ : Type} [Fintype ι] [Fintype κ] :
    Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ →L[ℝ] Matrix ι κ ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M.submatrix Sum.inl Sum.inr
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem upperBlock_apply {ι κ : Type} [Fintype ι] [Fintype κ]
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (i : ι) (j : κ) :
    upperBlock M i j = M (Sum.inl i) (Sum.inr j) := rfl

private theorem analyticSplit {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (a : ℝ) (d : ι ⊕ κ → ℂ)
    (hd : ∀ i j, d (Sum.inl i) ≠ d (Sum.inr j))
    (H : ℝ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (hH : AnalyticAt ℝ H a)
    (hD : H a = diagonal d) :
    ∃ V : ℝ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ,
      AnalyticAt ℝ V a ∧ V a = 1 ∧ (∀ t, V t ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ) ∧
      (∀ᶠ t in 𝓝 a, ∀ i j, (star (V t) * H t * V t) (Sum.inl i) (Sum.inr j) = 0) := by
  let F : ℝ × Matrix ι κ ℂ → Matrix ι κ ℂ := fun p =>
    upperBlock (exp (-skewBlocks p.2) * H p.1 * exp (skewBlocks p.2))
  have ha : AnalyticAt ℝ F (a, 0) := by
    have hs : AnalyticAt ℝ (fun p : ℝ × Matrix ι κ ℂ => p.2) (a, 0) := analyticAt_snd
    have hK : AnalyticAt ℝ (fun p : ℝ × Matrix ι κ ℂ => skewBlocks p.2) (a, 0) :=
      ((skewBlocks : Matrix ι κ ℂ →L[ℝ] _).analyticAt _).comp hs
    exact ((upperBlock : _ →L[ℝ] Matrix ι κ ℂ).analyticAt _).comp
      (((exp_analytic _).comp hK.neg).mul (hH.comp analyticAt_fst) |>.mul
        ((exp_analytic _).comp hK))
  have hzero : F (a, 0) = 0 := by
    ext i j
    simp [F, hD, upperBlock_apply]
  have hinv : (fderiv ℝ F (a, 0) ∘L .inr ℝ ℝ (Matrix ι κ ℂ)).IsInvertible := by
    let D := fderiv ℝ F (a, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (Matrix ι κ ℂ)
    have hb := (hasFDerivAt_const a (0 : Matrix ι κ ℂ)).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) (0 : Matrix ι κ ℂ))
    have hslice := ha.differentiableAt.hasFDerivAt.comp (0 : Matrix ι κ ℂ) hb
    let K : Matrix ι κ ℂ →L[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := skewBlocks
    have hp := hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)
    have hm := hp
    rw [← map_zero K] at hp
    rw [← map_zero (-K)] at hm
    have hplus := hp.comp (0 : Matrix ι κ ℂ) K.hasFDerivAt
    have hminus := hm.comp (0 : Matrix ι κ ℂ) (-K).hasFDerivAt
    have hraw := upperBlock.hasFDerivAt.comp 0 ((hminus.mul_const' (H a)).mul' hplus)
    have hD' := hslice.unique hraw
    have hformula (X : Matrix ι κ ℂ) (i : ι) (j : κ) :
        D X i j = (d (Sum.inl i) - d (Sum.inr j)) * X i j := by
      change ((fderiv ℝ F (a, 0)) ∘L ContinuousLinearMap.prod 0 (.id ℝ _)) X i j = _
      rw [hD']
      simp [K, hD, upperBlock_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, skewBlocks_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul] <;> ring
    have hinj : Function.Injective D := by
      intro X Y hXY
      ext i j
      have he := congrArg (fun M : Matrix ι κ ℂ => M i j) hXY
      rw [hformula, hformula] at he
      exact mul_left_cancel₀ (sub_ne_zero.mpr (hd i j)) he
    let e := LinearEquiv.ofBijective D.toLinearMap
      ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
    exact ⟨e.toContinuousLinearEquiv, by ext X; rfl⟩
  let hc : ContDiffAt ℝ ω F (a, 0) := ha.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let u := hc.implicitFunction hn hinv
  have hu : AnalyticAt ℝ u a :=
    (hc.contDiffAt_implicitFunction hn hinv).analyticAt
  have hu0 : u a = 0 := hc.implicitFunction_apply_self hn hinv
  let V : ℝ → Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := fun t => exp (skewBlocks (u t))
  have hKu : AnalyticAt ℝ (fun t => (skewBlocks : Matrix ι κ ℂ →L[ℝ] _) (u t)) a :=
    ((skewBlocks : Matrix ι κ ℂ →L[ℝ] _).analyticAt (u a)).comp hu
  refine ⟨V, (exp_analytic _).comp hKu, ?_, ?_, ?_⟩
  · simp [V, hu0]
  · intro t
    exact exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (skewBlocks_star _))
  · filter_upwards [hc.eventually_apply_implicitFunction hn hinv] with t ht
    rw [hzero] at ht
    intro i j
    have hij := congrArg (fun M : Matrix ι κ ℂ => M i j) ht
    simpa [F, V, u, upperBlock_apply, star_exp, skewBlocks_star] using hij

private def HasDiagonalization {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : ℝ → Matrix ι ι ℂ) (a : ℝ) : Prop :=
  ∃ U : ℝ → Matrix ι ι ℂ, AnalyticAt ℝ U a ∧
    ∀ᶠ t in 𝓝 a, U t ∈ Matrix.unitaryGroup ι ℂ ∧ (star (U t) * H t * U t).IsDiag

private theorem analyticReindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) {f : ℝ → Matrix ι ι ℂ} {a : ℝ}
    (hf : AnalyticAt ℝ f a) :
    AnalyticAt ℝ (fun t => reindexAlgEquiv ℝ ℂ e (f t)) a :=
  analyticMatrix fun i j => analyticEntry hf (e.symm i) (e.symm j)

private theorem reindexStar {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    reindexAlgEquiv ℝ ℂ e (star M) = star (reindexAlgEquiv ℝ ℂ e M) := by
  ext i j
  rfl

private theorem analyticBlockDiagonal {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {f : ℝ → Matrix ι ι ℂ} {g : ℝ → Matrix κ κ ℂ} {a : ℝ}
    (hf : AnalyticAt ℝ f a) (hg : AnalyticAt ℝ g a) :
    AnalyticAt ℝ (fun t => fromBlocks (f t) 0 0 (g t)) a := by
  refine analyticMatrix ?_
  rintro (i | i) (j | j)
  · exact analyticEntry hf i j
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticEntry hg i j

private theorem blockUnitary {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {P : Matrix ι ι ℂ} {Q : Matrix κ κ ℂ}
    (hP : P ∈ Matrix.unitaryGroup ι ℂ) (hQ : Q ∈ Matrix.unitaryGroup κ ℂ) :
    fromBlocks P 0 0 Q ∈ Matrix.unitaryGroup (ι ⊕ κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hP hQ ⊢
  rw [Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose]
  simp [fromBlocks_multiply, ← Matrix.star_eq_conjTranspose, hP, hQ, fromBlocks_one]

private theorem diagonalizeNonscalar {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (H : ℝ → Matrix ι ι ℂ) (hH : AnalyticAt ℝ H a)
    (hHerm : ∀ᶠ t in 𝓝 a, (H t).IsHermitian)
    (hn : ¬ ∃ c : ℂ, H a = c • (1 : Matrix ι ι ℂ)) (i₀ : ι)
    (ih : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ < Fintype.card ι →
      ∀ (G : ℝ → Matrix κ κ ℂ), AnalyticAt ℝ G a →
        (∀ᶠ t in 𝓝 a, (G t).IsHermitian) → HasDiagonalization G a) :
    HasDiagonalization H a := by
  classical
  have h₀ := hHerm.self_of_nhds
  let u : Matrix ι ι ℂ := h₀.eigenvectorUnitary
  have hu : u ∈ Matrix.unitaryGroup ι ℂ := h₀.eigenvectorUnitary.property
  let d : ι → ℂ := RCLike.ofReal ∘ h₀.eigenvalues
  have hconj : star u * H a * u = diagonal d := by
    simpa only [u, d, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star] using
      h₀.conjStarAlgAut_star_eigenvectorUnitary
  obtain ⟨j₀, hj₀⟩ : ∃ j, d j ≠ d i₀ := by
    by_contra! hall
    apply hn
    refine ⟨d i₀, ?_⟩
    have he : diagonal d = d i₀ • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [hall]
      · simp [hij]
    have hU := Matrix.mem_unitaryGroup_iff.mp hu
    calc
      H a = u * (star u * H a * u) * star u := by
        simp [mul_assoc, ← mul_assoc u (star u), hU]
      _ = d i₀ • (1 : Matrix ι ι ℂ) := by
        rw [hconj, he, mul_smul_comm, smul_mul_assoc, mul_one, hU]
  let p : ι → Prop := fun i => d i = d i₀
  let L := {i // p i}
  let R := {i // ¬ p i}
  let e : L ⊕ R ≃ ι := Equiv.sumCompl p
  let T := reindexAlgEquiv ℝ ℂ e
  let S : ℝ → Matrix (L ⊕ R) (L ⊕ R) ℂ :=
    fun t => T.symm (star u * H t * u)
  have hS : AnalyticAt ℝ S a := analyticReindex e.symm
    ((analyticAt_const.mul hH).mul analyticAt_const)
  have hS₀ : S a = diagonal (d ∘ e) := by
    change reindex e.symm e.symm (star u * H a * u) = _
    rw [hconj]
    ext i j
    simp [Matrix.reindex_apply, Matrix.diagonal_apply, e.injective.eq_iff]
  have hgap (i : L) (j : R) : (d ∘ e) (Sum.inl i) ≠ (d ∘ e) (Sum.inr j) := by
    change d i.val ≠ d j.val
    rw [show d i.val = d i₀ from i.property]
    exact Ne.symm j.property
  obtain ⟨V, hV, _, hVU, hV₀⟩ := analyticSplit a (d ∘ e) hgap S hS hS₀
  let C : ℝ → Matrix (L ⊕ R) (L ⊕ R) ℂ := fun t => star (V t) * S t * V t
  have hC : AnalyticAt ℝ C a := ((analyticStar hV).mul hS).mul hV
  have hCH : ∀ᶠ t in 𝓝 a, (C t).IsHermitian := by
    filter_upwards [hHerm] with t ht
    have hh := isHermitian_conjTranspose_mul_mul u ht
    exact isHermitian_conjTranspose_mul_mul (V t) (hh.submatrix e)
  let P : ℝ → Matrix L L ℂ := fun t => (C t).submatrix Sum.inl Sum.inl
  let Q : ℝ → Matrix R R ℂ := fun t => (C t).submatrix Sum.inr Sum.inr
  obtain ⟨U₁, hU₁, hu₁⟩ := ih L (Fintype.card_subtype_lt (x := j₀) hj₀) P
    (analyticMatrix fun i j => analyticEntry hC (Sum.inl i) (Sum.inl j))
    (hCH.mono fun t ht => ht.submatrix Sum.inl)
  obtain ⟨U₂, hU₂, hu₂⟩ := ih R (Fintype.card_subtype_lt (x := i₀) (by simp [p])) Q
    (analyticMatrix fun i j => analyticEntry hC (Sum.inr i) (Sum.inr j))
    (hCH.mono fun t ht => ht.submatrix Sum.inr)
  let W : ℝ → Matrix (L ⊕ R) (L ⊕ R) ℂ := fun t => fromBlocks (U₁ t) 0 0 (U₂ t)
  let U : ℝ → Matrix ι ι ℂ := fun t => u * T (V t * W t)
  refine ⟨U, analyticAt_const.mul (analyticReindex e (hV.mul (analyticBlockDiagonal hU₁ hU₂))), ?_⟩
  filter_upwards [hu₁, hu₂, hCH, hV₀] with t ht₁ ht₂ htH htV
  have hblock : C t = fromBlocks (P t) 0 0 (Q t) := by
    ext (i | i) (j | j)
    · rfl
    · exact htV i j
    · have he := congrArg (fun M : Matrix (L ⊕ R) (L ⊕ R) ℂ =>
        M (Sum.inr i) (Sum.inl j)) htH.eq
      change star (C t (Sum.inl j) (Sum.inr i)) = C t (Sum.inr i) (Sum.inl j) at he
      have hz : C t (Sum.inl j) (Sum.inr i) = 0 := htV j i
      rw [hz, star_zero] at he
      exact he.symm
    · rfl
  have hdiag : (star (W t) * C t * W t).IsDiag := by
    rw [hblock]
    simpa [W, Matrix.star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply] using
      ht₁.2.fromBlocks ht₂.2
  have hVW := (Matrix.unitaryGroup (L ⊕ R) ℂ).mul_mem (hVU t)
    (blockUnitary ht₁.1 ht₂.1)
  have hre : T (V t * W t) ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    rw [← reindexStar, ← map_mul, Matrix.mem_unitaryGroup_iff'.mp hVW, map_one]
  refine ⟨(Matrix.unitaryGroup ι ℂ).mul_mem hu hre, ?_⟩
  have he : star (U t) * H t * U t = T (star (W t) * C t * W t) := by
    have hs : T (S t) = star u * H t * u := T.apply_symm_apply _
    have hsT (M) : T (star M) = star (T M) := reindexStar e M
    simp only [U, C, star_mul, map_mul, hsT, hs, mul_assoc]
  rw [he]
  exact hdiag.submatrix e.symm.injective

private theorem analyticHermitianDiagonalAux (a : ℝ) (n : ℕ) :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ (H : ℝ → Matrix ι ι ℂ), AnalyticAt ℝ H a →
        (∀ᶠ t in 𝓝 a, (H t).IsHermitian) → HasDiagonalization H a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro ι _ _ hcard H hH hHerm
    classical
    cases isEmpty_or_nonempty ι with
    | inl h =>
      exact ⟨fun _ => 1, analyticAt_const, Eventually.of_forall fun t =>
        ⟨(Matrix.unitaryGroup ι ℂ).one_mem, isDiag_of_subsingleton _⟩⟩
    | inr h =>
      let i₀ : ι := Classical.choice h
      let c : ℝ → ℂ := fun t => H t i₀ i₀
      let B : ℝ → Matrix ι ι ℂ := fun t => H t - c t • 1
      have hB : AnalyticAt ℝ B a := hH.sub ((analyticEntry hH i₀ i₀).smul analyticAt_const)
      have hBc (t : ℝ) : B t i₀ i₀ = 0 := by simp [B, c]
      have hBH : ∀ᶠ t in 𝓝 a, star (B t) = B t := by
        filter_upwards [hHerm] with t ht
        have hc : star (c t) = c t := congrArg (fun M : Matrix ι ι ℂ => M i₀ i₀) ht.eq
        have hstar : star (H t) = H t := ht.eq
        simp [B, star_smul, hstar, hc]
      by_cases hvan : ∀ᶠ t in 𝓝 a, B t = 0
      · refine ⟨fun _ => 1, analyticAt_const, ?_⟩
        filter_upwards [hvan] with t ht
        have he : H t = c t • 1 := sub_eq_zero.mp ht
        exact ⟨(Matrix.unitaryGroup ι ℂ).one_mem, by simp [he]⟩
      obtain ⟨m, G, hG, hG₀, hBG⟩ := hB.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hvan
      have hp : ∀ᶠ t in 𝓝[≠] a, star (G t) = G t ∧ G t i₀ i₀ = 0 := by
        have hne : ∀ᶠ t in 𝓝[≠] a, t ≠ a := self_mem_nhdsWithin
        filter_upwards [hBG.filter_mono nhdsWithin_le_nhds,
          hBH.filter_mono nhdsWithin_le_nhds, hne] with t he hh ht
        have hpow := pow_ne_zero m (sub_ne_zero.mpr ht)
        have hm : star (G t) = G t := by
          apply (smul_right_injective (M := Matrix ι ι ℂ) hpow)
          simpa only [he, star_smul, star_trivial] using hh
        have hc := congrArg (fun M : Matrix ι ι ℂ => M i₀ i₀) he
        rw [hBc, Matrix.smul_apply, eq_comm, smul_eq_zero] at hc
        exact ⟨hm, hc.resolve_left hpow⟩
      have hGa : star (G a) = G a :=
        tendsto_nhds_unique_of_eventuallyEq
          (analyticStar hG).continuousAt.continuousWithinAt hG.continuousAt.continuousWithinAt
          (hp.mono fun _ ht => ht.1)
      have hGc : G a i₀ i₀ = 0 :=
        tendsto_nhds_unique_of_eventuallyEq
          (analyticEntry hG i₀ i₀).continuousAt.continuousWithinAt tendsto_const_nhds
          (hp.mono fun _ ht => ht.2)
      have hGH : ∀ᶠ t in 𝓝 a, (G t).IsHermitian := by
        filter_upwards [eventually_nhdsWithin_iff.mp hp] with t ht
        by_cases he : t = a
        · subst t
          exact hGa
        · exact (ht (by simpa using he)).1
      have hns : ¬ ∃ z : ℂ, G a = z • (1 : Matrix ι ι ℂ) := by
        rintro ⟨z, hz⟩
        have hz₀ : z = 0 := by simpa [hz] using hGc
        exact hG₀ (by simp [hz, hz₀])
      obtain ⟨U, hU, hUt⟩ := diagonalizeNonscalar a G hG hGH hns i₀
        (fun κ _ _ hk => ih (Fintype.card κ) (hcard ▸ hk) κ rfl)
      refine ⟨U, hU, ?_⟩
      filter_upwards [hUt, hBG] with t ht he
      have he' : H t = (t - a) ^ m • G t + c t • 1 := sub_eq_iff_eq_add.mp he
      have hUU := Matrix.mem_unitaryGroup_iff'.mp ht.1
      refine ⟨ht.1, ?_⟩
      simpa [he', mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hUU] using
        (ht.2.smul ((t - a) ^ m)).add (isDiag_smul_one ι (c t))

private theorem exists_nonroot_on_circle (p : Polynomial ℂ) (hp : p ≠ 0) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ¬ p.IsRoot z := by
  by_contra! h
  have hi : Set.Infinite (circleMap 0 1 '' Ioo (0 : ℝ) 1) := by
    apply (Set.Ioo_infinite zero_lt_one).image
    have hb : (1 : ℝ) - 0 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact (injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) one_ne_zero hb).mono
      Set.Ioo_subset_Ico_self
  apply hp (p.eq_zero_of_infinite_isRoot (hi.mono ?_))
  rintro _ ⟨t, _, rfl⟩
  exact h _ (by simp [norm_circleMap_zero])

private theorem star_resolvent {ι : Type} [Fintype ι] [DecidableEq ι]
    {B R : Matrix ι ι ℂ} (hB : B ∈ Matrix.unitaryGroup ι ℂ)
    (hR : (1 - B) * R = 1) :
    star R = 1 - R := by
  have hBU := Matrix.mem_unitaryGroup_iff'.mp hB
  have he : (1 - star B) * R = -star B := by
    calc
      (1 - star B) * R = (-(star B) * (1 - B)) * R := by
        rw [neg_mul, mul_sub, mul_one, hBU, neg_sub]
      _ = -star B := by rw [mul_assoc, hR, mul_one]
  have hl : star R * (1 - star B) = 1 := by
    simpa only [star_mul, star_sub, star_one] using congrArg star hR
  have hr : (1 - star B) * (1 - R) = 1 := by
    rw [mul_sub, mul_one, he, sub_neg_eq_add, sub_add_cancel]
  calc
    star R = star R * ((1 - star B) * (1 - R)) := by rw [hr, mul_one]
    _ = 1 - R := by rw [← mul_assoc, hl, one_mul]

private theorem analyticUnitaryDiagonal {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : ℝ → Matrix ι ι ℂ) (a : ℝ) (hA : AnalyticAt ℝ A a)
    (hUnit : ∀ t, A t ∈ Matrix.unitaryGroup ι ℂ) :
    ∃ (d : ι → ℝ → ℂ), (∀ i, AnalyticAt ℝ (d i) a) ∧
      ∀ᶠ t in 𝓝 a, (∀ i, ‖d i t‖ = 1) ∧
        (A t).charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i t)) := by
  classical
  obtain ⟨z, hz, hzr⟩ := exists_nonroot_on_circle (A a).charpoly (A a).charpoly_monic.ne_zero
  have hz₀ : z ≠ 0 := by
    intro he
    simp [he] at hz
  let B : ℝ → Matrix ι ι ℂ := fun t => z⁻¹ • A t
  have hB : AnalyticAt ℝ B a := by
    exact (analyticAt_const (v := z⁻¹)).smul hA
  have hBU (t : ℝ) : B t ∈ Matrix.unitaryGroup ι ℂ := by
    have hs : star z⁻¹ * z⁻¹ = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, norm_inv, hz]
      simp
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [B, star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hs, one_smul]
    exact Matrix.mem_unitaryGroup_iff.mp (hUnit t)
  let J : ℝ → Matrix ι ι ℂ := fun t => 1 - B t
  have hJ : AnalyticAt ℝ J a := analyticAt_const.sub hB
  have hJu : IsUnit (J a) := by
    have hi : IsUnit (algebraMap ℂ (Matrix ι ι ℂ) z - A a) := by
      by_contra! h
      exact hzr (Matrix.mem_spectrum_iff_isRoot_charpoly.mp (spectrum.mem_iff.mpr h))
    have hmul : IsUnit (algebraMap ℂ (Matrix ι ι ℂ) z⁻¹) :=
      (isUnit_iff_ne_zero.mpr (inv_ne_zero hz₀)).map (algebraMap ℂ (Matrix ι ι ℂ))
    convert hmul.mul hi using 1
    simp [J, B, mul_sub, ← map_mul, inv_mul_cancel₀ hz₀, Algebra.smul_def]
  have hJue : ∀ᶠ t in 𝓝 a, IsUnit (J t) :=
    hJ.continuousAt (Units.isOpen.mem_nhds hJu)
  let R : ℝ → Matrix ι ι ℂ := fun t => Ring.inverse (J t)
  have hR : AnalyticAt ℝ R a := by
    have hi : AnalyticAt ℝ (Ring.inverse : Matrix ι ι ℂ → Matrix ι ι ℂ) (J a) :=
      analyticAt_inverse (𝕜 := ℝ) hJu.unit
    exact hi.comp hJ
  have hRe : ∀ᶠ t in 𝓝 a, R t * J t = 1 ∧ J t * R t = 1 ∧ star (R t) = 1 - R t := by
    filter_upwards [hJue] with t ht
    have hl : R t * J t = 1 := Ring.inverse_mul_cancel _ ht
    have hr : J t * R t = 1 := Ring.mul_inverse_cancel _ ht
    exact ⟨hl, hr, star_resolvent (hBU t) hr⟩
  let H : ℝ → Matrix ι ι ℂ := fun t => Complex.I • ((2 : ℂ) • R t - 1)
  have hH : AnalyticAt ℝ H a := by
    have hh : AnalyticAt ℝ (fun t => (2 : ℂ) • R t - 1) a :=
      ((analyticAt_const (v := (2 : ℂ))).smul hR).sub (analyticAt_const (v := (1 : Matrix ι ι ℂ)))
    exact (analyticAt_const (v := Complex.I)).smul hh
  have hHerm : ∀ᶠ t in 𝓝 a, (H t).IsHermitian := by
    filter_upwards [hRe] with t ht
    change star (H t) = H t
    simp only [H, star_smul, star_sub, star_one, ht.2.2, star_ofNat, Complex.star_def, Complex.conj_I, smul_sub, neg_smul]
    module
  obtain ⟨U, hU, hUd⟩ := analyticHermitianDiagonalAux a (Fintype.card ι) ι rfl H hH hHerm
  let D : ℝ → Matrix ι ι ℂ := fun t => star (U t) * A t * U t
  have hD : AnalyticAt ℝ D a := ((analyticStar hU).mul hA).mul hU
  refine ⟨fun i t => D t i i, fun i => analyticEntry hD i i, ?_⟩
  filter_upwards [hUd, hRe] with t htU htR
  let u : unitary (Matrix ι ι ℂ) := ⟨U t, htU.1⟩
  let T := Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star u)
  have hT (M : Matrix ι ι ℂ) : T M = star (U t) * M * U t := by
    simp only [T, u, Unitary.conjStarAlgAut_star_apply, Unitary.coe_star]
  have hTD : T (A t) = D t := hT _
  have hTR : (T (R t)).IsDiag := by
    have he : (T (H t)).IsDiag := by rw [hT]; exact htU.2
    intro i j hij
    have hh := he hij
    simp only [H, map_smul, map_sub, map_one, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.one_apply_ne hij, sub_zero, smul_eq_mul] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left Complex.I_ne_zero)).resolve_left
      (by norm_num)
  have hprod : T (R t) * T (J t) = 1 := by
    rw [← map_mul, htR.1, map_one]
  have hTJ : (T (J t)).IsDiag := by
    intro i j hij
    rw [← hTR.diagonal_diag] at hprod
    have hi : T (R t) i i ≠ 0 := by
      have he := congrArg (fun M : Matrix ι ι ℂ => M i i) hprod
      apply left_ne_zero_of_mul_eq_one (b := T (J t) i i)
      simpa [Matrix.diagonal_mul, Matrix.diag] using he
    have he := congrArg (fun M : Matrix ι ι ℂ => M i j) hprod
    have hzero : T (R t) i i * T (J t) i j = 0 := by
      simpa [Matrix.diagonal_mul, Matrix.diag, Matrix.one_apply_ne hij] using he
    exact (mul_eq_zero.mp hzero).resolve_left hi
  have hdiag : (D t).IsDiag := by
    have hTB : (T (B t)).IsDiag := by
      have he := (isDiag_one (n := ι) (α := ℂ)).sub hTJ
      simpa only [J, map_sub, map_one, sub_sub_cancel] using he
    have he : z • T (B t) = D t := by
      simp [B, map_smul, smul_smul, mul_inv_cancel₀ hz₀, hTD]
    rw [← he]
    exact hTB.smul z
  have hDU : D t ∈ Matrix.unitaryGroup ι ℂ := by
    exact (Matrix.unitaryGroup ι ℂ).mul_mem
      ((Matrix.unitaryGroup ι ℂ).mul_mem (Unitary.star_mem htU.1) (hUnit t)) htU.1
  constructor
  · intro i
    have he := Matrix.mem_unitaryGroup_iff.mp hDU
    rw [← hdiag.diagonal_diag, Matrix.star_eq_conjTranspose, diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal] at he
    have hh := congrArg (fun M : Matrix ι ι ℂ => M i i) he
    have hsq : ‖D t i i‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      simpa [Matrix.diag, Complex.star_def, Complex.mul_conj, ← Complex.sq_norm] using hh
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hsq.trans (by norm_num))
  · have hchar : (D t).charpoly = (A t).charpoly := by
      change (star (U t) * A t * U t).charpoly = _
      rw [Matrix.charpoly_mul_comm, ← mul_assoc, Matrix.mem_unitaryGroup_iff.mp htU.1, one_mul]
    calc
      (A t).charpoly = (D t).charpoly := hchar.symm
      _ = (diagonal (diag (D t))).charpoly :=
        congrArg (fun M : Matrix ι ι ℂ => M.charpoly) hdiag.diagonal_diag.symm
      _ = _ := Matrix.charpoly_diagonal _

theorem OMA.solution : type_of% @OMA.S_mo_96308.main := by
  intro n A hUnit hDiff a
  have ha : AnalyticAt ℝ A a := analyticMatrix fun i j =>
    (hDiff i j).analyticOnNhd a (Set.mem_univ a)
  obtain ⟨d, hd, hdloc⟩ := analyticUnitaryDiagonal A a ha hUnit
  have he : ∀ᶠ t in 𝓝 a, ∀ i, AnalyticAt ℝ (d i) t :=
    Filter.eventually_all.mpr fun i => (hd i).eventually_analyticAt
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (he.and hdloc)
  rw [Real.ball_eq_Ioo] at hball
  let θ : Fin n → ℝ → ℝ := fun i t => Complex.arg (d i t)
  have hlabel (i) (t) (ht : t ∈ Ioo (a - ε) (a + ε)) :
      Complex.exp (Complex.I * (θ i t : ℂ)) = d i t := by
    have hn := (hball ht).2.1 i
    simpa [θ, mul_comm, hn] using Complex.norm_mul_exp_arg_mul_I (d i t)
  refine ⟨ε, hε, θ, ?_, ?_⟩
  · intro i
    have hh : AnalyticOnNhd ℝ (d i) (Ioo (a - ε) (a + ε)) := fun t ht => (hball ht).1 i
    exact (hh.contDiffOn (uniqueDiffOn_Ioo _ _)).congr (hlabel i)
  · intro t ht
    simpa only [hlabel _ t ht] using (hball ht).2.2
