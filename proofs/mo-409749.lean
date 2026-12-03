import OMAStatements.S_mo_409749

/- Crux: For every real inner product space E, every natural number n, every
x : Fin n → E and every z : Fin n → ℂ, the complex number
∑ i, ∑ j, star (z i) * Complex.exp (- (‖x j - x i‖ : ℂ) ^ 2 / 2) * z j
is real and nonnegative. The Gaussian on the finite-dimensional span of the
x i writes this sum as the integral of a squared modulus. -/

open MeasureTheory ProbabilityTheory Complex Filter
open scoped BigOperators ComplexOrder RealInnerProductSpace Topology

private theorem gaussian_positive_definite
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    OMA.S_mo_409749.IsPositiveDefinite (fun t : E => exp (- (‖t‖ : ℂ) ^ 2 / 2)) := by
  classical
  intro n x z
  let V := Submodule.span ℝ (Set.range x)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  letI : MeasurableSpace V := borel V
  letI : BorelSpace V := ⟨rfl⟩
  let v (i : Fin n) : V := ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩
  let μ := stdGaussian V
  let T (y t : V) : ℂ := exp ((⟪y, t⟫ : ℂ) * I)
  have intT (t : V) : Integrable (fun y => T y t) μ := by
    have hm : Continuous (fun y => T y t) := by dsimp [T]; fun_prop
    exact ⟨hm.aestronglyMeasurable, .of_bounded (C := 1)
      (ae_of_all _ fun y => (norm_exp_ofReal_mul_I ⟪y, t⟫).le)⟩
  have hT (y u w : V) : star (T y u) * T y w = T y (w - u) := by
    change (starRingEnd ℂ) (exp ((⟪y, u⟫ : ℂ) * I)) * exp ((⟪y, w⟫ : ℂ) * I) =
      exp ((⟪y, w - u⟫ : ℂ) * I)
    rw [← exp_conj, ← exp_add, inner_sub_right]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I, ofReal_sub]
    ring
  let B (y : V) (i : Fin n) : ℂ := T y (v i) * z i
  let A (y : V) : ℂ := ∑ i, B y i
  let Q (i j : Fin n) (y : V) : ℂ := star (B y i) * B y j
  have hQ (i j : Fin n) (y : V) : Q i j y = star (z i) * T y (v j - v i) * z j := by
    dsimp only [Q, B]
    rw [star_mul, ← hT]
    ac_rfl
  have hpair (i j : Fin n) :
      star (z i) * exp (- (‖x j - x i‖ : ℂ) ^ 2 / 2) * z j = ∫ y, Q i j y ∂μ := by
    have hnorm : ‖v j - v i‖ = ‖x j - x i‖ := rfl
    simp_rw [hQ, integral_mul_const, integral_const_mul]
    change _ = star (z i) * charFun μ (v j - v i) * z j
    rw [charFun_stdGaussian, hnorm]
  have intPair (i j : Fin n) : Integrable (Q i j) μ := by
    rw [show Q i j = (fun y => star (z i) * T y (v j - v i) * z j) from funext (hQ i j)]
    exact ((intT _).const_mul _).mul_const _
  have hrow (i : Fin n) : (∑ j, ∫ y, Q i j y ∂μ) = ∫ y, ∑ j, Q i j y ∂μ :=
    (integral_finsetSum Finset.univ fun j _ => intPair i j).symm
  have hsum :
      (∑ i, ∑ j, star (z i) * exp (- (‖x j - x i‖ : ℂ) ^ 2 / 2) * z j) =
        ∫ y, (normSq (A y) : ℂ) ∂μ := by
    simp only [hpair, hrow]
    rw [← integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => intPair i j))]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      simp only [normSq_eq_conj_mul_self, A, map_sum, Finset.sum_mul_sum, Q]
      rfl
  rw [hsum, integral_complex_ofReal, Complex.zero_le_real]
  exact integral_nonneg fun y => normSq_nonneg (A y)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409749.main) := by
  intro h
  let H := lp (fun _ : ℕ => ℝ) 2
  let X := ULift H
  let C (x : X) : ℂ := exp (- (‖x.down‖ : ℂ) ^ 2 / 2)
  have hC : OMA.S_mo_409749.IsPositiveDefinite C := by
    intro n x z
    exact gaussian_positive_definite n (fun i => (x i).down) z
  have h0 : C 0 = 1 := by simp [C]
  have hcont : Continuous C := by
    have hg : Continuous (fun x : H => exp (- (‖x‖ : ℂ) ^ 2 / 2)) := by fun_prop
    exact hg.comp continuous_uliftDown
  let D := StrongDual ℝ X
  letI : MeasurableSpace D := borel D
  letI : BorelSpace D := ⟨rfl⟩
  obtain ⟨μ, _, _, hμ⟩ := h X C hC h0 hcont
  have hone : (1 : ℂ) = ∫ _ : D, (1 : ℂ) ∂μ := by
    simpa only [h0, map_zero, ofReal_zero, mul_zero, exp_zero] using hμ (0 : X)
  letI : IsFiniteMeasure μ := by
    by_contra hf
    have hi : ¬ Integrable (fun _ : D => (1 : ℂ)) μ := fun hi =>
      hf ((integrable_const_iff_isFiniteMeasure one_ne_zero).mp hi)
    rw [integral_undef hi] at hone
    exact one_ne_zero hone
  let u (n : ℕ) : H := lp.single 2 n (1 : ℝ)
  let e (n : ℕ) : X := ULift.up (u n)
  have he (f : D) : Tendsto (fun n => f (e n)) atTop (𝓝 0) := by
    let lift : H →L[ℝ] X := (ContinuousLinearEquiv.ulift : X ≃L[ℝ] H).symm.toContinuousLinearMap
    let g : StrongDual ℝ H := f.comp lift
    let w : H := (InnerProductSpace.toDual ℝ H).symm g
    have hfg (n : ℕ) : f (e n) = w n := by
      calc
        f (e n) = g (u n) := rfl
        _ = ⟪w, u n⟫ := (InnerProductSpace.toDual_symm_apply (y := g)).symm
        _ = ⟪w n, (1 : ℝ)⟫ := lp.inner_single_right (𝕜 := ℝ) n 1 w
        _ = w n := by rw [Real.inner_apply, mul_one]
    simp_rw [hfg]
    have hs : Summable (fun n : ℕ => ‖w n‖ ^ 2) := by
      simpa using (w.property.summable (p := 2) (by simp))
    have ht : Tendsto (fun n => Real.sqrt (‖w n‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hs.tendsto_atTop_zero
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht
  let F (n : ℕ) (f : D) : ℂ := exp (I * (f (e n) : ℂ))
  have hFcont (n : ℕ) : Continuous (F n) := by
    have hev : Continuous (fun f : D => f (e n)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e n)).continuous
    dsimp [F]
    fun_prop
  have ht : Tendsto (fun n => ∫ f, F n f ∂μ) atTop
      (𝓝 (∫ _ : D, (1 : ℂ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (hFcont n).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · exact fun n => ae_of_all _ fun f => (norm_exp_I_mul_ofReal (f (e n))).le
    · refine ae_of_all _ fun f => ?_
      have hExp : Continuous (fun r : ℝ => exp (I * (r : ℂ))) := by fun_prop
      simpa only [F, Function.comp_def, ofReal_zero, mul_zero, exp_zero] using
        (hExp.tendsto 0).comp (he f)
  have hc (n : ℕ) : (∫ f, F n f ∂μ) = exp (-(1 : ℂ) / 2) := by
    rw [← hμ (e n)]
    have hu : ‖u n‖ = 1 := by
      exact (lp.norm_single (E := fun _ : ℕ => ℝ)
        (by norm_num : (0 : ENNReal) < 2) n 1).trans norm_one
    change exp (- (‖u n‖ : ℂ) ^ 2 / 2) = _
    simp [hu]
  simp_rw [hc, ← hone] at ht
  have hEq : exp (-(1 : ℂ) / 2) = 1 := tendsto_nhds_unique tendsto_const_nhds ht
  have hlt : Real.exp (-(1 : ℝ) / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hcast : ((-(1 : ℝ) / 2 : ℝ) : ℂ) = -(1 : ℂ) / 2 := by
    simp only [ofReal_div, ofReal_neg, ofReal_one, ofReal_ofNat]
  rw [← hcast, ← ofReal_exp] at hEq
  exact hlt.ne (ofReal_injective (hEq.trans ofReal_one.symm))
