import OMAStatements.S_mo_437597

/- Crux
For every real r with 0 < r, the function ξ ↦ (‖ξ‖ ^ 2)⁻¹ from
EuclideanSpace ℝ (Fin 1) to ℝ is not Lebesgue integrable on the open ball
of radius r centered at zero.
-/

open MeasureTheory OMA.S_mo_437597
open scoped NNReal

private theorem not_integrable_inv_sq_norm (r : ℝ) (hr : 0 < r) :
    ¬ IntegrableOn (fun ξ : Space 1 => (‖ξ‖ ^ 2)⁻¹) (Metric.ball 0 r) := by
  intro h
  rw [integrableOn_fun_norm_addHaar volume (f := fun x : ℝ => (x ^ 2)⁻¹)] at h
  have hInterval : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioo 0 r) := by
    simpa [Space] using h
  have hPower : IntegrableOn (fun x : ℝ => x ^ (-2 : ℝ)) (Set.Ioo 0 r) := by
    refine hInterval.congr_fun (fun x hx => ?_) measurableSet_Ioo
    rw [Real.rpow_neg hx.1.le, Real.rpow_two]
  have hExponent := (intervalIntegral.integrableOn_Ioo_rpow_iff hr).mp hPower
  norm_num at hExponent

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437597.main) := by
  intro h
  have hbar_pos : 0 < (1 : ℝ) / (2 * Real.pi) := by
    positivity
  have hscale : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := by
    rw [one_div, mul_inv_cancel₀ (by positivity)]
  have hMomentum (ξ : Space 1) :
      (momentumSquare (1 / (2 * Real.pi)) ξ : ℝ) = ‖ξ‖ ^ 2 := by
    change ‖(2 * Real.pi * (1 / (2 * Real.pi))) • ξ‖ ^ 2 = ‖ξ‖ ^ 2
    rw [hscale, one_smul]
  obtain ⟨_, hT, _⟩ :=
    h 1 Nat.one_pos (1 / (2 * Real.pi)) hbar_pos (fun y : ℝ≥0 => (y : ℝ)⁻¹)
  have hCompact := hT.1.integrableOn_isCompact (isCompact_closedBall (0 : Space 1) 1)
  have hBall := hCompact.mono_set Metric.ball_subset_closedBall
  have hReal := Complex.reCLM.integrable_comp hBall
  apply not_integrable_inv_sq_norm 1 zero_lt_one
  simpa only [IntegrableOn, multiplierSymbol, Complex.reCLM_apply, Complex.ofReal_re, hMomentum]
    using hReal
