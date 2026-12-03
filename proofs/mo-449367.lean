import OMAStatements.S_mo_449367

/- The crux is the following uniform area bound. For every smooth real two-form
   ω on Ω = {z : ℂ² | 1 < ‖z‖∞ ∧ ‖z‖∞ < 10}, if dω vanishes at every
   point of Ω, there exists M : ℝ such that for every t : ℝ with 1 < t ≤ 2,
   ∫_{(x,y) ∈ [-2,2]²} ω(x+iy,t)((1,0),(i,0)) dx dy ≤ M.
   Closedness identifies the difference of the areas with flux through four
   side faces in a fixed compact subset of Ω. -/

open Set Filter MeasureTheory
open scoped ENNReal Interval ContDiff Topology

namespace OMA
namespace Mo449367

open OMA.S_mo_449367

private def shell : Set (ComplexSpace 2) :=
  Metric.ball 0 10 \ Metric.closedBall 0 1

private theorem mem_shell {p : ComplexSpace 2} :
    p ∈ shell ↔ 1 < ‖p‖ ∧ ‖p‖ < 10 := by
  simp [shell, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, and_comm]

private theorem shell_open : IsOpen shell :=
  Metric.isOpen_ball.sdiff Metric.isClosed_closedBall

private theorem shell_bounded : Bornology.IsBounded shell :=
  Metric.isBounded_ball.subset diff_subset

private noncomputable def lift : (Fin 3 → ℝ) →L[ℝ] ComplexSpace 2 :=
  ContinuousLinearMap.pi ![
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj 0) +
      Complex.I • Complex.ofRealCLM.comp (ContinuousLinearMap.proj 1),
    Complex.ofRealCLM.comp (ContinuousLinearMap.proj 2)]

private theorem lift_zero (p : Fin 3 → ℝ) :
    lift p 0 = (p 0 : ℂ) + Complex.I * (p 1 : ℂ) := rfl

private theorem lift_one (p : Fin 3 → ℝ) :
    lift p 1 = (p 2 : ℂ) := rfl

private noncomputable def axis (i : Fin 3) : ComplexSpace 2 :=
  lift (Pi.single i 1)

private theorem axis_zero_ne : axis 0 ≠ 0 := by
  intro he
  have h := congrFun he 0
  norm_num [axis, lift_zero, Pi.single_apply] at h

private theorem axis_one : axis 1 = Complex.I • axis 0 := by
  ext i : 1
  fin_cases i <;> norm_num [axis, lift_zero, lift_one, Pi.single_apply, Pi.smul_apply, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private def low (t : ℝ) : Fin 3 → ℝ := ![-2, -2, t]
private def high : Fin 3 → ℝ := ![2, 2, 2]
private def square : Set (Fin 2 → ℝ) := Icc ![-2, -2] ![2, 2]

private theorem lift_mem_shell {p : Fin 3 → ℝ} (hp : p ∈ Icc (low (1 : ℝ)) high)
    (h : 1 < p 2 ∨ 1 < |p 0| ∨ 1 < |p 1|) : lift p ∈ shell := by
  have h₀ := hp.1 0
  have h₁ := hp.1 1
  have h₂ := hp.1 2
  have h₃ := hp.2 0
  have h₄ := hp.2 1
  have h₅ := hp.2 2
  simp [low, high] at h₀ h₁ h₂ h₃ h₄ h₅
  have hre : (lift p 0).re = p 0 := by simp [lift_zero, Complex.mul_re]
  have him : (lift p 0).im = p 1 := by simp [lift_zero, Complex.mul_im]
  have hn : ‖lift p 1‖ = |p 2| := by simp [lift_one]
  refine mem_shell.mpr ⟨?_, (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 10)).2 ?_⟩
  · by_contra! hn'
    have hle := (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).1 hn'
    have hr := (Complex.abs_re_le_norm (lift p 0)).trans (hle 0)
    have hi := (Complex.abs_im_le_norm (lift p 0)).trans (hle 0)
    rw [hre] at hr
    rw [him] at hi
    have ht := hle 1
    rw [hn] at ht
    rcases h with h | h | h
    · exact (not_lt_of_ge (le_trans (le_abs_self _) ht)) h
    · exact (not_lt_of_ge hr) h
    · exact (not_lt_of_ge hi) h
  · intro i
    fin_cases i
    · change ‖lift p 0‖ < 10
      rw [lift_zero]
      refine (norm_add_le _ _).trans_lt ?_
      simp [norm_mul, abs_le.mpr ⟨h₀, h₃⟩, abs_le.mpr ⟨h₁, h₄⟩]
      linarith [abs_le.mpr ⟨h₀, h₃⟩, abs_le.mpr ⟨h₁, h₄⟩]
    · change ‖lift p 1‖ < 10
      rw [hn, abs_of_nonneg (by linarith)]
      linarith

-- The signed coordinate coefficients of the pulled-back two-form give a
-- vector field in three variables whose divergence is its exterior derivative.
private noncomputable def coefficient (form : ComplexSpace 2 → TwoForm 2)
    (i : Fin 3) (p : Fin 3 → ℝ) : ℝ :=
  (-1 : ℝ) ^ i.val • form (lift p) (i.removeNth axis)

private noncomputable def sliceAreaDensity (form : ComplexSpace 2 → TwoForm 2)
    (t : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  form (lift ((2 : Fin 3).insertNth t q)) ![axis 0, Complex.I • axis 0]

private theorem last_coefficient (form : ComplexSpace 2 → TwoForm 2)
    (t : ℝ) (q : Fin 2 → ℝ) :
    coefficient form 2 ((2 : Fin 3).insertNth t q) = sliceAreaDensity form t q := by
  have he : (2 : Fin 3).removeNth axis = ![axis 0, axis 1] := by
    change (Fin.last 2).removeNth axis = _
    rw [Fin.removeNth_last]
    ext i : 1
    fin_cases i <;> rfl
  simp [coefficient, sliceAreaDensity, he, axis_one]

private theorem coefficient_cont {form : ComplexSpace 2 → TwoForm 2}
    (hform : ContinuousOn form shell) {s : Set (Fin 3 → ℝ)} (hs : MapsTo lift s shell)
    (i : Fin 3) : ContinuousOn (coefficient form i) s := by
  have hconst : ContinuousOn (fun _ : Fin 3 → ℝ => (-1 : ℝ) ^ i.val) s := continuousOn_const
  exact hconst.smul ((continuous_eval_const (i.removeNth axis)).comp_continuousOn
    (hform.comp lift.continuous.continuousOn hs))

private theorem coefficient_derivative_zero {form : ComplexSpace 2 → TwoForm 2}
    (hform : ContDiffOn ℝ ∞ form shell) (hc : ∀ p ∈ shell, extDerivWithin form shell p = 0)
    {p : Fin 3 → ℝ} (hp : lift p ∈ shell) :
    ∑ i : Fin 3, fderiv ℝ (coefficient form i) p (Pi.single i 1) = 0 := by
  have hn := shell_open.mem_nhds hp
  have hdiff := (hform.contDiffAt hn).differentiableAt (by simp)
  have hcoef (i : Fin 3) :
      fderiv ℝ (coefficient form i) p (Pi.single i 1) =
        (-1 : ℝ) ^ i.val • fderiv ℝ (fun z => form z (i.removeNth axis))
          (lift p) (axis i) := by
    let ev := ContinuousAlternatingMap.apply ℝ (ComplexSpace 2) ℝ (i.removeNth axis)
    have hD : DifferentiableAt ℝ (fun z => form z (i.removeNth axis)) (lift p) :=
      ev.differentiableAt.comp _ hdiff
    have hD' := hD.hasFDerivAt.comp p lift.hasFDerivAt
    have hD'' := hD'.const_smul ((-1 : ℝ) ^ i.val)
    exact congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L (Pi.single i 1)) hD''.fderiv
  simp_rw [hcoef]
  have he : extDerivWithin form shell (lift p) = extDeriv form (lift p) := by
    simp [extDerivWithin, extDeriv, fderivWithin_of_mem_nhds hn]
  calc
    _ = extDeriv form (lift p) axis := by
      simpa [← Int.cast_smul_eq_zsmul ℝ] using (extDeriv_apply hdiff axis).symm
    _ = 0 := by rw [← he, hc _ hp]; rfl

private theorem uniform_area {form : ComplexSpace 2 → TwoForm 2}
    (hform : ContDiffOn ℝ ∞ form shell) (hc : ∀ p ∈ shell, extDerivWithin form shell p = 0) :
    ∃ M : ℝ, ∀ t ∈ Ioc (1 : ℝ) 2, (∫ q in square, sliceAreaDensity form t q) ≤ M := by
  let K : Set (Fin 3 → ℝ) := Icc (low 1) high ∩
    ({p | |p 0| = 2} ∪ {p | |p 1| = 2} ∪ {p | p 2 = 2})
  have hK : IsCompact K := isCompact_Icc.inter_right
    (((isClosed_singleton.preimage ((continuous_apply 0).abs)).union
      (isClosed_singleton.preimage ((continuous_apply 1).abs))).union
      (isClosed_singleton.preimage (continuous_apply 2)))
  have hKL : MapsTo lift K shell := by
    intro p hp
    apply lift_mem_shell hp.1
    rcases hp.2 with (h | h) | h
    · right; left; change |p 0| = 2 at h; linarith
    · right; right; change |p 1| = 2 at h; linarith
    · left; change p 2 = 2 at h; linarith
  have hKc : ContinuousOn (fun p i => coefficient form i p) K :=
    continuousOn_pi.2 fun i => coefficient_cont hform.continuousOn hKL i
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hKc
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨16 * B * 5, ?_⟩
  intro t ht
  have hle : low t ≤ high := by
    intro i
    fin_cases i <;> simp [low, high, ht.2]
  have hlow : low 1 ≤ low t := by
    intro i
    fin_cases i <;> simp [low, ht.1.le]
  have hbox : MapsTo lift (Icc (low t) high) shell := by
    intro p hp
    apply lift_mem_shell ⟨le_trans hlow hp.1, hp.2⟩
    exact Or.inl (ht.1.trans_le (hp.1 2))
  have hzero : EqOn (fun p => ∑ i : Fin 3, fderiv ℝ (coefficient form i) p (Pi.single i 1))
      0 (Icc (low t) high) := fun p hp => coefficient_derivative_zero hform hc (hbox hp)
  have hfun (p : Fin 3 → ℝ) (hp : p ∈ Icc (low t) high) (i : Fin 3) :
      HasFDerivAt (coefficient form i) (fderiv ℝ (coefficient form i) p) p := by
    let ev := ContinuousAlternatingMap.apply ℝ (ComplexSpace 2) ℝ (i.removeNth axis)
    have hd := (hform.contDiffAt (shell_open.mem_nhds (hbox hp))).differentiableAt
      (by simp : (∞ : ℕ∞ω) ≠ 0)
    exact (((ev.differentiableAt.comp _ hd).comp _ lift.differentiableAt).const_smul
      ((-1 : ℝ) ^ i.val)).hasFDerivAt
  have hflux := integral_divergence_of_hasFDerivAt_off_countable' (low t) high hle
    (coefficient form) (fun i p => fderiv ℝ (coefficient form i) p) ∅ countable_empty
    (fun i => coefficient_cont hform.continuousOn hbox i)
    (fun p hp i => hfun p
      ⟨fun j => (hp.1 j (mem_univ j)).1.le, fun j => (hp.1 j (mem_univ j)).2.le⟩ i)
    ((integrableOn_zero (s := Icc (low t) high)).congr_fun hzero.symm measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc hzero] at hflux
  change (∫ _ in Icc (low t) high, (0 : ℝ)) = _ at hflux
  rw [integral_zero] at hflux
  let face (i : Fin 3) : Set (Fin 2 → ℝ) := Icc (low t ∘ i.succAbove) (high ∘ i.succAbove)
  have faceBox (i : Fin 3) {v : ℝ} (hv : v ∈ Icc (low t i) (high i))
      {q : Fin 2 → ℝ} (hq : q ∈ face i) :
      i.insertNth v q ∈ Icc (low t) high := by
    refine ⟨?_, ?_⟩
    · intro j
      refine i.succAboveCases ?_ (fun k => ?_) j
      · simpa only [Fin.insertNth_apply_same] using hv.1
      · simpa only [Fin.insertNth_apply_succAbove, Function.comp_apply] using hq.1 k
    · intro j
      refine i.succAboveCases ?_ (fun k => ?_) j
      · simpa only [Fin.insertNth_apply_same] using hv.2
      · simpa only [Fin.insertNth_apply_succAbove, Function.comp_apply] using hq.2 k
  have faceBound (i : Fin 3) (v : ℝ) (hv : v ∈ Icc (low t i) (high i))
      (hk : v = high i ∨ i ≠ 2 ∧ v = low t i) :
      ‖∫ q in face i, coefficient form i (i.insertNth v q)‖ ≤ 16 * B := by
    have hs : face i ⊆ square := by
      intro q hq
      refine ⟨fun j => ?_, fun j => ?_⟩
      · have hqj := hq.1 j
        change low t (i.succAbove j) ≤ q j at hqj
        have hh : ∀ k : Fin 3, -2 ≤ low t k := by
          intro k
          fin_cases k <;> simp [low] <;> linarith [ht.1]
        fin_cases j <;> exact (hh _).trans hqj
      · have hqj := hq.2 j
        have hh (k : Fin 3) : high k = 2 := by fin_cases k <;> rfl
        change q j ≤ high (i.succAbove j) at hqj
        rw [hh] at hqj
        fin_cases j <;> exact hqj
    have hv₀ : volume square = 16 := by
      simp [square, Real.volume_Icc_pi, Fin.prod_univ_two]
      norm_num
    have hv₁ : volume (face i) ≤ 16 := (measure_mono hs).trans_eq hv₀
    have hbr : ∀ q ∈ face i, ‖coefficient form i (i.insertNth v q)‖ ≤ B := by
      intro q hq
      apply (norm_le_pi_norm (fun j => coefficient form j (i.insertNth v q)) i).trans
      apply (hC _ ?_).trans (le_max_left _ _)
      have hq' := faceBox i hv hq
      refine ⟨⟨le_trans hlow hq'.1, hq'.2⟩, ?_⟩
      rcases hk with hk | ⟨hi, hk⟩
      · fin_cases i
        · left; left
          change |@Fin.insertNth 2 (fun _ => ℝ) 0 v q 0| = 2
          simpa [high] using congrArg abs hk
        · left; right
          change |@Fin.insertNth 2 (fun _ => ℝ) 1 v q 1| = 2
          simpa [high] using congrArg abs hk
        · right
          change @Fin.insertNth 2 (fun _ => ℝ) 2 v q 2 = 2
          simpa [high] using hk
      · fin_cases i
        · left; left
          change |@Fin.insertNth 2 (fun _ => ℝ) 0 v q 0| = 2
          simpa [low] using congrArg abs hk
        · left; right
          change |@Fin.insertNth 2 (fun _ => ℝ) 1 v q 1| = 2
          simpa [low] using congrArg abs hk
        · exact False.elim (hi rfl)
    have hv₂ := hv₁.trans_lt (by norm_num : (16 : ℝ≥0∞) < (⊤ : ℝ≥0∞))
    refine (norm_setIntegral_le_of_norm_le_const hv₂ hbr).trans ?_
    rw [mul_comm 16]
    apply mul_le_mul_of_nonneg_left _ hB
    simpa [Measure.real] using ENNReal.toReal_mono (by norm_num : (16 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞)) hv₁
  have htop (i : Fin 3) :
      (∫ q in face i, coefficient form i (i.insertNth (high i) q)) ≤ 16 * B :=
    (le_abs_self _).trans (faceBound i _ ⟨hle i, le_rfl⟩ (Or.inl rfl))
  have hbot (i : Fin 3) (hi : i ≠ 2) :
      -(16 * B) ≤ ∫ q in face i, coefficient form i (i.insertNth (low t i) q) :=
    (abs_le.mp (faceBound i _ ⟨le_rfl, hle i⟩ (Or.inr ⟨hi, rfl⟩))).1
  change (0 : ℝ) = ∑ i : Fin 3,
    ((∫ q in face i, coefficient form i (i.insertNth (high i) q)) -
      ∫ q in face i, coefficient form i (i.insertNth (low t i) q)) at hflux
  rw [Fin.sum_univ_three] at hflux
  have he : (∫ q in face 2, coefficient form 2 ((2 : Fin 3).insertNth (low t 2) q)) =
      ∫ q in square, sliceAreaDensity form t q := by
    have hf : face 2 = square := by
      have hl : low t ∘ (2 : Fin 3).succAbove = ![-2, -2] := by
        funext i
        fin_cases i <;> rfl
      have hh : high ∘ (2 : Fin 3).succAbove = ![2, 2] := by
        funext i
        fin_cases i <;> rfl
      change Icc (low t ∘ (2 : Fin 3).succAbove) (high ∘ (2 : Fin 3).succAbove) = _
      rw [hl, hh]
      rfl
    rw [hf]
    exact setIntegral_congr_fun measurableSet_Icc (fun q _ => last_coefficient form t q)
  rw [he] at hflux
  linarith [htop 0, htop 1, htop 2, hbot 0 (by decide), hbot 1 (by decide)]

private theorem shell_connected : IsConnected shell := by
  have hr : 1 < Module.rank ℝ (ComplexSpace 2) := by
    apply Module.one_lt_rank_of_one_lt_finrank
    change 1 < Module.finrank ℝ (Fin 2 → ℂ)
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex, Fin.sum_univ_two]
  have hs := isPathConnected_sphere hr (0 : ComplexSpace 2) (by norm_num : (0 : ℝ) ≤ 1)
  have hi := (convex_Ioo (1 : ℝ) 10).isPathConnected ⟨2, by norm_num⟩
  have him : shell =
      (fun p : ComplexSpace 2 × ℝ => p.2 • p.1) ''
        (Metric.sphere 0 1 ×ˢ Ioo (1 : ℝ) 10) := by
    ext p
    constructor
    · intro hp
      have hp' := mem_shell.mp hp
      have hn : 0 < ‖p‖ := by linarith [hp'.1]
      refine ⟨(‖p‖⁻¹ • p, ‖p‖), ⟨?_, hp'⟩, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
      · change ‖p‖ • (‖p‖⁻¹ • p) = p
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    · rintro ⟨⟨p, r⟩, ⟨hp, hr⟩, rfl⟩
      have hp' : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
      have hr' : 0 ≤ r := by linarith [hr.1]
      simpa [mem_shell, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr', hp'] using hr
  rw [him]
  exact ((hs.prod hi).image (continuous_snd.smul continuous_fst)).isConnected

private theorem square_mem {q : Fin 2 → ℝ} :
    q ∈ square ↔ q 0 ∈ Icc (-2 : ℝ) 2 ∧ q 1 ∈ Icc (-2 : ℝ) 2 := by
  simp [square, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two] <;> tauto

private theorem insert_xy (x y t : ℝ) :
    (2 : Fin 3).insertNth t ![x, y] = ![x, y, t] := by
  ext i : 1
  fin_cases i <;> rfl

private theorem insert_box {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2)
    {q : Fin 2 → ℝ} (hq : q ∈ square) :
    (2 : Fin 3).insertNth t q ∈ Icc (low 1) high := by
  have h := square_mem.mp hq
  refine ⟨?_, ?_⟩
  · intro i
    fin_cases i
    · exact h.1.1
    · exact h.2.1
    · exact ht.1
  · intro i
    fin_cases i
    · exact h.1.2
    · exact h.2.2
    · exact ht.2

private def lowerSlice : Set (Fin 2 → ℝ) :=
  square ∩ (fun q => lift ((2 : Fin 3).insertNth 1 q)) ⁻¹' shell

private theorem lowerSlice_measurable : MeasurableSet lowerSlice :=
  measurableSet_Icc.inter
    (shell_open.preimage (lift.continuous.comp (continuous_const.finInsertNth 2 continuous_id))).measurableSet

private theorem slice_continuous {form : ComplexSpace 2 → TwoForm 2}
    (hform : ContinuousOn form shell) (t : ℝ) {S : Set (Fin 2 → ℝ)}
    (hS : MapsTo (fun q => lift ((2 : Fin 3).insertNth t q)) S shell) :
    ContinuousOn (sliceAreaDensity form t) S :=
  (continuous_eval_const ![axis 0, Complex.I • axis 0]).comp_continuousOn
    (hform.comp (lift.continuous.comp (continuous_const.finInsertNth 2 continuous_id)).continuousOn hS)

-- Fatou bounds the area on the part of the bottom slice that lies in the shell.
private theorem lower_slice_integrable {form : ComplexSpace 2 → TwoForm 2}
    (hform : ContDiffOn ℝ ∞ form shell) (hc : ∀ p ∈ shell, extDerivWithin form shell p = 0)
    (hpos : ∀ p ∈ shell, ∀ v : ComplexSpace 2, v ≠ 0 → 0 < form p ![v, Complex.I • v]) :
    IntegrableOn (sliceAreaDensity form 1) lowerSlice := by
  obtain ⟨M, hM⟩ := uniform_area hform hc
  let t (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : t n ∈ Ioc (1 : ℝ) 2 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
    have hh : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    dsimp [t]
    linarith
  have htn : Tendsto t atTop (𝓝 1) := by
    simpa [t] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hs (n : ℕ) : MapsTo (fun q => lift ((2 : Fin 3).insertNth (t n) q)) square shell := by
    intro q hq
    exact lift_mem_shell (insert_box ⟨(ht n).1.le, (ht n).2⟩ hq) (Or.inl (ht n).1)
  have hcon (n : ℕ) : ContinuousOn (sliceAreaDensity form (t n)) square :=
    slice_continuous hform.continuousOn _ (hs n)
  have hnn (n : ℕ) : ∀ q ∈ square, 0 ≤ sliceAreaDensity form (t n) q :=
    fun q hq => (hpos _ (hs n hq) _ axis_zero_ne).le
  have hlim (q : Fin 2 → ℝ) (hq : q ∈ lowerSlice) :
      Tendsto (fun n => sliceAreaDensity form (t n) q) atTop (𝓝 (sliceAreaDensity form 1 q)) := by
    have hins : Continuous (fun u : ℝ => @Fin.insertNth 2 (fun _ => ℝ) 2 u q) :=
      Continuous.finInsertNth (A := fun _ => ℝ) 2
        (f := fun u : ℝ => u) (g := fun _ : ℝ => q) continuous_id continuous_const
    have hl := (lift.continuous.comp hins).continuousAt (x := (1 : ℝ))
    have hp := (hform.continuousOn _ hq.2).continuousAt (shell_open.mem_nhds hq.2)
    have hpc : ContinuousAt (fun u : ℝ => form (lift ((2 : Fin 3).insertNth u q))) 1 :=
      ContinuousAt.comp (f := fun u : ℝ => lift ((2 : Fin 3).insertNth u q)) hp hl
    have hct : ContinuousAt (fun u : ℝ => sliceAreaDensity form u q) 1 :=
      ContinuousAt.comp (f := fun u : ℝ => form (lift ((2 : Fin 3).insertNth u q)))
        (continuous_eval_const ![axis 0, Complex.I • axis 0]).continuousAt hpc
    exact hct.tendsto.comp htn
  let μ : Measure (Fin 2 → ℝ) := volume.restrict lowerSlice
  have hlim' : ∀ᵐ q ∂μ, Tendsto (fun n => ‖sliceAreaDensity form (t n) q‖ₑ) atTop
      (𝓝 ‖sliceAreaDensity form 1 q‖ₑ) :=
    (ae_restrict_mem lowerSlice_measurable).mono fun q hq => (hlim q hq).enorm
  have hmeas (n : ℕ) : AEMeasurable (fun q => ‖sliceAreaDensity form (t n) q‖ₑ) μ :=
    ((hcon n).mono inter_subset_left).aestronglyMeasurable lowerSlice_measurable |>.aemeasurable.enorm
  have hbound (n : ℕ) : (∫⁻ q, ‖sliceAreaDensity form (t n) q‖ₑ ∂μ) ≤ ENNReal.ofReal M := by
    have hi : IntegrableOn (sliceAreaDensity form (t n)) square volume :=
      (hcon n).integrableOn_compact (isCompact_Icc (α := Fin 2 → ℝ))
    have hnn' : ∀ᵐ q ∂(volume.restrict square), 0 ≤ sliceAreaDensity form (t n) q :=
      (ae_restrict_mem (show MeasurableSet square from measurableSet_Icc)).mono (hnn n)
    calc
      _ ≤ ∫⁻ q in square, ‖sliceAreaDensity form (t n) q‖ₑ :=
        lintegral_mono_set (show lowerSlice ⊆ square from inter_subset_left)
      _ = ENNReal.ofReal (∫ q in square, sliceAreaDensity form (t n) q) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi hnn']
        exact lintegral_congr_ae (hnn'.mono fun q hq => Real.enorm_of_nonneg hq)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (hM _ (ht n))
  refine ⟨(slice_continuous hform.continuousOn 1 (fun _ hq => hq.2)).aestronglyMeasurable
    lowerSlice_measurable, ?_⟩
  have hb : (∫⁻ q, ‖sliceAreaDensity form 1 q‖ₑ ∂μ) ≤ ENNReal.ofReal M := calc
    ∫⁻ q, ‖sliceAreaDensity form 1 q‖ₑ ∂μ =
        ∫⁻ q, liminf (fun n => ‖sliceAreaDensity form (t n) q‖ₑ) atTop ∂μ :=
      lintegral_congr_ae (hlim'.mono fun _ hq => hq.liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ q, ‖sliceAreaDensity form (t n) q‖ₑ ∂μ) atTop :=
      lintegral_liminf_le' hmeas
    _ ≤ ENNReal.ofReal M := liminf_le_of_le (by isBoundedDefault) fun b hb => by
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans (hbound n)
  exact hb.trans_lt ENNReal.ofReal_lt_top

private theorem lift_norm_z (x y t : ℝ) : ‖lift ![x, y, t] 0‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [Complex.sq_norm, lift_zero, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, pow_two]

-- Fubini selects a line on which the quadratic form has finite integral.
private theorem finite_energy_ray {form : ComplexSpace 2 → TwoForm 2}
    (h : IntegrableOn (sliceAreaDensity form 1) lowerSlice) :
    ∃ a y : ℝ, a ≤ 1 ∧ lift ![a, y, 1] ∉ shell ∧
      (∀ x ∈ Ioc a 2, lift ![x, y, 1] ∈ shell) ∧
      IntegrableOn (fun x => sliceAreaDensity form 1 ![x, y]) (Ioc a 2) := by
  let f := lowerSlice.indicator (sliceAreaDensity form 1)
  have hf : Integrable f := h.integrable_indicator lowerSlice_measurable
  have hp : Integrable (fun p : ℝ × ℝ => f ![p.1, p.2])
      ((volume : Measure ℝ).prod volume) := by
    have he := (volume_preserving_finTwoArrow ℝ).symm _
    exact he.integrable_comp_of_integrable hf
  obtain ⟨y, hy, hy'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := (volume : Measure ℝ)) (s := Ioo (0 : ℝ) (1/2))
    (by norm_num [Real.volume_Ioo])
    (hp.prod_left_ae.filter_mono (ae_mono Measure.restrict_le_self))
  let a := Real.sqrt (1 - y^2)
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hy₁ := hy.1
  have hy₂ := hy.2
  have ha₂ : a ^ 2 = 1 - y ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha₁ : a ≤ 1 := by nlinarith
  have hnorm (x : ℝ) : ‖lift ![x, y, 1] 0‖ ^ 2 = x ^ 2 + y ^ 2 := lift_norm_z x y 1
  have hbad : lift ![a, y, 1] ∉ shell := by
    intro hab
    have hn : ‖lift ![a, y, 1]‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
      fin_cases i
      · change ‖lift ![a, y, 1] 0‖ ≤ 1
        nlinarith [hnorm a, norm_nonneg (lift ![a, y, 1] 0)]
      · change ‖((1 : ℝ) : ℂ)‖ ≤ 1
        norm_num
    exact (not_lt_of_ge hn) (mem_shell.mp hab).1
  have hgood (x : ℝ) (hx : x ∈ Ioc a 2) : lift ![x, y, 1] ∈ shell := by
    have hx₀ := hx.1
    have hx₂ := hx.2
    refine mem_shell.mpr ⟨?_, (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 10)).2 ?_⟩
    · have hn0 : 1 < ‖lift ![x, y, 1] 0‖ := by
        have hh : a ^ 2 < x ^ 2 := by
          have hh := mul_pos (sub_pos.mpr hx₀) (show 0 < x + a by linarith)
          nlinarith
        nlinarith [hnorm x, norm_nonneg (lift ![x, y, 1] 0)]
      exact hn0.trans_le (norm_le_pi_norm _ 0)
    · intro i
      fin_cases i
      · change ‖lift ![x, y, 1] 0‖ < 10
        have hb₁ : x ^ 2 ≤ 4 := by
          have hh := mul_nonneg (sub_nonneg.mpr hx₂) (show 0 ≤ 2 + x by linarith)
          nlinarith
        have hb₂ : y ^ 2 ≤ 1 := by
          have hh := mul_nonneg (show 0 ≤ 1-y by linarith) (show 0 ≤ 1+y by linarith)
          nlinarith
        nlinarith [hnorm x, norm_nonneg (lift ![x, y, 1] 0)]
      · change ‖((1 : ℝ) : ℂ)‖ < 10
        norm_num
  refine ⟨a, y, ha₁, hbad, hgood, ?_⟩
  refine hy'.integrableOn.congr_fun ?_ measurableSet_Ioc
  intro x hx
  change f ![x, y] = sliceAreaDensity form 1 ![x, y]
  have hsquare : (![x, y] : Fin 2 → ℝ) ∈ square := square_mem.mpr
    ⟨⟨by change -2 ≤ x; linarith [hx.1], hx.2⟩,
      ⟨by change -2 ≤ y; linarith, by change y ≤ 2; linarith⟩⟩
  apply indicator_of_mem
  refine ⟨hsquare, ?_⟩
  change lift ((2 : Fin 3).insertNth 1 ![x, y]) ∈ shell
  rw [insert_xy]
  exact hgood x hx

private noncomputable def speed (form : ComplexSpace 2 → TwoForm 2)
    (p v : ComplexSpace 2) : ℝ :=
  Real.sqrt (form p ![v, Complex.I • v])

private theorem speed_nonneg (form : ComplexSpace 2 → TwoForm 2) (p v : ComplexSpace 2) :
    0 ≤ speed form p v := Real.sqrt_nonneg _

private theorem speed_smul (form : ComplexSpace 2 → TwoForm 2) (p v : ComplexSpace 2)
    {c : ℝ} (hc : 0 ≤ c) : speed form p (c • v) = c * speed form p v := by
  have he : (![c • v, Complex.I • (c • v)] : Fin 2 → ComplexSpace 2) =
      (fun i => (fun _ : Fin 2 => c) i • (![v, Complex.I • v] : Fin 2 → ComplexSpace 2) i) := by
    ext i : 1
    fin_cases i
    · rfl
    · change Complex.I • (c • v) = c • (Complex.I • v)
      exact smul_comm _ _ _
  rw [speed, he, ContinuousAlternatingMap.map_smul_univ, Fin.prod_univ_two]
  change Real.sqrt (c * c * _) = _
  rw [← pow_two, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, speed]

private theorem speed_continuous {form : ComplexSpace 2 → TwoForm 2}
    (hf : ContinuousOn form shell) :
    ContinuousOn (fun p : ComplexSpace 2 × ComplexSpace 2 => speed form p.1 p.2)
      (shell ×ˢ (univ : Set (ComplexSpace 2))) := by
  have h₁ := hf.comp continuous_fst.continuousOn
    (show MapsTo Prod.fst (shell ×ˢ (univ : Set (ComplexSpace 2))) shell from fun _ h => h.1)
  have h₂ : Continuous (fun p : ComplexSpace 2 × ComplexSpace 2 =>
      (![p.2, Complex.I • p.2] : Fin 2 → ComplexSpace 2)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_snd
    · exact continuous_snd.const_smul Complex.I
  exact Real.continuous_sqrt.comp_continuousOn
    (continuous_eval.comp_continuousOn (h₁.prodMk h₂.continuousOn))

private theorem lift_line (x u y : ℝ) :
    lift ![x + u, y, 1] = x • axis 0 + lift ![u, y, 1] := by
  have ht : (![x + u, y, 1] : Fin 3 → ℝ) = x • Pi.single 0 1 + ![u, y, 1] := by
    ext i : 1
    fin_cases i <;> simp [Pi.single_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
  rw [ht, map_add, map_smul, axis]

private theorem ray_length_bound (form : ComplexSpace 2 → TwoForm 2) {a y u v : ℝ}
    (hgood : ∀ x ∈ Ioc a 2, lift ![x, y, 1] ∈ shell)
    (hu : u ∈ Ioc a 2) (hv : v ∈ Ioc a 2) (huv : u < v) :
    kahlerEDist form (⟨lift ![u, y, 1], hgood u hu⟩ : shell)
      ⟨lift ![v, y, 1], hgood v hv⟩ ≤
      ENNReal.ofReal (∫ x in u..v, speed form (lift ![x, y, 1]) (axis 0)) := by
  let γ (t : ℝ) := ((v - u) * t) • axis 0 + lift ![u, y, 1]
  have he (t : ℝ) : γ t = lift ![(v - u) * t + u, y, 1] :=
    (lift_line _ _ _).symm
  have hγ : ContDiffOn ℝ 1 γ (Icc 0 1) := by
    apply ContDiff.contDiffOn
    dsimp [γ]
    fun_prop
  have hmap : MapsTo γ (Icc 0 1) shell := by
    intro t ht
    have ht₀ := ht.1
    have ht₁ := ht.2
    have hvu : 0 < v - u := sub_pos.mpr huv
    rw [he]
    apply hgood
    refine ⟨?_, ?_⟩
    · linarith [hu.1, mul_nonneg hvu.le ht₀]
    · linarith [hv.2, mul_le_mul_of_nonneg_left ht₁ hvu.le]
  have h₀ : γ 0 = lift ![u, y, 1] := by rw [he]; simp
  have h₁ : γ 1 = lift ![v, y, 1] := by rw [he]; simp
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      derivWithin γ (Icc 0 1) t = (v - u) • axis 0 := by
    have hh : HasDerivAt γ ((v - u) • axis 0) t := by
      simpa [γ] using
        (((hasDerivAt_id' t).const_mul (v - u)).smul_const (axis 0)).add_const (lift ![u, y, 1])
    exact hh.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) t ht)
  let f (x : ℝ) := speed form (lift ![x, y, 1]) (axis 0)
  have hi : (∫ t in (0 : ℝ)..1, speed form (γ t) (derivWithin γ (Icc 0 1) t)) =
      ∫ x in u..v, f x := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (v - u) * f ((v - u) * t + u) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num)]
        intro t ht
        change speed form (γ t) (derivWithin γ (Icc 0 1) t) = (v - u) * f ((v - u) * t + u)
        rw [hd t ht, he t, speed_smul form _ _ (sub_nonneg.mpr huv.le)]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        change (v - u) • (∫ t in (0 : ℝ)..1, f ((v - u) * t + u)) = _
        rw [intervalIntegral.smul_integral_comp_mul_add]
        simp
  unfold kahlerEDist
  refine iInf_le_of_le γ (iInf_le_of_le hγ (iInf_le_of_le hmap
    (iInf_le_of_le h₀ (iInf_le_of_le h₁ ?_))))
  exact ENNReal.ofReal_le_ofReal hi.le

private theorem speed_integrable {form : ComplexSpace 2 → TwoForm 2} {a y : ℝ}
    (h : IntegrableOn (fun x => sliceAreaDensity form 1 ![x, y]) (Ioc a 2)) :
    IntegrableOn (fun x => speed form (lift ![x, y, 1]) (axis 0)) (Ioc a 2) := by
  have he (x : ℝ) : speed form (lift ![x, y, 1]) (axis 0) =
      Real.sqrt (sliceAreaDensity form 1 ![x, y]) := by
    rw [speed, sliceAreaDensity, insert_xy]
  simp_rw [he]
  exact (integrable_const (1 : ℝ)).add h.norm |>.mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable h.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply, Real.norm_eq_abs]
      let z := sliceAreaDensity form 1 ![x, y]
      change Real.sqrt z ≤ 1 + |z|
      by_cases hz : 0 ≤ z
      · rw [abs_of_nonneg hz]
        nlinarith [Real.sq_sqrt hz, sq_nonneg (Real.sqrt z - 1)]
      · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hz)]
        positivity)

private theorem speed_pos {form : ComplexSpace 2 → TwoForm 2}
    (hp : ∀ p ∈ shell, ∀ v : ComplexSpace 2, v ≠ 0 → 0 < form p ![v, Complex.I • v])
    {p v : ComplexSpace 2} (h : p ∈ shell) (hv : v ≠ 0) : 0 < speed form p v :=
  Real.sqrt_pos.2 (hp p h v hv)

private theorem bump_derivative_bound {form : ComplexSpace 2 → TwoForm 2}
    (hf : ContinuousOn form shell)
    (hp : ∀ p ∈ shell, ∀ v : ComplexSpace 2, v ≠ 0 → 0 < form p ![v, Complex.I • v])
    {x : ComplexSpace 2} (b : ContDiffBump x) (hb : Metric.closedBall x b.rOut ⊆ shell) :
    ∃ C : ℝ, 0 < C ∧ ∀ p v : ComplexSpace 2,
      ‖fderiv ℝ (b : ComplexSpace 2 → ℝ) p v‖ ≤ C * speed form p v := by
  let K := Metric.closedBall x b.rOut ×ˢ Metric.sphere (0 : ComplexSpace 2) 1
  have hk : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have had : ∀ z ∈ K, 0 < speed form z.1 z.2 := by
    rintro ⟨p, v⟩ ⟨h₁, h₂⟩
    have hn : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using h₂
    exact speed_pos hp (hb h₁) (by rintro rfl; simp at hn)
  have hd : Continuous (fderiv ℝ (b : ComplexSpace 2 → ℝ)) :=
    (b.contDiff (n := 1)).continuous_fderiv (by norm_num)
  have hdc : Continuous (fun z : ComplexSpace 2 × ComplexSpace 2 =>
      ‖fderiv ℝ (b : ComplexSpace 2 → ℝ) z.1 z.2‖) :=
    ((hd.comp continuous_fst).clm_apply continuous_snd).norm
  have hs := (speed_continuous hf).mono
    (show K ⊆ shell ×ˢ (univ : Set (ComplexSpace 2)) from fun _ h => ⟨hb h.1, mem_univ _⟩)
  obtain ⟨C₀, hC₀⟩ := hk.exists_bound_of_continuousOn
    (hdc.continuousOn.div hs (fun z hz => (had z hz).ne'))
  let C : ℝ := max C₀ 1
  have hC : 0 < C := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨C, hC, fun p v => ?_⟩
  by_cases hmem : p ∈ Metric.closedBall x b.rOut
  · by_cases hv : v = 0
    · subst v
      simpa using mul_nonneg hC.le (speed_nonneg form p 0)
    · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hinv : 0 < ‖v‖⁻¹ := inv_pos.mpr hn
      have hv' : ‖‖v‖⁻¹ • v‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg hinv.le, inv_mul_cancel₀ hn.ne']
      have hK : (p, ‖v‖⁻¹ • v) ∈ K :=
        ⟨hmem, by simpa [Metric.mem_sphere, dist_zero_right] using hv'⟩
      have hden := had _ hK
      have hq := hC₀ _ hK
      change ‖‖fderiv ℝ (b : ComplexSpace 2 → ℝ) p (‖v‖⁻¹ • v)‖ /
        speed form p (‖v‖⁻¹ • v)‖ ≤ C₀ at hq
      rw [Real.norm_eq_abs] at hq
      have hquot := (le_abs_self _).trans (hq.trans (le_max_left C₀ 1))
      have hnorm : ‖fderiv ℝ (b : ComplexSpace 2 → ℝ) p (‖v‖⁻¹ • v)‖ ≤
          C * speed form p (‖v‖⁻¹ • v) := (div_le_iff₀ hden).mp hquot
      rw [map_smul, norm_smul, Real.norm_of_nonneg hinv.le, speed_smul form _ _ hinv.le,
        ← mul_left_comm ‖v‖⁻¹ C] at hnorm
      exact (mul_le_mul_iff_right₀ hinv).mp hnorm
  · have hzero := fderiv_of_notMem_tsupport ℝ
      (show p ∉ tsupport (b : ComplexSpace 2 → ℝ) from b.tsupport_eq ▸ hmem)
    rw [hzero, ContinuousLinearMap.zero_apply, norm_zero]
    exact mul_nonneg hC.le (speed_nonneg form p v)

-- A smooth bump supported in the shell gives a positive lower bound on
-- the length of any path from its center to outside its support ball.
private theorem intrinsic_separation {form : ComplexSpace 2 → TwoForm 2}
    (hf : ContinuousOn form shell)
    (hp : ∀ p ∈ shell, ∀ v : ComplexSpace 2, v ≠ 0 → 0 < form p ![v, Complex.I • v])
    (x : shell) :
    ∃ R δ : ℝ, 0 < δ ∧ Metric.closedBall x.val R ⊆ shell ∧
      ∀ y : shell, y.val ∉ Metric.closedBall x.val R →
        ENNReal.ofReal δ ≤ kahlerEDist form x y := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.mp (shell_open.mem_nhds x.property)
  let b : ContDiffBump x.val := ⟨R / 4, R / 2, by linarith, by linarith⟩
  have hb : Metric.closedBall x.val b.rOut ⊆ shell :=
    (Metric.closedBall_subset_ball (show b.rOut < R by dsimp [b]; linarith)).trans hball
  obtain ⟨C, hC, hbound⟩ := bump_derivative_bound hf hp b hb
  refine ⟨b.rOut, C⁻¹, inv_pos.mpr hC, hb, fun y hy => ?_⟩
  have h₀ : b x.val = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  have h₁ : b y.val = 0 := Function.notMem_support.mp (by
    rw [b.support_eq]
    exact fun h => hy (Metric.ball_subset_closedBall h))
  unfold kahlerEDist
  refine le_iInf fun γ => le_iInf fun hγ => le_iInf fun hmap =>
    le_iInf fun hstart => le_iInf fun hend => ENNReal.ofReal_le_ofReal ?_
  let g (t : ℝ) := speed form (γ t) (derivWithin γ (Icc 0 1) t)
  let F (t : ℝ) := b (γ t)
  have hab : (0 : ℝ) ≤ 1 := zero_le_one
  have hder : ContinuousOn (derivWithin γ (Icc 0 1)) (Icc 0 1) :=
    hγ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  have hg : ContinuousOn g (Icc 0 1) :=
    (speed_continuous hf).comp (hγ.continuousOn.prodMk hder)
      (fun t ht => ⟨hmap ht, mem_univ _⟩)
  have hFc : ContinuousOn F (Icc 0 1) :=
    (b.contDiff (n := 1)).continuous.comp_continuousOn hγ.continuousOn
  have hFder (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (fderiv ℝ (b : ComplexSpace 2 → ℝ) (γ t)
        (derivWithin γ (Icc 0 1) t)) t := by
    have hN := Icc_mem_nhds ht.1 ht.2
    have hd := (hγ.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt hN
    rw [derivWithin_of_mem_nhds hN]
    exact ((b.contDiff (n := 1)).differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
      hd.hasDerivAt
  have hFdiff : DifferentiableOn ℝ F (Ioo 0 1) :=
    fun t ht => (hFder t ht).differentiableAt.differentiableWithinAt
  have hlen : ‖F 1 - F 0‖ ≤ ∫ t in (0 : ℝ)..1, C * g t :=
    norm_sub_le_integral_of_norm_deriv_le_of_le hab hFc hFdiff
      (Filter.Eventually.of_forall fun t ht => by
        rw [(hFder t ht).deriv]
        exact hbound _ _)
      ((continuousOn_const.mul hg).intervalIntegrable_of_Icc hab)
  have hleft : ‖F 1 - F 0‖ = 1 := by
    dsimp [F]
    rw [hend, hstart, h₁, h₀]
    norm_num
  rw [hleft, intervalIntegral.integral_const_mul] at hlen
  change C⁻¹ ≤ ∫ t in (0 : ℝ)..1, g t
  rw [← one_div, div_le_iff₀ hC, mul_comm]
  exact hlen

private theorem shell_incomplete : ¬ AdmitsCompleteKahlerMetric shell := by
  rintro ⟨form, hf, hc, -, hp, d, hd, hdist⟩
  obtain ⟨a, y, ha, hbad, hgood, hi⟩ := finite_energy_ray (lower_slice_integrable hf hc hp)
  let f (x : ℝ) := speed form (lift ![x, y, 1]) (axis 0)
  have hfi : IntegrableOn f (Ioc a 2) := speed_integrable hi
  let r (n : ℕ) : ℝ := a + 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : r n ∈ Ioc a 2 := by
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have h₀ : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have h₁ : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    exact ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hranti : Antitone r := by
    intro m n hmn
    have hh : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (by linarith)) a
  have hr_lim : Tendsto r atTop (𝓝 a) := by
    simpa [r] using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0))
  have hmeasure (n : ℕ) :
      (volume.restrict (Ioc a 2) : Measure ℝ) (Ioc a (r n)) = ENNReal.ofReal (r n - a) := by
    rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc le_rfl (hr n).2),
      Real.volume_Ioc]
  have hμ : Tendsto (fun n => (volume.restrict (Ioc a 2) : Measure ℝ) (Ioc a (r n)))
      atTop (𝓝 0) := by
    simp only [hmeasure]
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (hr_lim.sub tendsto_const_nhds : Tendsto (fun n => r n - a) atTop (𝓝 (a - a)))
  have htail : Tendsto (fun n => ∫ x in a..r n, f x) atTop (𝓝 0) := by
    have hh := hfi.tendsto_setIntegral_nhds_zero (s := fun n => Ioc a (r n)) hμ
    convert hh using 1
    funext n
    rw [intervalIntegral.integral_of_le (hr n).1.le, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc le_rfl (hr n).2)]
  letI : MetricSpace shell := d
  letI : PseudoMetricSpace shell := d.toPseudoMetricSpace
  letI : Dist shell := d.toDist
  letI : UniformSpace shell := d.toUniformSpace
  letI : TopologicalSpace shell := d.toUniformSpace.toTopologicalSpace
  letI : @CompleteSpace shell d.toUniformSpace := hd
  let seq (n : ℕ) : shell := ⟨lift ![r n, y, 1], hgood (r n) (hr n)⟩
  have hseq : CauchySeq seq := Metric.cauchySeq_iff'.2 fun ε hε => by
    obtain ⟨N, hN⟩ := (htail.eventually (gt_mem_nhds hε)).exists
    refine ⟨N, fun n hn => ?_⟩
    have hle := hranti hn
    rcases hle.lt_or_eq with hlt | heq
    · have hcomp : (∫ x in r n..r N, f x) ≤ ∫ x in a..r N, f x :=
        intervalIntegral.integral_mono_interval (hr n).1.le hle le_rfl
          (Filter.Eventually.of_forall fun x => speed_nonneg _ _ _)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hr N).1.le).2
            (hfi.mono_set (Ioc_subset_Ioc le_rfl (hr N).2)))
      have hle' : ENNReal.ofReal (dist (seq n) (seq N)) ≤
          ENNReal.ofReal (∫ x in a..r N, f x) :=
        (hdist (seq n) (seq N)).le.trans
          ((ray_length_bound form hgood (hr n) (hr N) hlt).trans (ENNReal.ofReal_le_ofReal hcomp))
      have hnn : 0 ≤ ∫ x in a..r N, f x :=
        intervalIntegral.integral_nonneg (hr N).1.le (fun x _ => speed_nonneg _ _ _)
      exact ((ENNReal.ofReal_le_ofReal_iff hnn).mp hle').trans_lt hN
    · have he : seq n = seq N := Subtype.ext (by change lift ![r n, y, 1] = lift ![r N, y, 1]; rw [heq])
      simpa [he] using hε
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hseq
  obtain ⟨R, δ, hδ, hball, hsep⟩ := intrinsic_separation hf.continuousOn hp x
  have hlim : Tendsto (fun n => (seq n).val) atTop (𝓝 (lift ![a, y, 1])) := by
    have hcon : Continuous (fun u : ℝ => lift ![u, y, 1]) := by
      apply lift.continuous.comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_id
      · exact continuous_const
      · exact continuous_const
    exact hcon.continuousAt.tendsto.comp hr_lim
  have hout : ∀ᶠ n in atTop, (seq n).val ∉ Metric.closedBall x.val R :=
    hlim.eventually (Metric.isClosed_closedBall.isOpen_compl.mem_nhds (fun h => hbad (hball h)))
  have hnear := (Metric.tendsto_nhds.mp hx) δ hδ
  obtain ⟨n, houtn, hnearn⟩ := (hout.and hnear).exists
  have hle' : ENNReal.ofReal δ ≤ ENNReal.ofReal (dist x (seq n)) :=
    (hsep (seq n) houtn).trans (hdist x (seq n)).ge
  have hle := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hle'
  rw [dist_comm] at hle
  exact (not_lt_of_ge hle) hnearn

end Mo449367
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449367.main) := by
  intro h
  exact OMA.Mo449367.shell_incomplete
    (h 2 OMA.Mo449367.shell OMA.Mo449367.shell_open
      OMA.Mo449367.shell_connected OMA.Mo449367.shell_bounded)
