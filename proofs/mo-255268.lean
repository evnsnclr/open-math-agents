import OMAStatements.S_mo_255268
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Poisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/- Crux. For every r, η : ℝ with 0 < r and 0 < η and every g : ℂ → ℝ
   continuous on Metric.sphere 0 r, there exists H : ℂ → ℂ such that
   (∀ z : ℂ, AnalyticAt ℂ H z) and
   (∀ z : ℂ, z ∈ Metric.sphere 0 r → |(H z).re - g z| ≤ η).

   The submean argument uses the following minorant. For real p > 2, let a = π/(2p), s = sin a, and define
   G on ℂ as follows. If |Re z| ≤ s ‖z‖, put
     G(z) = -(cos a / sin a) Re ((u z)^p),
   where u = -i if Im z ≥ 0 and u = i otherwise, and the power is principal.
   Otherwise put G(z) = (p/2) ‖z‖^(p-2) ((Re z / s)^2 - ‖z‖²).
   For every c : ℂ, r > 0, and every f : ℂ → ℂ complex differentiable on a
   neighborhood of the closed disk of center c and radius r,
   G(f(c)) ≤ (2π)⁻¹ ∫ t in 0..2π, G(f(c + r exp(it))).
   For every z : ℂ, G(z) ≤ (|Re z|/s)^p - ‖z‖^p.
-/

open Set Filter MeasureTheory
open scoped Topology
open OMA.S_mo_255268

private noncomputable def angle (p : ℝ) : ℝ := Real.pi / (2 * p)

private lemma angle_pos {p : ℝ} (hp : 0 < p) : 0 < angle p := by
  unfold angle
  positivity

private lemma angle_lt_quarter {p : ℝ} (hp : 2 < p) : angle p < Real.pi / 4 := by
  unfold angle
  exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)

private lemma mul_angle {p : ℝ} (hp : p ≠ 0) : p * angle p = Real.pi / 2 := by
  unfold angle
  field_simp

private lemma sector_sine {p x : ℝ} (hp : 2 < p)
    (hx₀ : 0 < x) (hx : x ≤ angle p) :
    Real.sin (2 * x) / Real.sin (2 * angle p) ≤ Real.sin (p * x) := by
  let a := angle p
  have hp₀ : 0 < p := by linarith
  have haq := angle_lt_quarter hp
  have hpa : p * a = Real.pi / 2 := mul_angle hp₀.ne'
  have hsin₂ (y : ℝ) (hy₀ : 0 < y) (hya : y ≤ a) : 0 < Real.sin (2 * y) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  let W : ℝ → ℝ := fun y =>
    p * Real.cos (p * y) * Real.sin (2 * y) -
      2 * Real.sin (p * y) * Real.cos (2 * y)
  have hsin (k y : ℝ) : HasDerivAt (fun t : ℝ => Real.sin (k * t))
      (Real.cos (k * y) * k) y := by
    have h : HasDerivAt (fun t : ℝ => k * t) k y := by
      simpa using (hasDerivAt_id y).const_mul k
    exact (Real.hasDerivAt_sin _).comp y h
  have hcos (k y : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (k * t))
      (-Real.sin (k * y) * k) y := by
    have h : HasDerivAt (fun t : ℝ => k * t) k y := by
      simpa using (hasDerivAt_id y).const_mul k
    exact (Real.hasDerivAt_cos _).comp y h
  have hW (y : ℝ) : HasDerivAt W
      ((4 - p ^ 2) * Real.sin (p * y) * Real.sin (2 * y)) y := by
    convert (((hcos p y).const_mul p).mul (hsin 2 y)).sub
      (((hsin p y).const_mul 2).mul (hcos 2 y)) using 1 <;> first | rfl | ring
  have hWa : AntitoneOn W (Icc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun y _ => (hW y).continuousAt.continuousWithinAt
    · exact fun y _ => (hW y).differentiableAt.differentiableWithinAt
    intro y hy
    rw [interior_Icc] at hy
    rw [(hW y).deriv]
    have hpy : p * y ≤ Real.pi / 2 :=
      (mul_le_mul_of_nonneg_left hy.2.le hp₀.le).trans_eq hpa
    have hs : 0 ≤ Real.sin (p * y) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hp₀.le hy.1.le)
        (by linarith [Real.pi_pos])
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hs) (hsin₂ y hy.1 hy.2.le).le
  have hW₀ (y : ℝ) (hy₀ : 0 ≤ y) (hya : y ≤ a) : W y ≤ 0 := by
    simpa [W] using hWa ⟨le_rfl, hy₀.trans hya⟩ ⟨hy₀, hya⟩ hy₀
  let R : ℝ → ℝ := fun y => Real.sin (p * y) / Real.sin (2 * y)
  have hR (y : ℝ) (hy₀ : 0 < y) (hya : y ≤ a) :
      HasDerivAt R (W y / Real.sin (2 * y) ^ 2) y := by
    convert (hsin p y).div (hsin 2 y) (hsin₂ y hy₀ hya).ne' using 1 <;>
      first | rfl | simp only [W]; ring
  have hRa : AntitoneOn R (Icc x a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro y hy
      exact (hR y (hx₀.trans_le hy.1) hy.2).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      exact (hR y (hx₀.trans hy.1) hy.2.le).differentiableAt.differentiableWithinAt
    intro y hy
    rw [interior_Icc] at hy
    have hy₀ := hx₀.trans hy.1
    rw [(hR y hy₀ hy.2.le).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (hW₀ y hy₀.le hy.2.le) (sq_nonneg _)
  have h := hRa ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
  change Real.sin (p * a) / Real.sin (2 * a) ≤
    Real.sin (p * x) / Real.sin (2 * x) at h
  rw [hpa, Real.sin_pi_div_two] at h
  have hh := (le_div_iff₀ (hsin₂ x hx₀ hx)).mp h
  simpa [one_div, div_eq_mul_inv, mul_comm] using hh

private lemma sector_angular {p x : ℝ} (hp : 2 < p)
    (hx₀ : 0 ≤ x) (hx : x ≤ angle p) :
    p / (2 * Real.sin (2 * angle p)) *
      (Real.cos (2 * x) - Real.cos (2 * angle p)) ≤ Real.cos (p * x) := by
  let a := angle p
  have hp₀ : 0 < p := by linarith
  have hpa : p * a = Real.pi / 2 := mul_angle hp₀.ne'
  let F : ℝ → ℝ := fun y => Real.cos (p * y) -
    p / (2 * Real.sin (2 * a)) * (Real.cos (2 * y) - Real.cos (2 * a))
  have hcos (k y : ℝ) : HasDerivAt (fun t : ℝ => Real.cos (k * t))
      (-Real.sin (k * y) * k) y := by
    have h : HasDerivAt (fun t : ℝ => k * t) k y := by
      simpa using (hasDerivAt_id y).const_mul k
    exact (Real.hasDerivAt_cos _).comp y h
  have hF (y : ℝ) : HasDerivAt F
      (-Real.sin (p * y) * p -
        p / (2 * Real.sin (2 * a)) * (-Real.sin (2 * y) * 2)) y :=
    (hcos p y).sub (((hcos 2 y).sub_const _).const_mul _)
  have hsa : 0 < Real.sin (2 * a) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos (by norm_num) (angle_pos hp₀))
      (by linarith [angle_lt_quarter hp, Real.pi_pos])
  have hFa : AntitoneOn F (Icc 0 a) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun y _ => (hF y).continuousAt.continuousWithinAt
    · exact fun y _ => (hF y).differentiableAt.differentiableWithinAt
    intro y hy
    rw [interior_Icc] at hy
    rw [(hF y).deriv]
    have hy' := sector_sine hp hy.1 hy.2.le
    have hh : p / (2 * Real.sin (2 * a)) * (-Real.sin (2 * y) * 2) =
        -p * (Real.sin (2 * y) / Real.sin (2 * a)) := by
      field_simp
    rw [hh]
    nlinarith [mul_le_mul_of_nonneg_left hy' hp₀.le]
  have h := hFa ⟨hx₀, hx⟩ ⟨hx₀.trans hx, le_rfl⟩ hx
  change F a ≤ F x at h
  dsimp [F] at h
  rw [hpa, Real.cos_pi_div_two, sub_self, mul_zero, sub_zero] at h
  exact sub_nonneg.mp h

private lemma sin_angle_pos {p : ℝ} (hp : 2 < p) : 0 < Real.sin (angle p) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_pos (by linarith))
    (by linarith [angle_lt_quarter hp, Real.pi_pos])

private lemma cos_angle_pos {p : ℝ} (hp : 2 < p) : 0 < Real.cos (angle p) :=
  Real.cos_pos_of_mem_Ioo
    ⟨by linarith [angle_pos (p := p) (by linarith), Real.pi_pos],
      by linarith [angle_lt_quarter hp, Real.pi_pos]⟩

private lemma sector_tangent {p x : ℝ} (hp : 2 < p) (hx₀ : 0 ≤ x)
    (hx : x ≤ angle p) :
    -(Real.cos (angle p) / Real.sin (angle p)) * Real.cos (p * x) ≤
      (p / 2) * ((Real.sin x / Real.sin (angle p)) ^ 2 - 1) := by
  have h := sector_angular hp hx₀ hx
  have hs := sin_angle_pos hp
  have hc := cos_angle_pos hp
  have hh := mul_le_mul_of_nonneg_left h (div_nonneg hc.le hs.le)
  rw [Real.cos_two_mul_eq_one_sub, Real.cos_two_mul_eq_one_sub, Real.sin_two_mul] at hh
  have he :
      Real.cos (angle p) / Real.sin (angle p) *
        (p / (2 * (2 * Real.sin (angle p) * Real.cos (angle p))) *
          ((1 - 2 * Real.sin x ^ 2) - (1 - 2 * Real.sin (angle p) ^ 2))) =
      -((p / 2) * ((Real.sin x / Real.sin (angle p)) ^ 2 - 1)) := by
    field_simp
    <;> ring
  rw [he] at hh
  linarith

private lemma tangent_rpow {p y : ℝ} (hp : 2 < p) (hy : 0 ≤ y) :
    (p / 2) * (y ^ 2 - 1) ≤ y ^ p - 1 := by
  have h := one_add_mul_self_le_rpow_one_add (s := y ^ 2 - 1)
    (p := p / 2) (by nlinarith [sq_nonneg y]) (by linarith)
  rw [show 1 + (y ^ 2 - 1) = y ^ 2 by ring, ← Real.rpow_two,
    ← Real.rpow_mul hy, show 2 * (p / 2) = p by ring] at h
  simp only [Real.rpow_two] at h
  exact le_sub_iff_add_le.mpr (by simpa only [add_comm] using h)

private lemma cpow_re_polar {z : ℂ} (hz : z ≠ 0) (q : ℝ) :
    (z ^ (q : ℂ)).re = ‖z‖ ^ q * Real.cos (q * z.arg) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add, Complex.log_re, Complex.log_im,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  ring_nf

private lemma cpow_im_polar {z : ℂ} (hz : z ≠ 0) (q : ℝ) :
    (z ^ (q : ℂ)).im = ‖z‖ ^ q * Real.sin (q * z.arg) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.exp_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add, Complex.log_re, Complex.log_im,
    Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  ring_nf

private noncomputable def turned (z : ℂ) : ℂ :=
  (if 0 ≤ z.im then -Complex.I else Complex.I) * z

private lemma norm_turned (z : ℂ) : ‖turned z‖ = ‖z‖ := by
  unfold turned
  split <;> simp

private lemma turned_re_nonneg (z : ℂ) : 0 ≤ (turned z).re := by
  unfold turned
  split_ifs with h
  · simpa [Complex.mul_re] using h
  · simpa [Complex.mul_re] using le_of_lt (lt_of_not_ge h)

private lemma abs_turned_im (z : ℂ) : |(turned z).im| = |z.re| := by
  unfold turned
  split_ifs <;> simp [Complex.mul_im]

private noncomputable def minorant (p : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ p * (if |z.re| ≤ Real.sin (angle p) * ‖z‖ then
    -(Real.cos (angle p) / Real.sin (angle p)) *
      Real.cos (p * (turned z).arg)
  else (p / 2) * ((|z.re| / (Real.sin (angle p) * ‖z‖)) ^ 2 - 1))

private lemma minorant_zero {p : ℝ} (hp : 2 < p) : minorant p 0 = 0 := by
  unfold minorant
  simp [Real.zero_rpow (show p ≠ 0 by linarith)]

private lemma minorant_le {p : ℝ} (hp : 2 < p) (z : ℂ) :
    minorant p z ≤ (|z.re| / Real.sin (angle p)) ^ p - ‖z‖ ^ p := by
  by_cases hz : z = 0
  · simp [hz, minorant_zero hp, Real.zero_rpow (show p ≠ 0 by linarith)]
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hs := sin_angle_pos hp
  let y := |z.re| / (Real.sin (angle p) * ‖z‖)
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hscale : ‖z‖ * y = |z.re| / Real.sin (angle p) := by
    dsimp [y]
    field_simp
  have hh := tangent_rpow hp hy
  have hsinArg : Real.sin |(turned z).arg| = |z.re| / ‖z‖ := by
    have ha := Complex.abs_arg_le_pi_div_two_iff.mpr (turned_re_nonneg z)
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos, ha]),
      Complex.sin_arg, abs_div, abs_turned_im, abs_of_nonneg (norm_nonneg _), norm_turned]
  have hg :
      (if |z.re| ≤ Real.sin (angle p) * ‖z‖ then
        -(Real.cos (angle p) / Real.sin (angle p)) * Real.cos (p * (turned z).arg)
      else (p / 2) * (y ^ 2 - 1)) ≤ (p / 2) * (y ^ 2 - 1) := by
    split_ifs with h
    · have ha := Complex.abs_arg_le_pi_div_two_iff.mpr (turned_re_nonneg z)
      have hb : angle p ≤ Real.pi / 2 := by linarith [angle_lt_quarter hp, Real.pi_pos]
      have ha₀ := abs_nonneg (turned z).arg
      have hb₀ := angle_pos (p := p) (by linarith)
      have hx : |(turned z).arg| ≤ angle p := by
        apply (Real.strictMonoOn_sin.le_iff_le ⟨by linarith [Real.pi_pos], ha⟩
          ⟨by linarith [Real.pi_pos], hb⟩).mp
        rw [hsinArg]
        exact (div_le_iff₀ hr).mpr h
      have hy' : Real.sin |(turned z).arg| / Real.sin (angle p) = y := by
        rw [hsinArg]
        dsimp [y]
        ring
      have he : Real.cos (p * |(turned z).arg|) = Real.cos (p * (turned z).arg) := by
        calc
          Real.cos (p * |(turned z).arg|) = Real.cos |p * (turned z).arg| := by
            rw [abs_mul, abs_of_pos (show 0 < p by linarith)]
          _ = _ := Real.cos_abs _
      simpa only [he, hy'] using sector_tangent hp ha₀ hx
    · exact le_rfl
  unfold minorant
  change ‖z‖ ^ p * _ ≤ (|z.re| / Real.sin (angle p)) ^ p - ‖z‖ ^ p
  rw [← hscale, Real.mul_rpow hr.le hy]
  calc
    _ ≤ ‖z‖ ^ p * (y ^ p - 1) :=
      mul_le_mul_of_nonneg_left (hg.trans hh) (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [mul_sub, mul_one]

private lemma angular_support {p c₀ c₁ c₂ : ℝ} (hp : 0 < p)
    (hΔ : 0 < p ^ 2 * (c₀ + c₁) - 4 * c₁) :
    ∀ᶠ t : ℝ in 𝓝 0,
      (c₀ + c₁) * Real.cos (p * t) + (2 * c₂ / p) * Real.sin (p * t) ≤
        c₀ + c₁ * Real.cos (2 * t) + c₂ * Real.sin (2 * t) := by
  let F : ℝ → ℝ := fun t => c₀ + c₁ * Real.cos (2 * t) + c₂ * Real.sin (2 * t) -
    ((c₀ + c₁) * Real.cos (p * t) + (2 * c₂ / p) * Real.sin (p * t))
  let D : ℝ → ℝ := fun t => c₁ * (-Real.sin (2 * t) * 2) +
    c₂ * (Real.cos (2 * t) * 2) -
    ((c₀ + c₁) * (-Real.sin (p * t) * p) + (2 * c₂ / p) * (Real.cos (p * t) * p))
  have hlin (k t : ℝ) : HasDerivAt (fun x : ℝ => k * x) k t := by
    simpa using (hasDerivAt_id t).const_mul k
  have hsin (k t : ℝ) : HasDerivAt (fun x : ℝ => Real.sin (k * x))
      (Real.cos (k * t) * k) t :=
    (Real.hasDerivAt_sin _).comp t (hlin k t)
  have hcos (k t : ℝ) : HasDerivAt (fun x : ℝ => Real.cos (k * x))
      (-Real.sin (k * t) * k) t :=
    (Real.hasDerivAt_cos _).comp t (hlin k t)
  have hF (t : ℝ) : HasDerivAt F (D t) t :=
    ((((hcos 2 t).const_mul c₁).const_add c₀).add ((hsin 2 t).const_mul c₂)).sub
      (((hcos p t).const_mul (c₀ + c₁)).add ((hsin p t).const_mul (2 * c₂ / p)))
  have hD : HasDerivAt D (p ^ 2 * (c₀ + c₁) - 4 * c₁) 0 := by
    have h := ((((hsin 2 0).neg.mul_const 2).const_mul c₁).add
      (((hcos 2 0).mul_const 2).const_mul c₂)).sub
      ((((hsin p 0).neg.mul_const p).const_mul (c₀ + c₁)).add
        (((hcos p 0).mul_const p).const_mul (2 * c₂ / p)))
    convert h using 1 <;> first | rfl | simp; ring
  have hDF : deriv F = D := funext fun t => (hF t).deriv
  have hmin : IsLocalMin F 0 := by
    apply isLocalMin_of_deriv_deriv_pos
    · simpa only [hDF, hD.deriv] using hΔ
    · rw [hDF]
      simp only [D, mul_zero, Real.sin_zero, Real.cos_zero, neg_zero, one_mul,
        zero_mul, zero_add]
      field_simp [hp.ne']
      <;> ring
    · exact (hF 0).continuousAt
  filter_upwards [hmin] with t ht
  have h0 : F 0 = 0 := by simp [F]
  change F 0 ≤ F t at ht
  rw [h0] at ht
  exact sub_nonneg.mp ht

private noncomputable def outerAngle (p x : ℝ) : ℝ :=
  (p / 2) * ((Real.sin x / Real.sin (angle p)) ^ 2 - 1)

private noncomputable def outerSlope (p x : ℝ) : ℝ :=
  Real.sin (2 * x) / (2 * Real.sin (angle p) ^ 2)

private lemma outerAngle_support {p b : ℝ} (hp : 2 < p)
    (hb : Real.sin (angle p) ^ 2 ≤ Real.sin b ^ 2) :
    ∀ᶠ x : ℝ in 𝓝 b,
      outerAngle p b * Real.cos (p * (x - b)) +
        outerSlope p b * Real.sin (p * (x - b)) ≤ outerAngle p x := by
  let s := Real.sin (angle p)
  have hs : 0 < s := sin_angle_pos hp
  have hp₀ : 0 < p := by linarith
  let c₀ := p / 2 * (1 / (2 * s ^ 2) - 1)
  let c₁ := -(p / 2) * Real.cos (2 * b) / (2 * s ^ 2)
  let c₂ := (p / 2) * Real.sin (2 * b) / (2 * s ^ 2)
  have hc : 0 < Real.cos (2 * angle p) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [angle_pos hp₀, Real.pi_pos],
      by linarith [angle_lt_quarter hp]⟩
  rw [Real.cos_two_mul_eq_one_sub] at hc
  have hδ : 0 < p ^ 2 * (c₀ + c₁) - 4 * c₁ := by
    have he : p ^ 2 * (c₀ + c₁) - 4 * c₁ =
        p / (2 * s ^ 2) * ((p ^ 2 - 4) * (Real.sin b ^ 2 - s ^ 2) + (2 - 4 * s ^ 2)) := by
      dsimp [c₀, c₁]
      rw [Real.cos_two_mul_eq_one_sub]
      field_simp [hs.ne']
      <;> ring
    rw [he]
    have h₁ : 0 ≤ (p ^ 2 - 4) * (Real.sin b ^ 2 - s ^ 2) := by
      exact mul_nonneg (by nlinarith) (sub_nonneg.mpr hb)
    have h₂ : 0 < 2 - 4 * s ^ 2 := by dsimp [s]; linarith
    exact mul_pos (by positivity) (add_pos_of_nonneg_of_pos h₁ h₂)
  have htrig (x : ℝ) : outerAngle p x =
      c₀ + c₁ * Real.cos (2 * (x - b)) + c₂ * Real.sin (2 * (x - b)) := by
    have hcos : Real.cos (2 * x) = Real.cos (2 * b) * Real.cos (2 * (x - b)) -
        Real.sin (2 * b) * Real.sin (2 * (x - b)) := by
      rw [← Real.cos_add, show 2 * b + 2 * (x - b) = 2 * x by ring]
    have hsin : 2 * Real.sin x ^ 2 = 1 - Real.cos (2 * x) := by
      rw [Real.cos_two_mul_eq_one_sub]; ring
    have he : outerAngle p x = p / 2 * ((1 - Real.cos (2 * x)) / (2 * s ^ 2) - 1) := by
      unfold outerAngle
      rw [← hsin]
      change p / 2 * ((Real.sin x / s) ^ 2 - 1) = _
      field_simp [hs.ne']
      <;> ring
    rw [he, hcos]
    dsimp [c₀, c₁, c₂]
    ring
  have h₀ : outerAngle p b = c₀ + c₁ := by
    simpa using htrig b
  have h₁ : outerSlope p b = 2 * c₂ / p := by
    unfold outerSlope
    dsimp [c₂, s]
    field_simp [hp₀.ne', (sin_angle_pos hp).ne']
  have ht : Tendsto (fun x : ℝ => x - b) (𝓝 b) (𝓝 0) := by
    have hh : Continuous (fun x : ℝ => x - b) := by fun_prop
    simpa only [sub_self] using (hh.continuousAt (x := b)).tendsto
  filter_upwards [ht.eventually (angular_support hp₀ hδ)] with x hx
  rw [h₀, h₁, htrig x]
  exact hx

private noncomputable def innerAngle (p x : ℝ) : ℝ :=
  -(Real.cos (angle p) / Real.sin (angle p)) * Real.cos (p * x)

private noncomputable def angleBranch (p x : ℝ) : ℝ :=
  if |x| ≤ angle p then innerAngle p x else outerAngle p x

private lemma angular_support_at {p b : ℝ} (hp : 2 < p) (hb : |b| ≤ Real.pi / 2) :
    ∃ A B : ℝ, A = angleBranch p b ∧
      ∀ᶠ x : ℝ in 𝓝 b,
        A * Real.cos (p * (x - b)) + B * Real.sin (p * (x - b)) ≤ angleBranch p x := by
  let a := angle p
  let k := Real.cos a / Real.sin a
  have hs := sin_angle_pos hp
  have hsa : Real.sin a ≠ 0 := hs.ne'
  have hp₀ : 0 < p := by linarith
  have hpa : p * a = Real.pi / 2 := mul_angle hp₀.ne'
  have hinner (x : ℝ) : innerAngle p b * Real.cos (p * (x - b)) +
      (k * Real.sin (p * b)) * Real.sin (p * (x - b)) = innerAngle p x := by
    have h : p * x = p * b + p * (x - b) := by ring
    unfold innerAngle
    rw [h, Real.cos_add]
    dsimp [k, a]
    ring
  rcases lt_trichotomy |b| a with h | h | h
  · refine ⟨innerAngle p b, k * Real.sin (p * b), if_pos h.le |>.symm, ?_⟩
    have hh : ∀ᶠ x : ℝ in 𝓝 b, |x| < a :=
      continuous_abs.continuousAt.tendsto.eventually (Iio_mem_nhds h)
    filter_upwards [hh] with x hx
    rw [hinner, angleBranch, if_pos hx.le]
  · have hb' : b = a ∨ b = -a := by
      by_cases hh : 0 ≤ b
      · exact Or.inl ((abs_of_nonneg hh).symm.trans h)
      · exact Or.inr (by linarith [abs_of_neg (lt_of_not_ge hh)])
    have hseam : outerAngle p b = innerAngle p b ∧
        outerSlope p b = k * Real.sin (p * b) ∧
        Real.sin b ^ 2 = Real.sin a ^ 2 := by
      rcases hb' with rfl | rfl
      · refine ⟨?_, ?_, rfl⟩
        · change p / 2 * ((Real.sin a / Real.sin a) ^ 2 - 1) = -k * Real.cos (p * a)
          simp [hpa, hsa]
        · change Real.sin (2 * a) / (2 * Real.sin a ^ 2) = k * Real.sin (p * a)
          rw [hpa, Real.sin_pi_div_two, mul_one, Real.sin_two_mul]
          dsimp [k, a]
          field_simp [hs.ne']
      · have hneg : p * (-a) = -(Real.pi / 2) := by rw [mul_neg, hpa]
        have h₂ : 2 * (-a) = -(2 * a) := by ring
        refine ⟨?_, ?_, by simp⟩
        · change p / 2 * ((Real.sin (-a) / Real.sin a) ^ 2 - 1) = -k * Real.cos (p * (-a))
          simp [hneg, hsa]
        · change Real.sin (2 * (-a)) / (2 * Real.sin a ^ 2) = k * Real.sin (p * (-a))
          rw [h₂, hneg, Real.sin_neg, Real.sin_neg, Real.sin_pi_div_two, Real.sin_two_mul]
          dsimp [k, a]
          field_simp [hs.ne']
    refine ⟨innerAngle p b, k * Real.sin (p * b), if_pos h.le |>.symm, ?_⟩
    have hout := outerAngle_support hp (b := b) (by rw [hseam.2.2])
    filter_upwards [hout] with x hx
    by_cases hi : |x| ≤ a
    · rw [hinner, angleBranch, if_pos hi]
    · rw [angleBranch, if_neg hi]
      rwa [hseam.1, hseam.2.1] at hx
  · have hs₁ : Real.sin a ≤ |Real.sin b| := by
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos, hb])]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [angle_pos hp₀, Real.pi_pos]) hb h.le
    have hs₂ : Real.sin a ^ 2 ≤ Real.sin b ^ 2 := by
      rw [← sq_abs (Real.sin b)]
      exact pow_le_pow_left₀ hs.le hs₁ 2
    refine ⟨outerAngle p b, outerSlope p b, if_neg (not_le_of_gt h) |>.symm, ?_⟩
    have ho : ∀ᶠ x : ℝ in 𝓝 b, a < |x| :=
      continuous_abs.continuousAt.tendsto.eventually (Ioi_mem_nhds h)
    filter_upwards [ho, outerAngle_support hp hs₂] with x hx hy
    rwa [angleBranch, if_neg (not_le_of_gt hx)]

private lemma polar_germ {p A B : ℝ} {u z₀ : ℂ} (hu : ‖u‖ = 1) (hz₀ : z₀ ≠ 0)
    (hs : u * z₀ ∈ Complex.slitPlane) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (F z).re = ‖z‖ ^ p *
        (A * Real.cos (p * ((u * z).arg - (u * z₀).arg)) +
          B * Real.sin (p * ((u * z).arg - (u * z₀).arg))) := by
  let b := (u * z₀).arg
  let k : ℂ := Complex.exp ((-b : ℝ) * Complex.I)
  let g : ℂ → ℂ := fun z => k * (u * z)
  let θ : ℂ → ℝ := fun z => (u * z).arg - b
  have hg : AnalyticAt ℂ g z₀ := by unfold g; fun_prop
  have hθ : ContinuousAt θ z₀ := by
    have hh : Continuous (fun z : ℂ => u * z) := by fun_prop
    exact (ContinuousAt.comp (f := fun z : ℂ => u * z)
      (Complex.continuousAt_arg hs) hh.continuousAt).sub continuousAt_const
  have hk : ‖k‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hnorm (z : ℂ) : ‖g z‖ = ‖z‖ := by simp [g, norm_mul, hu, hk]
  have he (z : ℂ) : g z = (‖z‖ : ℂ) * Complex.exp ((θ z : ℂ) * Complex.I) := by
    have hz := Complex.norm_mul_exp_arg_mul_I (u * z)
    rw [norm_mul, hu, one_mul] at hz
    change k * (u * z) = _
    rw [← hz, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast [k, θ]
    ring
  have hsmall : ∀ᶠ z in 𝓝 z₀, θ z ∈ Ioo (-Real.pi) Real.pi := by
    have hzero : θ z₀ = 0 := sub_self _
    exact hθ.tendsto.eventually (Ioo_mem_nhds (by rw [hzero]; linarith [Real.pi_pos])
      (by rw [hzero]; exact Real.pi_pos))
  have ha : ∀ᶠ z in 𝓝 z₀, (g z).arg = θ z ∧ g z ≠ 0 := by
    filter_upwards [isOpen_ne.eventually_mem hz₀, hsmall] with z hz hθz
    have hzp := norm_pos_iff.mpr hz
    refine ⟨?_, ?_⟩
    · rw [he, Complex.arg_real_mul _ hzp, Complex.arg_exp_mul_I, toIocMod_eq_self]
      exact ⟨hθz.1, by linarith [hθz.2]⟩
    · exact norm_ne_zero_iff.mp (by rw [hnorm]; exact hzp.ne')
  have hslit : g z₀ ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, ha.self_of_nhds.2⟩
    rw [ha.self_of_nhds.1, show θ z₀ = 0 from sub_self _]
    exact Real.pi_pos.ne
  let c : ℂ := (A : ℂ) - (B : ℂ) * Complex.I
  refine ⟨fun z => c * g z ^ (p : ℂ), analyticAt_const.mul (hg.cpow analyticAt_const hslit), ?_⟩
  filter_upwards [ha] with z hz
  rw [Complex.mul_re, cpow_re_polar hz.2, cpow_im_polar hz.2, hnorm, hz.1]
  simp [c, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private lemma minorant_local_support {p : ℝ} (hp : 2 < p) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F z₀ ∧ (F z₀).re = minorant p z₀ ∧
      ∀ᶠ z in 𝓝 z₀, (F z).re ≤ minorant p z := by
  let u : ℂ := if 0 ≤ z₀.im then -Complex.I else Complex.I
  let θ : ℂ → ℝ := fun z => (u * z).arg
  let s := Real.sin (angle p)
  have hs : 0 < s := sin_angle_pos hp
  have hu : ‖u‖ = 1 := by dsimp [u]; split_ifs <;> simp
  have hun : ∀ z : ℂ, ‖u * z‖ = ‖z‖ := fun z => by rw [norm_mul, hu, one_mul]
  have h₀ : u * z₀ = turned z₀ := rfl
  have harg : |θ z₀| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (by rw [h₀]; exact turned_re_nonneg z₀)
  have hslit : u * z₀ ∈ Complex.slitPlane := by
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_, ?_⟩
    · intro h
      change (u * z₀).arg = Real.pi at h
      have hh : |θ z₀| = Real.pi := by change |(u * z₀).arg| = _; simp [h, Real.pi_pos.le]
      linarith [Real.pi_pos]
    · exact norm_ne_zero_iff.mp (by rw [hun]; exact norm_ne_zero_iff.mpr hz₀)
  have hθ : ContinuousAt θ z₀ := by
    have hh : Continuous (fun z : ℂ => u * z) := by fun_prop
    exact ContinuousAt.comp (f := fun z : ℂ => u * z)
      (Complex.continuousAt_arg hslit) hh.continuousAt
  have hsin (z : ℂ) : |Real.sin (θ z)| = |z.re| / ‖z‖ := by
    change |Real.sin (u * z).arg| = _
    rw [Complex.sin_arg, abs_div, abs_of_nonneg (norm_nonneg _), hun]
    have hi : |(u * z).im| = |z.re| := by
      dsimp [u]
      split_ifs <;> simp [Complex.mul_im]
    rw [hi]
  have houteq (z : ℂ) : (p / 2) * ((|z.re| / (s * ‖z‖)) ^ 2 - 1) = outerAngle p (θ z) := by
    have h : |z.re| / (s * ‖z‖) = |Real.sin (θ z) / s| := by
      rw [abs_div, abs_of_pos hs, hsin]
      ring
    unfold outerAngle
    rw [h, sq_abs]
  have hgeom : ∀ᶠ z in 𝓝 z₀, minorant p z = ‖z‖ ^ p * angleBranch p (θ z) := by
    rcases lt_or_eq_of_le harg with hlt | heq
    · have hh : ∀ᶠ z in 𝓝 z₀, |θ z| < Real.pi / 2 :=
        hθ.abs.tendsto.eventually (Iio_mem_nhds hlt)
      filter_upwards [hh, isOpen_ne.eventually_mem hz₀] with z hz hz'
      have hn := norm_pos_iff.mpr hz'
      have hreal : 0 < (u * z).re := by
        have hnz : u * z ≠ 0 := norm_ne_zero_iff.mp (by rw [hun]; exact hn.ne')
        exact (Complex.abs_arg_lt_pi_div_two_iff.mp hz).resolve_right hnz
      have hu' : turned z = u * z := by
        by_cases hh : 0 ≤ z₀.im
        · have hi : 0 < z.im := by simpa [u, hh, Complex.mul_re] using hreal
          simp [turned, u, hh, hi.le]
        · have hi : z.im < 0 := by simpa [u, hh, Complex.mul_re] using hreal
          simp [turned, u, hh, not_le.mpr hi]
      have ha : angle p ≤ Real.pi / 2 := by linarith [angle_lt_quarter hp, Real.pi_pos]
      have hcond : |z.re| ≤ s * ‖z‖ ↔ |θ z| ≤ angle p := by
        rw [← div_le_iff₀ hn, ← hsin, Real.abs_sin_eq_sin_abs_of_abs_le_pi
          (by linarith [Real.pi_pos, hz])]
        exact Real.strictMonoOn_sin.le_iff_le ⟨by linarith [abs_nonneg (θ z), Real.pi_pos], hz.le⟩
          ⟨by linarith [angle_pos (p := p) (by linarith), Real.pi_pos], ha⟩
      unfold minorant angleBranch
      by_cases hi : |θ z| ≤ angle p
      · rw [if_pos (hcond.mpr hi), if_pos hi, hu']; rfl
      · rw [if_neg (fun h => hi (hcond.mp h)), if_neg hi, houteq]
    · have he : |Real.sin (θ z₀)| = 1 := by
        rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos, harg]), heq,
          Real.sin_pi_div_two]
      have hs₁ : s < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.strictMonoOn_sin
          ⟨by linarith [angle_pos (p := p) (by linarith), Real.pi_pos],
            by linarith [angle_lt_quarter hp, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], le_rfl⟩ (by linarith [angle_lt_quarter hp, Real.pi_pos])
      have hh : ∀ᶠ z in 𝓝 z₀, s < |Real.sin (θ z)| := by
        apply (Real.continuous_sin.continuousAt.comp hθ).abs.tendsto.eventually
        apply Ioi_mem_nhds
        change s < |Real.sin (θ z₀)|
        rwa [he]
      have hha : ∀ᶠ z in 𝓝 z₀, angle p < |θ z| := by
        apply hθ.abs.tendsto.eventually
        apply Ioi_mem_nhds
        rw [heq]
        linarith [angle_lt_quarter hp, Real.pi_pos]
      filter_upwards [hh, hha, isOpen_ne.eventually_mem hz₀] with z hz ha hz'
      have hstrict : s * ‖z‖ < |z.re| := by
        rw [hsin] at hz
        exact (lt_div_iff₀ (norm_pos_iff.mpr hz')).mp hz
      unfold minorant angleBranch
      rw [if_neg (not_le_of_gt hstrict), if_neg (not_le_of_gt ha), houteq]
  obtain ⟨A, B, hA, hAB⟩ := angular_support_at hp harg
  obtain ⟨F, hF, hFre⟩ := polar_germ (p := p) (A := A) (B := B) hu hz₀ hslit
  refine ⟨F, hF, ?_, ?_⟩
  · rw [hFre.self_of_nhds, hgeom.self_of_nhds, sub_self, mul_zero, Real.cos_zero,
      Real.sin_zero, mul_one, mul_zero, add_zero, hA]
  · filter_upwards [hθ.tendsto.eventually hAB, hFre, hgeom] with z hz hFz hg
    rw [hFz, hg]
    exact mul_le_mul_of_nonneg_left hz (Real.rpow_nonneg (norm_nonneg _) _)

private noncomputable def circlePoint (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

private lemma norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal t

private lemma radialTrace_eq_of_tendsto {f : ℂ → ℂ} {t : ℝ} {w : ℂ}
    (hw : Tendsto (fun r : ℝ => f ((r : ℂ) * circlePoint t))
      (𝓝[<] (1 : ℝ)) (𝓝 w)) : radialTrace f t = w := by
  have hw' : Tendsto (fun r : ℝ => f ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
      (𝓝[<] (1 : ℝ)) (𝓝 w) := hw
  have hex : ∃ v : ℂ, Tendsto
      (fun r : ℝ => f ((r : ℂ) * Complex.exp (Complex.I * (t : ℂ))))
      (𝓝[<] (1 : ℝ)) (𝓝 v) := ⟨w, hw'⟩
  unfold radialTrace
  rw [dif_pos hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) hw'

private lemma radialTrace_of_continuousAt {f : ℂ → ℂ} {t : ℝ}
    (hf : ContinuousAt f (circlePoint t)) : radialTrace f t = f (circlePoint t) := by
  have hpath : Tendsto (fun r : ℝ => (r : ℂ) * circlePoint t)
      (𝓝[<] (1 : ℝ)) (𝓝 (circlePoint t)) := by
    have h : ContinuousAt (fun r : ℝ => (r : ℂ) * circlePoint t) 1 := by fun_prop
    have hh := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simpa only [Complex.ofReal_one, one_mul] using hh
  exact radialTrace_eq_of_tendsto (hf.tendsto.comp hpath)

private noncomputable def powerMap (p r : ℝ) (z : ℂ) : ℂ :=
  (1 - (r : ℂ) * z) ^ ((-1 / p : ℝ) : ℂ)

private noncomputable def sharpMap (p r : ℝ) (z : ℂ) : ℂ :=
  Complex.I * (powerMap p r z - 1)

private lemma base_re_bound {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - r ≤ (1 - (r : ℂ) * z).re := by
  have h := mul_le_mul_of_nonneg_left ((Complex.re_le_norm z).trans hz) hr
  simpa [Complex.sub_re, Complex.mul_re] using sub_le_sub_left h 1

private lemma powerMap_differentiableAt {p r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (powerMap p r) z := by
  unfold powerMap
  apply DifferentiableAt.cpow_const
  · fun_prop
  · exact Complex.mem_slitPlane_iff.mpr
      (Or.inl ((sub_pos.mpr hr).trans_le (base_re_bound hr₀ hz)))

private lemma powerMap_norm_bound {p r : ℝ} (hp : 0 < p) (hr₀ : 0 ≤ r) (hr : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖powerMap p r z‖ ≤ (1 - r) ^ (-1 / p : ℝ) := by
  rw [powerMap, Complex.norm_cpow_real]
  exact Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr)
    ((base_re_bound hr₀ hz).trans (Complex.re_le_norm _))
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp.le)

private lemma sharpMap_admissible {p r : ℝ} (hp : 0 < p) (hr₀ : 0 ≤ r) (hr : r < 1) :
    admissible (sharpMap p r) := by
  have hnorm (z : ℂ) (hz : z ∈ unitDisk) : ‖z‖ ≤ 1 :=
    (show ‖z‖ < 1 by simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hz).le
  refine ⟨?_, ⟨(1 - r) ^ (-1 / p : ℝ) + 1, ?_⟩, ?_⟩
  · intro z hz
    have h := powerMap_differentiableAt (p := p) hr₀ hr (hnorm z hz)
    exact ((h.sub_const 1).const_mul Complex.I).differentiableWithinAt
  · intro z hz
    rw [sharpMap, norm_mul, Complex.norm_I, one_mul]
    exact (norm_sub_le _ _).trans (by
      rw [norm_one]
      exact add_le_add (powerMap_norm_bound hp hr₀ hr (hnorm z hz)) le_rfl)
  · simp [sharpMap, powerMap]

private lemma sharpMap_trace {p r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (t : ℝ) :
    radialTrace (sharpMap p r) t = sharpMap p r (circlePoint t) := by
  apply radialTrace_of_continuousAt
  have h := powerMap_differentiableAt (p := p) hr₀ hr (norm_circlePoint t).le
  exact ((h.sub_const 1).const_mul Complex.I).continuousAt

private lemma sharpMap_re_bound {p r : ℝ} (hp : 2 < p) (hr₀ : 0 ≤ r) (hr : r < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    |(sharpMap p r z).re| ≤ Real.sin (angle p) * ‖powerMap p r z‖ := by
  let b : ℂ := 1 - (r : ℂ) * z
  have hb : 0 < b.re := (sub_pos.mpr hr).trans_le (base_re_bound hr₀ hz)
  have hb₀ : b ≠ 0 := by
    intro e
    simp [e] at hb
  have harg := Complex.abs_arg_le_pi_div_two_iff.mpr hb.le
  have hp₀ : 0 < p := by linarith
  have hθ : |(-1 / p) * b.arg| ≤ angle p := by
    rw [abs_mul, abs_div, abs_neg, abs_one, abs_of_pos hp₀]
    calc
      1 / p * |b.arg| ≤ 1 / p * (Real.pi / 2) :=
        mul_le_mul_of_nonneg_left harg (by positivity)
      _ = angle p := by unfold angle; ring
  have ha : angle p ≤ Real.pi / 2 := by linarith [angle_lt_quarter hp, Real.pi_pos]
  have hsin : |Real.sin ((-1 / p) * b.arg)| ≤ Real.sin (angle p) := by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos, hθ])]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [abs_nonneg ((-1 / p) * b.arg), Real.pi_pos]) ha hθ
  have hre : (sharpMap p r z).re = -(powerMap p r z).im := by
    simp [sharpMap, Complex.mul_re, Complex.sub_im]
  rw [hre, abs_neg, powerMap, cpow_im_polar hb₀, Complex.norm_cpow_real,
    abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg b) _), mul_comm (Real.sin _)]
  exact mul_le_mul_of_nonneg_left hsin (Real.rpow_nonneg (norm_nonneg b) _)

private noncomputable abbrev arcμ : Measure ℝ :=
  volume.restrict (Ioc 0 (2 * Real.pi))

private lemma lpNorm_boundary {E : Type*} [NormedAddCommGroup E] {p : ℝ}
    (hp : 0 < p) {f : ℝ → E} (hf : AEStronglyMeasurable f arcμ) :
    lpNorm f (ENNReal.ofReal p) arcμ = boundaryLpNorm p f := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp.le, boundaryLpNorm, one_div,
    intervalIntegral.integral_of_le (by positivity)]
  rfl

private lemma norm_powerMap_rpow {p r : ℝ} (hp : 0 < p) (z : ℂ) :
    ‖powerMap p r z‖ ^ p = ‖1 - (r : ℂ) * z‖⁻¹ := by
  rw [powerMap, Complex.norm_cpow_real, ← Real.rpow_mul (norm_nonneg _),
    show -1 / p * p = -1 by field_simp, Real.rpow_neg_one]

private lemma norm_circle_base_le {r t : ℝ} (hr₀ : 0 ≤ r) (hr : r ≤ 1) (ht : 0 ≤ t) :
    ‖1 - (r : ℂ) * circlePoint t‖ ≤ 1 - r + t := by
  have h : ‖1 - circlePoint t‖ ≤ t := by
    rw [norm_sub_rev]
    simpa [circlePoint, Real.norm_eq_abs, abs_of_nonneg ht]
      using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t))
  calc
    ‖1 - (r : ℂ) * circlePoint t‖ =
        ‖(1 - (r : ℂ)) + (r : ℂ) * (1 - circlePoint t)‖ := by congr 1; ring
    _ ≤ ‖1 - (r : ℂ)‖ + ‖(r : ℂ) * (1 - circlePoint t)‖ := norm_add_le _ _
    _ ≤ 1 - r + t := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hr), norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hr₀]
      simp only [Complex.ofReal_one]
      linarith only [mul_le_mul_of_nonneg_left h hr₀, mul_le_mul_of_nonneg_right hr ht]

private lemma powerMap_boundary_continuous {p r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) :
    Continuous (fun t : ℝ => powerMap p r (circlePoint t)) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hf : Continuous (circlePoint) := by unfold circlePoint; fun_prop
  exact (powerMap_differentiableAt (p := p) hr₀ hr (norm_circlePoint t).le).continuousAt.comp
    hf.continuousAt

private lemma powerMap_boundary_memLp {p r : ℝ} (hp : 0 < p) (hr₀ : 0 ≤ r) (hr : r < 1) :
    MemLp (fun t : ℝ => powerMap p r (circlePoint t)) (ENNReal.ofReal p) arcμ :=
  MemLp.of_bound (powerMap_boundary_continuous (p := p) hr₀ hr).aestronglyMeasurable
    ((1 - r) ^ (-1 / p : ℝ))
    (Eventually.of_forall fun t => powerMap_norm_bound hp hr₀ hr (norm_circlePoint t).le)

private lemma powerMap_unboundedLp {p : ℝ} (hp : 0 < p) {K : ℝ} (hK : 0 ≤ K) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      K < lpNorm (fun t => powerMap p r (circlePoint t)) (ENNReal.ofReal p) arcμ := by
  let L := K ^ p + 1
  have hL : 0 < L := by dsimp [L]; positivity
  let δ := Real.exp (-L)
  have hδ : 0 < δ := Real.exp_pos _
  have hδ₁ : δ ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  let r := 1 - δ
  have hr₀ : 0 ≤ r := sub_nonneg.mpr hδ₁
  have hr : r < 1 := sub_lt_self _ hδ
  have he : 1 - r = δ := by dsimp [r]; ring
  let f : ℝ → ℝ := fun t => ‖powerMap p r (circlePoint t)‖ ^ p
  have hf : Continuous f := (powerMap_boundary_continuous (p := p) hr₀ hr).norm.rpow_const
    (fun _ => Or.inr hp.le)
  have h1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hfi : IntervalIntegrable f volume 0 (2 * Real.pi) := hf.intervalIntegrable _ _
  have hfi₁ : IntervalIntegrable f volume 0 1 := hf.intervalIntegrable _ _
  have hsmall : ∀ t ∈ Icc (0 : ℝ) 1, (t + δ)⁻¹ ≤ f t := by
    intro t ht
    have hb : 0 < ‖1 - (r : ℂ) * circlePoint t‖ :=
      (sub_pos.mpr hr).trans_le
        ((base_re_bound hr₀ (norm_circlePoint t).le).trans (Complex.re_le_norm _))
    have hh := norm_circle_base_le hr₀ hr.le ht.1
    rw [he, add_comm] at hh
    dsimp [f]
    rw [norm_powerMap_rpow hp]
    exact inv_anti₀ hb hh
  have hgi : IntervalIntegrable (fun t : ℝ => (t + δ)⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact (continuous_id.add continuous_const).continuousOn.inv₀
      (fun t ht => (add_pos_of_nonneg_of_pos ht.1 hδ).ne')
  have hint : L ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
    calc
      L ≤ ∫ t in (0 : ℝ)..1, (t + δ)⁻¹ := by
        rw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ => x⁻¹),
          zero_add, integral_inv_of_pos hδ (by positivity), Real.log_div
            (show 1 + δ ≠ 0 by positivity) hδ.ne']
        have hh : Real.log δ = -L := Real.log_exp _
        have hlog : 0 ≤ Real.log (1 + δ) := Real.log_nonneg (by linarith)
        linarith
      _ ≤ ∫ t in (0 : ℝ)..1, f t :=
        intervalIntegral.integral_mono_on zero_le_one hgi hfi₁ hsmall
      _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), f t :=
        intervalIntegral.integral_mono_interval le_rfl zero_le_one h1
          (Eventually.of_forall fun t => Real.rpow_nonneg (norm_nonneg _) _) hfi
  refine ⟨r, hr₀, hr, ?_⟩
  rw [lpNorm_boundary hp (powerMap_boundary_memLp hp hr₀ hr).aestronglyMeasurable,
    boundaryLpNorm]
  change K < (∫ t in (0 : ℝ)..(2 * Real.pi), f t) ^ (1 / p : ℝ)
  rw [one_div, ← Real.rpow_lt_rpow_iff hK (Real.rpow_nonneg (by linarith) _) hp,
    Real.rpow_inv_rpow (by linarith) hp.ne']
  linarith [show L = K ^ p + 1 from rfl]

private lemma sharp_lower {p C : ℝ} (hp : 2 < p)
    (hC : ∀ f : ℂ → ℂ, admissible f → boundaryLpNorm p (radialTrace f) ≤
      C * boundaryLpNorm p (fun t => (radialTrace f t).re)) :
    1 / Real.sin (angle p) ≤ C := by
  have hp₀ : 0 < p := by linarith
  let s := Real.sin (angle p)
  have hs : 0 < s := sin_angle_pos hp
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (by linarith)
  let e : ℝ → ℂ := fun _ => 1
  let D := lpNorm e q arcμ
  have hD : 0 ≤ D := lpNorm_nonneg
  by_contra! hlt
  have hδ : 0 < 1 - max C 0 * s := by
    have hh : max C 0 < 1 / s := max_lt hlt (by positivity)
    linarith [(lt_div_iff₀ hs).mp hh]
  obtain ⟨r, hr₀, hr, hw⟩ := powerMap_unboundedLp hp₀
    (div_nonneg hD hδ.le : 0 ≤ D / (1 - max C 0 * s))
  let w : ℝ → ℂ := fun t => powerMap p r (circlePoint t)
  let W := lpNorm w q arcμ
  let b := radialTrace (sharpMap p r)
  have hwm : MemLp w q arcμ := powerMap_boundary_memLp hp₀ hr₀ hr
  have hbm : AEStronglyMeasurable b arcμ := by
    have hh : b = fun t => Complex.I * (w t - 1) := by
      funext t
      exact sharpMap_trace hr₀ hr t
    rw [hh]
    exact (continuous_const.mul
      ((powerMap_boundary_continuous hr₀ hr).sub continuous_const)).aestronglyMeasurable
  have hbr : AEStronglyMeasurable (fun t => (b t).re) arcμ :=
    Complex.continuous_re.comp_aestronglyMeasurable hbm
  have hnorm : (fun t => ‖(w - e) t‖) = (fun t => ‖b t‖) := by
    funext t
    change ‖w t - 1‖ = ‖radialTrace (sharpMap p r) t‖
    rw [sharpMap_trace hr₀ hr, sharpMap, norm_mul, Complex.norm_I, one_mul]
  have htriangle : W ≤ D + lpNorm b q arcμ := by
    have he : MemLp e q arcμ := memLp_const _
    have h := lpNorm_le_lpNorm_add_lpNorm_sub' (f := w) he hq
    rw [← lpNorm_norm (hwm.sub he).aestronglyMeasurable, hnorm, lpNorm_norm hbm] at h
    exact h
  have hreal : lpNorm (fun t => (b t).re) q arcμ ≤ s * W := by
    have h := lpNorm_mono_real (f := fun t => (b t).re) (hwm.norm.const_smul s)
      (fun t => by
        change ‖(radialTrace (sharpMap p r) t).re‖ ≤ s * ‖w t‖
        rw [Real.norm_eq_abs, sharpMap_trace hr₀ hr]
        exact sharpMap_re_bound hp hr₀ hr (norm_circlePoint t).le)
    rw [lpNorm_const_smul, lpNorm_norm hwm.aestronglyMeasurable] at h
    simpa only [coe_nnnorm, Real.norm_eq_abs, abs_of_pos hs] using h
  have hbound : lpNorm b q arcμ ≤ max C 0 * (s * W) := by
    refine (show lpNorm b q arcμ ≤ C * lpNorm (fun t => (b t).re) q arcμ from ?_).trans ?_
    · rw [lpNorm_boundary hp₀ hbm, lpNorm_boundary hp₀ hbr]
      exact hC _ (sharpMap_admissible hp₀ hr₀ hr)
    · exact mul_le_mul (le_max_left _ _) hreal lpNorm_nonneg (le_max_right _ _)
  have hlarge : D < W * (1 - max C 0 * s) := (div_lt_iff₀ hδ).mp hw
  linarith only [hlarge, htriangle, hbound]

private lemma conjugate_cos {p : ℝ} (hp : 2 < p) :
    Real.cos (Real.pi / (2 * (p / (p - 1)))) = Real.sin (angle p) := by
  have hp₀ : p ≠ 0 := by linarith
  have hp₁ : p - 1 ≠ 0 := by linarith
  rw [show Real.pi / (2 * (p / (p - 1))) = Real.pi / 2 - angle p by
    unfold angle
    field_simp [hp₀, hp₁], Real.cos_pi_div_two_sub]

private noncomputable def profile (p x : ℝ) : ℝ :=
  -(Real.cos (angle p) / Real.sin (angle p)) * Real.cos (p * min x (angle p)) +
    (p / 2) * ((Real.sin (max x (angle p)) / Real.sin (angle p)) ^ 2 - 1)

private lemma continuous_profile (p : ℝ) : Continuous (profile p) := by
  unfold profile
  fun_prop

private lemma minorant_profile {p : ℝ} (hp : 2 < p) (z : ℂ) :
    minorant p z = ‖z‖ ^ p * profile p (Real.arcsin (|z.re| / ‖z‖)) := by
  have hp₀ : 0 < p := by linarith
  by_cases hz : z = 0
  · simp [hz, minorant_zero hp, Real.zero_rpow hp₀.ne']
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hs := sin_angle_pos hp
  have ha : |(turned z).arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.mpr (turned_re_nonneg z)
  have ha₀ := abs_nonneg (turned z).arg
  have hb : angle p ≤ Real.pi / 2 := by linarith [angle_lt_quarter hp, Real.pi_pos]
  have hb₀ := angle_pos hp₀
  have hsin : Real.sin |(turned z).arg| = |z.re| / ‖z‖ := by
    rw [← Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_pos, ha]),
      Complex.sin_arg, abs_div, abs_turned_im, abs_of_nonneg (norm_nonneg _), norm_turned]
  have hsector : |z.re| ≤ Real.sin (angle p) * ‖z‖ ↔ |(turned z).arg| ≤ angle p := by
    rw [← div_le_iff₀ hn, ← hsin]
    exact Real.strictMonoOn_sin.le_iff_le ⟨by linarith [Real.pi_pos], ha⟩
      ⟨by linarith [Real.pi_pos], hb⟩
  rw [← hsin, Real.arcsin_sin (by linarith [Real.pi_pos]) ha, minorant, profile]
  split_ifs with h
  · have hh := hsector.mp h
    rw [min_eq_left hh, max_eq_right hh, div_self hs.ne']
    have he : Real.cos (p * |(turned z).arg|) = Real.cos (p * (turned z).arg) := by
      convert Real.cos_abs (p * (turned z).arg) using 2
      rw [abs_mul, abs_of_pos hp₀]
    simp [he]
  · have hh := le_of_not_ge (fun e => h (hsector.mpr e))
    rw [min_eq_right hh, max_eq_left hh, mul_angle hp₀.ne', Real.cos_pi_div_two, mul_zero,
      zero_add, hsin]
    congr 2
    field_simp

private lemma minorant_norm_bound {p : ℝ} (hp : 2 < p) :
    ∃ C : ℝ, ∀ z : ℂ, ‖minorant p z‖ ≤ C * ‖z‖ ^ p := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2)).exists_bound_of_continuousOn
    (continuous_profile p).continuousOn
  refine ⟨C, fun z => ?_⟩
  rw [minorant_profile hp, norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ ⟨Real.arcsin_nonneg.mpr (by positivity),
    Real.arcsin_le_pi_div_two _⟩) (Real.rpow_nonneg (norm_nonneg _) _)

private lemma continuous_minorant {p : ℝ} (hp : 2 < p) : Continuous (minorant p) := by
  have hp₀ : 0 < p := by linarith
  have hpow : Continuous (fun z : ℂ => ‖z‖ ^ p) :=
    continuous_norm.rpow_const (fun _ => Or.inr hp₀.le)
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z = 0
  · subst z
    obtain ⟨C, hC⟩ := minorant_norm_bound hp
    have hlim : Tendsto (fun z : ℂ => C * ‖z‖ ^ p) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp₀.ne'] using (hpow.const_mul C).continuousAt (x := (0 : ℂ)).tendsto
    have hh : Tendsto (fun z => ‖minorant p z‖) (𝓝 (0 : ℂ)) (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hC hlim
    rw [ContinuousAt, minorant_zero hp]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hh
  · simp_rw [show minorant p = fun w : ℂ =>
        ‖w‖ ^ p * profile p (Real.arcsin (|w.re| / ‖w‖)) from funext (minorant_profile hp)]
    have hratio : ContinuousAt (fun w : ℂ => |w.re| / ‖w‖) z :=
      Complex.continuous_re.continuousAt.abs.div continuous_norm.continuousAt
        (norm_ne_zero_iff.mpr hz)
    have hx : ContinuousAt (fun w : ℂ => Real.arcsin (|w.re| / ‖w‖)) z :=
      Real.continuous_arcsin.continuousAt.comp hratio
    exact hpow.continuousAt.mul ((continuous_profile p).continuousAt.comp hx)

private lemma minorant_near_zero {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {f : ℂ → ℂ} {c : ℂ} (hf : DifferentiableAt ℂ f c) (hc : f c = 0) :
    ∀ᶠ z in 𝓝 c, -ε * ‖z - c‖ ^ 2 ≤ minorant p (f z) := by
  have hp₀ : 0 < p := by linarith
  obtain ⟨C, hC⟩ := minorant_norm_bound hp
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff.mp hf.isBigO_sub
  let K := max C 0
  let L := max M 0
  have hK : 0 ≤ K := le_max_right _ _
  have hL : 0 ≤ L := le_max_right _ _
  let q : ℂ → ℝ := fun z => K * L ^ p * ‖z - c‖ ^ (p - 2)
  have hq : Continuous q := by
    have hnorm : Continuous (fun z : ℂ => ‖z - c‖) := by fun_prop
    exact (hnorm.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hp.le))).const_mul _
  have hqc : q c = 0 := by simp [q, Real.zero_rpow (show p - 2 ≠ 0 by linarith)]
  have hsmall : ∀ᶠ z in 𝓝 c, q z < ε :=
    hq.continuousAt.tendsto.eventually (Iio_mem_nhds (hqc ▸ hε))
  filter_upwards [hM, hsmall] with z hz hsmallz
  have hnorm : ‖f z‖ ≤ L * ‖z - c‖ := by
    have h : ‖f z - f c‖ ≤ M * ‖z - c‖ := hz
    rw [hc, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hpow : ‖f z‖ ^ p ≤ L ^ p * ‖z - c‖ ^ p := by
    rw [← Real.mul_rpow hL (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm hp₀.le
  have he : ‖z - c‖ ^ p = ‖z - c‖ ^ (p - 2) * ‖z - c‖ ^ (2 : ℕ) := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (norm_nonneg _) (sub_nonneg.mpr hp.le)
      (by norm_num : (0 : ℝ) ≤ 2), sub_add_cancel]
  have hres : ‖minorant p (f z)‖ ≤ ε * ‖z - c‖ ^ 2 := by
    calc
      _ ≤ C * ‖f z‖ ^ p := hC _
      _ ≤ K * ‖f z‖ ^ p := mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (norm_nonneg _) _)
      _ ≤ K * (L ^ p * ‖z - c‖ ^ p) := mul_le_mul_of_nonneg_left hpow hK
      _ = q z * ‖z - c‖ ^ 2 := by rw [he]; unfold q; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmallz.le (sq_nonneg _)
  rw [Real.norm_eq_abs] at hres
  linarith [neg_abs_le (minorant p (f z))]

private lemma analytic_no_quadratic_max {ε : ℝ} (hε : 0 < ε)
    {F : ℂ → ℂ} {c : ℂ} (hF : AnalyticAt ℂ F c)
    (hmax : ∀ᶠ z in 𝓝 c, (F z).re + ε * ‖z - c‖ ^ 2 ≤ (F c).re) : False := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hF.harmonicAt_re.eventually.and hmax)
  let ρ := r / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hsub : Metric.closedBall c ρ ⊆ Metric.ball c r :=
    Metric.closedBall_subset_ball (by dsimp [ρ]; linarith)
  have hh : InnerProductSpace.HarmonicOnNhd (fun z => (F z).re)
      (Metric.closedBall c |ρ|) := by
    rw [abs_of_pos hρ]
    exact fun z hz => (hball (hsub hz)).1
  have hint : CircleIntegrable (fun z => (F z).re) c ρ :=
    (hh.continuousOn.mono Metric.sphere_subset_closedBall).circleIntegrable'
  have hb : ∀ z ∈ Metric.sphere c |ρ|, (F z).re ≤ (F c).re - ε * ρ ^ 2 := by
    intro z hz
    rw [abs_of_pos hρ] at hz
    have hn : ‖z - c‖ = ρ := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have h := (hball (hsub (Metric.sphere_subset_closedBall hz))).2
    rw [hn] at h
    linarith
  have h := Real.circleAverage_mono_on_of_le_circle hint hb
  rw [hh.circleAverage_eq] at h
  have hpos : 0 < ε * ρ ^ 2 := by positivity
  linarith

private lemma minorant_no_quadratic_max {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε)
    {f H : ℂ → ℂ} {c : ℂ} (hf : AnalyticAt ℂ f c) (hH : AnalyticAt ℂ H c)
    (hmax : ∀ᶠ z in 𝓝 c, minorant p (f z) - (H z).re + ε * ‖z‖ ^ 2 ≤
      minorant p (f c) - (H c).re + ε * ‖c‖ ^ 2) : False := by
  obtain ⟨G, hG, hGc, hGlo⟩ : ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧
      (G c).re = minorant p (f c) ∧
      ∀ᶠ z in 𝓝 c, (G z).re ≤ minorant p (f z) + (ε / 2) * ‖z - c‖ ^ 2 := by
    by_cases hc : f c = 0
    · refine ⟨fun _ => 0, analyticAt_const, by simp [hc, minorant_zero hp], ?_⟩
      filter_upwards [minorant_near_zero hp (show 0 < ε / 2 by positivity) hf.differentiableAt hc]
        with z hz
      simp only [Complex.zero_re]
      linarith only [hz]
    · obtain ⟨F, hF, hFc, hFlo⟩ := minorant_local_support hp hc
      refine ⟨F ∘ f, hF.comp hf, hFc, ?_⟩
      filter_upwards [hf.continuousAt.tendsto.eventually hFlo] with z hz
      exact hz.trans (le_add_of_nonneg_right (by positivity))
  let L : ℂ → ℂ := fun z => 2 * ((c.re : ℂ) - (c.im : ℂ) * Complex.I) * z - (‖c‖ ^ 2 : ℝ)
  have hL : AnalyticAt ℂ L c := by unfold L; fun_prop
  have he (z : ℂ) : (L z).re = ‖z‖ ^ 2 - ‖z - c‖ ^ 2 := by
    simp [L, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im]
    ring
  let F : ℂ → ℂ := fun z => G z - H z + (ε : ℂ) * L z
  have hF : AnalyticAt ℂ F c := (hG.sub hH).add (analyticAt_const.mul hL)
  have hFre (z : ℂ) : (F z).re =
      (G z).re - (H z).re + ε * (‖z‖ ^ 2 - ‖z - c‖ ^ 2) := by
    simp [F, Complex.mul_re, Complex.add_re, Complex.sub_re, he]
  apply analytic_no_quadratic_max (show 0 < ε / 2 by positivity) hF
  filter_upwards [hmax, hGlo] with z hz hz'
  rw [hFre, hFre, hGc, sub_self, norm_zero, zero_pow two_ne_zero, sub_zero]
  linarith only [hz, hz']

private lemma sphere_approx_real_part {r η : ℝ} (hr : 0 < r) (hη : 0 < η)
    {g : ℂ → ℝ} (hg : ContinuousOn g (Metric.sphere 0 r)) :
    ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧
      ∀ z ∈ Metric.sphere 0 r, |(H z).re - g z| ≤ η := by
  classical
  let : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let T := AddCircle (1 : ℝ)
  let σ : T → ℂ := fun x => (r : ℂ) * (AddCircle.toCircle x : ℂ)
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hσ : ∀ x, σ x ∈ Metric.sphere 0 r := by
    intro x
    simp [σ, Metric.mem_sphere, dist_zero_right, norm_mul, Circle.norm_coe,
      Complex.norm_real, abs_of_pos hr]
  have hσc : Continuous σ := continuous_const.mul
    (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  let G : C(T, ℂ) :=
    ⟨fun x => (g (σ x) : ℂ), Complex.continuous_ofReal.comp
      (hg.comp_continuous hσc hσ)⟩
  let V := Submodule.span ℂ (range (fourier (T := (1 : ℝ))))
  have hG : G ∈ closure (V : Set C(T, ℂ)) := by
    change G ∈ V.topologicalClosure
    have hV : V.topologicalClosure = ⊤ := span_fourier_closure_eq_top
    rw [hV]
    trivial
  obtain ⟨F, hF, hclose⟩ := Metric.mem_closure_iff.mp hG η hη
  have hnat (n : ℕ) (x : T) :
      fourier (n : ℤ) x = (σ x / (r : ℂ)) ^ n := by
    rw [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul,
      Circle.coe_pow]
    simp [σ, hr']
  have hspan : ∀ a : ℂ, ∃ H : ℂ → ℂ, (∀ z, AnalyticAt ℂ H z) ∧
      ∀ x : T, (H (σ x)).re = (a * F x).re := by
    clear hclose
    induction hF using Submodule.span_induction with
    | mem F hF =>
      obtain ⟨n, rfl⟩ := hF
      intro a
      cases n with
      | ofNat n =>
        refine ⟨fun z => a * (z / (r : ℂ)) ^ n, fun z => ?_, fun x => ?_⟩
        · fun_prop
        · change (a * (σ x / (r : ℂ)) ^ n).re = (a * fourier (n : ℤ) x).re
          rw [hnat n x]
      | negSucc n =>
        refine ⟨fun z => star a * (z / (r : ℂ)) ^ (n + 1), fun z => ?_, fun x => ?_⟩
        · fun_prop
        · change (star a * (σ x / (r : ℂ)) ^ (n + 1)).re =
            (a * fourier (Int.negSucc n) x).re
          rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
            fourier_neg, hnat (n + 1) x]
          rw [← Complex.conj_re (star a * (σ x / (r : ℂ)) ^ (n + 1)), map_mul]
          simp
    | zero =>
      intro a
      exact ⟨fun _ => 0, fun _ => analyticAt_const, fun x => by simp⟩
    | add F L _ _ ihF ihL =>
      intro a
      obtain ⟨H, hH, heH⟩ := ihF a
      obtain ⟨J, hJ, heJ⟩ := ihL a
      exact ⟨fun z => H z + J z, fun z => (hH z).add (hJ z), fun x => by
        simp only [Complex.add_re, ContinuousMap.add_apply, mul_add, heH, heJ]⟩
    | smul b F _ ih =>
      intro a
      simpa only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc] using ih (a * b)
  obtain ⟨H, hH, heH⟩ := hspan 1
  refine ⟨H, hH, ?_⟩
  intro z hz
  have hzn : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hz
  let w : Circle := ⟨z / (r : ℂ), by
    change z / (r : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, hzn, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr, div_self hr.ne']⟩
  obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective w
  have hx' : σ x = z := by
    rw [AddCircle.homeomorphCircle_apply] at hx
    change (r : ℂ) * (AddCircle.toCircle x : ℂ) = z
    rw [hx]
    dsimp [w]
    field_simp
  rw [← hx', heH, one_mul]
  have hle := ContinuousMap.dist_apply_le_dist (f := G) (g := F) x
  have hre := Complex.abs_re_le_norm (F x - G x)
  rw [Complex.sub_re] at hre
  change |(F x).re - (G x).re| ≤ _ at hre
  rw [dist_comm, dist_eq_norm] at hle
  change |(F x).re - (G x).re| ≤ η
  exact hre.trans (hle.trans hclose.le)

private lemma minorant_submean {p r : ℝ} (hp : 2 < p) (hr₀ : 0 < r) (hr : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk) :
    minorant p (f 0) ≤ Real.circleAverage (minorant p ∘ f) 0 r := by
  let S := Metric.closedBall (0 : ℂ) r
  let g := minorant p ∘ f
  have hS : S ⊆ unitDisk := Metric.closedBall_subset_ball hr
  have h0 : (0 : ℂ) ∈ S := Metric.mem_closedBall_self hr₀.le
  have hg : ContinuousOn g S := (continuous_minorant hp).comp_continuousOn
    (hf.continuousOn.mono hS)
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let η := δ / 3
  let ε := η / (r ^ 2 + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεr : ε * r ^ 2 ≤ η := by
    have he : ε * (r ^ 2 + 1) = η := div_mul_cancel₀ _ (by positivity)
    linarith only [he, hε]
  obtain ⟨H, hH, happrox⟩ := sphere_approx_real_part hr₀ hη
    (hg.mono Metric.sphere_subset_closedBall)
  let v : ℂ → ℝ := fun z => g z - (H z).re + ε * ‖z‖ ^ 2
  have hHc : Continuous (fun z => (H z).re) :=
    Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun z => (hH z).continuousAt)
  have hv : ContinuousOn v S := (hg.sub hHc.continuousOn).add (by
    have hh : Continuous (fun z : ℂ => ε * ‖z‖ ^ (2 : ℕ)) := by fun_prop
    exact hh.continuousOn)
  obtain ⟨c, hc, hmax⟩ := (isCompact_closedBall (0 : ℂ) r).exists_isMaxOn ⟨0, h0⟩ hv
  have hcb : c ∈ Metric.sphere 0 r := by
    rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hc) with hlt | he
    · exfalso
      have hball : Metric.ball (0 : ℂ) r ∈ 𝓝 c := Metric.isOpen_ball.mem_nhds hlt
      have hn : S ∈ 𝓝 c := mem_of_superset hball Metric.ball_subset_closedBall
      have ha : AnalyticAt ℂ f c := hf.analyticOnNhd Metric.isOpen_ball c (hS hc)
      exact minorant_no_quadratic_max hp hε ha (hH c) (hmax.isLocalMax hn)
    · exact Metric.mem_sphere.mpr he
  have hcn : ‖c‖ = r := by simpa [Metric.mem_sphere, dist_zero_right] using hcb
  have hv0 : g 0 - (H 0).re ≤ g c - (H c).re + ε * r ^ 2 := by
    have hh := hmax h0
    simpa [v, hcn] using hh
  have hga : CircleIntegrable g 0 r := (hg.mono Metric.sphere_subset_closedBall).circleIntegrable hr₀.le
  have hHa : CircleIntegrable (fun z => (H z).re) 0 r :=
    hHc.continuousOn.circleIntegrable hr₀.le
  have hHavg : Real.circleAverage (fun z => (H z).re) 0 r = (H 0).re :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (fun z _ => (hH z).harmonicAt_re)
  have hconst : CircleIntegrable (fun _ : ℂ => η) 0 r :=
    continuous_const.continuousOn.circleIntegrable hr₀.le
  have hpoint : ∀ z ∈ Metric.sphere 0 |r|, (H z).re ≤ g z + η := by
    rw [abs_of_pos hr₀]
    intro z hz
    have hh := (abs_le.mp (happrox z hz)).2
    linarith only [hh]
  have havg := Real.circleAverage_mono hHa (hga.add hconst) hpoint
  change Real.circleAverage (fun z => (H z).re) 0 r ≤
    Real.circleAverage (fun z => g z + η) 0 r at havg
  rw [hHavg, Real.circleAverage_fun_add hga hconst, Real.circleAverage_const] at havg
  have hlast := (abs_le.mp (happrox c hcb)).1
  dsimp [η] at hlast hεr havg
  change g 0 ≤ Real.circleAverage g 0 r + δ
  linarith only [hv0, hlast, hεr, havg]

private lemma eventually_radius : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), 0 < r ∧ r < 1 := by
  have h₀ : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), 0 < r := Ioi_mem_nhds zero_lt_one
  have h₁ : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  exact (h₀.filter_mono nhdsWithin_le_nhds).and h₁

private lemma circlePoint_add (x y : ℝ) : circlePoint (x + y) = circlePoint x * circlePoint y := by
  simp [circlePoint, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma circlePoint_pi_eq : circlePoint (-Real.pi) = circlePoint Real.pi := by
  rw [circlePoint, circlePoint, Complex.ofReal_neg, mul_neg, Complex.exp_neg,
    mul_comm Complex.I, Complex.exp_pi_mul_I]
  simp

private lemma circleMap_one_eq (x : ℝ) : circleMap (0 : ℂ) 1 x = circlePoint x := by
  simp [circleMap, circlePoint, mul_comm Complex.I]

private lemma hasDerivAt_circlePoint (x : ℝ) :
    HasDerivAt circlePoint (Complex.I * circlePoint x) x := by
  have heq : circleMap (0 : ℂ) 1 = circlePoint := funext circleMap_one_eq
  simpa [heq, mul_comm Complex.I] using hasDerivAt_circleMap (0 : ℂ) 1 x

private lemma lipschitz_circlePoint : LipschitzWith 1 circlePoint := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_circlePoint x).differentiableAt)
  intro x
  rw [(hasDerivAt_circlePoint x).deriv]
  change ‖Complex.I * circlePoint x‖ ≤ (1 : ℝ)
  simp [norm_circlePoint]

private noncomputable def diskDenom (r x : ℝ) : ℝ := 1 + r ^ 2 - 2 * r * Real.cos x

private noncomputable def diskKernel (r x : ℝ) : ℝ := (1 - r ^ 2) / diskDenom r x

private noncomputable def diskSlope (r x : ℝ) : ℝ :=
  -((1 - r ^ 2) * (2 * r * Real.sin x)) / diskDenom r x ^ 2

private lemma diskDenom_pos {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℝ) :
    0 < diskDenom r x := by
  have h₁ : 0 < (1 - r) ^ 2 := by positivity
  have h₂ := mul_nonneg hr.le (sub_nonneg.mpr (Real.cos_le_one x))
  unfold diskDenom
  nlinarith only [h₁, h₂]

private lemma diskKernel_nonneg {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℝ) :
    0 ≤ diskKernel r x := by
  have hn : 0 ≤ 1 - r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
  exact div_nonneg hn (diskDenom_pos hr hr' x).le

private lemma continuous_diskSlope {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Continuous (diskSlope r) := by
  unfold diskSlope
  refine Continuous.div (by fun_prop) (by unfold diskDenom; fun_prop) ?_
  intro x
  exact pow_ne_zero _ (diskDenom_pos hr hr' x).ne'

private lemma hasDerivAt_diskKernel {r : ℝ} (hr : 0 < r) (hr' : r < 1) (x : ℝ) :
    HasDerivAt (diskKernel r) (diskSlope r x) x := by
  have hd : HasDerivAt (diskDenom r) (2 * r * Real.sin x) x := by
    unfold diskDenom
    convert (hasDerivAt_const x (1 + r ^ 2)).sub ((Real.hasDerivAt_cos x).const_mul (2 * r))
      using 1 <;> first | rfl | ring
  unfold diskKernel diskSlope
  convert (hasDerivAt_const x (1 - r ^ 2)).div hd (diskDenom_pos hr hr' x).ne' using 1 <;>
    first | rfl | simp [mul_comm]

private lemma diskDenom_eq_norm (r x : ℝ) :
    diskDenom r x = ‖circlePoint x - (r : ℂ)‖ ^ 2 := by
  have hcp : circlePoint x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [circlePoint, mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  rw [Complex.sq_norm, Complex.normSq_apply, hcp]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im]
  unfold diskDenom
  nlinarith only [Real.sin_sq_add_cos_sq x]

private lemma disk_poisson {J : ℂ → ℂ} (hJ : DiffContOnCl ℂ J unitDisk)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (2 * Real.pi)⁻¹ • (∫ x in -Real.pi..Real.pi, diskKernel r x • J (circlePoint x)) =
      J (r : ℂ) := by
  have hmem : (r : ℂ) ∈ unitDisk := by
    simpa [unitDisk, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr] using hr'
  have hf := hJ.circleAverage_poissonKernel_smul' hmem
  rw [Real.circleAverage_eq_integral_add (-Real.pi)] at hf
  erw [intervalIntegral.integral_comp_add_right
    (fun x => ((‖circleMap (0 : ℂ) 1 x - 0‖ ^ 2 - ‖(r : ℂ) - 0‖ ^ 2) /
      ‖circleMap (0 : ℂ) 1 x - 0 - ((r : ℂ) - 0)‖ ^ 2) • J (circleMap 0 1 x))] at hf
  have hb : 2 * Real.pi + -Real.pi = Real.pi := by ring
  simp only [zero_add, hb, circleMap_one_eq, sub_zero, norm_circlePoint, one_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, ← diskDenom_eq_norm] at hf
  exact hf

private lemma integral_diskKernel {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∫ x in -Real.pi..Real.pi, diskKernel r x) = 2 * Real.pi := by
  have h : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) unitDisk :=
    diffContOnCl_const
  have hh := disk_poisson h hr hr'
  have hs (a : ℝ) : a • (1 : ℂ) = (a : ℂ) := by simp [Complex.real_smul]
  simp only [hs] at hh
  have hK : Continuous (diskKernel r) := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_diskKernel hr hr' x).continuousAt
  change (2 * Real.pi)⁻¹ •
    (∫ x in -Real.pi..Real.pi, Complex.ofRealCLM (diskKernel r x)) = (1 : ℂ) at hh
  rw [Complex.ofRealCLM.intervalIntegral_comp_comm (hK.intervalIntegrable _ _)] at hh
  have he := congrArg Complex.re hh
  simp only [Complex.ofRealCLM_apply, Complex.smul_re, Complex.ofReal_re, Complex.one_re,
    smul_eq_mul] at he
  exact (inv_mul_eq_iff_eq_mul₀ (by positivity : 2 * Real.pi ≠ 0)).mp he |>.trans (mul_one _)

private lemma weighted_diskSlope {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    (∫ x in -Real.pi..Real.pi, |x| * |diskSlope r x|) ≤ 2 * Real.pi := by
  have hp := Real.pi_pos
  have hab : -Real.pi ≤ Real.pi := by linarith
  have hK : Continuous (diskKernel r) := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_diskKernel hr hr' x).continuousAt
  have hD := continuous_diskSlope hr hr'
  have he (x : ℝ) (hx : x ∈ Icc (-Real.pi) Real.pi) :
      |x| * |diskSlope r x| = -(x * diskSlope r x) := by
    have hn : 0 ≤ 1 - r ^ 2 := by nlinarith [sq_nonneg (1 - r)]
    have hc : 0 ≤ (1 - r ^ 2) * (2 * r) / diskDenom r x ^ 2 := by positivity
    have hsign : diskSlope r x = -((1 - r ^ 2) * (2 * r) / diskDenom r x ^ 2) * Real.sin x := by
      unfold diskSlope
      ring
    by_cases h : 0 ≤ x
    · have hh : diskSlope r x ≤ 0 := by
        rw [hsign]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc)
          (Real.sin_nonneg_of_nonneg_of_le_pi h hx.2)
      rw [abs_of_nonneg h, abs_of_nonpos hh]
      ring
    · have hh : 0 ≤ diskSlope r x := by
        rw [hsign]
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hc)
          (Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_ge h) hx.1)
      rw [abs_of_nonpos (le_of_not_ge h), abs_of_nonneg hh]
      ring
  rw [intervalIntegral.integral_congr (fun x hx => he x (by simpa [uIcc_of_le hab] using hx)),
    intervalIntegral.integral_neg]
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := -Real.pi) (b := Real.pi) continuous_id.continuousOn hK.continuousOn
    (fun x _ => hasDerivAt_id x) (fun x _ => hasDerivAt_diskKernel hr hr' x)
    (continuous_const.intervalIntegrable _ _) (hD.intervalIntegrable _ _)
  simp only [id_eq, one_mul, integral_diskKernel hr hr'] at hi
  rw [hi]
  have h₁ := diskKernel_nonneg hr hr' Real.pi
  have h₂ := diskKernel_nonneg hr hr' (-Real.pi)
  nlinarith only [mul_nonneg hp.le h₁, mul_nonneg hp.le h₂]

private lemma diskSlope_bound_away {r d x : ℝ} (hr : 1 / 2 < r) (hr' : r < 1)
    (hd : 0 < d) (hxd : d ≤ |x|) (hx : |x| ≤ Real.pi) :
    |diskSlope r x| ≤ (2 / (1 - Real.cos d) ^ 2) * (1 - r ^ 2) := by
  have hr₀ : 0 < r := by linarith
  have hdc : 0 < 1 - Real.cos d := by
    have h := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 Real.pi by simp [Real.pi_pos.le])
      (show d ∈ Icc 0 Real.pi from ⟨hd.le, hxd.trans hx⟩) hd
    simpa using sub_pos.mpr (show Real.cos d < 1 by simpa only [Real.cos_zero] using h)
  have hc : Real.cos x ≤ Real.cos d := by
    rw [← Real.cos_abs x]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hd.le, hxd.trans hx⟩ ⟨abs_nonneg _, hx⟩ hxd
  have hl : 1 - Real.cos d ≤ diskDenom r x := by
    have hh := mul_nonneg (show 0 ≤ 2 * r - 1 by linarith) (sub_nonneg.mpr (Real.cos_le_one x))
    unfold diskDenom
    nlinarith only [sq_nonneg (1 - r), hh, hc]
  have hn : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr₀.le (sub_nonneg.mpr hr'.le)]
  have hsin : |Real.sin x| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hds : 0 < diskDenom r x ^ 2 := sq_pos_of_pos (diskDenom_pos hr₀ hr' x)
  have hsq : (1 - Real.cos d) ^ 2 ≤ diskDenom r x ^ 2 := by gcongr
  have hfac : 2 * r * |Real.sin x| ≤ 2 := by
    calc
      2 * r * |Real.sin x| ≤ 2 * r * 1 := by gcongr
      _ ≤ 2 := by linarith
  simp only [diskSlope, abs_div, abs_neg, abs_mul, abs_of_nonneg hn,
    abs_of_nonneg (show 0 ≤ (2 : ℝ) by norm_num), abs_of_nonneg hr₀.le,
    abs_of_nonneg (sq_nonneg (diskDenom r x))]
  calc
    (1 - r ^ 2) * (2 * r * |Real.sin x|) / diskDenom r x ^ 2
        ≤ (1 - r ^ 2) * 2 / diskDenom r x ^ 2 :=
      (div_le_div_iff_of_pos_right hds).mpr (mul_le_mul_of_nonneg_left hfac hn)
    _ ≤ (1 - r ^ 2) * 2 / (1 - Real.cos d) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = _ := by ring

/-- The angular Poisson derivative sends a continuous remainder of size o(|x|) to zero. -/
private lemma diskSlope_integral_tendsto_zero {G : ℝ → ℂ} (hG : Continuous G)
    (hG₀ : ∀ e > 0, ∀ᶠ x in 𝓝 (0 : ℝ), ‖G x‖ ≤ e * |x|) :
    Tendsto (fun r : ℝ => ∫ x in -Real.pi..Real.pi, diskSlope r x • G x)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hp := Real.pi_pos
  have hab : -Real.pi ≤ Real.pi := by linarith
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
    (hG.norm.continuousOn : ContinuousOn (fun x => ‖G x‖) (Icc (-Real.pi) Real.pi))
  have hB' : ∀ x ∈ Icc (-Real.pi) Real.pi, ‖G x‖ ≤ B :=
    fun x hx => hB ⟨x, hx, rfl⟩
  have hB₀ : 0 ≤ B := (norm_nonneg (G 0)).trans (hB' 0 ⟨by linarith, hp.le⟩)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let e := ε / (2 * (2 * Real.pi))
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨d, hd, hsmall⟩ := Metric.mem_nhds_iff.mp (hG₀ e he)
  let A := (2 / (1 - Real.cos d) ^ 2) * B
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hc : Continuous (fun r : ℝ => (2 * Real.pi) * (A * (1 - r ^ 2))) := by fun_prop
  have hlim : Tendsto (fun r : ℝ => (2 * Real.pi) * (A * (1 - r ^ 2)))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using hc.continuousAt.continuousWithinAt.tendsto (x := (1 : ℝ))
  have hev := hlim.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
  have hrhalf₀ : ∀ᶠ r : ℝ in 𝓝 (1 : ℝ), 1 / 2 < r :=
    Ioi_mem_nhds (by norm_num)
  have hrhalf := hrhalf₀.filter_mono (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
  filter_upwards [eventually_radius, hrhalf, hev] with r hr hrhalf hrsmall
  have hn : 0 ≤ 1 - r ^ 2 := by nlinarith [mul_nonneg hr.1.le (sub_nonneg.mpr hr.2.le)]
  have hD := continuous_diskSlope hr.1 hr.2
  have hW : Continuous (fun x : ℝ => |x| * |diskSlope r x|) :=
    continuous_abs.mul hD.abs
  have hpoint (x : ℝ) (hx : x ∈ Icc (-Real.pi) Real.pi) :
      ‖diskSlope r x • G x‖ ≤ e * (|x| * |diskSlope r x|) + A * (1 - r ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    by_cases h : |x| < d
    · have hx' : x ∈ Metric.ball (0 : ℝ) d := by simpa [Real.dist_eq] using h
      have hs := hsmall hx'
      change ‖G x‖ ≤ e * |x| at hs
      calc
        |diskSlope r x| * ‖G x‖ ≤ |diskSlope r x| * (e * |x|) := by gcongr
        _ = e * (|x| * |diskSlope r x|) := by ring
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hA hn)
    · have htail := diskSlope_bound_away hrhalf hr.2 hd (le_of_not_gt h) (abs_le.mpr hx)
      calc
        |diskSlope r x| * ‖G x‖ ≤ ((2 / (1 - Real.cos d) ^ 2) * (1 - r ^ 2)) * B :=
          mul_le_mul htail (hB' x hx) (norm_nonneg _) (by positivity)
        _ = A * (1 - r ^ 2) := by dsimp [A]; ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab
    ((hD.smul hG).norm.intervalIntegrable _ _)
    (((hW.const_mul e).add continuous_const).intervalIntegrable _ _) hpoint
  have hεe : e * (2 * Real.pi) = ε / 2 := by dsimp [e]; field_simp
  change (∫ x in -Real.pi..Real.pi, ‖diskSlope r x • G x‖) ≤
    ∫ x in -Real.pi..Real.pi, e * (|x| * |diskSlope r x|) + A * (1 - r ^ 2) at hm
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, show Real.pi - -Real.pi = 2 * Real.pi by ring] at hm
  · have hw := mul_le_mul_of_nonneg_left (weighted_diskSlope hr.1 hr.2) he.le
    change (2 * Real.pi) * (A * (1 - r ^ 2)) < ε / 2 at hrsmall
    rw [dist_zero_right]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_lt (hm.trans_lt ?_)
    linarith only [hrsmall, hw, hεe]
  · exact (hW.const_mul e).intervalIntegrable _ _
  · exact intervalIntegrable_const

private lemma hasDerivAt_angular_primitive {P f : ℂ → ℂ}
    (hP : ∀ z ∈ unitDisk, HasDerivAt P (f z) z) {w : ℂ} (hw : ‖w‖ < 1) (x : ℝ) :
    HasDerivAt (fun y => P (w * circlePoint y))
      (Complex.I * (w * circlePoint x) * f (w * circlePoint x)) x := by
  have hz : w * circlePoint x ∈ unitDisk := by
    simpa [unitDisk, Metric.mem_ball, dist_zero_right, norm_mul, norm_circlePoint] using hw
  have h := (hP _ hz).scomp x ((hasDerivAt_circlePoint x).const_mul w)
  simpa [Function.comp_def, smul_eq_mul, mul_left_comm, mul_assoc] using h

/-- Integrating by parts on interior circles puts the angular derivative on the kernel.
    The radius of those circles then tends to one with the kernel fixed. -/
private lemma poisson_primitive_deriv {P f : ℂ → ℂ} (hPc : Continuous P)
    (hf : DifferentiableOn ℂ f unitDisk)
    (hP : ∀ z ∈ unitDisk, HasDerivAt P (f z) z) {u : ℂ} (hu : ‖u‖ = 1)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Complex.I * ((r : ℂ) * u) * f ((r : ℂ) * u) =
      -((2 * Real.pi)⁻¹ • (∫ x in -Real.pi..Real.pi, diskSlope r x • P (u * circlePoint x))) := by
  let w : ℝ → ℂ := fun s => (s : ℂ) * u
  let F : ℝ → ℝ → ℂ := fun s x => P (w s * circlePoint x)
  let J : ℝ → ℂ → ℂ := fun s z => Complex.I * (w s * z) * f (w s * z)
  have hn (s : ℝ) (hs : 0 ≤ s) : ‖w s‖ = s := by
    simp [w, hu, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs]
  have hK : Continuous (diskKernel r) := continuous_iff_continuousAt.mpr
    fun x => (hasDerivAt_diskKernel hr hr' x).continuousAt
  have hD := continuous_diskSlope hr hr'
  have hϕ (s : ℝ) : Continuous (fun x => F s x) :=
    hPc.comp (continuous_const.mul lipschitz_circlePoint.continuous)
  have hid (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
      J s (r : ℂ) =
        -((2 * Real.pi)⁻¹ • (∫ x in -Real.pi..Real.pi, diskSlope r x • F s x)) := by
    have hmap : MapsTo (fun z : ℂ => w s * z) (closure unitDisk) unitDisk := by
      intro z hz
      have hz' : ‖z‖ ≤ 1 := by
        have hh := Metric.closure_ball_subset_closedBall (x := (0 : ℂ)) (ε := (1 : ℝ)) hz
        simpa [Metric.mem_closedBall, dist_zero_right] using hh
      have hh : ‖w s * z‖ < 1 := by
        rw [norm_mul, hn s hs.le]
        exact (mul_le_of_le_one_right hs.le hz').trans_lt hs'
      simpa [unitDisk, Metric.mem_ball, dist_zero_right] using hh
    have hlin : Differentiable ℂ (fun z : ℂ => w s * z) := by fun_prop
    have hJC : ContinuousOn (J s) (closure unitDisk) :=
      ((continuous_const.mul hlin.continuous).continuousOn).mul
        (hf.continuousOn.comp hlin.continuous.continuousOn hmap)
    have hJ₀ : Differentiable ℂ (fun z : ℂ => Complex.I * (w s * z)) := by fun_prop
    have hJD : DifferentiableOn ℂ (J s) unitDisk :=
      hJ₀.differentiableOn.mul
        (hf.comp hlin.differentiableOn (hmap.mono_left subset_closure))
    have hPo := disk_poisson ⟨hJD, hJC⟩ hr hr'
    have hd (x : ℝ) : HasDerivAt (F s) (J s (circlePoint x)) x :=
      hasDerivAt_angular_primitive hP (by simpa only [hn s hs.le] using hs') x
    have hi : IntervalIntegrable (fun x => J s (circlePoint x)) volume (-Real.pi) Real.pi := by
      apply ContinuousOn.intervalIntegrable
      refine hJC.comp lipschitz_circlePoint.continuous.continuousOn (fun x _ => ?_)
      rw [unitDisk, closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)]
      simp [Metric.mem_closedBall, dist_zero_right, norm_circlePoint]
    have hib := intervalIntegral.integral_smul_deriv_eq_deriv_smul
      (a := -Real.pi) (b := Real.pi)
      (fun x _ => hasDerivAt_diskKernel hr hr' x) (fun x _ => hd x)
      (hD.intervalIntegrable _ _) hi
    have he₁ : diskKernel r (-Real.pi) = diskKernel r Real.pi := by
      simp [diskKernel, diskDenom, Real.cos_neg]
    have he₂ : F s (-Real.pi) = F s Real.pi := by simp [F, circlePoint_pi_eq]
    rw [he₁, he₂, sub_self, zero_sub] at hib
    rw [← hPo, hib, smul_neg]
  have hright : Tendsto (fun s : ℝ => ∫ x in -Real.pi..Real.pi, diskSlope r x • F s x)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ x in -Real.pi..Real.pi, diskSlope r x • F 1 x)) := by
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).bddAbove_image hPc.norm.continuousOn
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun x => |diskSlope r x| * B)
    · exact Eventually.of_forall fun s => (hD.smul (hϕ s)).aestronglyMeasurable
    · filter_upwards [eventually_radius] with s hs
      exact Eventually.of_forall fun x _ => by
        have hnorm : ‖w s * circlePoint x‖ ≤ 1 := by
          rw [norm_mul, hn s hs.1.le, norm_circlePoint, mul_one]
          exact hs.2.le
        have hval : ‖F s x‖ ≤ B := hB ⟨w s * circlePoint x,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm, rfl⟩
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hval (abs_nonneg _)
    · exact (hD.abs.mul continuous_const).intervalIntegrable _ _
    · exact Eventually.of_forall fun x _ => by
        have hc : Continuous (fun s => F s x) := hPc.comp (by unfold w; fun_prop)
        exact (hc.const_smul (diskSlope r x)).continuousAt.continuousWithinAt.tendsto
  have hleft : Tendsto (fun s : ℝ => J s (r : ℂ))
      (𝓝[<] (1 : ℝ)) (𝓝 (J 1 (r : ℂ))) := by
    have hmem : w 1 * (r : ℂ) ∈ unitDisk := by
      simpa [unitDisk, Metric.mem_ball, dist_zero_right, norm_mul, hn 1 zero_le_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] using hr'
    have hc : Continuous (fun s => w s * (r : ℂ)) := by unfold w; fun_prop
    have hf' : ContinuousAt f (w 1 * (r : ℂ)) :=
      (hf.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).continuousAt
    have hc₁ : ContinuousAt (fun s => f (w s * (r : ℂ))) 1 :=
      hf'.comp (f := fun s : ℝ => w s * (r : ℂ)) (hc.continuousAt (x := (1 : ℝ)))
    exact ((hc.continuousAt (x := (1 : ℝ))).const_mul Complex.I |>.mul hc₁).continuousWithinAt.tendsto
  have heq : (fun s : ℝ => J s (r : ℂ)) =ᶠ[𝓝[<] (1 : ℝ)]
      (fun s => -((2 * Real.pi)⁻¹ •
        (∫ x in -Real.pi..Real.pi, diskSlope r x • F s x))) := by
    filter_upwards [eventually_radius] with s hs using hid s hs.1 hs.2
  have he := tendsto_nhds_unique hleft ((tendsto_const_nhds.smul hright).neg.congr' heq.symm)
  simpa [J, F, w, mul_comm (u : ℂ) (r : ℂ)] using he

private lemma radial_limit_ae {f : ℂ → ℂ} (hf : admissible f) :
    ∀ᵐ t ∂arcμ, Tendsto (fun r : ℝ => f ((r : ℂ) * circlePoint t))
      (𝓝[<] (1 : ℝ)) (𝓝 (radialTrace f t)) := by
  obtain ⟨P₀, hP₀⟩ := hf.1.isExactOn_ball
  obtain ⟨B, hB⟩ := hf.2.1
  have hL₀ : LipschitzOnWith (Real.toNNReal B) P₀ unitDisk := by
    apply (convex_ball (0 : ℂ) 1).lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => (hP₀ z hz).differentiableAt)
    intro z hz
    rw [(hP₀ z hz).deriv]
    change ‖f z‖ ≤ (Real.toNNReal B : ℝ)
    rw [Real.coe_toNNReal _ ((norm_nonneg (f z)).trans (hB z hz))]
    exact hB z hz
  obtain ⟨P, hP, hEq⟩ := hL₀.extend_finite_dimension
  have hder (z : ℂ) (hz : z ∈ unitDisk) : HasDerivAt P (f z) z := by
    apply (hP₀ z hz).congr_of_eventuallyEq
    filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw using (hEq hw).symm
  have hLip := hP.comp lipschitz_circlePoint
  have ha : ∀ᵐ t ∂volume, DifferentiableAt ℝ (P ∘ circlePoint) t :=
    hLip.ae_differentiableAt (μ := volume)
  filter_upwards [ae_mono Measure.restrict_le_self ha] with t ht
  let u := circlePoint t
  have hu : ‖u‖ = 1 := norm_circlePoint t
  have hu₀ : u ≠ 0 := by
    intro h
    simp [h] at hu
  have hiu : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero hu₀
  let D := deriv (P ∘ circlePoint) t
  let L := D / (Complex.I * u)
  -- Subtract the affine function with the same angular derivative at the boundary point.
  let Q : ℂ → ℂ := fun z => P z - P u - L * (z - u)
  have hQ : Continuous Q := by
    exact (hP.continuous.sub continuous_const).sub
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hQ' (z : ℂ) (hz : z ∈ unitDisk) : HasDerivAt Q (f z - L) z := by
    have h := ((hder z hz).sub_const (P u)).sub
      (((hasDerivAt_id z).sub_const u).const_mul L)
    rwa [mul_one] at h
  let G : ℝ → ℂ := fun x => Q (u * circlePoint x)
  have hG : Continuous G := hQ.comp (continuous_const.mul lipschitz_circlePoint.continuous)
  have hcp₀ : circlePoint 0 = 1 := by simp [circlePoint]
  have hG₀ : G 0 = 0 := by simp [G, Q, hcp₀]
  have hds : HasDerivAt (fun x : ℝ => P (u * circlePoint x)) D 0 := by
    have hshift : HasDerivAt (fun x : ℝ => t + x) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have hDt : HasDerivAt (P ∘ circlePoint) D t := ht.hasDerivAt
    have hh := hDt.scomp_of_eq 0 hshift (add_zero t).symm
    simpa only [one_smul, Function.comp_def, circlePoint_add, u] using hh
  have hlinear : HasDerivAt (fun x : ℝ => L * (u * circlePoint x - u)) D 0 := by
    have hh := (((hasDerivAt_circlePoint 0).const_mul u).sub_const u).const_mul L
    rwa [hcp₀, mul_one, mul_comm u Complex.I, show L * (Complex.I * u) = D from
      div_mul_cancel₀ D hiu] at hh
  have hG' : HasDerivAt G 0 0 := by
    have h := (hds.sub_const (P u)).sub hlinear
    rwa [sub_self] at h
  have hsmall (e : ℝ) (he : 0 < e) : ∀ᶠ x in 𝓝 (0 : ℝ), ‖G x‖ ≤ e * |x| := by
    simpa [hG₀, Real.norm_eq_abs] using hG'.isLittleO.def he
  have hInt := diskSlope_integral_tendsto_zero hG hsmall
  have hprod : Tendsto (fun r : ℝ => Complex.I * ((r : ℂ) * u) * (f ((r : ℂ) * u) - L))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have h' : Tendsto (fun r : ℝ => -((2 * Real.pi)⁻¹ •
        (∫ x in -Real.pi..Real.pi, diskSlope r x • G x))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hs : Tendsto (fun _ : ℝ => (2 * Real.pi)⁻¹) (𝓝[<] (1 : ℝ))
          (𝓝 ((2 * Real.pi)⁻¹)) := tendsto_const_nhds
      simpa using (hs.smul hInt).neg
    apply h'.congr'
    filter_upwards [eventually_radius] with r hr
    exact (poisson_primitive_deriv hQ (hf.1.sub (differentiableOn_const L)) hQ' hu hr.1 hr.2).symm
  have hfactor : Tendsto (fun r : ℝ => Complex.I * ((r : ℂ) * u))
      (𝓝[<] (1 : ℝ)) (𝓝 (Complex.I * u)) := by
    have hc : Continuous (fun r : ℝ => Complex.I * ((r : ℂ) * u)) := by fun_prop
    simpa using hc.continuousAt.continuousWithinAt.tendsto (x := (1 : ℝ))
  have hd : Tendsto (fun r : ℝ => f ((r : ℂ) * u) - L) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hh := hprod.div hfactor hiu
    rw [zero_div] at hh
    apply hh.congr'
    filter_upwards [eventually_radius] with r hr
    have hn : Complex.I * ((r : ℂ) * u) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.1.ne') hu₀)
    exact mul_div_cancel_left₀ _ hn
  have htend : Tendsto (fun r : ℝ => f ((r : ℂ) * circlePoint t))
      (𝓝[<] (1 : ℝ)) (𝓝 L) := by
    have hL : Tendsto (fun _ : ℝ => L) (𝓝[<] (1 : ℝ)) (𝓝 L) := tendsto_const_nhds
    simpa [u] using hd.add hL
  rwa [radialTrace_eq_of_tendsto htend]

private lemma slice_mem_disk {r : ℝ} (hr₀ : 0 < r) (hr : r < 1) (t : ℝ) :
    (r : ℂ) * circlePoint t ∈ unitDisk := by
  simpa [unitDisk, Metric.mem_ball, dist_zero_right, norm_mul, norm_circlePoint,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀] using hr

private lemma continuous_slice {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f unitDisk)
    {r : ℝ} (hr₀ : 0 < r) (hr : r < 1) :
    Continuous (fun t : ℝ => f ((r : ℂ) * circlePoint t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have h : Continuous (fun x : ℝ => (r : ℂ) * circlePoint x) := by
    unfold circlePoint
    fun_prop
  have hft : ContinuousAt f ((r : ℂ) * circlePoint t) :=
    ((hf _ (slice_mem_disk hr₀ hr t)).differentiableAt
      (Metric.isOpen_ball.mem_nhds (slice_mem_disk hr₀ hr t))).continuousAt
  exact ContinuousAt.comp (f := fun x : ℝ => (r : ℂ) * circlePoint x) hft h.continuousAt

private lemma slice_inequality {p r : ℝ} (hp : 2 < p) (hr₀ : 0 < r) (hr : r < 1)
    {f : ℂ → ℂ} (hf : admissible f) :
    boundaryLpNorm p (fun t => f ((r : ℂ) * circlePoint t)) ≤
      (1 / Real.sin (angle p)) *
        boundaryLpNorm p (fun t => (f ((r : ℂ) * circlePoint t)).re) := by
  let s := Real.sin (angle p)
  have hs : 0 < s := sin_angle_pos hp
  have hp₀ : 0 < p := by linarith
  let b : ℝ → ℂ := fun t => f ((r : ℂ) * circlePoint t)
  have hb : Continuous b := continuous_slice hf.1 hr₀ hr
  let X : ℝ → ℝ := fun t => ‖b t‖ ^ p
  let Y : ℝ → ℝ := fun t => ‖(b t).re‖ ^ p
  have hX : Continuous X := hb.norm.rpow_const fun _ => Or.inr hp₀.le
  have hY : Continuous Y := (Complex.continuous_re.comp hb).norm.rpow_const
    fun _ => Or.inr hp₀.le
  have hm : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), minorant p (b t) := by
    have hh := minorant_submean hp hr₀ hr hf.1
    rw [hf.2.2, minorant_zero hp, Real.circleAverage_def] at hh
    have hpos : 0 < (2 * Real.pi)⁻¹ := by positivity
    have he (t : ℝ) : circleMap (0 : ℂ) r t = (r : ℂ) * circlePoint t := by
      simp [circleMap, circlePoint, mul_comm Complex.I]
    simpa only [Function.comp_apply, he, smul_eq_mul, mul_nonneg_iff_of_pos_left hpos] using hh
  have hbound : (∫ t in (0 : ℝ)..(2 * Real.pi), X t) ≤
      (1 / s) ^ p * (∫ t in (0 : ℝ)..(2 * Real.pi), Y t) := by
    have hh := intervalIntegral.integral_mono (μ := volume)
      (by positivity : 0 ≤ 2 * Real.pi)
      (((continuous_minorant hp).comp hb).intervalIntegrable 0 (2 * Real.pi))
      (((hY.const_mul ((1 / s) ^ p)).sub hX).intervalIntegrable 0 (2 * Real.pi))
      (fun t => by
        have h := minorant_le hp (b t)
        change minorant p (b t) ≤ (1 / s) ^ p * ‖(b t).re‖ ^ p - ‖b t‖ ^ p
        rw [Real.norm_eq_abs, ← Real.mul_rpow (by positivity) (abs_nonneg _)]
        simpa [s, div_eq_mul_inv, mul_comm] using h)
    change (∫ t in (0 : ℝ)..(2 * Real.pi), minorant p (b t)) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), (1 / s) ^ p * Y t - X t at hh
    rw [intervalIntegral.integral_sub, intervalIntegral.integral_const_mul] at hh
    · linarith only [hm, hh]
    · exact (hY.const_mul _).intervalIntegrable _ _
    · exact hX.intervalIntegrable _ _
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), Y t :=
    intervalIntegral.integral_nonneg (by positivity) fun t _ => Real.rpow_nonneg (norm_nonneg _) _
  change (∫ t in (0 : ℝ)..(2 * Real.pi), X t) ^ (1 / p : ℝ) ≤
    (1 / s) * (∫ t in (0 : ℝ)..(2 * Real.pi), Y t) ^ (1 / p : ℝ)
  have hmono := Real.rpow_le_rpow
    (intervalIntegral.integral_nonneg (by positivity : 0 ≤ 2 * Real.pi)
      (fun t _ => Real.rpow_nonneg (norm_nonneg (b t)) _) :
      0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), X t) hbound (one_div_nonneg.mpr hp₀.le)
  rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hnonneg, one_div p,
    Real.rpow_rpow_inv (by positivity) hp₀.ne'] at hmono
  simpa only [one_div] using hmono

private lemma boundary_tendsto {E : Type*} [NormedAddCommGroup E]
    {p : ℝ} (hp : 0 < p) {f : ℂ → ℂ} (hf : admissible f)
    {v : ℂ → E} (hv : Continuous v) (hvbound : ∀ z, ‖v z‖ ≤ ‖z‖) :
    Tendsto (fun r : ℝ => boundaryLpNorm p (fun t => v (f ((r : ℂ) * circlePoint t))))
      (𝓝[<] (1 : ℝ)) (𝓝 (boundaryLpNorm p (fun t => v (radialTrace f t)))) := by
  obtain ⟨M, hM⟩ := hf.2.1
  let G : ℝ → ℝ → ℝ := fun r t => ‖v (f ((r : ℂ) * circlePoint t))‖ ^ p
  let g : ℝ → ℝ := fun t => ‖v (radialTrace f t)‖ ^ p
  have hg : Tendsto (fun r : ℝ => ∫ t, G r t ∂arcμ)
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ t, g t ∂arcμ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M ^ p)
    · filter_upwards [eventually_radius] with r hr
      exact (((hv.comp (continuous_slice hf.1 hr.1 hr.2)).norm.rpow_const
        (fun _ => Or.inr hp.le))).aestronglyMeasurable
    · filter_upwards [eventually_radius] with r hr
      exact Eventually.of_forall fun t => by
        change ‖‖v (f ((r : ℂ) * circlePoint t))‖ ^ p‖ ≤ M ^ p
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          ((hvbound _).trans (hM _ (slice_mem_disk hr.1 hr.2 t))) hp.le
    · exact integrable_const _
    · filter_upwards [radial_limit_ae hf] with t ht
      exact (((hv.norm.rpow_const (fun _ => Or.inr hp.le)).continuousAt).tendsto.comp ht)
  have hc : Continuous (fun x : ℝ => x ^ (1 / p : ℝ)) :=
    continuous_id.rpow_const (fun _ => Or.inr (one_div_nonneg.mpr hp.le))
  have hh := hc.continuousAt.tendsto.comp hg
  simp only [boundaryLpNorm, intervalIntegral.integral_of_le (by positivity : 0 ≤ 2 * Real.pi)]
  exact hh

private lemma boundary_upper {p : ℝ} (hp : 2 < p) {f : ℂ → ℂ} (hf : admissible f) :
    boundaryLpNorm p (radialTrace f) ≤
      (1 / Real.sin (angle p)) * boundaryLpNorm p (fun t => (radialTrace f t).re) := by
  have hp₀ : 0 < p := by linarith
  have h₁ := boundary_tendsto hp₀ hf (v := id) continuous_id (fun _ => le_rfl)
  have h₂ := boundary_tendsto hp₀ hf Complex.continuous_re (fun z => by
    rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm z)
  apply le_of_tendsto_of_tendsto h₁ (h₂.const_mul (1 / Real.sin (angle p)))
  filter_upwards [eventually_radius] with r hr
  exact slice_inequality hp hr.1 hr.2 hf

theorem OMA.solution : type_of% @OMA.S_mo_255268.main := by
  intro p hp
  rw [conjugate_cos hp]
  constructor
  · exact fun _ hf => boundary_upper hp hf
  · exact fun _ hC => sharp_lower hp hC
