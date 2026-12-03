import OMAStatements.S_mo_479019

/- Crux. For every real t > 0, let L be the period pair (1, it) and let
   ℘ be its Weierstrass function. There exist real e₁, e₂, e₃ with
   e₃ < e₂ < e₁ and ℘(1/2) = e₁, ℘((1+it)/2) = e₂, ℘(it/2) = e₃.
   For D = e₁ − e₃ and m = (e₂ − e₃)/D, the two complete elliptic
   integrals satisfy 2 K(√m) = √D and 2 K(√(1−m)) = t √D. -/

open OMA.S_mo_479019
open scoped Topology ArithmeticFunction.sigma
open Complex Set Filter

namespace MO479019

private noncomputable def rect (t : ℝ) (ht : 0 < t) : PeriodPair where
  ω₁ := 1
  ω₂ := (t : ℂ) * I
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have hi := congrArg Complex.im h
    have hr := congrArg Complex.re h
    simp [Complex.real_smul, Complex.mul_im, Complex.mul_re] at hi hr
    exact ⟨hr, hi.resolve_right ht.ne'⟩

private lemma half_deriv_zero (L : PeriodPair) (x : ℂ) (hx : x + x ∈ L.lattice) :
    L.derivWeierstrassP x = 0 := by
  have h := L.derivWeierstrassP_add_coe (-x) ⟨x + x, hx⟩
  change L.derivWeierstrassP (-x + (x + x)) = L.derivWeierstrassP (-x) at h
  rw [show -x + (x + x) = x by ring, L.derivWeierstrassP_neg,
    CharZero.eq_neg_self_iff] at h
  exact h

private lemma half_sum_off_lattice (L : PeriodPair) :
    (L.ω₁ + L.ω₂) / 2 ∉ L.lattice := by
  have h := L.mul_ω₁_add_mul_ω₂_mem_lattice (α := 1 / 2) (β := 1 / 2)
  convert h.not.mpr (by norm_num) using 2
  push_cast
  ring

private lemma mero_order_finite {f : ℂ → ℂ} (hf : Meromorphic f) {x y : ℂ}
    (h : meromorphicOrderAt f x ≠ ⊤) : meromorphicOrderAt f y ≠ ⊤ :=
  (meromorphicOn_univ.mpr hf).meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ x) (mem_univ y) h

private lemma mero_germ_equal {f g : ℂ → ℂ} (hf : Meromorphic f) (hg : Meromorphic g)
    {x : ℂ} (h : f =ᶠ[𝓝 x] g) (y : ℂ) : f =ᶠ[𝓝[≠] y] g := by
  have hzero : meromorphicOrderAt (f - g) x = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with w hw
    exact sub_eq_zero.mpr hw
  rw [eventuallyEq_iff_sub]
  apply meromorphicOrderAt_eq_top_iff.mp
  by_contra hy
  exact mero_order_finite (hf.sub hg) hy hzero

private lemma weierstrass_second (L : PeriodPair) {x : ℂ} (hx : x ∉ L.lattice) :
    deriv L.derivWeierstrassP x = 6 * L.weierstrassP x ^ 2 - L.g₂ / 2 := by
  have hd₀ : meromorphicOrderAt L.derivWeierstrassP 0 ≠ ⊤ := by
    rw [← L.deriv_weierstrassP, meromorphicOrderAt_deriv_eq_sub_one (n := -2)
      (by norm_num) (L.order_weierstrassP 0 (by simp))]
    simp
  have hxN : ∀ᶠ z in 𝓝 x, z ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hx
  have he : (fun z => L.derivWeierstrassP z ^ 2) =ᶠ[𝓝[≠] x]
      (fun z => 4 * L.weierstrassP z ^ 3 - L.g₂ * L.weierstrassP z - L.g₃) :=
    (hxN.filter_mono nhdsWithin_le_nhds).mono fun z hz => L.derivWeierstrassP_sq z hz
  have hzN := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (L.meromorphic_derivWeierstrassP x)).mp
      (mero_order_finite L.meromorphic_derivWeierstrassP hd₀)
  have hh : (fun z => deriv L.derivWeierstrassP z) =ᶠ[𝓝[≠] x]
      (fun z => 6 * L.weierstrassP z ^ 2 - L.g₂ / 2) := by
    filter_upwards [he.nhdsNE_deriv, hzN, hxN.filter_mono nhdsWithin_le_nhds] with z he' hn hz
    have hP := (L.analyticOnNhd_weierstrassP z hz).differentiableAt
    have hP' := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt
    rw [deriv_fun_pow hP', deriv_fun_sub (by fun_prop) (by fun_prop),
      deriv_fun_sub (by fun_prop) (by fun_prop), deriv_const_mul _ (by fun_prop),
      deriv_fun_pow hP, deriv_const_mul _ hP, deriv_const] at he'
    rw [L.deriv_weierstrassP] at he'
    norm_num at he'
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (_ : L.derivWeierstrassP z * _ = 0)).resolve_left hn
    linear_combination he' / 2
  have h1 := (L.analyticOnNhd_derivWeierstrassP x hx).deriv.continuousAt
  have h2 : ContinuousAt (fun z => 6 * L.weierstrassP z ^ 2 - L.g₂ / 2) x :=
    (continuousAt_const.mul ((L.analyticOnNhd_weierstrassP x hx).continuousAt.pow 2)).sub
      continuousAt_const
  exact ((h1.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h2).mp hh).eq_of_nhds

private lemma linear_ode_zero {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (h₀ : f x = 0) (h₁ : deriv f x = 0)
    (he : deriv (deriv f) =ᶠ[𝓝 x] g * f) : f =ᶠ[𝓝 x] 0 := by
  apply analyticOrderAt_eq_top.mp
  by_contra hfin
  have h := hf.analyticOrderAt_deriv_add_one
  have h' := hf.deriv.analyticOrderAt_deriv_add_one
  simp only [h₀, h₁, sub_zero] at h h'
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hg hf] at h'
  change analyticOrderAt g x + analyticOrderAt f x + 1 = _ at h'
  have hle : analyticOrderAt f x + 1 ≤ analyticOrderAt (deriv f) x := by
    rw [← h']
    gcongr
    exact le_add_self
  exact (lt_irrefl (analyticOrderAt f x)) <|
    (ENat.add_one_le_iff hfin).mp (hle.trans (h ▸ le_self_add))

private lemma critical_val_unique (L : PeriodPair) {x y : ℂ} (hx : x ∉ L.lattice)
    (hy : y ∉ L.lattice) (hx' : L.derivWeierstrassP x = 0)
    (hy' : L.derivWeierstrassP y = 0) (hxy : L.weierstrassP x = L.weierstrassP y) :
    y - x ∈ L.lattice := by
  let d := y - x
  let f := L.weierstrassP
  let g : ℂ → ℂ := fun z => f (z + d)
  have hd : x + d = y := by dsimp [d]; ring
  have hf : AnalyticAt ℂ f x := L.analyticOnNhd_weierstrassP x hx
  have hg : AnalyticAt ℂ g x := by
    have ha : AnalyticAt ℂ f (x + d) := hd ▸ L.analyticOnNhd_weierstrassP y hy
    exact ha.comp (f := fun z : ℂ => z + d) (by fun_prop)
  have hxf : ∀ᶠ z in 𝓝 x, z ∉ L.lattice := L.isClosed_lattice.isOpen_compl.mem_nhds hx
  have hxg : ∀ᶠ z in 𝓝 x, z + d ∉ L.lattice := by
    have hcont : ContinuousAt (fun z : ℂ => z + d) x := by fun_prop
    have hm : x + d ∉ L.lattice := by rwa [hd]
    exact hcont.eventually (L.isClosed_lattice.isOpen_compl.mem_nhds hm)
  have hg' : deriv g = fun z => deriv f (z + d) :=
    funext fun z => deriv_comp_add_const f d z
  have hfg' : deriv (f - g) =ᶠ[𝓝 x] deriv f - deriv g := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with z hfa hga
    exact deriv_sub hfa.differentiableAt hga.differentiableAt
  have hODE : deriv (deriv (f - g)) =ᶠ[𝓝 x] (6 * (f + g)) * (f - g) := by
    filter_upwards [hfg'.deriv, hf.deriv.eventually_analyticAt, hg.deriv.eventually_analyticAt,
      hxf, hxg] with z hz hfa hga hz₁ hz₂
    rw [hz, deriv_sub hfa.differentiableAt hga.differentiableAt, hg',
      deriv_comp_add_const]
    dsimp [f, g]
    rw [L.deriv_weierstrassP, weierstrass_second L hz₁, weierstrass_second L hz₂]
    ring
  have hdiff := linear_ode_zero (hf.sub hg) ((analyticAt_const (v := (6 : ℂ))).mul
    (hf.add hg)) (by simpa [f, g, hd] using sub_eq_zero.mpr hxy)
    (by rw [hfg'.eq_of_nhds, Pi.sub_apply, hg']; simp [hd, f, hx', hy', L.deriv_weierstrassP]) hODE
  have hgf : f =ᶠ[𝓝 x] g := hdiff.mono fun z hz => sub_eq_zero.mp hz
  have hgm : Meromorphic g := by
    intro z
    exact meromorphicAt_comp_add_const_iff_meromorphicAt.mpr (L.meromorphic_weierstrassP _)
  by_contra hn
  have ha : AnalyticAt ℂ f (0 + d) :=
    L.analyticOnNhd_weierstrassP _ (by simpa [d] using hn)
  have hnonneg := (ha.comp (f := fun z : ℂ => z + d) (by fun_prop)).meromorphicOrderAt_nonneg
  change 0 ≤ meromorphicOrderAt g 0 at hnonneg
  rw [← meromorphicOrderAt_congr (mero_germ_equal L.meromorphic_weierstrassP hgm hgf 0),
    L.order_weierstrassP 0 (by simp)] at hnonneg
  exact (not_le_of_gt (show (-2 : WithTop ℤ) < 0 by decide)) hnonneg

private lemma critical_half (L : PeriodPair) {x : ℂ} (hx : x ∉ L.lattice)
    (h : L.derivWeierstrassP x = 0) : x + x ∈ L.lattice := by
  have hh := critical_val_unique L hx (by simpa using hx) h
    (by rw [L.derivWeierstrassP_neg, h, neg_zero]) (L.weierstrassP_neg x).symm
  rw [show -x - x = -(x + x) by ring] at hh
  exact L.lattice.neg_mem_iff.mp hh

private lemma rect_lattice_mem (t : ℝ) (ht : 0 < t) (z : ℂ) :
    z ∈ (rect t ht).lattice ↔ ∃ m n : ℤ, z.re = m ∧ z.im = n * t := by
  rw [PeriodPair.mem_lattice]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨m, n, by simp [rect, Complex.mul_re], by simp [rect, Complex.mul_im, Complex.mul_re]⟩
  · rintro ⟨m, n, hm, hn⟩
    refine ⟨m, n, Complex.ext ?_ ?_⟩
    · simpa [rect, Complex.mul_re] using hm.symm
    · simpa [rect, Complex.mul_im, Complex.mul_re] using hn.symm

private lemma rect_conj (t : ℝ) (ht : 0 < t) (z : ℂ) :
    (rect t ht).weierstrassP (starRingEnd ℂ z) =
      starRingEnd ℂ ((rect t ht).weierstrassP z) := by
  let L := rect t ht
  have hc (w : L.lattice) : star (w : ℂ) ∈ L.lattice := by
    obtain ⟨m, n, hm, hn⟩ := (rect_lattice_mem t ht w).mp w.property
    exact (rect_lattice_mem t ht _).mpr ⟨m, -n, by simpa using hm, by simpa using congrArg Neg.neg hn⟩
  let e : L.lattice ≃ L.lattice :=
    { toFun := fun w => ⟨star (w : ℂ), hc w⟩
      invFun := fun w => ⟨star (w : ℂ), hc w⟩
      left_inv := fun w => Subtype.ext (star_star (w : ℂ))
      right_inv := fun w => Subtype.ext (star_star (w : ℂ)) }
  change L.weierstrassP (starRingEnd ℂ z) = starRingEnd ℂ (L.weierstrassP z)
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, Complex.conj_tsum, ← e.tsum_eq]
  apply tsum_congr
  intro w
  change 1 / (starRingEnd ℂ z - starRingEnd ℂ (w : ℂ)) ^ 2 -
    1 / starRingEnd ℂ (w : ℂ) ^ 2 =
    starRingEnd ℂ (1 / (z - (w : ℂ)) ^ 2 - 1 / (w : ℂ) ^ 2)
  simp only [map_div₀, map_pow, map_sub, map_one]

private lemma rect_real (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (((rect t ht).weierstrassP (x : ℂ)).re : ℂ) = (rect t ht).weierstrassP (x : ℂ) :=
  Complex.conj_eq_iff_re.mp (by simpa using (rect_conj t ht (x : ℂ)).symm)

private lemma rect_imag (t : ℝ) (ht : 0 < t) (x : ℝ) :
    (((rect t ht).weierstrassP ((x : ℂ) * I)).re : ℂ) =
      (rect t ht).weierstrassP ((x : ℂ) * I) := by
  apply Complex.conj_eq_iff_re.mp
  rw [← rect_conj, map_mul (starRingEnd ℂ)]
  simp [(rect t ht).weierstrassP_neg]

private lemma rect_diag (t : ℝ) (ht : 0 < t) :
    let L := rect t ht
    let z := (L.ω₁ + L.ω₂) / 2
    ((L.weierstrassP z).re : ℂ) = L.weierstrassP z := by
  intro L z
  apply Complex.conj_eq_iff_re.mp
  change starRingEnd ℂ ((rect t ht).weierstrassP z) = _
  rw [← rect_conj]
  have hz : starRingEnd ℂ z = z + -L.ω₂ := by
    change starRingEnd ℂ ((1 + (t : ℂ) * I) / 2) =
      (1 + (t : ℂ) * I) / 2 + -((t : ℂ) * I)
    simp only [map_div₀, map_add, map_mul, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hz]
  exact L.weierstrassP_add_coe z ⟨-L.ω₂, neg_mem L.ω₂_mem_lattice⟩

private lemma half_cubic (L : PeriodPair) {a b c : ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : L.weierstrassP (L.ω₁ / 2) = a)
    (hb : L.weierstrassP ((L.ω₁ + L.ω₂) / 2) = b)
    (hc : L.weierstrassP (L.ω₂ / 2) = c) (z : ℂ) :
    4 * z ^ 3 - L.g₂ * z - L.g₃ = 4 * (z - a) * (z - b) * (z - c) := by
  have root (x : ℂ) (hx : x ∉ L.lattice) (hx' : x + x ∈ L.lattice) :
      0 = 4 * L.weierstrassP x ^ 3 - L.g₂ * L.weierstrassP x - L.g₃ := by
    simpa [half_deriv_zero L x hx'] using L.derivWeierstrassP_sq x hx
  have ra := root _ L.ω₁_div_two_notMem_lattice (by
    convert L.ω₁_mem_lattice using 1
    ring)
  have rb := root _ (half_sum_off_lattice L) (by
    convert add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice using 1
    ring)
  have rc := root _ L.ω₂_div_two_notMem_lattice (by
    convert L.ω₂_mem_lattice using 1
    ring)
  rw [ha] at ra
  rw [hb] at rb
  rw [hc] at rc
  have ab : 4 * (a^2 + a*b + b^2) - L.g₂ = 0 := by
    apply (mul_eq_zero.mp (_ : (a - b) * _ = 0)).resolve_left (sub_ne_zero.mpr hab)
    linear_combination rb - ra
  have ac : 4 * (a^2 + a*c + c^2) - L.g₂ = 0 := by
    apply (mul_eq_zero.mp (_ : (a - c) * _ = 0)).resolve_left (sub_ne_zero.mpr hac)
    linear_combination rc - ra
  have hs : a + b + c = 0 := by
    apply (mul_eq_zero.mp (_ : (b - c) * _ = 0)).resolve_left (sub_ne_zero.mpr hbc)
    linear_combination (ab - ac) / 4
  linear_combination -ra + (z - a)*(ab + 4*(z - b)*hs)

private lemma rect_off_re (t : ℝ) (ht : 0 < t) {z : ℂ}
    (h₀ : 0 < z.re) (h₁ : z.re < 1) : z ∉ (rect t ht).lattice := by
  intro hx
  obtain ⟨m, _, hm, _⟩ := (rect_lattice_mem t ht _).mp hx
  have hm₀ : (0 : ℤ) < m := by exact_mod_cast (hm ▸ h₀)
  have hm₁ : m < (1 : ℤ) := by exact_mod_cast (hm ▸ h₁)
  omega

private lemma axis_off_real (t : ℝ) (ht : 0 < t) {x : ℝ}
    (h₀ : 0 < x) (h₁ : x < 1) : (x : ℂ) ∉ (rect t ht).lattice :=
  rect_off_re t ht (by simpa using h₀) (by simpa using h₁)

private lemma axis_off_imag (t : ℝ) (ht : 0 < t) {x : ℝ}
    (h₀ : 0 < x) (h₁ : x < t) : (x : ℂ) * I ∉ (rect t ht).lattice := by
  intro hx
  obtain ⟨_, n, _, hn⟩ := (rect_lattice_mem t ht _).mp hx
  simp [Complex.mul_im] at hn
  have hn₀ : (0 : ℝ) < n := pos_of_mul_pos_left (hn ▸ h₀) ht.le
  have hn₁ : (n : ℝ) < 1 := (mul_lt_mul_iff_of_pos_right ht).mp (by simpa [← hn] using h₁)
  have h₀' : (0 : ℤ) < n := by exact_mod_cast hn₀
  have h₁' : n < (1 : ℤ) := by exact_mod_cast hn₁
  omega

private lemma axis_pole (L : PeriodPair) (u : ℂ) (s : ℝ) (hs : s ≠ 0)
    (hu : u^2 = (s : ℂ)) :
    Tendsto (fun x : ℝ => s * (L.weierstrassP ((x : ℂ)*u)).re) (𝓝[>] 0) atTop := by
  have hR : ContinuousAt (fun x : ℝ => s * (L.weierstrassPExcept 0 ((x : ℂ)*u)).re) 0 := by
    have hC : ContinuousAt (fun x : ℝ => (x : ℂ)*u) 0 := by fun_prop
    have hP : ContinuousAt (L.weierstrassPExcept 0) (((0 : ℝ) : ℂ)*u) := by
      simpa using (L.analyticAt_weierstrassPExcept 0).continuousAt
    have hp := hP.comp (f := fun x : ℝ => (x : ℂ)*u) hC
    exact continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hp)
  have htInv : Tendsto (fun x : ℝ => 1 / x^2) (𝓝[>] 0) atTop := by
    simpa only [Function.comp_def, inv_pow, one_div] using
      (tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp
        (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  refine (hR.continuousWithinAt.add_atTop htInv).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0)] with x hx
  have he := L.weierstrassPExcept_add (0 : L.lattice) ((x : ℂ)*u)
  rw [Submodule.coe_zero, sub_zero] at he
  have hS : 1 / ((x : ℂ) * u)^2 = ((1 / (x^2*s) : ℝ) : ℂ) := by
    push_cast
    rw [mul_pow, hu]
  have hx₀ : x ≠ 0 := (show 0 < x from hx).ne'
  have htS : s * (1 / (x^2 * s)) = 1 / x^2 := by field_simp
  simp only [zero_pow (by decide : 2 ≠ 0), div_zero, sub_zero, hS] at he
  rw [← he, Complex.add_re, Complex.ofReal_re, mul_add, htS]

private lemma axis_deriv (L : PeriodPair) (u : ℂ) (s : ℝ)
    (hreal : ∀ x : ℝ, ((L.weierstrassP ((x : ℂ)*u)).re : ℂ) =
      L.weierstrassP ((x : ℂ)*u)) {x : ℝ} (hx : (x : ℂ)*u ∉ L.lattice) :
    let f := fun y : ℝ => s * (L.weierstrassP ((y : ℂ)*u)).re
    let d := (s : ℂ) * L.derivWeierstrassP ((x : ℂ)*u) * u
    HasDerivAt f d.re x ∧ (d.re : ℂ) = d := by
  intro f d
  have hP : HasDerivAt L.weierstrassP (L.derivWeierstrassP ((x : ℂ)*u)) ((x : ℂ)*u) := by
    rw [← L.deriv_weierstrassP]
    exact (L.analyticOnNhd_weierstrassP _ hx).differentiableAt.hasDerivAt
  have hlin : HasDerivAt (fun z : ℂ => z*u) u (x : ℂ) := by
    simpa using (hasDerivAt_id (x : ℂ)).mul_const u
  have hC : HasDerivAt (fun z : ℂ => (s : ℂ) * L.weierstrassP (z*u)) d (x : ℂ) := by
    simpa only [Function.comp_def, mul_assoc, d] using
      ((hP.comp (x : ℂ) hlin).const_mul (s : ℂ))
  have hR : HasDerivAt f d.re x := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, f] using
      hC.real_of_complex
  have heq : (fun y : ℝ => (f y : ℂ)) = fun y : ℝ => (s : ℂ) * L.weierstrassP ((y : ℂ)*u) := by
    funext y
    simp only [f, Complex.ofReal_mul, hreal]
  refine ⟨hR, ?_⟩
  have hh := hR.ofReal_comp
  rw [heq] at hh
  exact hh.deriv.symm.trans hC.comp_ofReal.deriv

private lemma axis_data (L : PeriodPair) (u : ℂ) (s l a b c : ℝ)
    (hs : s^2 = 1) (hu : u^2 = (s : ℂ))
    (hreal : ∀ x : ℝ, ((L.weierstrassP ((x : ℂ)*u)).re : ℂ) =
      L.weierstrassP ((x : ℂ)*u))
    (hoff : ∀ x ∈ Ioc 0 l, (x : ℂ)*u ∉ L.lattice)
    (hdouble : ∀ x ∈ Ioo 0 l, (x : ℂ)*u + (x : ℂ)*u ∉ L.lattice)
    (hcubic : ∀ z : ℂ, 4 * z ^ 3 - L.g₂ * z - L.g₃ =
      4 * (z - a) * (z - b) * (z - c)) :
    let f := fun y : ℝ => s * (L.weierstrassP ((y : ℂ)*u)).re
    Tendsto f (𝓝[>] 0) atTop ∧ ContinuousOn f (Ioc 0 l) ∧
      ContinuousOn (deriv f) (Ioo 0 l) ∧
      ∀ x ∈ Ioo 0 l, HasDerivAt f (deriv f x) x ∧ deriv f x ≠ 0 ∧
        deriv f x ^ 2 = 4 * (f x - s*a) * (f x - s*b) * (f x - s*c) := by
  intro f
  have hs₀ : s ≠ 0 := by intro h; simp [h] at hs
  have hsC : (s : ℂ)^2 = 1 := by exact_mod_cast hs
  have hu₀ : u ≠ 0 := by
    intro h
    apply hs₀
    exact_mod_cast (show (s : ℂ) = 0 by simpa [h] using hu.symm)
  let d := fun x : ℝ => ((s : ℂ) * L.derivWeierstrassP ((x : ℂ)*u) * u).re
  have hd (x : ℝ) (hx : x ∈ Ioc 0 l) := axis_deriv L u s hreal (hoff x hx)
  have hdf (x : ℝ) (hx : x ∈ Ioo 0 l) : deriv f x = d x :=
    (hd x (Ioo_subset_Ioc_self hx)).1.deriv
  refine ⟨axis_pole L u s hs₀ hu, fun x hx => (hd x hx).1.continuousAt.continuousWithinAt, ?_, ?_⟩
  · apply ContinuousOn.congr _ hdf
    intro x hx
    have hc : ContinuousAt (fun y : ℝ => (y : ℂ)*u) x := by fun_prop
    have hP := (L.analyticOnNhd_derivWeierstrassP _ (hoff x (Ioo_subset_Ioc_self hx))).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      ((continuousAt_const.mul (hP.comp (f := fun y : ℝ => (y : ℂ)*u) hc)).mul
        continuousAt_const)).continuousWithinAt
  · intro x hx
    obtain ⟨hD, hDC⟩ := hd x (Ioo_subset_Ioc_self hx)
    have hD₀ : L.derivWeierstrassP ((x : ℂ)*u) ≠ 0 := fun hp =>
      hdouble x hx (critical_half L (hoff x (Ioo_subset_Ioc_self hx)) hp)
    have hne : d x ≠ 0 := by
      intro he
      rw [show ((d x : ℝ) : ℂ) = 0 by exact_mod_cast he] at hDC
      exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast hs₀) hD₀) hu₀) hDC.symm
    refine ⟨by simpa only [hdf x hx] using hD, by simpa only [hdf x hx] using hne, ?_⟩
    rw [hdf x hx]
    apply Complex.ofReal_injective
    push_cast
    rw [show ((d x : ℝ) : ℂ) = _ from hDC]
    dsimp [f]
    push_cast
    rw [hreal x, mul_pow, mul_pow, hsC, hu, one_mul, mul_comm _ (s : ℂ),
      L.derivWeierstrassP_sq _ (hoff x (Ioo_subset_Ioc_self hx)), hcubic]
    linear_combination
      -(4 * (s : ℂ) * (L.weierstrassP ((x : ℂ)*u) - a) *
        (L.weierstrassP ((x : ℂ)*u) - b) * (L.weierstrassP ((x : ℂ)*u) - c)) *
        (hsC : (s : ℂ)^2 = 1)

private lemma pole_before {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) atTop)
    {y : ℝ} (hy : 0 < y) (r : ℝ) : ∃ x ∈ Ioo 0 y, r < f x := by
  have h₀ : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  have h₁ : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < y :=
    nhdsWithin_le_nhds (Iio_mem_nhds hy)
  obtain ⟨x, hx₀, hx₁, hx₂⟩ := (h₀.and (h₁.and (hf.eventually_gt_atTop r))).exists
  exact ⟨x, ⟨hx₀, hx₁⟩, hx₂⟩

private lemma branch_above {l : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Ioc 0 l))
    (hp : Tendsto f (𝓝[>] 0) atTop) {r : ℝ} (hroot : ∀ x ∈ Ioo 0 l, f x ≠ r) :
    ∀ y ∈ Ioc 0 l, r ≤ f y := by
  intro y hy
  by_contra! hbelow
  obtain ⟨x, hx, hbig⟩ := pole_before hp hy.1 r
  have hsub : Icc x y ⊆ Ioc 0 l := fun z hz => ⟨hx.1.trans_le hz.1, hz.2.trans hy.2⟩
  obtain ⟨z, hz, he⟩ := intermediate_value_Icc' hx.2.le (hf.mono hsub)
    ⟨hbelow.le, hbig.le⟩
  exact hroot z ⟨hx.1.trans_le hz.1, (lt_of_le_of_ne hz.2 (by rintro rfl; exact hbelow.ne he)).trans_le hy.2⟩ he

private lemma branch_neg {l : ℝ} {f : ℝ → ℝ} (hl : 0 < l)
    (hf : ContinuousOn f (Ioc 0 l)) (hp : Tendsto f (𝓝[>] 0) atTop)
    (hdc : ContinuousOn (deriv f) (Ioo 0 l))
    (hd : ∀ x ∈ Ioo 0 l, HasDerivAt f (deriv f x) x ∧ deriv f x ≠ 0) :
    ∀ x ∈ Ioo 0 l, deriv f x < 0 := by
  obtain ⟨x, hx, hbig⟩ := pole_before hp hl (f l)
  have hsub : Icc x l ⊆ Ioc 0 l := fun z hz => ⟨hx.1.trans_le hz.1, hz.2⟩
  obtain ⟨z, hz, hzs⟩ := exists_hasDerivAt_eq_slope f (deriv f) hx.2 (hf.mono hsub)
    (fun y hy => (hd y ⟨hx.1.trans hy.1, hy.2⟩).1)
  have hzI : z ∈ Ioo 0 l := ⟨hx.1.trans hz.1, hz.2⟩
  have hzneg : deriv f z < 0 := hzs ▸ div_neg_of_neg_of_pos (sub_neg.mpr hbig) (sub_pos.mpr hx.2)
  intro y hy
  by_contra! hnonneg
  obtain ⟨w, hw, he⟩ := isPreconnected_Ioo.intermediate_value hzI hy hdc
    (show (0 : ℝ) ∈ Icc (deriv f z) (deriv f y) from ⟨hzneg.le, hnonneg⟩)
  exact (hd w hw).2 he

private lemma roots_g₂ {L : PeriodPair} {a b c : ℝ} (hcb : c < b) (hba : b < a)
    (ha : L.weierstrassP (L.ω₁ / 2) = (a : ℂ))
    (hb : L.weierstrassP ((L.ω₁ + L.ω₂) / 2) = (b : ℂ))
    (hc : L.weierstrassP (L.ω₂ / 2) = (c : ℂ)) :
    3 * L.g₂ = 4 * (((a : ℂ) - c) ^ 2 - ((a : ℂ) - c) * ((b : ℂ) - c) + ((b : ℂ) - c) ^ 2) := by
  have root (x : ℂ) (hx : x ∉ L.lattice) (hx' : x + x ∈ L.lattice) :
      0 = 4 * L.weierstrassP x ^ 3 - L.g₂ * L.weierstrassP x - L.g₃ := by
    simpa [half_deriv_zero L x hx'] using L.derivWeierstrassP_sq x hx
  have ra := root _ L.ω₁_div_two_notMem_lattice (by
    convert L.ω₁_mem_lattice using 1
    ring)
  have rb := root _ (half_sum_off_lattice L) (by
    convert add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice using 1
    ring)
  have rc := root _ L.ω₂_div_two_notMem_lattice (by
    convert L.ω₂_mem_lattice using 1
    ring)
  rw [ha] at ra
  rw [hb] at rb
  rw [hc] at rc
  have hab : (a : ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hba.ne')
  have hac : (a : ℂ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hcb.trans hba).ne')
  have hbc : (b : ℂ) - c ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hcb.ne')
  have ab : 4 * ((a : ℂ)^2 + a*b + b^2) - L.g₂ = 0 := by
    apply (mul_eq_zero.mp (_ : ((a : ℂ) - b) * _ = 0)).resolve_left hab
    linear_combination rb - ra
  have ac : 4 * ((a : ℂ)^2 + a*c + c^2) - L.g₂ = 0 := by
    apply (mul_eq_zero.mp (_ : ((a : ℂ) - c) * _ = 0)).resolve_left hac
    linear_combination rc - ra
  have sum : (a : ℂ) + b + c = 0 := by
    apply (mul_eq_zero.mp (_ : ((b : ℂ) - c) * _ = 0)).resolve_left hbc
    linear_combination (ab - ac) / 4
  linear_combination -3*ab + 4*(2*(a : ℂ)+2*b-c)*sum

private lemma integrand_pos {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1) (x : ℝ) :
    0 < 1 - k ^ 2 * Real.sin x ^ 2 := by
  have hs : Real.sin x ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.cos x)]
  have hp := mul_le_mul_of_nonneg_left hs (sq_nonneg k)
  nlinarith [mul_pos (sub_pos.mpr hk') (show 0 < 1 + k by linarith)]

private lemma integrand_continuous {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1) :
    Continuous (fun x : ℝ => 1 / Real.sqrt (1 - k ^ 2 * Real.sin x ^ 2)) :=
  continuous_const.div (by fun_prop) (fun x => (Real.sqrt_pos.2 (integrand_pos hk hk' x)).ne')

private lemma branch_period {l a b c : ℝ} {f : ℝ → ℝ}
    (hl : 0 < l) (hcb : c < b) (hba : b < a) (ha : f l = a)
    (hf : ContinuousOn f (Ioc 0 l)) (hp : Tendsto f (𝓝[>] 0) atTop)
    (hdc : ContinuousOn (deriv f) (Ioo 0 l))
    (hd : ∀ x ∈ Ioo 0 l, HasDerivAt f (deriv f x) x ∧ deriv f x ≠ 0 ∧
      deriv f x ^ 2 = 4 * (f x - a) * (f x - b) * (f x - c)) :
    K (Real.sqrt ((b-c)/(a-c))) = l * Real.sqrt (a-c) := by
  let D := a - c
  let m := (b-c)/D
  have hD : 0 < D := sub_pos.mpr (hcb.trans hba)
  have hm : 0 < m := div_pos (sub_pos.mpr hcb) hD
  have hm₁ : m < 1 := (div_lt_one hD).mpr (by dsimp [D]; linarith)
  have hsq := Real.sq_sqrt hm.le
  have hk₁ : Real.sqrt m < 1 := by simpa using Real.sqrt_lt_sqrt hm.le hm₁
  have hno (x : ℝ) (hx : x ∈ Ioo 0 l) : f x ≠ a := by
    intro h
    have he := (hd x hx).2.2
    simp [h] at he
    exact (hd x hx).2.1 he
  have hge := branch_above hf hp hno
  have hgt (x : ℝ) (hx : x ∈ Ioo 0 l) : a < f x :=
    lt_of_le_of_ne (hge x (Ioo_subset_Ioc_self hx)) (Ne.symm (hno x hx))
  have hneg := branch_neg hl hf hp hdc (fun x hx => ⟨(hd x hx).1, (hd x hx).2.1⟩)
  let r := fun x : ℝ => D / (f x - c)
  let θ₀ := fun x : ℝ => Real.arcsin (Real.sqrt (r x))
  let θ := fun x : ℝ => if x = 0 then 0 else θ₀ x
  let F := fun y : ℝ => 1 / Real.sqrt (1 - (Real.sqrt m)^2 * Real.sin y ^ 2)
  let J := fun y : ℝ => ∫ z in 0..y, F z
  have hF : Continuous F := integrand_continuous (Real.sqrt_nonneg m) hk₁
  have hJ (y : ℝ) : HasDerivAt J (F y) y :=
    intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable _ _)
      hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt
  have hset : insert (0 : ℝ) (Ioc 0 l) = Icc 0 l := by
    ext x
    simp only [mem_insert_iff, mem_Ioc, mem_Icc]
    constructor
    · rintro (rfl | h)
      · exact ⟨le_rfl, hl.le⟩
      · exact ⟨h.1.le, h.2⟩
    · intro h
      rcases eq_or_lt_of_le h.1 with he | he
      · exact Or.inl he.symm
      · exact Or.inr ⟨he, h.2⟩
  have hθc : ContinuousOn θ (Icc 0 l) := by
    intro x hx
    by_cases h₀ : x = 0
    · subst x
      rw [← hset, continuousWithinAt_insert_self]
      have hlim : Tendsto r (𝓝[>] 0) (𝓝 0) := by
        simpa only [r, sub_eq_add_neg] using
          (tendsto_atTop_add_const_right _ (-c) hp).const_div_atTop D
      have hθlim : Tendsto θ₀ (𝓝[>] 0) (𝓝 0) := by
        simpa only [Real.sqrt_zero, Real.arcsin_zero, Function.comp_def] using
          (Real.continuous_arcsin.continuousAt (x := Real.sqrt (0 : ℝ))).tendsto.comp
            ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hlim)
      change Tendsto θ (𝓝[Ioc 0 l] 0) (𝓝 (θ 0))
      rw [show θ 0 = 0 by simp [θ]]
      refine (hθlim.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)).congr' ?_
      filter_upwards [self_mem_nhdsWithin (s := Ioc (0 : ℝ) l) (a := 0)] with y hy
      simp [θ, hy.1.ne']
    · rw [← hset, continuousWithinAt_insert]
      have hx' : x ∈ Ioc 0 l := ⟨lt_of_le_of_ne hx.1 (fun h => h₀ h.symm), hx.2⟩
      have hden : 0 < f x - c := sub_pos.mpr ((hcb.trans hba).trans_le (hge x hx'))
      have hr : ContinuousWithinAt r (Ioc 0 l) x :=
        continuousWithinAt_const.div ((hf x hx').sub continuousWithinAt_const) hden.ne'
      have hθ₀ : ContinuousWithinAt θ₀ (Ioc 0 l) x :=
        Real.continuous_arcsin.continuousAt.comp_continuousWithinAt
          (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt hr)
      exact hθ₀.congr (fun y hy => if_neg hy.1.ne') (if_neg h₀)
  have hθd (x : ℝ) (hx : x ∈ Ioo 0 l) :
      HasDerivAt θ (Real.sqrt D * Real.sqrt (1 - m * Real.sin (θ x)^2)) x := by
    let U := f x - c
    have hU : 0 < U := sub_pos.mpr ((hcb.trans hba).trans (hgt x hx))
    have hr : 0 < r x := div_pos hD hU
    have hr₁ : r x < 1 := (div_lt_one hU).mpr (by dsimp [D, U]; linarith [hgt x hx])
    let S := Real.sqrt (r x)
    let T := Real.sqrt (1 - S^2)
    let W := Real.sqrt (1 - m*S^2)
    have hS : 0 < S := Real.sqrt_pos.mpr hr
    have hS₁ : S < 1 := by simpa [S] using Real.sqrt_lt_sqrt hr.le hr₁
    have hS₂ : S^2 = r x := Real.sq_sqrt hr.le
    have hT₀ : 0 < 1 - S^2 := by rw [hS₂]; linarith
    have hT : 0 < T := Real.sqrt_pos.mpr hT₀
    have hθeq : θ x = Real.arcsin S := if_neg hx.1.ne'
    have hsin : Real.sin (θ x) = S := by
      rw [hθeq, Real.sin_arcsin (by linarith) hS₁.le]
    have hW₀ : 0 < 1 - m*S^2 := by
      rw [← hsin, ← hsq]
      exact integrand_pos (Real.sqrt_nonneg m) hk₁ _
    have hW : 0 < W := Real.sqrt_pos.mpr hW₀
    have hrD : HasDerivAt r (-(D * deriv f x)/U^2) x := by
      simpa only [zero_mul, zero_sub, sub_zero, U, r] using
        (hasDerivAt_const x D).fun_div ((hd x hx).1.sub_const c) hU.ne'
    have hsD := (Real.hasDerivAt_sqrt hr.ne').comp x hrD
    have htD := (Real.hasDerivAt_arcsin (show S ≠ -1 by linarith) hS₁.ne).comp x hsD
    have hθ₀D : HasDerivAt θ₀
        ((1/T) * ((1/(2*S)) * (-(D*deriv f x)/U^2))) x := htD
    have he : θ =ᶠ[𝓝 x] θ₀ := by
      filter_upwards [Ioi_mem_nhds hx.1] with y hy
      exact if_neg (ne_of_gt (show 0 < y from hy))
    have hder : (1/T) * ((1/(2*S)) * (-(D*deriv f x)/U^2)) = Real.sqrt D * W := by
      have hden : 0 < T*(2*S)*U^2 := by positivity
      have heq : (-(D*deriv f x))^2 = (Real.sqrt D * W * (T*(2*S)*U^2))^2 := by
        have hT₂ : T^2 = 1-S^2 := Real.sq_sqrt hT₀.le
        have hW₂ : W^2 = 1-m*S^2 := Real.sq_sqrt hW₀.le
        simp only [mul_pow, neg_sq, Real.sq_sqrt hD.le, hW₂, hT₂, hS₂, (hd x hx).2.2]
        simp only [r, m, D, U] at *
        field_simp [hD.ne', hU.ne']
        <;> ring
      have hnum := (sq_eq_sq_iff_abs_eq_abs _ _).mp heq
      rw [abs_of_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hD (hneg x hx))),
        abs_of_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr hD) hW) hden)] at hnum
      field_simp [hT.ne', hS.ne', hU.ne']
      convert hnum using 1 <;> ring
    rw [hsin, ← hder]
    exact hθ₀D.congr_of_eventuallyEq he
  have hJθ (x : ℝ) (hx : x ∈ Ioo 0 l) :
      HasDerivAt (J ∘ θ) (Real.sqrt D) x := by
    have hv : Real.sqrt (1 - m * Real.sin (θ x)^2) ≠ 0 := by
      rw [← hsq]
      exact (Real.sqrt_pos.mpr (integrand_pos (Real.sqrt_nonneg m) hk₁ _)).ne'
    have ht := (hJ (θ x)).comp x (hθd x hx)
    change HasDerivAt (J ∘ θ)
      ((1 / Real.sqrt (1 - (Real.sqrt m)^2 * Real.sin (θ x)^2)) *
        (Real.sqrt D * Real.sqrt (1 - m * Real.sin (θ x)^2))) x at ht
    rwa [hsq, one_div, mul_left_comm, inv_mul_cancel₀ hv, mul_one] at ht
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun y => (hJ y).continuousAt
  obtain ⟨x, hx, hsl⟩ := exists_hasDerivAt_eq_slope (J ∘ θ) (fun _ => Real.sqrt D) hl
    (hJc.comp_continuousOn hθc) hJθ
  have hθl : θ l = Real.pi / 2 := by
    simp [θ, hl.ne', θ₀, r, ha, D, div_self hD.ne']
  have hθzero : θ 0 = 0 := if_pos rfl
  simp only [Function.comp_apply, hθl, hθzero, J, intervalIntegral.integral_same, sub_zero] at hsl
  rw [eq_div_iff hl.ne'] at hsl
  simpa [K, F, mul_comm, m, D] using hsl.symm

private lemma branch_no_roots {l a b c : ℝ} {f : ℝ → ℝ}
    (hd : ∀ x ∈ Ioo 0 l, HasDerivAt f (deriv f x) x ∧ deriv f x ≠ 0 ∧
      deriv f x ^ 2 = 4 * (f x-a) * (f x-b) * (f x-c))
    {r : ℝ} (hr : r = a ∨ r = b ∨ r = c) (x : ℝ) (hx : x ∈ Ioo 0 l) :
    f x ≠ r := by
  intro he
  have h := (hd x hx).2.2
  rw [he] at h
  rcases hr with rfl | rfl | rfl <;>
    exact (hd x hx).2.1 (by simpa using h)

private lemma rect_periods (t : ℝ) (ht : 0 < t) :
    let L := rect t ht
    ∃ a b c : ℝ, c < b ∧ b < a ∧
      L.weierstrassP (L.ω₁ / 2) = (a : ℂ) ∧
      L.weierstrassP ((L.ω₁ + L.ω₂) / 2) = (b : ℂ) ∧
      L.weierstrassP (L.ω₂ / 2) = (c : ℂ) ∧
      2 * K (Real.sqrt ((b - c) / (a - c))) = Real.sqrt (a - c) ∧
      2 * K (Real.sqrt (1 - (b - c) / (a - c))) = t * Real.sqrt (a - c) := by
  intro L
  let x := L.ω₁ / 2
  let y := (L.ω₁ + L.ω₂) / 2
  let z := L.ω₂ / 2
  let a := (L.weierstrassP x).re
  let b := (L.weierstrassP y).re
  let c := (L.weierstrassP z).re
  have xR : x = ((1/2 : ℝ) : ℂ) := by norm_num [x, L, rect]
  have zI : z = ((t/2 : ℝ) : ℂ) * I := by
    dsimp [z, L, rect]
    push_cast
    ring
  have ha : L.weierstrassP x = (a : ℂ) := by
    dsimp [a]
    rw [xR]
    exact (rect_real t ht (1/2)).symm
  have hb : L.weierstrassP y = (b : ℂ) := (rect_diag t ht).symm
  have hc : L.weierstrassP z = (c : ℂ) := by
    dsimp [c]
    rw [zI]
    exact (rect_imag t ht (t/2)).symm
  have hxd := half_deriv_zero L x (by
    convert L.ω₁_mem_lattice using 1
    dsimp [x]
    ring)
  have hyd := half_deriv_zero L y (by
    convert add_mem L.ω₁_mem_lattice L.ω₂_mem_lattice using 1
    dsimp [y]
    ring)
  have hzd := half_deriv_zero L z (by
    convert L.ω₂_mem_lattice using 1
    dsimp [z]
    ring)
  have hxy : y - x = z := by dsimp [y, x, z]; ring
  have hzy : y - z = x := by dsimp [y, x, z]; ring
  have hxz : x - z ∉ L.lattice := by
    apply rect_off_re t ht <;> rw [xR, zI] <;> norm_num [Complex.mul_re]
  have hab : (a : ℂ) ≠ b := by
    intro h
    have hh := critical_val_unique L L.ω₁_div_two_notMem_lattice
      (half_sum_off_lattice L) hxd hyd (ha.trans (h.trans hb.symm))
    exact L.ω₂_div_two_notMem_lattice (by change z ∈ L.lattice; rwa [← hxy])
  have hac : (a : ℂ) ≠ c := by
    intro h
    exact hxz (critical_val_unique L L.ω₂_div_two_notMem_lattice
      L.ω₁_div_two_notMem_lattice hzd hxd (hc.trans (h.symm.trans ha.symm)))
  have hbc : (b : ℂ) ≠ c := by
    intro h
    have hh := critical_val_unique L L.ω₂_div_two_notMem_lattice
      (half_sum_off_lattice L) hzd hyd (hc.trans (h.symm.trans hb.symm))
    exact L.ω₁_div_two_notMem_lattice (by change x ∈ L.lattice; rwa [← hzy])
  have hP := half_cubic L hab hac hbc ha hb hc
  let f := fun w : ℝ => (L.weierstrassP (w : ℂ)).re
  let g := fun w : ℝ => -(L.weierstrassP ((w : ℂ)*I)).re
  have hfo (w : ℝ) (hw : w ∈ Ioc 0 (1/2 : ℝ)) : (w : ℂ)*1 ∉ L.lattice := by
    simpa only [mul_one] using axis_off_real t ht hw.1 (hw.2.trans_lt (by norm_num))
  have hfd (w : ℝ) (hw : w ∈ Ioo 0 (1/2 : ℝ)) :
      (w : ℂ)*1 + (w : ℂ)*1 ∉ L.lattice := by
    simpa using axis_off_real t ht (x := w+w) (by linarith [hw.1]) (by linarith [hw.2])
  have hgo (w : ℝ) (hw : w ∈ Ioc 0 (t/2)) : (w : ℂ)*I ∉ L.lattice :=
    axis_off_imag t ht hw.1 (hw.2.trans_lt (by linarith))
  have hgd (w : ℝ) (hw : w ∈ Ioo 0 (t/2)) :
      (w : ℂ)*I + (w : ℂ)*I ∉ L.lattice := by
    simpa [add_mul] using
      axis_off_imag t ht (x := w+w) (by linarith [hw.1]) (by linarith [hw.2])
  obtain ⟨hfp, hfc, hfdc, hfD⟩ :
      Tendsto f (𝓝[>] 0) atTop ∧ ContinuousOn f (Ioc 0 (1/2)) ∧
        ContinuousOn (deriv f) (Ioo 0 (1/2)) ∧
        ∀ w ∈ Ioo 0 (1/2), HasDerivAt f (deriv f w) w ∧ deriv f w ≠ 0 ∧
          deriv f w ^ 2 = 4 * (f w-a) * (f w-b) * (f w-c) := by
    simpa only [one_mul, mul_one, f] using
      axis_data L 1 1 (1/2) a b c (by norm_num) (by norm_num)
        (fun w => by simpa only [mul_one] using rect_real t ht w) hfo hfd hP
  obtain ⟨hgp, hgc, hgdc, hgD⟩ :
      Tendsto g (𝓝[>] 0) atTop ∧ ContinuousOn g (Ioc 0 (t/2)) ∧
        ContinuousOn (deriv g) (Ioo 0 (t/2)) ∧
        ∀ w ∈ Ioo 0 (t/2), HasDerivAt g (deriv g w) w ∧ deriv g w ≠ 0 ∧
          deriv g w ^ 2 = 4 * (g w-(-a)) * (g w-(-b)) * (g w-(-c)) := by
    simpa only [neg_one_mul, g] using
      axis_data L I (-1) (t/2) a b c (by norm_num) (by simp [pow_two, Complex.I_mul_I])
        (rect_imag t ht) hgo hgd hP
  have hfa : f (1/2) = a := by
    change (L.weierstrassP ((1/2 : ℝ) : ℂ)).re = (L.weierstrassP x).re
    rw [xR]
  have hgc' : g (t/2) = -c := by
    change -(L.weierstrassP (((t/2 : ℝ) : ℂ)*I)).re = -(L.weierstrassP z).re
    rw [zI]
  have hba : b < a := by
    have h := branch_above hfc hfp (branch_no_roots hfD (Or.inr (Or.inl rfl)))
      (1/2) ⟨by norm_num, le_rfl⟩
    rw [hfa] at h
    exact lt_of_le_of_ne h (by exact_mod_cast hab.symm)
  have hcb : c < b := by
    have h := branch_above hgc hgp (branch_no_roots hgD (Or.inr (Or.inl rfl)))
      (t/2) ⟨by positivity, le_rfl⟩
    rw [hgc'] at h
    have hne : c ≠ b := by exact_mod_cast hbc.symm
    exact lt_of_le_of_ne (by linarith) hne
  have h₁ := branch_period (by norm_num : (0 : ℝ) < 1/2) hcb hba hfa hfc hfp hfdc hfD
  have hgD' (w : ℝ) (hw : w ∈ Ioo 0 (t/2)) :
      HasDerivAt g (deriv g w) w ∧ deriv g w ≠ 0 ∧
        deriv g w ^ 2 = 4 * (g w-(-c)) * (g w-(-b)) * (g w-(-a)) := by
    obtain ⟨hD, hne, he⟩ := hgD w hw
    exact ⟨hD, hne, by rw [he]; ring⟩
  have h₂ := branch_period (half_pos ht) (neg_lt_neg hba) (neg_lt_neg hcb)
    hgc' hgc hgp hgdc hgD'
  have hD : a - c ≠ 0 := sub_ne_zero.mpr (hcb.trans hba).ne'
  have hh : -c - (-a) = a-c := by ring
  have hm : (-b-(-a))/(-c-(-a)) = 1-(b-c)/(a-c) := by
    rw [hh]
    field_simp
    ring
  rw [hm, hh] at h₂
  exact ⟨a,b,c,hcb,hba,ha,hb,hc,by linarith [h₁], by linarith [h₂]⟩

private lemma K_pos {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1) : 0 < K k := by
  unfold K
  have hp : 0 < Real.pi / 2 := by positivity
  refine intervalIntegral.integral_pos hp (integrand_continuous hk hk').continuousOn ?_ ?_
  · intro x _
    exact (one_div_pos.mpr (Real.sqrt_pos.2 (integrand_pos hk hk' x))).le
  · exact ⟨0, ⟨le_rfl, hp.le⟩, one_div_pos.mpr (Real.sqrt_pos.2 (integrand_pos hk hk' 0))⟩

private lemma K_strict {k l : ℝ} (hk : 0 ≤ k) (hkl : k < l) (hl : l < 1) :
    K k < K l := by
  have hl₀ : 0 ≤ l := hk.trans hkl.le
  have hk₁ := hkl.trans hl
  have hp : 0 < Real.pi / 2 := by positivity
  have hsq : k ^ 2 < l ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hkl) (show 0 < l + k by linarith)]
  unfold K
  refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hp
    (integrand_continuous hk hk₁).continuousOn (integrand_continuous hl₀ hl).continuousOn ?_ ?_
  · intro x _
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (integrand_pos hl₀ hl x))
      (Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hsq.le) (sq_nonneg (Real.sin x))]))
  · refine ⟨Real.pi / 2, ⟨hp.le, le_rfl⟩, ?_⟩
    apply one_div_lt_one_div_of_lt (Real.sqrt_pos.2 (integrand_pos hl₀ hl _))
    exact Real.sqrt_lt_sqrt (integrand_pos hl₀ hl _).le (by simpa using sub_lt_sub_left hsq 1)

private noncomputable def ratio (k : ℝ) : ℝ :=
  K (Real.sqrt (1 - k ^ 2)) / K k

private lemma comp_pos {k : ℝ} (hk : 0 < k) (hk' : k < 1) :
    0 < Real.sqrt (1 - k ^ 2) := by
  apply Real.sqrt_pos.2
  nlinarith [mul_pos (sub_pos.mpr hk') (show 0 < 1 + k by linarith)]

private lemma comp_lt_one {k : ℝ} (hk : 0 < k) : Real.sqrt (1 - k ^ 2) < 1 := by
  exact (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith [mul_pos hk hk])

private lemma ratio_pos {k : ℝ} (hk : 0 < k) (hk' : k < 1) : 0 < ratio k :=
  div_pos (K_pos (Real.sqrt_nonneg _) (comp_lt_one hk)) (K_pos hk.le hk')

private lemma ratio_strict : StrictAntiOn ratio (Ioo 0 1) := by
  intro k hk l hl hkl
  have hcomp : Real.sqrt (1 - l ^ 2) < Real.sqrt (1 - k ^ 2) := by
    apply Real.sqrt_lt_sqrt (Real.sqrt_pos.1 (comp_pos hl.1 hl.2)).le
    nlinarith [mul_pos (sub_pos.mpr hkl) (show 0 < l + k by linarith [hk.1])]
  have hnum := K_strict (Real.sqrt_nonneg _) hcomp (comp_lt_one hk.1)
  have hden := K_strict hk.1.le hkl hl.2
  unfold ratio
  exact (div_lt_div_of_pos_right hnum (K_pos hl.1.le hl.2)).trans_le
    (div_le_div_of_nonneg_left (K_pos (Real.sqrt_nonneg _) (comp_lt_one hk.1)).le
      (K_pos hk.1.le hk.2) hden.le)

private lemma rect_fourier (t : ℝ) (ht : 0 < t) :
    3 * (rect t ht).g₂ / (4 * (Real.pi : ℂ)^4) =
      (↑((1 : ℝ) + 240 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ)^3 *
        Real.exp (-Real.pi * t) ^ (2 * (n + 1)) /
        (1 - Real.exp (-Real.pi * t) ^ (2 * (n + 1)))) : ℂ) := by
  let z : UpperHalfPlane := ⟨(t : ℂ) * I, by simpa [Complex.mul_im] using ht⟩
  let L := rect t ht
  let e := ((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).trans L.latticeEquivProd.symm.toEquiv
  have hG : L.G 4 = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand 4 v z := by
    rw [PeriodPair.G, ← e.tsum_eq]
    refine tsum_congr fun v => ?_
    rw [EisensteinSeries.eisSummand, zpow_neg, zpow_ofNat]
    change ((↑(L.latticeEquivProd.symm (v 1, v 0)) : ℂ) ^ 4)⁻¹ = _
    rw [L.latticeEquiv_symm_apply]
    simp [L, rect, z, add_comm]
  have hq : cexp (2 * (Real.pi : ℂ) * I * (z : ℂ)) = (Real.exp (-Real.pi * t) : ℂ)^2 := by
    rw [Complex.ofReal_exp, ← Complex.exp_nat_mul]
    congr 1
    change 2 * (Real.pi : ℂ) * I * ((t : ℂ) * I) = (2 : ℂ) * ↑(-Real.pi * t)
    calc
      _ = 2 * (Real.pi : ℂ) * t * (I * I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; push_cast; ring
  have hnorm := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
  have hE := tsum_eisSummand_eq_tsum_sigma_mul_cexp_pow
    (k := 4) (by decide) (by decide) z
  norm_num [Nat.factorial] at hE
  rw [riemannZeta_four, ← tsum_pow_div_one_sub_eq_tsum_sigma hnorm, hq,
    tsum_pnat_eq_tsum_succ (f := fun n =>
      (n : ℂ)^3 * ((Real.exp (-Real.pi * t) : ℂ)^2)^n /
      (1 - ((Real.exp (-Real.pi * t) : ℂ)^2)^n))] at hE
  push_cast
  push_cast [← pow_mul] at hE
  change 3 * (60 * L.G 4) / (4 * (Real.pi : ℂ)^4) = _
  rw [hG, hE]
  norm_num [mul_pow, Complex.I_pow_four, ← pow_mul]
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

theorem solve (k : ℝ) (hk : 0 < k) (hk' : k < 1) :
    let q := nome k
    (2 * K k / Real.pi) ^ 4 * (1 - k ^ 2 + k ^ 4) =
      1 + 240 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 3 * q ^ (2 * (n + 1)) /
        (1 - q ^ (2 * (n + 1))) := by
  dsimp only
  let t := ratio k
  have ht : 0 < t := ratio_pos hk hk'
  obtain ⟨a, b, c, hcb, hba, ha, hb, hc, hK, hK'⟩ := rect_periods t ht
  let m := (b - c) / (a - c)
  have hD : 0 < a - c := sub_pos.mpr (hcb.trans hba)
  have hm : 0 < m := div_pos (sub_pos.mpr hcb) hD
  have hm' : m < 1 := (div_lt_one hD).mpr (by linarith)
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have hs' : Real.sqrt m < 1 := by simpa using Real.sqrt_lt_sqrt hm.le hm'
  have hsq : (Real.sqrt m)^2 = m := Real.sq_sqrt hm.le
  have hratio : ratio (Real.sqrt m) = ratio k := by
    change K (Real.sqrt (1 - (Real.sqrt m)^2)) / K (Real.sqrt m) = t
    rw [hsq, div_eq_iff (K_pos hs.le hs').ne']
    change 2 * K (Real.sqrt (1 - m)) = t * Real.sqrt (a - c) at hK'
    nlinarith [hK', congrArg (t * ·) hK]
  have hsk : Real.sqrt m = k := ratio_strict.injOn ⟨hs, hs'⟩ ⟨hk, hk'⟩ hratio
  rw [hsk] at hsq hK
  have hDsq : (2 * K k)^2 = a - c := by
    rw [hK, Real.sq_sqrt hD.le]
  have hdiff : b - c = k ^ 2 * (a - c) := by
    have h := (eq_div_iff hD.ne').mp hsq
    linarith
  have hF := rect_fourier t ht
  have hG := roots_g₂ hcb hba ha hb hc
  have hq : nome k = Real.exp (-Real.pi * t) := rfl
  rw [← hq] at hF
  apply Complex.ofReal_injective
  rw [← hF, hG]
  push_cast
  have hDsq' : (2 * (K k : ℂ))^2 = ((a - c : ℝ) : ℂ) := by exact_mod_cast hDsq
  have hdiff' : ((b : ℂ) - c) = (k : ℂ)^2 * ((a : ℂ) - c) := by exact_mod_cast hdiff
  push_cast at hDsq'
  rw [hdiff', ← hDsq']
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

end MO479019

theorem OMA.solution : type_of% @OMA.S_mo_479019.main := MO479019.solve
