import OMAStatements.S_mo_225285

/- Crux. For every u, v, g, h : ℝ → ℝ and every z ∈ [45,55], assume
u and v are absolutely continuous on [0,100], with derivatives g and h
almost everywhere in (0,100), and g, g²v², and h²+(1-v)² are integrable
there. If u(0)=0, u(z)=500, u(100)=1000, and 0 ≤ v(x) ≤ 1 for every
x ∈ [0,100], then the sum of the integrals of g²v² and h²+(1-v)² over
(0,100) is at least 3/2. -/

open Set MeasureTheory Filter
open scoped Interval Topology ContDiff NNReal

namespace Mo225285

private abbrev J : Set ℝ := Ioo 0 100

private def damage (v h : ℝ → ℝ) (x : ℝ) : ℝ :=
  h x ^ 2 + (1 - v x) ^ 2

private def strain (v g : ℝ → ℝ) (x : ℝ) : ℝ :=
  g x ^ 2 * v x ^ 2

private theorem segment_subset {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 100) :
    Ioo a b ⊆ J := Ioo_subset_Ioo ha hb

private theorem ac_segment {f : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 100)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100) :
    AbsolutelyContinuousOnInterval f a b := by
  apply hf.mono
  simpa [uIcc_of_le hab, uIcc_of_le (by norm_num : (0 : ℝ) ≤ 100)] using
    (Icc_subset_Icc ha hb)

private theorem interval_to_set {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, f x) = ∫ x in Ioo a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]

private theorem ae_deriv_segment {f g : ℝ → ℝ} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 100)
    (h : ∀ᵐ x ∂volume.restrict J, HasDerivAt f (g x) x)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100) :
    (∫ x in a..b, g x) = f b - f a := by
  have h' := (ae_restrict_iff' measurableSet_Ioo).mp h
  have heq : (∫ x in a..b, g x) = ∫ x in a..b, deriv f x := by
    rw [interval_to_set hab, interval_to_set hab]
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [h'] with x hx hx'
    exact (hx (segment_subset ha hb hx')).deriv.symm
  exact heq.trans (ac_segment hf ha hab hb).integral_deriv_eq_sub

private theorem strain_nonneg (v g : ℝ → ℝ) (x : ℝ) : 0 ≤ strain v g x := by
  unfold strain
  positivity

private theorem damage_nonneg (v h : ℝ → ℝ) (x : ℝ) : 0 ≤ damage v h x := by
  unfold damage
  positivity

private theorem integral_segment_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f J) (hn : ∀ x, 0 ≤ f x) (ha : 0 ≤ a) (hb : b ≤ 100) :
    (∫ x in Ioo a b, f x) ≤ ∫ x in J, f x :=
  setIntegral_mono_set hf (Eventually.of_forall hn)
    (Eventually.of_forall fun _ hx => segment_subset ha hb hx)

private theorem strain_bound {u v g : ℝ → ℝ} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u 0 100)
    (hdu : ∀ᵐ x ∂volume.restrict J, HasDerivAt u (g x) x)
    (hg : IntegrableOn g J) (hs : IntegrableOn (strain v g) J)
    (hEs : (∫ x in J, strain v g x) < 3 / 2)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100)
    (hv : ∀ x ∈ Ioo a b, 1 / 20 ≤ v x) :
    |u b - u a| < 250 := by
  have sub : Ioo a b ⊆ J := segment_subset ha hb
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo a b) :=
    integrableOn_const (by simp) (by simp)
  have hi : IntegrableOn (fun x => 1 + 100 * strain v g x) (Ioo a b) :=
    hone.add ((hs.mono_set sub).const_mul 100)
  have hpoint (x : ℝ) (hx : x ∈ Ioo a b) : ‖g x‖ ≤ 1 + 100 * strain v g x := by
    have hv2 : (1 / 20 : ℝ) ^ 2 ≤ v x ^ 2 :=
      sq_le_sq₀ (by norm_num) (by linarith [hv x hx]) |>.2 (hv x hx)
    have hm := mul_le_mul_of_nonneg_left hv2 (sq_nonneg (g x))
    rw [Real.norm_eq_abs]
    have hsq : |g x| ^ 2 = g x ^ 2 := sq_abs _
    unfold strain
    nlinarith [sq_nonneg (|g x| - 2)]
  have hmono := setIntegral_mono_on (hg.mono_set sub).norm hi measurableSet_Ioo hpoint
  have hnorm := intervalIntegral.norm_integral_le_integral_norm
    (f := g) (μ := volume) hab
  rw [ae_deriv_segment hu hdu ha hab hb, interval_to_set hab, Real.norm_eq_abs] at hnorm
  change _ ≤ (∫ x in Ioo a b, 1 + 100 * strain v g x) at hmono
  rw [integral_add hone ((hs.mono_set sub).const_mul 100),
    setIntegral_const, integral_const_mul] at hmono
  simp only [measureReal_def, Real.volume_Ioo, smul_eq_mul, mul_one] at hmono
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hmono
  have hsub := integral_segment_le hs (strain_nonneg v g) ha hb
  linarith

private theorem has_high {v h : ℝ → ℝ} {a b : ℝ}
    (hi : IntegrableOn (damage v h) J)
    (hE : (∫ x in J, damage v h x) < 3 / 2)
    (ha : 0 ≤ a) (hb : b ≤ 100) (hlen : b - a = 20) :
    ∃ x ∈ Ioo a b, 7 / 10 ≤ v x := by
  by_contra! hall
  have hpoint (x : ℝ) (hx : x ∈ Ioo a b) : (9 / 100 : ℝ) ≤ damage v h x := by
    have hvx := hall x hx
    unfold damage
    nlinarith [sq_nonneg (h x), sq_nonneg (v x - 7 / 10)]
  have hc : IntegrableOn (fun _ : ℝ => (9 / 100 : ℝ)) (Ioo a b) :=
    integrableOn_const (by simp) (by simp)
  have hm := setIntegral_mono_on hc
    (hi.mono_set (segment_subset ha hb)) measurableSet_Ioo hpoint
  rw [setIntegral_const, measureReal_def, Real.volume_Ioo, hlen] at hm
  norm_num at hm
  have hsub := integral_segment_le hi (damage_nonneg v h) ha hb
  linarith

private theorem damage_segment {v h : ℝ → ℝ} {a b : ℝ}
    (hv : AbsolutelyContinuousOnInterval v 0 100)
    (hdv : ∀ᵐ x ∂volume.restrict J, HasDerivAt v (h x) x)
    (hi : IntegrableOn (damage v h) J)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 100) :
    |(1 - v b) ^ 2 - (1 - v a) ^ 2| ≤ ∫ x in Ioo a b, damage v h x := by
  let q := fun x => 2 * (1 - v x) * (-h x)
  have hac : AbsolutelyContinuousOnInterval (fun x => 1 - v x) 0 100 := by
    have hc : AbsolutelyContinuousOnInterval (fun _ => (1 : ℝ)) 0 100 := by
      apply ContDiffOn.absolutelyContinuousOnInterval
      fun_prop
    exact hc.fun_sub hv
  have hac₂ : AbsolutelyContinuousOnInterval (fun x => (1 - v x) ^ 2) 0 100 := by
    simpa only [pow_two] using hac.fun_mul hac
  have hdq : ∀ᵐ x ∂volume.restrict J, HasDerivAt (fun y => (1 - v y) ^ 2) (q x) x := by
    filter_upwards [hdv] with x hx
    have hx' : HasDerivAt (fun y => 1 - v y) (-h x) x := by
      simpa only [zero_sub] using (hasDerivAt_const x (1 : ℝ)).fun_sub hx
    simpa [q] using hx'.fun_pow 2
  have h := intervalIntegral.norm_integral_le_of_norm_le (f := q) (μ := volume)
    hab (Eventually.of_forall fun x _ => by
      dsimp [q, damage]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (h x - (1 - v x)), sq_nonneg (h x + (1 - v x))])
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab |>.2
      (hi.mono_set (segment_subset ha hb)))
  rwa [ae_deriv_segment hac₂ hdq ha hab hb, interval_to_set hab, Real.norm_eq_abs] at h

private theorem endpoint_cost {v : ℝ → ℝ} {a b : ℝ}
    (hb : v b ≤ 1) (hla : v a ≤ 1 / 20) (hhb : 7 / 10 ≤ v b) :
    (13 / 16 : ℝ) ≤ (1 - v a) ^ 2 - (1 - v b) ^ 2 := by
  have h₁ : (19 / 20 : ℝ) ^ 2 ≤ (1 - v a) ^ 2 :=
    sq_le_sq₀ (by norm_num) (by linarith) |>.2 (by linarith)
  have h₂ : (1 - v b) ^ 2 ≤ (3 / 10 : ℝ) ^ 2 :=
    sq_le_sq₀ (by linarith) (by norm_num) |>.2 (by linarith)
  linarith

private theorem energy_barrier {u v g h : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Icc 45 55)
    (hu : AbsolutelyContinuousOnInterval u 0 100)
    (hv : AbsolutelyContinuousOnInterval v 0 100)
    (hdu : ∀ᵐ x ∂volume.restrict J, HasDerivAt u (g x) x)
    (hdv : ∀ᵐ x ∂volume.restrict J, HasDerivAt v (h x) x)
    (hg : IntegrableOn g J) (hs : IntegrableOn (strain v g) J)
    (hd : IntegrableOn (damage v h) J)
    (hu₀ : u 0 = 0) (huz : u z = 500) (hu₁ : u 100 = 1000)
    (hvb : ∀ x ∈ Icc (0 : ℝ) 100, 0 ≤ v x ∧ v x ≤ 1) :
    (3 / 2 : ℝ) ≤ (∫ x in J, strain v g x) + ∫ x in J, damage v h x := by
  by_contra! hE
  have hEs : (∫ x in J, strain v g x) < 3 / 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (integral_nonneg (damage_nonneg v h))) hE
  have hEd : (∫ x in J, damage v h x) < 3 / 2 :=
    lt_of_le_of_lt (le_add_of_nonneg_left (integral_nonneg (strain_nonneg v g))) hE
  obtain ⟨l, hl, hvl⟩ := has_high hd hEd (a := 20) (b := 40) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨r, hr, hvr⟩ := has_high hd hEd (a := 60) (b := 80) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨p, hp, hvp⟩ : ∃ x ∈ Icc 0 z, v x ≤ 1 / 20 := by
    by_contra! h
    have hb := strain_bound hu hdu hg hs hEs (a := 0) (b := z) le_rfl
      (by linarith [hz.1]) (by linarith [hz.2])
      (fun x hx => (h x ⟨hx.1.le, hx.2.le⟩).le)
    norm_num [hu₀, huz] at hb
  obtain ⟨q, hq, hvq⟩ : ∃ x ∈ Icc z 100, v x ≤ 1 / 20 := by
    by_contra! h
    have hb := strain_bound hu hdu hg hs hEs (a := z) (b := 100)
      (by linarith [hz.1]) (by linarith [hz.2]) le_rfl
      (fun x hx => (h x ⟨hx.1.le, hx.2.le⟩).le)
    norm_num [hu₁, huz] at hb
  have hp' : p ∈ Icc (0 : ℝ) 100 := ⟨hp.1, by linarith [hp.2, hz.2]⟩
  have hq' : q ∈ Icc (0 : ℝ) 100 := ⟨by linarith [hq.1, hz.1], hq.2⟩
  have hl' : l ∈ Icc (0 : ℝ) 100 := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  have hr' : r ∈ Icc (0 : ℝ) 100 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have cross {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 100) (hb : b ∈ Icc (0 : ℝ) 100)
      (hab : a ≤ b) (hval : v a ≤ 1 / 20 ∧ 7 / 10 ≤ v b ∨
        7 / 10 ≤ v a ∧ v b ≤ 1 / 20) :
      (13 / 16 : ℝ) ≤ ∫ x in Ioo a b, damage v h x := by
    refine le_trans ?_ (damage_segment hv hdv hd ha.1 hab hb.2)
    rcases hval with ⟨hal, hbh⟩ | ⟨hah, hbl⟩
    · rw [abs_sub_comm]
      exact (endpoint_cost (hvb b hb).2 hal hbh).trans (le_abs_self _)
    · exact (endpoint_cost (hvb a ha).2 hbl hah).trans (le_abs_self _)
  have combine {a b c d : ℝ} (ha : 0 ≤ a) (hb : b ≤ 100) (hc : 0 ≤ c)
      (hd' : d ≤ 100) (hbc : b ≤ c)
      (h₁ : (13 / 16 : ℝ) ≤ ∫ x in Ioo a b, damage v h x)
      (h₂ : (13 / 16 : ℝ) ≤ ∫ x in Ioo c d, damage v h x) : False := by
    have s₁ : Ioo a b ⊆ J := segment_subset ha hb
    have s₂ : Ioo c d ⊆ J := segment_subset hc hd'
    have hdis : Disjoint (Ioo a b) (Ioo c d) :=
      disjoint_left.mpr fun _ hx₁ hx₂ => (not_lt_of_ge hbc) (hx₂.1.trans hx₁.2)
    have hm := setIntegral_mono_set hd (Eventually.of_forall (damage_nonneg v h))
      (Eventually.of_forall fun _ hx => union_subset s₁ s₂ hx)
    change (∫ x in Ioo a b ∪ Ioo c d, damage v h x) ≤ _ at hm
    rw [setIntegral_union hdis measurableSet_Ioo (hd.mono_set s₁) (hd.mono_set s₂)] at hm
    linarith
  by_cases hpl : p ≤ l
  · by_cases hrq : r ≤ q
    · exact combine hp'.1 hl'.2 hr'.1 hq'.2 (by linarith [hl.2, hr.1])
        (cross hp' hl' hpl (Or.inl ⟨hvp, hvl⟩)) (cross hr' hq' hrq (Or.inr ⟨hvr, hvq⟩))
    · have hlq : l ≤ q := by linarith [hl.2, hz.1, hq.1]
      exact combine hl'.1 hq'.2 hq'.1 hr'.2 le_rfl
        (cross hl' hq' hlq (Or.inr ⟨hvl, hvq⟩))
        (cross hq' hr' (le_of_lt (lt_of_not_ge hrq)) (Or.inl ⟨hvq, hvr⟩))
  · have hpr : p ≤ r := by linarith [hp.2, hz.2, hr.1]
    exact combine hl'.1 hp'.2 hp'.1 hr'.2 le_rfl
      (cross hl' hp' (le_of_lt (lt_of_not_ge hpl)) (Or.inr ⟨hvl, hvp⟩))
      (cross hp' hr' hpr (Or.inl ⟨hvp, hvr⟩))

/- Scalar weak derivatives and absolutely continuous representatives. -/

private noncomputable abbrev μJ : Measure ℝ := volume.restrict J

private abbrev RealTest (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ J

private def RealWeak (u g : ℝ → ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, RealTest φ →
    (∫ x in J, u x * deriv φ x) = -(∫ x in J, g x * φ x)

private theorem realTest_zero {φ : ℝ → ℝ} (hφ : RealTest φ) {x : ℝ} (hx : x ∉ J) :
    φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h))

private theorem integral_of_vanish {f : ℝ → ℝ} (hf : ∀ x ∉ J, f x = 0) :
    (∫ x, f x) = ∫ x in J, f x := by
  rw [← setIntegral_univ]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ _)
    (fun x hx => hf x hx.2)

private theorem interval_of_integrable {f : ℝ → ℝ} (hf : IntegrableOn f J) :
    IntervalIntegrable f volume 0 100 :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hf

private theorem mul_test_integrable {f p : ℝ → ℝ} (hf : IntegrableOn f J)
    (hp : Continuous p) : IntegrableOn (fun x => f x * p x) J :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
    ((interval_of_integrable hf).mul_continuousOn hp.continuousOn)

private theorem realWeak_of_ac {u g : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 100)
    (hd : ∀ᵐ x ∂μJ, HasDerivAt u (g x) x) : RealWeak u g := by
  intro φ hφ
  have hφac : AbsolutelyContinuousOnInterval φ 0 100 :=
    ContDiffOn.absolutelyContinuousOnInterval (hφ.1.of_le (by simp)).contDiffOn
  have h := hu.integral_mul_deriv_eq_deriv_mul hφac
  have ha : φ 0 = 0 := realTest_zero hφ (by simp [J])
  have hb : φ 100 = 0 := realTest_zero hφ (by simp [J])
  have he : (∫ x in J, deriv u x * φ x) = ∫ x in J, g x * φ x := by
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx.deriv]
  rw [interval_to_set (by norm_num : (0 : ℝ) ≤ 100),
    interval_to_set (by norm_num : (0 : ℝ) ≤ 100), ha, hb, he] at h
  simpa using h

private noncomputable def midpointBump : ContDiffBump (50 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def bump : ℝ → ℝ := midpointBump.normed volume

private theorem bump_test : RealTest bump := by
  refine ⟨midpointBump.contDiff_normed, midpointBump.hasCompactSupport_normed, ?_⟩
  rw [bump, midpointBump.tsupport_normed_eq]
  intro x hx
  change dist x 50 ≤ 1 at hx
  rw [Real.dist_eq, abs_le] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem bump_integral : (∫ x in J, bump x) = 1 := by
  rw [← integral_of_vanish (fun _ hx => realTest_zero bump_test hx)]
  exact midpointBump.integral_normed

private theorem test_primitive {η : ℝ → ℝ} (hη : RealTest η)
    (hηi : (∫ x, η x) = 0) : ∃ ψ : ℝ → ℝ, RealTest ψ ∧ deriv ψ = η := by
  let ψ := fun x : ℝ => ∫ t in (-1 : ℝ)..x, η t
  have hd (x : ℝ) : HasDerivAt ψ (η x) x :=
    intervalIntegral.integral_hasDerivAt_right (hη.1.continuous.intervalIntegrable _ _)
      hη.1.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hη.1.continuous.continuousAt
  have he : deriv ψ = η := funext fun x => (hd x).deriv
  have hψ : ContDiff ℝ ∞ ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, he ▸ hη.1⟩
  let K := tsupport η ∪ ({50} : Set ℝ)
  have hK : IsCompact K := hη.2.1.union isCompact_singleton
  have hK' : K ⊆ J := union_subset hη.2.2 (singleton_subset_iff.mpr (by norm_num [J]))
  have hKn : K.Nonempty := ⟨50, Or.inr rfl⟩
  obtain ⟨a, ha⟩ := hK.exists_isLeast hKn
  obtain ⟨b, hb⟩ := hK.exists_isGreatest hKn
  have ha' := (hK' ha.1).1
  have hb' := (hK' hb.1).2
  have hψs : tsupport ψ ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    by_contra! hnot
    have hzero : ψ x = 0 := by
      rcases lt_or_ge x a with hxa | hax
      · have heq : EqOn η (fun _ => 0) (uIcc (-1) x) := by
          intro y hy
          apply image_eq_zero_of_notMem_tsupport
          intro hys
          have hay : a ≤ y := ha.2 (Or.inl hys)
          have hym : y ≤ max (-1) x := hy.2
          exact (not_lt_of_ge (hay.trans hym)) (max_lt (by linarith) hxa)
        rw [show ψ x = ∫ t in (-1 : ℝ)..x, η t from rfl,
          intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
      · have hbx : b < x := lt_of_not_ge (fun hxb => hnot ⟨hax, hxb⟩)
        have hs : Function.support η ⊆ Ioc (-1) x := by
          intro y hy
          have hyK : y ∈ K := Or.inl (subset_tsupport η hy)
          exact ⟨by linarith [(hK' hyK).1], (hb.2 hyK).trans hbx.le⟩
        exact (intervalIntegral.integral_eq_integral_of_support_subset hs).trans hηi
    exact hx hzero
  exact ⟨ψ, ⟨hψ, isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hψs,
    hψs.trans (fun x hx => ⟨ha'.trans_le hx.1, hx.2.trans_lt hb'⟩)⟩, he⟩

private theorem const_of_realWeak_zero {f : ℝ → ℝ} (hf : IntegrableOn f J)
    (h : RealWeak f (fun _ => 0)) :
    ∃ c : ℝ, f =ᵐ[μJ] fun _ => c := by
  let c := ∫ x in J, f x * bump x
  refine ⟨c, ?_⟩
  have hi := hf.sub (integrableOn_const (C := c) (by simp) (by simp))
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
    (fun φ hφ hc hs => by
      let k := ∫ x in J, φ x
      let η := fun x => φ x - k * bump x
      have hφ' : RealTest φ := ⟨hφ, hc, hs⟩
      have hηs : tsupport η ⊆ tsupport φ ∪ tsupport bump :=
        (tsupport_sub _ _).trans (union_subset_union_right _
          (tsupport_smul_subset_right (fun _ => k) bump))
      have hη : RealTest η := by
        refine ⟨hφ.sub (contDiff_const.mul bump_test.1), ?_,
          hηs.trans (union_subset hs bump_test.2.2)⟩
        exact (hc.union bump_test.2.1).of_isClosed_subset (isClosed_tsupport _) hηs
      have hηi : (∫ x, η x) = 0 := by
        rw [integral_of_vanish (fun _ hx => realTest_zero hη hx)]
        change (∫ x in J, φ x - k * bump x) = 0
        rw [integral_sub (hφ.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          ((bump_test.1.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self).const_mul k),
          integral_const_mul, bump_integral, mul_one, sub_self]
      obtain ⟨ψ, hψ, hψd⟩ := test_primitive hη hηi
      have hηzero : (∫ x in J, f x * η x) = 0 := by
        simpa [hψd] using h ψ hψ
      have hfφ := mul_test_integrable hf hφ.continuous
      have hfb := mul_test_integrable hf bump_test.1.continuous
      have hsplit : (∫ x in J, f x * η x) =
          (∫ x in J, f x * φ x) - k * c := by
        simp only [η, mul_sub, mul_left_comm (f _) k]
        rw [integral_sub hfφ (hfb.const_mul k), integral_const_mul]
      rw [hsplit] at hηzero
      rw [integral_of_vanish (fun x hx => by simp [realTest_zero hφ' hx])]
      simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
      have hφi : IntegrableOn φ J := hφ.continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      change (∫ x in J, φ x * f x - φ x * c) = 0
      have hif : Integrable (fun x => f x * φ x) μJ := hfφ
      rw [integral_sub (by simpa only [mul_comm (φ _) (f _)] using hif)
        (hφi.mul_const c), integral_mul_const]
      simpa only [mul_comm (φ _) (f _)] using hηzero)
  exact ((ae_restrict_iff' measurableSet_Ioo).2 hz).mono fun x hx => sub_eq_zero.mp hx

private theorem ac_representative {f g : ℝ → ℝ} (hf : IntegrableOn f J)
    (hg : IntegrableOn g J) (hw : RealWeak f g) :
    ∃ u : ℝ → ℝ, AbsolutelyContinuousOnInterval u 0 100 ∧ f =ᵐ[μJ] u ∧
      ∀ᵐ x ∂μJ, HasDerivAt u (g x) x := by
  let P := fun x : ℝ => ∫ y in (0 : ℝ)..x, g y
  have hP := (interval_of_integrable hg).absolutelyContinuousOnInterval_intervalIntegral
    (c := 0) (by simp)
  have hPd : ∀ᵐ x ∂μJ, HasDerivAt P (g x) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(interval_of_integrable hg).ae_hasDerivAt_integral] with x hx hx'
    exact hx (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 100)] using
      (Ioo_subset_Icc_self hx')) 0 (by simp)
  have hPi : IntegrableOn P J := (hP.continuousOn.integrableOn_compact isCompact_uIcc).mono_set
    (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 100)] using
      (Ioo_subset_Icc_self : J ⊆ Icc 0 100))
  have hdiff : RealWeak (fun x => f x - P x) (fun _ => 0) := by
    intro φ hφ
    have hφd := hφ.1.continuous_deriv (by simp)
    simp only [sub_mul]
    rw [integral_sub (mul_test_integrable hf hφd) (mul_test_integrable hPi hφd),
      hw φ hφ, realWeak_of_ac hP hPd φ hφ]
    simp
  obtain ⟨c, hc⟩ := const_of_realWeak_zero (hf.sub hPi) hdiff
  have hca : AbsolutelyContinuousOnInterval (fun _ => c) 0 100 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    fun_prop
  refine ⟨fun x => P x + c, hP.fun_add hca, ?_, ?_⟩
  · filter_upwards [hc] with x hx
    exact sub_eq_iff_eq_add.mp hx |>.trans (add_comm _ _)
  · filter_upwards [hPd] with x hx
    exact hx.add_const c

open OMA.S_mo_225285

/- Transport between the scalar interval and the pinned Euclidean domain. -/

private noncomputable def coord : Ambient 1 ≃ₗᵢ[ℝ] ℝ :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm

private def D : Set (Ambient 1) := coord ⁻¹' J

private theorem D_open : IsOpen D :=
  isOpen_Ioo.preimage coord.continuous

private theorem D_bounded : Bornology.IsBounded D := by
  apply ((isCompact_Icc (α := ℝ) (a := 0) (b := 100)).image coord.symm.continuous).isBounded.subset
  intro x hx
  exact ⟨coord x, Ioo_subset_Icc_self hx, coord.symm_apply_apply x⟩

private theorem D_smooth : SmoothBoundary D := by
  intro x hx
  change x ∈ frontier (coord.toHomeomorph ⁻¹' J) at hx
  rw [← coord.toHomeomorph.preimage_frontier, J, frontier_Ioo (by norm_num)] at hx
  change coord x ∈ ({0, 100} : Set ℝ) at hx
  have hc := coord.toContinuousLinearEquiv.contDiff (n := ∞)
  have hdc (y : Ambient 1) :
      HasFDerivAt (fun z => coord z) coord.toContinuousLinearEquiv.toContinuousLinearMap y :=
    coord.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hn : coord.toContinuousLinearEquiv.toContinuousLinearMap ≠ 0 := by
    intro h
    have he := congrArg (fun A : Ambient 1 →L[ℝ] ℝ => A (coord.symm 1)) h
    simp at he
  rcases (show coord x = 0 ∨ coord x = 100 by simpa using hx) with h | h
  · refine ⟨coord ⁻¹' Iio 50, fun y => -coord y, isOpen_Iio.preimage coord.continuous,
      ?_, hc.neg.contDiffOn, by simp [h], ?_, ?_⟩
    · change coord x < 50
      norm_num [h]
    · change fderiv ℝ (-(fun y => coord y)) x ≠ 0
      rw [(hdc x).neg.fderiv, neg_ne_zero]
      exact hn
    · ext y
      change ((0 < coord y ∧ coord y < 100) ∧ coord y < 50) ↔
        -coord y < 0 ∧ coord y < 50
      exact ⟨fun hy => ⟨by linarith [hy.1.1], hy.2⟩,
        fun hy => ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, hy.2⟩⟩
  · refine ⟨coord ⁻¹' Ioi 50, fun y => coord y - 100, isOpen_Ioi.preimage coord.continuous,
      ?_, (hc.sub contDiff_const).contDiffOn, by simp [h], ?_, ?_⟩
    · change (50 : ℝ) < coord x
      norm_num [h]
    · rw [(hdc x).sub_const 100 |>.fderiv]
      exact hn
    · ext y
      change ((0 < coord y ∧ coord y < 100) ∧ 50 < coord y) ↔
        coord y - 100 < 0 ∧ 50 < coord y
      exact ⟨fun hy => ⟨by linarith [hy.1.2], hy.2⟩,
        fun hy => ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, hy.2⟩⟩

private noncomputable def coordM : Ambient 1 ≃ᵐ ℝ := coord.toHomeomorph.toMeasurableEquiv

private theorem coord_mp : MeasurePreserving coordM (domainMeasure D) μJ :=
  coord.measurePreserving.restrict_preimage measurableSet_Ioo

private theorem coord_inv_mp : MeasurePreserving coordM.symm μJ (domainMeasure D) :=
  MeasurePreserving.symm coordM coord_mp

private theorem pull_integral (f : Ambient 1 → ℝ) :
    (∫ x in J, f (coord.symm x)) = ∫ x in D, f x :=
  coord_inv_mp.integral_comp' f

private theorem pull_test {φ : Ambient 1 → ℝ} (hφ : IsTestFunction D φ) :
    RealTest (φ ∘ coord.symm) := by
  refine ⟨hφ.1.comp coord.symm.toContinuousLinearEquiv.contDiff,
    hφ.2.1.comp_homeomorph coord.symm.toHomeomorph, ?_⟩
  change tsupport (φ ∘ coord.symm.toHomeomorph) ⊆ J
  rw [tsupport_comp_eq_preimage]
  intro x hx
  simpa [D] using hφ.2.2 hx

private theorem push_test {φ : ℝ → ℝ} (hφ : RealTest φ) :
    IsTestFunction D (φ ∘ coord) := by
  refine ⟨hφ.1.comp coord.toContinuousLinearEquiv.contDiff,
    hφ.2.1.comp_homeomorph coord.toHomeomorph, ?_⟩
  change tsupport (φ ∘ coord.toHomeomorph) ⊆ D
  rw [tsupport_comp_eq_preimage]
  exact preimage_mono hφ.2.2

private theorem coord_inner (v d : Ambient 1) : inner ℝ v d = coord v * coord d := by
  rw [← coord.inner_map_map v d, Real.inner_apply]

private theorem push_deriv {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (x d : Ambient 1) :
    fderiv ℝ (φ ∘ coord) x d = deriv φ (coord x) * coord d := by
  have hd : HasDerivAt φ (deriv φ (coord x)) (coord x) :=
    (hφ (coord x)).hasDerivAt
  have hc := hd.hasFDerivAt.comp x
    (coord.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := x))
  rw [hc.fderiv]
  simp [mul_comm]

private theorem pull_deriv {φ : Ambient 1 → ℝ} (hφ : Differentiable ℝ φ)
    (x : ℝ) (d : Ambient 1) :
    fderiv ℝ φ (coord.symm x) d = deriv (φ ∘ coord.symm) x * coord d := by
  have hf : (φ ∘ coord.symm) ∘ coord = φ := by ext y; simp
  simpa only [hf, coord.apply_symm_apply] using
    push_deriv (hφ.comp coord.symm.differentiable) (coord.symm x) d

private theorem pull_gradient {φ : Ambient 1 → ℝ} (hφ : Differentiable ℝ φ) (x : ℝ) :
    coord (gradient φ (coord.symm x)) = deriv (φ ∘ coord.symm) x := by
  calc
    coord (gradient φ (coord.symm x)) =
        inner ℝ (gradient φ (coord.symm x)) (coord.symm 1) := by rw [coord_inner]; simp
    _ = fderiv ℝ φ (coord.symm x) (coord.symm 1) := by
      rw [← InnerProductSpace.toDual_apply_apply, gradient, LinearIsometryEquiv.apply_symm_apply]
    _ = deriv (φ ∘ coord.symm) x := by simpa using pull_deriv hφ x (coord.symm 1)

private theorem realWeak_congr {u₁ u₂ g₁ g₂ : ℝ → ℝ}
    (hu : u₁ =ᵐ[μJ] u₂) (hg : g₁ =ᵐ[μJ] g₂) (hw : RealWeak u₁ g₁) : RealWeak u₂ g₂ := by
  intro φ hφ
  calc
    (∫ x in J, u₂ x * deriv φ x) = ∫ x in J, u₁ x * deriv φ x :=
      integral_congr_ae (hu.symm.mono fun _ hx => congrArg (fun t => t * _) hx)
    _ = -(∫ x in J, g₁ x * φ x) := hw φ hφ
    _ = -(∫ x in J, g₂ x * φ x) :=
      congrArg Neg.neg (integral_congr_ae (hg.mono fun _ hx => congrArg (fun t => t * _) hx))

private theorem coord_weak (u : ScalarL2 D) (g : VectorL2 D) :
    IsWeakGradient u g ↔ RealWeak (u ∘ coord.symm) (fun x => coord (g (coord.symm x))) := by
  constructor
  · intro hw φ hφ
    have h := hw (φ ∘ coord) (push_test hφ) (coord.symm 1)
    rw [← pull_integral (fun y => u y * fderiv ℝ (φ ∘ coord) y (coord.symm 1)),
      ← pull_integral (fun y => inner ℝ (g y) (coord.symm 1) * (φ ∘ coord) y)] at h
    simp only [push_deriv (hφ.1.differentiable (by simp)), coord_inner,
      LinearIsometryEquiv.apply_symm_apply, mul_one] at h
    simpa [Function.comp_def] using h
  · intro hw φ hφ d
    have h := hw (φ ∘ coord.symm) (pull_test hφ)
    rw [← pull_integral (fun y => u y * fderiv ℝ φ y d),
      ← pull_integral (fun y => inner ℝ (g y) d * φ y)]
    simp only [pull_deriv (hφ.1.differentiable (by simp)), coord_inner]
    have hleft (x : ℝ) : u (coord.symm x) * (deriv (φ ∘ coord.symm) x * coord d) =
        (u (coord.symm x) * deriv (φ ∘ coord.symm) x) * coord d := by ring
    have hright (x : ℝ) : coord (g (coord.symm x)) * coord d * φ (coord.symm x) =
        (coord (g (coord.symm x)) * φ (coord.symm x)) * coord d := by ring
    simpa only [Function.comp_apply, hleft, hright, integral_mul_const, neg_mul] using
      congrArg (fun r : ℝ => r * coord d) h

private noncomputable def scalarPull : ScalarL2 D →L[ℝ] Lp ℝ 2 μJ :=
  (Lp.compMeasurePreservingₗᵢ ℝ coordM.symm coord_inv_mp).toContinuousLinearMap

private noncomputable def vectorPull : VectorL2 D →L[ℝ] Lp ℝ 2 μJ :=
  (coord.toContinuousLinearEquiv.toContinuousLinearMap.compLpL 2 μJ).comp
    (Lp.compMeasurePreservingₗᵢ ℝ coordM.symm coord_inv_mp).toContinuousLinearMap

private theorem scalarPull_ae (u : ScalarL2 D) : scalarPull u =ᵐ[μJ] u ∘ coord.symm :=
  Lp.coeFn_compMeasurePreserving u coord_inv_mp

private theorem vectorPull_ae (g : VectorL2 D) :
    vectorPull g =ᵐ[μJ] fun x => coord (g (coord.symm x)) := by
  let h := Lp.compMeasurePreserving coordM.symm coord_inv_mp g
  have h₁ : vectorPull g =ᵐ[μJ] fun x => coord (h x) :=
    coord.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL h
  have h₂ := Lp.coeFn_compMeasurePreserving g coord_inv_mp
  filter_upwards [h₁, h₂] with x hx₁ hx₂
  rw [hx₁, hx₂]
  rfl

private theorem raw_scalar_mem (u : ScalarL2 D) : MemLp (u ∘ coord.symm) 2 μJ :=
  (memLp_congr_ae (scalarPull_ae u)).mp (Lp.memLp (scalarPull u))

private theorem raw_vector_mem (g : VectorL2 D) :
    MemLp (fun x => coord (g (coord.symm x))) 2 μJ :=
  (memLp_congr_ae (vectorPull_ae g)).mp (Lp.memLp (vectorPull g))

private theorem continuousOn_mem {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 100)) :
    MemLp f 2 μJ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable measurableSet_Icc |>.mono_measure
    (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)) C
  exact (ae_restrict_mem measurableSet_Ioo).mono fun x hx => hC x (Ioo_subset_Icc_self hx)

private theorem ac_cont {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 100) :
    ContinuousOn f (Icc 0 100) := by
  simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 100)] using hf.continuousOn

private theorem realWeak_unique {f g₁ g₂ : ℝ → ℝ} (hf : IntegrableOn f J)
    (hg₁ : IntegrableOn g₁ J) (hg₂ : IntegrableOn g₂ J)
    (h₁ : RealWeak f g₁) (h₂ : RealWeak f g₂) : g₁ =ᵐ[μJ] g₂ := by
  obtain ⟨p, hp, hpf, hpd⟩ := ac_representative hf hg₁ h₁
  obtain ⟨q, hq, hqf, hqd⟩ := ac_representative hf hg₂ h₂
  have he : EqOn p q J :=
    Measure.eqOn_open_of_ae_eq (hpf.symm.trans hqf) isOpen_Ioo
      ((ac_cont hp).mono Ioo_subset_Icc_self) ((ac_cont hq).mono Ioo_subset_Icc_self)
  filter_upwards [hpd, hqd, ae_restrict_mem measurableSet_Ioo] with x hx₁ hx₂ hx
  have hnh : ∀ᶠ y in 𝓝 x, y ∈ J := isOpen_Ioo.mem_nhds hx
  have hloc : q =ᶠ[𝓝 x] p := hnh.mono fun y hy => (he hy).symm
  exact (hx₁.congr_of_eventuallyEq hloc).unique hx₂

private theorem h1Weak (u : H1 D) :
    RealWeak (u.val ∘ coord.symm) (fun x => coord (weakGradient u (coord.symm x))) :=
  (coord_weak _ _).mp (Classical.choose_spec u.property)

private theorem h1AC (u : H1 D) :
    ∃ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 100 ∧
      u.val ∘ coord.symm =ᵐ[μJ] f ∧
      ∀ᵐ x ∂μJ, HasDerivAt f (coord (weakGradient u (coord.symm x))) x :=
  ac_representative ((raw_scalar_mem u.val).integrable (by norm_num))
    ((raw_vector_mem (weakGradient u)).integrable (by norm_num)) (h1Weak u)

private theorem liftAC {f g : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 100)
    (hg : MemLp g 2 μJ) (hd : ∀ᵐ x ∂μJ, HasDerivAt f (g x) x) :
    ∃ u : H1 D, u.val ∘ coord.symm =ᵐ[μJ] f ∧
      (fun x => coord (weakGradient u (coord.symm x))) =ᵐ[μJ] g := by
  have hm := ((continuousOn_mem (ac_cont hf)).comp_measurePreserving coord_mp)
  have hmg := (coord.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hg)
    |>.comp_measurePreserving coord_mp
  let u₀ : ScalarL2 D := hm.toLp (f ∘ coord)
  let g₀ : VectorL2 D := hmg.toLp ((coord.symm ∘ g) ∘ coord)
  have hu₀ : u₀ ∘ coord.symm =ᵐ[μJ] f := by
    have h := coord_inv_mp.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hm)
    filter_upwards [h] with x hx
    change u₀ (coord.symm x) = f (coord (coord.symm x)) at hx
    simpa only [Function.comp_apply, coord.apply_symm_apply] using hx
  have hg₀ : (fun x => coord (g₀ (coord.symm x))) =ᵐ[μJ] g := by
    have h := coord_inv_mp.quasiMeasurePreserving.ae (MemLp.coeFn_toLp hmg)
    filter_upwards [h] with x hx
    change g₀ (coord.symm x) = coord.symm (g (coord (coord.symm x))) at hx
    simp [hx]
  have hw : IsWeakGradient u₀ g₀ :=
    (coord_weak _ _).mpr (realWeak_congr hu₀.symm hg₀.symm (realWeak_of_ac hf hd))
  let u : H1 D := ⟨u₀, g₀, hw⟩
  refine ⟨u, hu₀, ?_⟩
  exact realWeak_unique ((raw_scalar_mem u.val).integrable (by norm_num))
    ((raw_vector_mem (weakGradient u)).integrable (by norm_num)) (hg.integrable (by norm_num))
    (h1Weak u) (realWeak_congr hu₀.symm EventuallyEq.rfl (realWeak_of_ac hf hd))

/- The endpoint values are continuous linear functionals of the function and gradient pair. -/

private noncomputable def weighted {w : ℝ → ℝ} (hw : MemLp w 2 μJ) :
    Lp ℝ 2 μJ →L[ℝ] ℝ :=
  innerSL ℝ (hw.toLp w)

private theorem weighted_apply {w f : ℝ → ℝ} (hw : MemLp w 2 μJ)
    (p : Lp ℝ 2 μJ) (hf : p =ᵐ[μJ] f) :
    weighted hw p = ∫ x in J, f x * w x := by
  rw [weighted, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hw, hf] with x hx hx'
  rw [Real.inner_apply, hx, hx', mul_comm]

private theorem affine_mem (b : ℝ) : MemLp (fun x => x + (b - 100)) 2 μJ :=
  continuousOn_mem (by fun_prop)

private noncomputable def traceForm (b : ℝ) : ScalarL2 D × VectorL2 D →L[ℝ] ℝ :=
  (weighted (memLp_const 1)).comp
      (scalarPull.comp (ContinuousLinearMap.fst ℝ _ _)) +
    (weighted (affine_mem b)).comp (vectorPull.comp (ContinuousLinearMap.snd ℝ _ _))

private theorem traceForm_eval {u : ScalarL2 D} {g : VectorL2 D} {f k : ℝ → ℝ}
    (b : ℝ) (hf : AbsolutelyContinuousOnInterval f 0 100)
    (hu : u ∘ coord.symm =ᵐ[μJ] f)
    (hg : (fun x => coord (g (coord.symm x))) =ᵐ[μJ] k)
    (hd : ∀ᵐ x ∂μJ, HasDerivAt f (k x) x) :
    traceForm b (u, g) = b * f 100 - (b - 100) * f 0 := by
  let w := fun x : ℝ => x + (b - 100)
  have hwa : AbsolutelyContinuousOnInterval w 0 100 := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    dsimp [w]
    fun_prop
  have hwd (x : ℝ) : deriv w x = 1 := ((hasDerivAt_id x).add_const (b - 100)).deriv
  have h := hf.integral_mul_deriv_eq_deriv_mul hwa
  have he : (∫ x in J, deriv f x * w x) = ∫ x in J, k x * w x := by
    apply integral_congr_ae
    filter_upwards [hd] with x hx
    rw [hx.deriv]
  rw [interval_to_set (by norm_num : (0 : ℝ) ≤ 100),
    interval_to_set (by norm_num : (0 : ℝ) ≤ 100), he] at h
  have ha : w 100 = b := by dsimp [w]; ring
  have hb : w 0 = b - 100 := by simp [w]
  change weighted (memLp_const 1) (scalarPull u) + weighted (affine_mem b) (vectorPull g) = _
  rw [weighted_apply _ _ ((scalarPull_ae u).trans hu),
    weighted_apply _ _ ((vectorPull_ae g).trans hg)]
  simp only [hwd, ha, hb, mul_one] at h ⊢
  linarith only [h, mul_comm b (f 100), mul_comm (b - 100) (f 0)]

private theorem traceForm_test (b : ℝ) {p : ScalarL2 D × VectorL2 D} {φ : Ambient 1 → ℝ}
    (hφ : IsTestFunction D φ) (hp₁ : ⇑p.1 =ᵐ[domainMeasure D] φ)
    (hp₂ : ⇑p.2 =ᵐ[domainMeasure D] gradient φ) : traceForm b p = 0 := by
  have ht := pull_test hφ
  have hfa : AbsolutelyContinuousOnInterval (φ ∘ coord.symm) 0 100 :=
    ContDiffOn.absolutelyContinuousOnInterval (ht.1.of_le (by simp)).contDiffOn
  have hfd := ht.1.differentiable (by simp)
  have he₁ : p.1 ∘ coord.symm =ᵐ[μJ] φ ∘ coord.symm :=
    coord_inv_mp.quasiMeasurePreserving.ae hp₁
  have he₂ : (fun x => coord (p.2 (coord.symm x))) =ᵐ[μJ] deriv (φ ∘ coord.symm) := by
    filter_upwards [coord_inv_mp.quasiMeasurePreserving.ae hp₂] with x hx
    change p.2 (coord.symm x) = gradient φ (coord.symm x) at hx
    rw [hx, pull_gradient (hφ.1.differentiable (by simp))]
  have hda : ∀ᵐ x ∂μJ, HasDerivAt (φ ∘ coord.symm) (deriv (φ ∘ coord.symm) x) x :=
    Eventually.of_forall fun x => (hfd x).hasDerivAt
  have hzero : (φ ∘ coord.symm) 0 = 0 := realTest_zero ht (by simp [J])
  have hzero' : (φ ∘ coord.symm) 100 = 0 := realTest_zero ht (by simp [J])
  have h := traceForm_eval b hfa he₁ he₂ hda
  change traceForm b p = b * (φ ∘ coord.symm) 100 - (b - 100) * (φ ∘ coord.symm) 0 at h
  rw [hzero, hzero', mul_zero, mul_zero, sub_self] at h
  exact h

private theorem traceForm_eq (b : ℝ) {u v : H1 D} (h : SameTrace u v) :
    traceForm b (u.val, weakGradient u) = traceForm b (v.val, weakGradient v) := by
  have hclosed : IsClosed {p | traceForm b p = 0} :=
    isClosed_eq (traceForm b).continuous continuous_const
  have hs : {p : ScalarL2 D × VectorL2 D | ∃ φ : Ambient 1 → ℝ, IsTestFunction D φ ∧
      (⇑p.1 =ᵐ[domainMeasure D] φ) ∧ (⇑p.2 =ᵐ[domainMeasure D] gradient φ)} ⊆
      {p | traceForm b p = 0} := by
    rintro p ⟨φ, hφ, hp, hg⟩
    exact traceForm_test b hφ hp hg
  have hz : traceForm b ((u.val, weakGradient u) - (v.val, weakGradient v)) = 0 :=
    closure_minimal hs hclosed h
  rwa [map_sub, sub_eq_zero] at hz

private theorem traced_endpoints {u v : H1 D} {f k : ℝ → ℝ}
    (h : SameTrace u v)
    (hf : AbsolutelyContinuousOnInterval f 0 100)
    (hk : AbsolutelyContinuousOnInterval k 0 100)
    (hu : u.val ∘ coord.symm =ᵐ[μJ] f) (hv : v.val ∘ coord.symm =ᵐ[μJ] k)
    (huf : ∀ᵐ x ∂μJ, HasDerivAt f (coord (weakGradient u (coord.symm x))) x)
    (hvk : ∀ᵐ x ∂μJ, HasDerivAt k (coord (weakGradient v (coord.symm x))) x) :
    f 0 = k 0 ∧ f 100 = k 100 := by
  have he (b : ℝ) : b * f 100 - (b - 100) * f 0 = b * k 100 - (b - 100) * k 0 := by
    rw [← traceForm_eval b hf hu EventuallyEq.rfl huf,
      ← traceForm_eval b hk hv EventuallyEq.rfl hvk]
    exact traceForm_eq b h
  exact ⟨by linarith [he 0], by linarith [he 100]⟩

/- Smooth steps near opposite ends of the interval and their auxiliary ramps. -/

private noncomputable def leftStep (x : ℝ) : ℝ :=
  1000 * Real.smoothTransition (20 * (x - 1 / 40))

private noncomputable def rightStep (x : ℝ) : ℝ := 1000 - leftStep (100 - x)

private theorem leftStep_smooth : ContDiff ℝ ∞ leftStep :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem rightStep_smooth : ContDiff ℝ ∞ rightStep :=
  contDiff_const.sub (leftStep_smooth.comp (by fun_prop))

private theorem leftStep_zero {x : ℝ} (hx : x ≤ 1 / 40) : leftStep x = 0 := by
  rw [leftStep, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem leftStep_full {x : ℝ} (hx : 3 / 40 ≤ x) : leftStep x = 1000 := by
  rw [leftStep, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem rightStep_zero {x : ℝ} (hx : x ≤ 3997 / 40) : rightStep x = 0 := by
  simp [rightStep, leftStep_full (by linarith : 3 / 40 ≤ 100 - x)]

private theorem rightStep_full {x : ℝ} (hx : 3999 / 40 ≤ x) : rightStep x = 1000 := by
  simp [rightStep, leftStep_zero (by linarith : 100 - x ≤ 1 / 40)]

private theorem stepDiff_test : RealTest (fun x => rightStep x - leftStep x) := by
  have hs : tsupport (fun x => rightStep x - leftStep x) ⊆ Icc (1 / 40) (3999 / 40) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change rightStep x - leftStep x ≠ 0 at hx
    constructor
    · by_contra! hn
      exact hx (by rw [rightStep_zero (by linarith), leftStep_zero hn.le, sub_zero])
    · by_contra! hn
      exact hx (by rw [rightStep_full hn.le, leftStep_full (by linarith), sub_self])
  exact ⟨rightStep_smooth.sub leftStep_smooth,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Icc_subset_Ioo (by norm_num) (by norm_num))⟩

private theorem liftSmooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ u : H1 D, u.val ∘ coord.symm =ᵐ[μJ] f ∧
      (fun x => coord (weakGradient u (coord.symm x))) =ᵐ[μJ] deriv f :=
  liftAC (ContDiffOn.absolutelyContinuousOnInterval (hf.of_le (by simp)).contDiffOn)
    (continuousOn_mem (hf.continuous_deriv (by simp)).continuousOn)
    (Eventually.of_forall fun x => (hf.differentiable (by simp) x).hasDerivAt)

private theorem sameTrace_of_testDiff {u v : H1 D} {f k : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hk : ContDiff ℝ ∞ k) (ht : RealTest (fun x => f x - k x))
    (hu : u.val ∘ coord.symm =ᵐ[μJ] f) (hv : v.val ∘ coord.symm =ᵐ[μJ] k)
    (hu' : (fun x => coord (weakGradient u (coord.symm x))) =ᵐ[μJ] deriv f)
    (hv' : (fun x => coord (weakGradient v (coord.symm x))) =ᵐ[μJ] deriv k) :
    SameTrace u v := by
  let ψ := (fun x => f x - k x) ∘ coord
  have hψ := push_test ht
  apply subset_closure
  refine ⟨ψ, hψ, ?_, ?_⟩
  · have h₁ := coord_mp.quasiMeasurePreserving.ae hu
    have h₂ := coord_mp.quasiMeasurePreserving.ae hv
    filter_upwards [Lp.coeFn_sub u.val v.val, h₁, h₂] with x hx hx₁ hx₂
    change u.val (coord.symm (coord x)) = f (coord x) at hx₁
    change v.val (coord.symm (coord x)) = k (coord x) at hx₂
    simp only [coord.symm_apply_apply] at hx₁ hx₂
    change (u.val - v.val) x = f (coord x) - k (coord x)
    exact hx.trans (by change u.val x - v.val x = _; rw [hx₁, hx₂])
  · have h₁ := coord_mp.quasiMeasurePreserving.ae hu'
    have h₂ := coord_mp.quasiMeasurePreserving.ae hv'
    filter_upwards [Lp.coeFn_sub (weakGradient u) (weakGradient v), h₁, h₂] with x hx hx₁ hx₂
    change coord (weakGradient u (coord.symm (coord x))) = deriv f (coord x) at hx₁
    change coord (weakGradient v (coord.symm (coord x))) = deriv k (coord x) at hx₂
    simp only [coord.symm_apply_apply] at hx₁ hx₂
    change (weakGradient u - weakGradient v) x = gradient ψ x
    apply coord.injective
    rw [hx]
    change coord (weakGradient u x - weakGradient v x) = coord (gradient ψ x)
    rw [map_sub, hx₁, hx₂, ← deriv_sub (hf.differentiable (by simp) _) (hk.differentiable (by simp) _)]
    have hψeq : ψ ∘ coord.symm = f - k := by ext y; simp [ψ]
    have h := pull_gradient (φ := ψ) (hψ.1.differentiable (by simp)) (coord x)
    rw [coord.symm_apply_apply, hψeq] at h
    exact h.symm

private noncomputable def ramp (x : ℝ) : ℝ := max 0 (min 1 ((x - 1 / 10) / 2))

private noncomputable def rampRight (x : ℝ) : ℝ := ramp (100 - x)

private theorem ramp_range (x : ℝ) : 0 ≤ ramp x ∧ ramp x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem ramp_zero {x : ℝ} (hx : x ≤ 1 / 10) : ramp x = 0 := by
  unfold ramp
  rw [max_eq_left (min_le_right _ _ |>.trans (by linarith))]

private theorem ramp_one {x : ℝ} (hx : 21 / 10 ≤ x) : ramp x = 1 := by
  unfold ramp
  rw [min_eq_left (by linarith), max_eq_right (by norm_num)]

private theorem ramp_linear {x : ℝ} (hx : 1 / 10 < x) (hx' : x < 21 / 10) :
    ramp x = (x - 1 / 10) / 2 := by
  unfold ramp
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem ramp_lip : LipschitzWith (1 / 2) ramp := by
  have h : LipschitzWith (1 / 2) (fun x : ℝ => (x - 1 / 10) / 2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show (x - 1 / 10) / 2 - (y - 1 / 10) / 2 = (x - y) / 2 by ring,
      abs_div]
    norm_num
    exact le_of_eq (by ring)
  exact (h.const_min 1).const_max 0

private theorem rampRight_lip : LipschitzWith (1 / 2) rampRight := by
  have hr : LipschitzWith 1 (fun x : ℝ => 100 - x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, show 100 - x - (100 - y) = -(x - y) by ring, abs_neg]
    norm_num
  have h := ramp_lip.comp hr
  rw [mul_one] at h
  exact h

private theorem liftLipschitz {C : ℝ≥0} {f : ℝ → ℝ} (hf : LipschitzWith C f) :
    ∃ u : H1 D, u.val ∘ coord.symm =ᵐ[μJ] f ∧
      (fun x => coord (weakGradient u (coord.symm x))) =ᵐ[μJ] deriv f := by
  have hac : AbsolutelyContinuousOnInterval f 0 100 :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  have hd : MemLp (deriv f) 2 μJ :=
    MemLp.of_bound (measurable_deriv f).aestronglyMeasurable C
      (Eventually.of_forall fun _ => norm_deriv_le_of_lipschitz hf)
  have hdiff : ∀ᵐ x ∂μJ, HasDerivAt f (deriv f x) x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hac.ae_differentiableAt] with x hx hx'
    exact (hx (by simpa [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 100)] using
      Ioo_subset_Icc_self hx')).hasDerivAt
  exact liftAC hac hd hdiff

private theorem strain_left_zero (x : ℝ) : strain ramp (deriv leftStep) x = 0 := by
  by_cases hx : x ≤ 1 / 10
  · simp [strain, ramp_zero hx]
  · have hnh : ∀ᶠ y in 𝓝 x, 3 / 40 < y :=
      isOpen_Ioi.mem_nhds (show 3 / 40 < x by linarith [lt_of_not_ge hx])
    have he : leftStep =ᶠ[𝓝 x] (fun _ => 1000) :=
      hnh.mono fun _ hy => leftStep_full hy.le
    simp [strain, he.deriv_eq]

private theorem strain_right_zero (x : ℝ) : strain rampRight (deriv rightStep) x = 0 := by
  have h : deriv rightStep x = deriv leftStep (100 - x) := by
    change deriv (fun y => 1000 - leftStep (100 - y)) x = _
    rw [deriv_const_sub, deriv_comp_const_sub, neg_neg]
  simpa only [strain, rampRight, h] using strain_left_zero (100 - x)

private theorem ramp_deriv_zero {x : ℝ} (hx : x < 1 / 10) : deriv ramp x = 0 := by
  have hnh : ∀ᶠ y in 𝓝 x, y ∈ Iio (1 / 10 : ℝ) := isOpen_Iio.mem_nhds hx
  have he : ramp =ᶠ[𝓝 x] (fun _ => 0) := hnh.mono fun _ hy => ramp_zero hy.le
  simp [he.deriv_eq]

private theorem ramp_deriv_one {x : ℝ} (hx : 21 / 10 < x) : deriv ramp x = 0 := by
  have hnh : ∀ᶠ y in 𝓝 x, y ∈ Ioi (21 / 10 : ℝ) := isOpen_Ioi.mem_nhds hx
  have he : ramp =ᶠ[𝓝 x] (fun _ => 1) := hnh.mono fun _ hy => ramp_one hy.le
  simp [he.deriv_eq]

private theorem ramp_deriv_linear {x : ℝ} (hx : 1 / 10 < x) (hx' : x < 21 / 10) :
    deriv ramp x = 1 / 2 := by
  have hnh : ∀ᶠ y in 𝓝 x, y ∈ Ioo (1 / 10 : ℝ) (21 / 10) :=
    isOpen_Ioo.mem_nhds ⟨hx, hx'⟩
  have he : ramp =ᶠ[𝓝 x] (fun y => (y - 1 / 10) / 2) :=
    hnh.mono fun _ hy => ramp_linear hy.1 hy.2
  exact he.deriv_eq.trans (((hasDerivAt_id x).sub_const (1 / 10)).div_const 2).deriv

private theorem ramp_cost : (∫ x in J, damage ramp (deriv ramp) x) = 19 / 15 := by
  let d := damage ramp (deriv ramp)
  have hdmeas : AEStronglyMeasurable d μJ :=
    ((measurable_deriv ramp).pow_const 2 |>.add
      ((measurable_const.sub ramp_lip.continuous.measurable).pow_const 2)).aestronglyMeasurable
  have hd : IntegrableOn d J := by
    refine (integrable_const (2 : ℝ)).mono' hdmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (damage_nonneg _ _ _)]
    have h := norm_deriv_le_of_lipschitz (x₀ := x) ramp_lip
    have hv := ramp_range x
    have habs : |deriv ramp x| ≤ 1 / 2 := by exact_mod_cast h
    have hsq : deriv ramp x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq.mpr (by simpa using habs)
    have hvq : (1 - ramp x) ^ 2 ≤ 1 ^ 2 := by
      rw [sq_le_sq, abs_of_nonneg (by linarith [hv.2]), abs_one]
      linarith [hv.1]
    unfold damage
    linarith
  have hI := interval_of_integrable hd
  have hab : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hbc : (1 / 10 : ℝ) ≤ 21 / 10 := by norm_num
  have hcd : (21 / 10 : ℝ) ≤ 100 := by norm_num
  have hI₁ : IntervalIntegrable d volume 0 (1 / 10) :=
    hI.mono_set (by simp only [uIcc_of_le hab, uIcc_of_le
      (by norm_num : (0 : ℝ) ≤ 100)]; exact Icc_subset_Icc le_rfl (by norm_num))
  have hI₂ : IntervalIntegrable d volume (1 / 10) (21 / 10) :=
    hI.mono_set (by simp only [uIcc_of_le hbc, uIcc_of_le
      (by norm_num : (0 : ℝ) ≤ 100)]; exact Icc_subset_Icc (by norm_num) (by norm_num))
  have hI₃ : IntervalIntegrable d volume (21 / 10) 100 :=
    hI.mono_set (by simp only [uIcc_of_le hcd, uIcc_of_le
      (by norm_num : (0 : ℝ) ≤ 100)]; exact Icc_subset_Icc (by norm_num) le_rfl)
  have h₁ : (∫ x in (0 : ℝ)..(1 / 10), d x) = 1 / 10 := by
    have he : EqOn d (fun _ => 1) (Ioo 0 (1 / 10)) := by
      intro x hx
      simp [d, damage, ramp_zero hx.2.le, ramp_deriv_zero hx.2]
    rw [intervalIntegral.integral_congr_Ioo_of_le hab he]
    norm_num
  have h₂ : (∫ x in (1 / 10 : ℝ)..(21 / 10), d x) = 7 / 6 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hbc
      (g := fun x => (1 / 4 : ℝ) + (1 / 4) * ((21 / 10) - x) ^ 2) fun x hx => by
      change damage ramp (deriv ramp) x = _
      rw [damage, ramp_linear hx.1 hx.2, ramp_deriv_linear hx.1 hx.2]
      ring]
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (f := fun x : ℝ => x ^ 2) (21 / 10), integral_pow]
    norm_num
  have h₃ : (∫ x in (21 / 10 : ℝ)..100, d x) = 0 := by
    have he : EqOn d (fun _ => 0) (Ioo (21 / 10) 100) := by
      intro x hx
      simp [d, damage, ramp_one hx.1.le, ramp_deriv_one hx.1]
    rw [intervalIntegral.integral_congr_Ioo_of_le hcd he]
    simp
  change (∫ x in J, d x) = _
  rw [← interval_to_set (by norm_num : (0 : ℝ) ≤ 100),
    ← intervalIntegral.integral_add_adjacent_intervals (hI₁.trans hI₂) hI₃,
    ← intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂, h₁, h₂, h₃]
  norm_num

private theorem rampRight_cost : (∫ x in J, damage rampRight (deriv rampRight) x) = 19 / 15 := by
  have h (x : ℝ) : damage rampRight (deriv rampRight) x = damage ramp (deriv ramp) (100 - x) := by
    have hd : deriv rampRight x = -deriv ramp (100 - x) := deriv_comp_const_sub ramp 100 x
    simp [damage, rampRight, hd]
  simp only [h, ← interval_to_set (by norm_num : (0 : ℝ) ≤ 100)]
  rw [intervalIntegral.integral_comp_sub_left (f := damage ramp (deriv ramp)) 100]
  simpa only [sub_self, sub_zero, interval_to_set (by norm_num : (0 : ℝ) ≤ 100)] using ramp_cost

private noncomputable def energy (u v : H1 D) : ℝ :=
  (∫ x in D, ‖weakGradient u x‖ ^ 2 * (v.val x) ^ 2) +
  (∫ x in D, ‖weakGradient v x‖ ^ 2 + (1 - v.val x) ^ 2)

private def energySet (u : H1 D) : Set ℝ :=
  {r | ∃ v : H1 D, Admissible v ∧ r = energy u v}

private theorem energy_bdd (u : H1 D) : BddBelow (energySet u) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  unfold energy
  exact add_nonneg (integral_nonneg fun _ => by positivity) (integral_nonneg fun _ => by positivity)

private theorem coord_energy (u v : H1 D) {g h p : ℝ → ℝ}
    (hg : (fun x => coord (weakGradient u (coord.symm x))) =ᵐ[μJ] g)
    (hh : (fun x => coord (weakGradient v (coord.symm x))) =ᵐ[μJ] h)
    (hp : v.val ∘ coord.symm =ᵐ[μJ] p) :
    energy u v = (∫ x in J, strain p g x) + ∫ x in J, damage p h x := by
  unfold energy
  rw [← pull_integral (fun x => ‖weakGradient u x‖ ^ 2 * (v.val x) ^ 2),
    ← pull_integral (fun x => ‖weakGradient v x‖ ^ 2 + (1 - v.val x) ^ 2)]
  have he (y : Ambient 1) : ‖y‖ ^ 2 = coord y ^ 2 := by
    rw [← coord.norm_map, Real.norm_eq_abs, sq_abs]
  congr 1
  · apply integral_congr_ae
    filter_upwards [hg, hp] with x hx hy
    change coord (weakGradient u (coord.symm x)) = g x at hx
    change v.val (coord.symm x) = p x at hy
    rw [he, hx, hy, strain]
  · apply integral_congr_ae
    filter_upwards [hh, hp] with x hx hy
    change coord (weakGradient v (coord.symm x)) = h x at hx
    change v.val (coord.symm x) = p x at hy
    rw [he, hx, hy, damage]

private theorem admissible_lift {u : H1 D} {p : ℝ → ℝ}
    (hu : u.val ∘ coord.symm =ᵐ[μJ] p) (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    Admissible u := by
  filter_upwards [coord_mp.quasiMeasurePreserving.ae hu] with x hx
  change u.val (coord.symm (coord x)) = p (coord x) at hx
  rw [coord.symm_apply_apply] at hx
  rw [hx]
  exact hp _

private theorem admissible_rep {u : H1 D} {p : ℝ → ℝ}
    (hu : Admissible u) (hp : u.val ∘ coord.symm =ᵐ[μJ] p)
    (hc : ContinuousOn p (Icc 0 100)) : ∀ x ∈ Icc (0 : ℝ) 100, 0 ≤ p x ∧ p x ≤ 1 := by
  let q := fun x => max 0 (min 1 (p x))
  have hq : ContinuousOn q (Icc 0 100) := by
    dsimp [q]
    fun_prop
  have he : p =ᵐ[μJ] q := by
    filter_upwards [coord_inv_mp.quasiMeasurePreserving.ae hu, hp] with x hx hx'
    change u.val (coord.symm x) = p x at hx'
    change 0 ≤ u.val (coord.symm x) ∧ u.val (coord.symm x) ≤ 1 at hx
    rw [hx'] at hx
    simp [q, min_eq_right hx.2, max_eq_right hx.1]
  change p =ᵐ[volume.restrict (Ioo 0 100)] q at he
  rw [restrict_Ioo_eq_restrict_Icc] at he
  have heq := Measure.eqOn_Icc_of_ae_eq volume (by norm_num : (0 : ℝ) ≠ 100) he hc hq
  intro x hx
  rw [heq hx]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem barrier_F (u : H1 D) (hn : (energySet u).Nonempty)
    {f : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f 0 100)
    (hd : ∀ᵐ x ∂μJ, HasDerivAt f (coord (weakGradient u (coord.symm x))) x)
    (h0 : f 0 = 0) (h1 : f 100 = 1000)
    {z : ℝ} (hz : z ∈ Icc 45 55) (hmid : f z = 500) : (3 / 2 : ℝ) ≤ F u := by
  change (3 / 2 : ℝ) ≤ sInf (energySet u)
  apply le_csInf hn
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨p, hp, hp', hpd⟩ := h1AC v
  have hpr := admissible_rep hv hp' (ac_cont hp)
  let g := fun x => coord (weakGradient u (coord.symm x))
  let k := fun x => coord (weakGradient v (coord.symm x))
  have hg := raw_vector_mem (weakGradient u)
  have hk := raw_vector_mem (weakGradient v)
  have hm := continuousOn_mem (ac_cont hp)
  have hs : IntegrableOn (strain p g) J := by
    refine hg.integrable_sq.mono' ((hg.aestronglyMeasurable.pow 2).mul
      (hm.aestronglyMeasurable.pow 2)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hr := hpr x (Ioo_subset_Icc_self hx)
    have hpq : p x ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hr.1 (sub_nonneg.mpr hr.2)]
    rw [Real.norm_of_nonneg (strain_nonneg _ _ _)]
    exact mul_le_of_le_one_right (sq_nonneg _) hpq
  have he : IntegrableOn (damage p k) J :=
    hk.integrable_sq.add ((memLp_const 1).sub hm).integrable_sq
  rw [coord_energy u v (g := g) (h := k) EventuallyEq.rfl EventuallyEq.rfl hp']
  exact energy_barrier hz hf hp hd hpd (hg.integrable (by norm_num)) hs he h0 hmid h1 hpr

private abbrev midSet : Set ℝ := Ioo 45 55

private theorem mid_mem : MemLp (midSet.indicator (fun _ => (1 : ℝ))) 2 μJ :=
  (memLp_const 1).indicator measurableSet_Ioo

private noncomputable def observation : ScalarL2 D →L[ℝ] ℝ :=
  (weighted mid_mem).comp scalarPull

private theorem observation_eval {u : ScalarL2 D} {f : ℝ → ℝ}
    (hu : u ∘ coord.symm =ᵐ[μJ] f) :
    observation u = ∫ x in midSet, f x := by
  change weighted mid_mem (scalarPull u) = _
  rw [weighted_apply _ _ ((scalarPull_ae u).trans hu)]
  have h (x : ℝ) : f x * midSet.indicator (fun _ => (1 : ℝ)) x = midSet.indicator f x := by
    by_cases hx : x ∈ midSet <;> simp [hx]
  simp only [h, integral_indicator measurableSet_Ioo]
  rw [Measure.restrict_restrict_of_subset (segment_subset (by norm_num) (by norm_num))]

private theorem mid_const (c : ℝ) : (∫ _ in midSet, c) = 10 * c := by
  rw [setIntegral_const, measureReal_def, Real.volume_Ioo]
  norm_num [smul_eq_mul]

private theorem mean_half {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 100))
    (h : (∫ x in midSet, f x) = 5000) : ∃ z ∈ Icc (45 : ℝ) 55, f z = 500 := by
  have hf' := hf.mono (Icc_subset_Icc (by norm_num : (0 : ℝ) ≤ 45) (by norm_num : (55 : ℝ) ≤ 100))
  have hn : (Icc (45 : ℝ) 55).Nonempty := nonempty_Icc.mpr (by norm_num)
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn hn hf'
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn hn hf'
  have hi : IntegrableOn f midSet := hf'.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have ha' : f a ≤ 500 := by
    have H : (∫ _ in midSet, f a) ≤ ∫ x in midSet, f x :=
      integral_mono_ae (integrable_const _) hi
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => hmin (Ioo_subset_Icc_self hx))
    rw [mid_const, h] at H
    linarith
  have hb' : 500 ≤ f b := by
    have H : (∫ x in midSet, f x) ≤ ∫ _ in midSet, f b :=
      integral_mono_ae hi (integrable_const _)
        ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => hmax (Ioo_subset_Icc_self hx))
    rw [mid_const, h] at H
    linarith
  exact isPreconnected_Icc.intermediate_value ha hb hf' ⟨ha', hb'⟩

private theorem endpoint_cost_le {u v : H1 D} {f p : ℝ → ℝ}
    (hg : (fun x => coord (weakGradient u (coord.symm x))) =ᵐ[μJ] deriv f)
    (hh : (fun x => coord (weakGradient v (coord.symm x))) =ᵐ[μJ] deriv p)
    (hp : v.val ∘ coord.symm =ᵐ[μJ] p)
    (hr : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (hs : ∀ x, strain p (deriv f) x = 0)
    (hd : (∫ x in J, damage p (deriv p) x) = 19 / 15) : F u ≤ 19 / 15 := by
  change sInf (energySet u) ≤ 19 / 15
  apply csInf_le (energy_bdd u)
  refine ⟨v, admissible_lift hp hr, ?_⟩
  rw [coord_energy u v hg hh hp, hd]
  simp [hs]

end Mo225285

open Mo225285 OMA.S_mo_225285

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225285.main) := by
  intro H
  obtain ⟨ul, hul, huld⟩ := liftSmooth leftStep_smooth
  obtain ⟨ur, hur, hurd⟩ := liftSmooth rightStep_smooth
  obtain ⟨vl, hvl, hvld⟩ := liftLipschitz ramp_lip
  obtain ⟨vr, hvr, hvrd⟩ := liftLipschitz rampRight_lip
  have hlt : SameTrace ul ul :=
    sameTrace_of_testDiff leftStep_smooth leftStep_smooth (by
      simp only [sub_self]
      exact ⟨contDiff_const, by simp [HasCompactSupport], by simp⟩) hul hul huld huld
  have hrt : SameTrace ur ul :=
    sameTrace_of_testDiff rightStep_smooth leftStep_smooth stepDiff_test hur hul hurd huld
  obtain ⟨a, ha0, ha1, ht, hc, hF⟩ := H 1 D D_open D_bounded D_smooth ul ul ur hlt hrt
  have hlF := endpoint_cost_le huld hvld hvl ramp_range strain_left_zero ramp_cost
  have hrF := endpoint_cost_le hurd hvrd hvr (fun x => ramp_range (100 - x))
    strain_right_zero rampRight_cost
  let G := fun t : unitInterval => observation (a t).val
  have hG : Continuous G := observation.continuous.comp hc
  have hG0 : G 0 = 10000 := by
    change observation (a 0).val = _
    rw [ha0, observation_eval hul, setIntegral_congr_fun measurableSet_Ioo
      (g := fun _ => 1000) (fun x hx => leftStep_full (by linarith [hx.1])), mid_const]
    norm_num
  have hG1 : G 1 = 0 := by
    change observation (a 1).val = _
    rw [ha1, observation_eval hur, setIntegral_congr_fun measurableSet_Ioo
      (g := fun _ => 0) (fun x hx => rightStep_zero (by linarith [hx.2])), mid_const]
    norm_num
  have hgmid : (5000 : ℝ) ∈ Icc (G 1) (G 0) := by norm_num [hG0, hG1]
  obtain ⟨t, hGmid⟩ := intermediate_value_univ 1 0 hG hgmid
  have ht0 : t ≠ 0 := by intro he; rw [he, hG0] at hGmid; norm_num at hGmid
  have ht1 : t ≠ 1 := by intro he; rw [he, hG1] at hGmid; norm_num at hGmid
  have hti : (t : ℝ) ∈ Ioo 0 1 :=
    ⟨unitInterval.pos_iff_ne_zero.mpr ht0, unitInterval.lt_one_iff_ne_one.mpr ht1⟩
  obtain ⟨f, hf, hfa, hfd⟩ := h1AC (a t)
  have hlac : AbsolutelyContinuousOnInterval leftStep 0 100 :=
    ContDiffOn.absolutelyContinuousOnInterval (leftStep_smooth.of_le (by simp)).contDiffOn
  have hld : ∀ᵐ x ∂μJ, HasDerivAt leftStep (coord (weakGradient ul (coord.symm x))) x := by
    filter_upwards [huld] with x hx
    change coord (weakGradient ul (coord.symm x)) = deriv leftStep x at hx
    rw [hx]
    exact (leftStep_smooth.differentiable (by simp) x).hasDerivAt
  obtain ⟨hf0, hf1⟩ := traced_endpoints (ht t hti) hf hlac hfa hul hfd hld
  have hobs : (∫ x in midSet, f x) = 5000 := (observation_eval hfa).symm.trans hGmid
  obtain ⟨z, hz, hfz⟩ := mean_half (ac_cont hf) hobs
  have hn : (energySet (a t)).Nonempty := ⟨_, vl, admissible_lift hvl ramp_range, rfl⟩
  have hbar := barrier_F (a t) hn hf hfd (hf0.trans (leftStep_zero (by norm_num)))
    (hf1.trans (leftStep_full (by norm_num))) hz hfz
  have hub := (hF t hti).trans (max_le hlF hrF)
  linarith
