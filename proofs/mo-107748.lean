import OMAStatements.S_mo_107748

/-
Crux:
∀ (k : Geometry) (n : ℕ) (p q : Point k n),
  HasDerivAt (fun s : ℝ => segmentPoint k p.val q.val (1 - s))
    (-radialDirection k p.val q.val) 0
-/

open OMA.S_mo_107748
open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

private noncomputable def chordSq {n : ℕ} (k : Geometry) (z : Ambient n) : ℝ :=
  match k with
  | .euclidean => 1
  | .hyperbolic => -lorentz z z
  | .spherical => ⟪z, z⟫

private theorem chordSq_point {k : Geometry} {n : ℕ} (q : Point k n) :
    chordSq k q.val = 1 := by
  cases k with
  | euclidean => rfl
  | hyperbolic =>
    have hq : lorentz q.val q.val = -1 := q.property.1
    simp [chordSq, hq]
  | spherical => exact q.property

private theorem segmentPoint_reverse {k : Geometry} {n : ℕ}
    (p q : Ambient n) (s : ℝ) :
    segmentPoint k p q (1 - s) =
      (Real.sqrt (chordSq k ((1 - s) • q + s • p)))⁻¹ • ((1 - s) • q + s • p) := by
  have h : 1 - (1 - s) = s := by ring
  cases k <;> simp [segmentPoint, h, add_comm, chordSq]

private theorem hasDerivAt_affineChord {n : ℕ} (p q : Ambient n) :
    HasDerivAt (fun s : ℝ => (1 - s) • q + s • p) (p - q) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  simpa [neg_smul, sub_eq_neg_add] using
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h).smul_const q).fun_add (h.smul_const p)

private theorem hasDerivAt_lorentz_self {n : ℕ} {z : ℝ → Ambient n}
    {v : Ambient n} {s : ℝ} (hz : HasDerivAt z v s) :
    HasDerivAt (fun t => lorentz (z t) (z t))
      (2 * lorentz (z s) v) s := by
  have hc : HasDerivAt (fun t => z t 0) (v 0) s :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).hasFDerivAt.comp_hasDerivAt s hz
  have h := (hz.inner ℝ hz).fun_sub (((hasDerivAt_const s (2 : ℝ)).fun_mul hc).fun_mul hc)
  refine h.congr_deriv ?_
  simp only [lorentz, real_inner_comm v (z s)]
  ring

private theorem hasDerivAt_normalized {n : ℕ} {z : ℝ → Ambient n}
    {b : ℝ → ℝ} {v : Ambient n} {d : ℝ} (hz : HasDerivAt z v 0)
    (hb : HasDerivAt b (2 * d) 0) (h₀ : b 0 = 1) :
    HasDerivAt (fun s => (Real.sqrt (b s))⁻¹ • z s) (v - d • z 0) 0 := by
  have hr : HasDerivAt (fun s => Real.sqrt (b s)) d 0 := by
    convert hb.sqrt (by simp [h₀]) using 1
    rw [h₀, Real.sqrt_one, mul_one, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hi : HasDerivAt (fun s => (Real.sqrt (b s))⁻¹) (-d) 0 := by
    simpa [h₀] using hr.fun_inv (by simp [h₀])
  simpa [h₀, sub_eq_add_neg, neg_smul] using hi.fun_smul hz

private theorem hasDerivAt_inwardChord {k : Geometry} {n : ℕ} (p q : Point k n) :
    HasDerivAt (fun s : ℝ => segmentPoint k p.val q.val (1 - s))
      (-radialDirection k p.val q.val) 0 := by
  let z : ℝ → Ambient n := fun s => (1 - s) • q.val + s • p.val
  have hz : HasDerivAt z (p.val - q.val) 0 := hasDerivAt_affineChord p.val q.val
  have hz₀ : z 0 = q.val := by simp [z]
  simp_rw [segmentPoint_reverse]
  change HasDerivAt (fun s => (Real.sqrt (chordSq k (z s)))⁻¹ • z s)
    (-radialDirection k p.val q.val) 0
  have hb₀ : chordSq k (z 0) = 1 := hz₀ ▸ chordSq_point q
  cases k with
  | euclidean =>
    simpa [chordSq, radialDirection, neg_sub] using hz
  | hyperbolic =>
    have hq : lorentz q.val q.val = -1 := q.property.1
    have hb : HasDerivAt (fun s => chordSq .hyperbolic (z s))
        (2 * (-lorentz p.val q.val - 1)) 0 := by
      refine (hasDerivAt_lorentz_self hz).fun_neg.congr_deriv ?_
      simp only [hz₀, lorentz, inner_sub_right, PiLp.sub_apply, real_inner_comm q.val p.val] at hq ⊢
      linarith
    refine (hasDerivAt_normalized hz hb hb₀).congr_deriv ?_
    rw [hz₀]
    simp only [radialDirection]
    module
  | spherical =>
    have hq : ⟪q.val, q.val⟫ = 1 := q.property
    have hb : HasDerivAt (fun s => chordSq .spherical (z s))
        (2 * (⟪p.val, q.val⟫ - 1)) 0 := by
      refine (hz.inner ℝ hz).congr_deriv ?_
      simp only [hz₀, inner_sub_left, inner_sub_right, real_inner_comm q.val p.val, hq]
      ring
    refine (hasDerivAt_normalized hz hb hb₀).congr_deriv ?_
    rw [hz₀]
    simp only [radialDirection]
    module

private theorem continuous_chordSq {n : ℕ} (k : Geometry) :
    Continuous (chordSq k : Ambient n → ℝ) := by
  cases k with
  | euclidean => exact continuous_const
  | hyperbolic =>
    have hc : Continuous (fun z : Ambient n => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (n + 1))).continuous
    exact ((continuous_id.inner continuous_id).sub ((continuous_const.mul hc).mul hc)).neg
  | spherical => exact continuous_id.inner continuous_id

private theorem eventually_continuousAt_chord_endpoint {k : Geometry} {n : ℕ}
    (p q : Point k n) :
    ∀ᶠ s : ℝ in 𝓝 0,
      ContinuousAt (fun x : Point k n => segmentPoint k p.val x.val (1 - s)) q := by
  have hz : Continuous (fun s : ℝ => (1 - s) • q.val + s • p.val) := by fun_prop
  have hb : ∀ᶠ s : ℝ in 𝓝 0, 0 < chordSq k ((1 - s) • q.val + s • p.val) :=
    ((continuous_chordSq k).comp hz).continuousAt.eventually_mem
      (Ioi_mem_nhds (show 0 < chordSq k ((1 - (0 : ℝ)) • q.val + (0 : ℝ) • p.val) by
        simp [chordSq_point]))
  filter_upwards [hb] with s hs
  have hx : Continuous (fun x : Point k n => (1 - s) • x.val + s • p.val) := by fun_prop
  simp_rw [segmentPoint_reverse]
  have hh := Real.continuous_sqrt.comp ((continuous_chordSq k).comp hx)
  exact (hh.continuousAt.inv₀ (Real.sqrt_pos.2 hs).ne').smul hx.continuousAt

private theorem tangent_radialDirection {k : Geometry} {n : ℕ} (p q : Point k n) :
    tangent k q.val (radialDirection k p.val q.val) := by
  cases k with
  | euclidean =>
    have hp : p.val 0 = 0 := p.property
    have hq : q.val 0 = 0 := q.property
    simp [tangent, radialDirection, PiLp.sub_apply, hp, hq]
  | hyperbolic =>
    have hq : lorentz q.val q.val = -1 := q.property.1
    have hsub (a : ℝ) :
        lorentz q.val (a • q.val - p.val) =
          a * lorentz q.val q.val - lorentz p.val q.val := by
      simp only [lorentz, inner_sub_right, real_inner_smul_right, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, real_inner_comm q.val p.val]
      ring
    simp only [tangent, radialDirection, hsub, hq]
    ring
  | spherical =>
    have hq : ⟪q.val, q.val⟫ = 1 := q.property
    simp only [tangent, radialDirection, inner_sub_right, real_inner_smul_right,
      hq, real_inner_comm q.val p.val, mul_one, sub_self]

private theorem metricInner_smul_swap {k : Geometry} {n : ℕ} (a : ℝ) (x y : Ambient n) :
    metricInner k (a • x) y = a * metricInner k y x := by
  cases k <;> simp only [metricInner, lorentz, real_inner_smul_left, real_inner_comm x y,
    PiLp.smul_apply, smul_eq_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_107748.main := by
  intro k n Ω p hΩ q hq r ν hr hν
  obtain ⟨_, _, _, _, hStar, _⟩ := hΩ
  obtain ⟨_, _, U, f, a, hU, hqU, hf, hfq, hLocal, ha, hNormal⟩ := hν
  obtain ⟨_, _, hr⟩ := hr
  let c := fun s : ℝ => segmentPoint k p.val q.val (1 - s)
  have hc : HasDerivAt c (-radialDirection k p.val q.val) 0 := hasDerivAt_inwardChord p q
  have hc₀ : c 0 = q.val := by simp [c, segmentPoint_reverse, chordSq_point]
  have heU : ∀ᶠ s : ℝ in 𝓝 0, c s ∈ U :=
    hc.continuousAt.eventually_mem (by rw [hc₀]; exact hU.mem_nhds hqU)
  have hf_nonpos {x : Ambient n} (hxU : x ∈ U)
      (hxΩ : x ∈ closure (Subtype.val '' Ω)) : f x ≤ 0 := by
    have hcx : x ∈ closure (U ∩ (Subtype.val '' Ω)) := hU.inter_closure ⟨hxU, hxΩ⟩
    have hfx := mem_closure_image (hf.continuousOn.continuousAt (hU.mem_nhds hxU)) hcx
    refine (closure_minimal ?_ isClosed_Iic) hfx
    rintro _ ⟨_, ⟨hyU, y, hyΩ, rfl⟩, rfl⟩
    exact ((hLocal y hyU).mp hyΩ).le
  have hMax : IsLocalMaxOn (fun s => f (c s)) (Icc (0 : ℝ) 1) 0 := by
    change ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] 0, f (c s) ≤ f (c 0)
    have hfilter : 𝓝[Icc (0 : ℝ) 1] 0 ≤ 𝓝 0 := nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, heU.filter_mono hfilter,
      (eventually_continuousAt_chord_endpoint p q).filter_mono hfilter]
      with s hs hsU hscont
    have ht : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have hsub : (fun x : Point k n => segmentPoint k p.val x.val (1 - s)) '' Ω ⊆
        Subtype.val '' Ω := by
      rintro _ ⟨y, hy, rfl⟩
      exact hStar y hy (1 - s) ht
    have hcs : c s ∈ closure (Subtype.val '' Ω) :=
      closure_mono hsub (mem_closure_image hscont (frontier_subset_closure hq))
    simpa only [hc₀, hfq] using hf_nonpos hsU hcs
  have hfd : DifferentiableAt ℝ f q.val :=
    (hf.differentiableOn (by simp) _ hqU).differentiableAt (hU.mem_nhds hqU)
  have hchain : HasDerivAt (fun s => f (c s))
      ((fderiv ℝ f q.val) (-radialDirection k p.val q.val)) 0 :=
    hfd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm
  have hcone : (1 : ℝ) ∈ posTangentConeAt (Icc (0 : ℝ) 1) (0 : ℝ) := by
    simpa using sub_mem_posTangentConeAt_of_segment_subset (x := (0 : ℝ)) (y := 1)
      (by rw [segment_eq_Icc zero_le_one])
  have hderiv := hMax.hasFDerivWithinAt_nonpos hchain.hasFDerivAt.hasFDerivWithinAt hcone
  have hnonneg : 0 ≤ (fderiv ℝ f q.val) (radialDirection k p.val q.val) := by
    simpa using hderiv
  rw [hNormal _ (tangent_radialDirection p q)] at hnonneg
  rw [hr, metricInner_smul_swap]
  exact mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (nonneg_of_mul_nonneg_right hnonneg ha)
