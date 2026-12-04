import OMAStatements.S_mo_448003

/-
Crux. For all real a, x, y, z, u, v, w, if a > 0, 3a² = 1,
x² + y² + z² = 1, and u² + v² + w² = 1, then
|xvw + yuw + zuv| ≤ a, with equality only if x² = y² = z² = a².
-/

open OMA.S_mo_448003
open scoped Matrix RealInnerProductSpace

namespace OMA.Mo448003

private theorem sharp_rayleigh {a x y z u v w : ℝ}
    (ha : 0 < a) (ha2 : 3 * a ^ 2 = 1)
    (hx : x ^ 2 + y ^ 2 + z ^ 2 = 1) (hu : u ^ 2 + v ^ 2 + w ^ 2 = 1) :
    let q := x * (v * w) + y * (u * w) + z * (u * v)
    |q| ≤ a ∧ (|q| = a → x ^ 2 = a ^ 2 ∧ y ^ 2 = a ^ 2 ∧ z ^ 2 = a ^ 2) := by
  let q := x * (v * w) + y * (u * w) + z * (u * v)
  let p := (v * w) ^ 2 + (u * w) ^ 2 + (u * v) ^ 2
  change |q| ≤ a ∧ (|q| = a → _)
  have hp : 2 * (1 - 3 * p) =
      (u ^ 2 - v ^ 2) ^ 2 + (u ^ 2 - w ^ 2) ^ 2 + (v ^ 2 - w ^ 2) ^ 2 := by
    rw [show (1 : ℝ) = (u ^ 2 + v ^ 2 + w ^ 2) ^ 2 by rw [hu]; norm_num]
    dsimp [p]
    ring
  have hres : (v * w - q * x) ^ 2 + (u * w - q * y) ^ 2 + (u * v - q * z) ^ 2 =
      p - q ^ 2 := by
    calc
      _ = p - 2 * q ^ 2 + q ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2) := by
        dsimp [p, q]
        ring
      _ = _ := by rw [hx]; ring
  have hqp : q ^ 2 ≤ p := by
    linarith only [hres, sq_nonneg (v * w - q * x), sq_nonneg (u * w - q * y),
      sq_nonneg (u * v - q * z)]
  have hpa : p ≤ a ^ 2 := by
    linarith only [hp, ha2, sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u ^ 2 - w ^ 2),
      sq_nonneg (v ^ 2 - w ^ 2)]
  have hbound : |q| ≤ a := (sq_le_sq₀ (abs_nonneg _) ha.le).mp (by rw [sq_abs]; exact hqp.trans hpa)
  refine ⟨hbound, fun heq => ?_⟩
  have hq : q ^ 2 = a ^ 2 := by rw [← sq_abs, heq]
  have hpa' : p = a ^ 2 := by linarith only [hqp, hpa, hq]
  have huv : (u ^ 2 - v ^ 2) ^ 2 = 0 := by
    linarith only [hp, hpa', ha2, sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u ^ 2 - w ^ 2),
      sq_nonneg (v ^ 2 - w ^ 2)]
  have huw : (u ^ 2 - w ^ 2) ^ 2 = 0 := by
    linarith only [hp, hpa', ha2, sq_nonneg (u ^ 2 - v ^ 2), sq_nonneg (u ^ 2 - w ^ 2),
      sq_nonneg (v ^ 2 - w ^ 2)]
  have hv' : u ^ 2 = v ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp huv)
  have hw' : u ^ 2 = w ^ 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp huw)
  have hua : u ^ 2 = a ^ 2 := by linarith only [hv', hw', hu, ha2]
  have hva : v ^ 2 = a ^ 2 := hv'.symm.trans hua
  have hwa : w ^ 2 = a ^ 2 := hw'.symm.trans hua
  have hcoord {b c d : ℝ} (hb : b ^ 2 = a ^ 2) (hc : c ^ 2 = a ^ 2)
      (hh : (b * c - q * d) ^ 2 = 0) : d ^ 2 = a ^ 2 := by
    have hh' : b * c = q * d := sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    have hs := congrArg (fun t : ℝ => t ^ 2) hh'.symm
    rw [mul_pow, hq, mul_pow, hb, hc] at hs
    exact mul_left_cancel₀ (pow_ne_zero _ ha.ne') hs
  refine ⟨hcoord hva hwa ?_, hcoord hua hwa ?_, hcoord hua hva ?_⟩ <;>
    linarith only [hres, hpa', hq, sq_nonneg (v * w - q * x),
      sq_nonneg (u * w - q * y), sq_nonneg (u * v - q * z)]


private abbrev V := EuclideanSpace ℝ (Fin 3)
private abbrev M := Matrix (Fin 3) (Fin 3) ℝ
private abbrev sphere : Set V := Metric.sphere 0 1

private theorem norm_sq (x : V) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]

private theorem unit_coords (x : V) (hx : x ∈ sphere) :
    x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  rw [← norm_sq, mem_sphere_zero_iff_norm.mp hx]
  norm_num

private theorem mem_sphere_of_coords (x : V)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) : x ∈ sphere := by
  apply mem_sphere_zero_iff_norm.mpr
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [norm_sq, hx, one_pow]

private def vec (x y z : ℝ) : V := WithLp.toLp 2 ![x, y, z]

private theorem vec_zero (x y z : ℝ) : vec x y z 0 = x := rfl
private theorem vec_one (x y z : ℝ) : vec x y z 1 = y := rfl
private theorem vec_two (x y z : ℝ) : vec x y z 2 = z := rfl

private def mat (d x y z : ℝ) : M := !![d, z, y; z, d, x; y, x, d]

private theorem mat_hermitian (d x y z : ℝ) : (mat d x y z).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private noncomputable abbrev asCLM : M ≃⋆ₐ[ℝ] (V →L[ℝ] V) := Matrix.toEuclideanCLM

private theorem spectralNorm_clm (A : M) : OMA.S_mo_448003.spectralNorm A = ‖asCLM A‖ := by
  have happ (u : V) : asCLM A u = WithLp.toLp 2 (A.mulVec (WithLp.ofLp u)) := by
    simpa only [WithLp.toLp_ofLp] using Matrix.toEuclideanCLM_toLp A (WithLp.ofLp u)
  calc
    OMA.S_mo_448003.spectralNorm A = sSup ((fun u : V => ‖asCLM A u‖) '' sphere) := by
      unfold OMA.S_mo_448003.spectralNorm
      apply congrArg (sSup : Set ℝ → ℝ)
      ext t
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, mem_sphere_zero_iff_norm.mpr hu, congrArg norm (happ u)⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, mem_sphere_zero_iff_norm.mp hu, congrArg norm (happ u)⟩
    _ = _ := (asCLM A).sSup_sphere_eq_norm

private noncomputable def quad (A : M) (u : V) : ℝ :=
  inner ℝ u (asCLM A u)

private theorem unit_rayleigh (A : M) {u : V} (hu : u ∈ sphere) :
    (asCLM A).rayleighQuotient u = quad A u := by
  change (asCLM A).reApplyInnerSelf u / ‖u‖ ^ 2 = quad A u
  rw [mem_sphere_zero_iff_norm.mp hu,
    one_pow, div_one, ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  exact real_inner_comm _ _

private theorem abs_quad_le_spectralNorm (A : M) {u : V} (hu : u ∈ sphere) :
    |quad A u| ≤ OMA.S_mo_448003.spectralNorm A := by
  rw [spectralNorm_clm, ← unit_rayleigh A hu]
  exact (asCLM A).rayleighQuotient_le_norm u

private theorem spectralNorm_attain_quad (A : M) (hA : A.IsHermitian) :
    ∃ u ∈ sphere, OMA.S_mo_448003.spectralNorm A = |quad A u| := by
  let T := asCLM A
  have hT : T.IsSymmetric := by
    change ((T : V →ₗ[ℝ] V)).IsSymmetric
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hc : Continuous fun u : V => |quad A u| := by
    unfold quad
    exact (continuous_id.inner T.continuous).abs
  obtain ⟨u, hu, hmax⟩ := (isCompact_sphere (0 : V) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) hc.continuousOn
  refine ⟨u, hu, le_antisymm ?_ (abs_quad_le_spectralNorm A hu)⟩
  rw [spectralNorm_clm, T.norm_eq_iSup_rayleighQuotient hT]
  apply ciSup_le
  intro v
  by_cases hv : v = 0
  · simp [hv]
  · have hv' : T.rayleighQuotient v ∈ T.rayleighQuotient '' ({0}ᶜ : Set V) :=
      ⟨v, by simpa using hv, rfl⟩
    rw [T.image_rayleigh_eq_image_rayleigh_sphere one_pos] at hv'
    obtain ⟨w, hw, heq⟩ := hv'
    rw [← heq, unit_rayleigh A hw]
    exact hmax hw

private theorem quad_mat (d x y z : ℝ) {u : V} (hu : u ∈ sphere) :
    quad (mat d x y z) u =
      2 * (x * (u 1 * u 2) + y * (u 0 * u 2) + z * (u 0 * u 1)) + d := by
  have hunit := unit_coords u hu
  unfold quad
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, mat, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination d * hunit

private noncomputable def a : ℝ := Real.sqrt (1 / 3)

private theorem a_pos : 0 < a := Real.sqrt_pos.2 (by norm_num)

private theorem a_sq : 3 * a ^ 2 = 1 := by
  unfold a
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private def pencil (ε : ℝ) (i : Fin 3) : M :=
  mat (ε * ![1, 2, 4] i) (![1, 0, 0] i) (![0, 1, 0] i) (![0, 0, 1] i)

private def shift (ε : ℝ) (x : V) : ℝ := ε * (x 0 + 2 * x 1 + 4 * x 2)

private theorem pencil_matrix (ε : ℝ) (x : V) :
    (∑ i, x i • pencil ε i) = mat (shift ε x) (x 0) (x 1) (x 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, pencil, mat, shift, Matrix.add_apply, Matrix.smul_apply] <;>
    ring

private noncomputable def value (ε : ℝ) (x : V) : ℝ :=
  ‖∑ i : Fin 3, x i • asCLM (pencil ε i)‖

private theorem value_spec (ε : ℝ) (x : V) :
    value ε x = OMA.S_mo_448003.spectralNorm (mat (shift ε x) (x 0) (x 1) (x 2)) := by
  rw [← pencil_matrix, spectralNorm_clm]
  simp only [value, map_sum, map_smul]

private theorem pencil_value (ε : ℝ) {x : V} (hx : x ∈ sphere) :
    pencilValue (pencil ε) x = value ε x := by
  rw [pencilValue, mem_sphere_zero_iff_norm.mp hx, div_one, value_spec, pencil_matrix]

private theorem coord_cont (i : Fin 3) : Continuous fun x : V => x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i

private theorem value_cont (ε : ℝ) : Continuous (value ε) := by
  apply Continuous.norm
  exact continuous_finsetSum _ fun i _ => (coord_cont i).smul continuous_const

private noncomputable def magnitudeError (x : V) : ℝ :=
  max (abs (|x 0| - a)) (max (abs (|x 1| - a)) (abs (|x 2| - a)))

private theorem magnitudeError_cont : Continuous magnitudeError := by
  exact (((coord_cont 0).abs.sub continuous_const).abs).max
    ((((coord_cont 1).abs.sub continuous_const).abs).max
      (((coord_cont 2).abs.sub continuous_const).abs))

private theorem base_lt {x : V} (hx : x ∈ sphere) (he : a / 10 ≤ magnitudeError x) :
    value 0 x < 2 * a := by
  obtain ⟨u, hu, hm⟩ := spectralNorm_attain_quad (mat 0 (x 0) (x 1) (x 2))
    (mat_hermitian _ _ _ _)
  have hval : value 0 x =
      2 * |x 0 * (u 1 * u 2) + x 1 * (u 0 * u 2) + x 2 * (u 0 * u 1)| := by
    rw [value_spec, show shift 0 x = 0 by simp [shift], hm, quad_mat _ _ _ _ hu,
      add_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hval]
  obtain ⟨hbound, heq⟩ := sharp_rayleigh a_pos a_sq (unit_coords x hx) (unit_coords u hu)
  refine mul_lt_mul_of_pos_left (lt_of_le_of_ne hbound ?_) (by norm_num)
  intro h
  obtain ⟨h0, h1, h2⟩ := heq h
  have hmag {v : ℝ} (hv : v ^ 2 = a ^ 2) : |v| = a :=
    (sq_eq_sq₀ (abs_nonneg _) a_pos.le).mp (by rw [sq_abs, hv])
  simp only [magnitudeError, hmag h0, hmag h1, hmag h2, sub_self, abs_zero, max_self] at he
  linarith only [a_pos, he]

-- Compactness turns the strict Rayleigh bound into a uniform gap on the cap boundaries.
private theorem uniform_gap :
    ∃ δ > 0, ∀ x ∈ sphere, a / 10 ≤ magnitudeError x → value 0 x ≤ 2 * a - δ := by
  let B : Set V := sphere ∩ {x | a / 10 ≤ magnitudeError x}
  have hB : IsCompact B :=
    (isCompact_sphere (0 : V) 1).inter_right (isClosed_le continuous_const magnitudeError_cont)
  by_cases hne : B.Nonempty
  · obtain ⟨x, hx, hmax⟩ := hB.exists_isMaxOn hne (value_cont 0).continuousOn
    have hlt : value 0 x < 2 * a := base_lt hx.1 hx.2
    refine ⟨2 * a - value 0 x, sub_pos.mpr hlt, fun y hy hy' => ?_⟩
    have h := hmax (show y ∈ B from ⟨hy, hy'⟩)
    change value 0 y ≤ value 0 x at h
    linarith only [h]
  · refine ⟨1, one_pos, fun x hx hx' => ?_⟩
    exact (hne ⟨x, hx, hx'⟩).elim

private def cross (x u : V) : ℝ :=
  x 0 * (u 1 * u 2) + x 1 * (u 0 * u 2) + x 2 * (u 0 * u 1)

private theorem attain_value (ε : ℝ) (x : V) :
    ∃ u ∈ sphere, value ε x = |2 * cross x u + shift ε x| := by
  rw [value_spec]
  obtain ⟨u, hu, heq⟩ := spectralNorm_attain_quad
    (mat (shift ε x) (x 0) (x 1) (x 2)) (mat_hermitian _ _ _ _)
  exact ⟨u, hu, by simpa only [quad_mat _ _ _ _ hu, cross] using heq⟩

private theorem abs_cross_le (ε : ℝ) (x : V) {u : V} (hu : u ∈ sphere) :
    |2 * cross x u + shift ε x| ≤ value ε x := by
  rw [value_spec]
  simpa only [quad_mat _ _ _ _ hu, cross] using
    abs_quad_le_spectralNorm (mat (shift ε x) (x 0) (x 1) (x 2)) hu

private theorem perturbation (ε : ℝ) (x : V) :
    value ε x ≤ value 0 x + |shift ε x| := by
  obtain ⟨u, hu, heq⟩ := attain_value ε x
  have h := abs_cross_le 0 x hu
  simp only [shift, zero_mul, add_zero] at h
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add h le_rfl)

private noncomputable def center (s t : ℝ) : V := vec (s * t * a) (s * a) (t * a)

private theorem center_unit {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    center s t ∈ sphere := by
  apply mem_sphere_of_coords
  simp only [center, vec_zero, vec_one, vec_two, mul_pow, hs, ht, one_mul]
  linarith only [a_sq]

private def weight (s t : ℝ) : ℝ := s * t + 2 * s + 4 * t

private def boxError (c x : V) : ℝ :=
  max (|x 0 - c 0|) (max (|x 1 - c 1|) (|x 2 - c 2|))

private theorem boxError_cont (c : V) : Continuous (boxError c) := by
  exact ((coord_cont 0).sub continuous_const).abs.max
    (((coord_cont 1).sub continuous_const).abs.max
      ((coord_cont 2).sub continuous_const).abs)

private theorem box_coords {s t : ℝ} {x : V} (h : boxError (center s t) x ≤ a / 10) :
    |x 0 - s * t * a| ≤ a / 10 ∧ |x 1 - s * a| ≤ a / 10 ∧ |x 2 - t * a| ≤ a / 10 := by
  simpa only [boxError, max_le_iff, center, vec_zero, vec_one, vec_two] using h

private theorem abs_sign {s : ℝ} (hs : s ^ 2 = 1) : |s| = 1 :=
  (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs, hs, one_pow])

private theorem signed_error {i x : ℝ} (hi : i ^ 2 = 1) :
    |i * x - a| = |x - i * a| := by
  have he : i * x - a = i * (x - i * a) := by linear_combination a * hi
  rw [he, abs_mul, abs_sign hi, one_mul]

private theorem magnitude_eq_box {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    {x : V} (hx : boxError (center s t) x ≤ a / 10) :
    magnitudeError x = boxError (center s t) x := by
  obtain ⟨h0, h1, h2⟩ := box_coords hx
  have hst : (s * t) ^ 2 = 1 := by rw [mul_pow, hs, ht, one_mul]
  have h {i v : ℝ} (hi : i ^ 2 = 1) (hv : |v - i * a| ≤ a / 10) :
      abs (|v| - a) = |v - i * a| := by
    rw [← signed_error hi] at hv
    have hp : 0 ≤ i * v := by linarith only [(abs_le.mp hv).1, a_pos]
    have hg : |v| = i * v := by rw [← abs_of_nonneg hp, abs_mul, abs_sign hi, one_mul]
    rw [hg, signed_error hi]
  simp only [magnitudeError, boxError, center, vec_zero, vec_one, vec_two, h hst h0, h hs h1, h ht h2]

private theorem shift_error {ε s t : ℝ} (hε : 0 ≤ ε) {x : V}
    (hx : boxError (center s t) x ≤ a / 10) :
    |shift ε x - (ε * a) * weight s t| ≤ (7 / 10) * (ε * a) := by
  obtain ⟨h0, h1, h2⟩ := box_coords hx
  have he : shift ε x - (ε * a) * weight s t =
      ε * ((x 0 - s * t * a) + 2 * (x 1 - s * a) + 4 * (x 2 - t * a)) := by
    unfold shift weight
    ring
  have hb : |(x 0 - s * t * a) + 2 * (x 1 - s * a) + 4 * (x 2 - t * a)| ≤ 7 * (a / 10) := by
    obtain ⟨h0l, h0u⟩ := abs_le.mp h0
    obtain ⟨h1l, h1u⟩ := abs_le.mp h1
    obtain ⟨h2l, h2u⟩ := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith only [h0l, h1l, h2l], by linarith only [h0u, h1u, h2u]⟩
  rw [he, abs_mul, abs_of_nonneg hε]
  calc
    _ ≤ ε * (7 * (a / 10)) := mul_le_mul_of_nonneg_left hb hε
    _ = _ := by ring

private theorem weight_bound {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    |weight s t| ≤ 7 := by
  unfold weight
  calc
    _ ≤ |s * t + 2 * s| + |4 * t| := abs_add_le _ _
    _ ≤ (|s * t| + |2 * s|) + |4 * t| := add_le_add (abs_add_le _ _) le_rfl
    _ = _ := by norm_num [abs_mul, abs_sign hs, abs_sign ht]

private theorem shift_bound {ε s t : ℝ} (hε : 0 ≤ ε) (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    {x : V} (hx : boxError (center s t) x ≤ a / 10) :
    |shift ε x| ≤ 8 * (ε * a) := by
  have hp : 0 ≤ ε * a := mul_nonneg hε a_pos.le
  have he := shift_error hε hx
  have hw := mul_le_mul_of_nonneg_left (weight_bound hs ht) hp
  have hc := abs_add_le (shift ε x - (ε * a) * weight s t) ((ε * a) * weight s t)
  rw [sub_add_cancel, abs_mul (ε * a), abs_of_nonneg hp] at hc
  linarith only [hc, he, hw, hp]

private theorem center_lower (ε : ℝ) {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    2 * a + (ε * a) * weight s t ≤ value ε (center s t) := by
  let u := vec a (t * a) (s * a)
  have hu : u ∈ sphere := by
    apply mem_sphere_of_coords
    simp only [u, vec_zero, vec_one, vec_two, mul_pow, hs, ht, one_mul]
    linarith only [a_sq]
  have hcross : cross (center s t) u = a := by
    simp only [cross, center, u, vec_zero, vec_one, vec_two]
    calc
      _ = (s ^ 2 * t ^ 2 + s ^ 2 + t ^ 2) * a ^ 3 := by ring
      _ = a := by
        rw [hs, ht]
        linear_combination a * a_sq
  have hshift : shift ε (center s t) = (ε * a) * weight s t := by
    simp only [shift, center, vec_zero, vec_one, vec_two, weight]
    ring
  have h := abs_cross_le ε (center s t) hu
  rw [hcross, hshift] at h
  exact (le_abs_self _).trans h

private theorem lower_cross_scalar {x y z u v w : ℝ}
    (hx : |x - a| ≤ a / 10) (hy : |y - a| ≤ a / 10) (hz : |z - a| ≤ a / 10)
    (hu : u ^ 2 + v ^ 2 + w ^ 2 = 1) :
    -(6 / 5) * a ≤ 2 * (x * (v * w) + y * (u * w) + z * (u * v)) := by
  have hterm {b f g : ℝ} (hb : |b - a| ≤ a / 10) :
      -(a / 10) * (f ^ 2 + g ^ 2) ≤ 2 * (b - a) * (f * g) := by
    have hf : |2 * (f * g)| ≤ f ^ 2 + g ^ 2 :=
      abs_le.mpr ⟨by nlinarith only [sq_nonneg (f + g)], by nlinarith only [sq_nonneg (f - g)]⟩
    have he : 2 * (b - a) * (f * g) = (b - a) * (2 * (f * g)) := by ring
    rw [he]
    have hh : |(b - a) * (2 * (f * g))| ≤ (a / 10) * (f ^ 2 + g ^ 2) := by
      rw [abs_mul]
      exact mul_le_mul hb hf (abs_nonneg _) (div_nonneg a_pos.le (by norm_num))
    simpa only [neg_mul] using (abs_le.mp hh).1
  have hx' := hterm (f := v) (g := w) hx
  have hy' := hterm (f := u) (g := w) hy
  have hz' := hterm (f := u) (g := v) hz
  have hpos := mul_nonneg a_pos.le (sq_nonneg (u + v + w))
  have ha := congrArg (fun t : ℝ => a * t) hu
  nlinarith only [hx', hy', hz', hpos, ha]

-- Changing the signs of two test-vector coordinates reduces to the positive cap.
private theorem lower_cross {s t : ℝ} (hs : s ^ 2 = 1) (ht : t ^ 2 = 1)
    {x u : V} (hx : boxError (center s t) x ≤ a / 10) (hu : u ∈ sphere) :
    -(6 / 5) * a ≤ 2 * cross x u := by
  obtain ⟨h0, h1, h2⟩ := box_coords hx
  have hst : (s * t) ^ 2 = 1 := by rw [mul_pow, hs, ht, one_mul]
  rw [← signed_error hst] at h0
  rw [← signed_error hs] at h1
  rw [← signed_error ht] at h2
  have hu' : u 0 ^ 2 + (t * u 1) ^ 2 + (s * u 2) ^ 2 = 1 := by
    simpa only [mul_pow, hs, ht, one_mul] using unit_coords u hu
  have he := lower_cross_scalar h0 h1 h2 hu'
  have hcross :
      s * t * x 0 * (t * u 1 * (s * u 2)) + s * x 1 * (u 0 * (s * u 2)) +
        t * x 2 * (u 0 * (t * u 1)) = cross x u := by
    calc
      _ = s ^ 2 * t ^ 2 * (x 0 * (u 1 * u 2)) + s ^ 2 * (x 1 * (u 0 * u 2)) +
            t ^ 2 * (x 2 * (u 0 * u 1)) := by ring
      _ = _ := by simp only [hs, ht, one_mul, cross]
  rwa [hcross] at he

private theorem cap_upper {ε s t : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 100)
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) {x : V} (hx : x ∈ sphere)
    (hb : boxError (center s t) x ≤ a / 10) :
    value ε x ≤ 2 * a + (ε * a) * weight s t + (7 / 10) * (ε * a) := by
  obtain ⟨u, hu, heq⟩ := attain_value ε x
  have htop : cross x u ≤ a :=
    (le_abs_self _).trans (sharp_rayleigh a_pos a_sq (unit_coords x hx) (unit_coords u hu)).1
  have hbottom := lower_cross hs ht hb hu
  have hshift := abs_le.mp (shift_bound hε hs ht hb)
  have hc := (abs_le.mp (shift_error hε hb)).2
  have hw : -(7 * (ε * a)) ≤ (ε * a) * weight s t := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp (weight_bound hs ht)).1 (mul_nonneg hε a_pos.le)
    linarith only [h]
  have hsmall := mul_le_mul_of_nonneg_right hε' a_pos.le
  have hp := mul_nonneg hε a_pos.le
  rw [heq]
  apply abs_le.mpr
  constructor <;> linarith only [htop, hbottom, hshift.1, hc, hw, hsmall, hp, a_pos]

private theorem cap_max {δ ε s t : ℝ}
    (hgap : ∀ x ∈ sphere, a / 10 ≤ magnitudeError x → value 0 x ≤ 2 * a - δ)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 100) (hsmall : 16 * (ε * a) < δ)
    (hs : s ^ 2 = 1) (ht : t ^ 2 = 1) :
    ∃ v ∈ localMaximumValues (pencil ε),
      2 * a + (ε * a) * weight s t ≤ v ∧
        v ≤ 2 * a + (ε * a) * weight s t + (7 / 10) * (ε * a) := by
  let C : Set V := sphere ∩ {x | boxError (center s t) x ≤ a / 10}
  have hc : center s t ∈ C := by
    refine ⟨center_unit hs ht, ?_⟩
    change boxError (center s t) (center s t) ≤ a / 10
    simp only [boxError, sub_self, abs_zero, max_self]
    exact div_nonneg a_pos.le (by norm_num)
  have hC : IsCompact C := (isCompact_sphere (0 : V) 1).inter_right
    (isClosed_le (boxError_cont _) continuous_const)
  obtain ⟨x, hx, hmax⟩ := hC.exists_isMaxOn ⟨_, hc⟩ (value_cont ε).continuousOn
  have hlower := (center_lower ε hs ht).trans (hmax hc)
  have hup := cap_upper hε.le hε' hs ht hx.1 hx.2
  -- The perturbation is small enough that the cap maximum lies in its interior.
  have hins : boxError (center s t) x < a / 10 := by
    by_contra! h
    have he : a / 10 ≤ magnitudeError x := by rwa [magnitude_eq_box hs ht hx.2]
    have hu := (perturbation ε x).trans
      (add_le_add (hgap x hx.1 he) (shift_bound hε.le hs ht hx.2))
    have hp := mul_pos hε a_pos
    have hw := mul_le_mul_of_nonneg_left (abs_le.mp (weight_bound hs ht)).1 hp.le
    linarith only [hlower, hu, hsmall, hw, hp]
  have hlocal : IsLocalMaxOn (pencilValue (pencil ε)) sphere x := by
    have hopen : IsOpen {y | boxError (center s t) y < a / 10} :=
      isOpen_lt (boxError_cont _) continuous_const
    have hnh := hopen.mem_nhds (show x ∈ {y | boxError (center s t) y < a / 10} from hins)
    change ∀ᶠ y in nhdsWithin x sphere, pencilValue (pencil ε) y ≤ pencilValue (pencil ε) x
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [hnh] with y hy hys
    rw [pencil_value ε hys, pencil_value ε hx.1]
    exact hmax (show y ∈ C from ⟨hys, (show boxError (center s t) y < a / 10 from hy).le⟩)
  exact ⟨value ε x, ⟨x, ⟨hx.1, hlocal⟩, pencil_value ε hx.1⟩, hlower, hup⟩

private theorem four_heights : ∃ ε : ℝ, (4 : ℕ∞) ≤ (localMaximumValues (pencil ε)).encard := by
  obtain ⟨δ, hδ, hgap⟩ := uniform_gap
  have hapos : 0 < 16 * a := mul_pos (by norm_num) a_pos
  obtain ⟨ε, hε, he⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 100) (div_pos hδ hapos))
  have hε' : ε ≤ 1 / 100 := he.le.trans (min_le_left _ _)
  have he' := (lt_div_iff₀ hapos).mp (lt_of_lt_of_le he (min_le_right _ _))
  have hsmall : 16 * (ε * a) < δ := by linarith only [he']
  let s : Fin 4 → ℝ := ![-1, 1, -1, 1]
  let t : Fin 4 → ℝ := ![-1, -1, 1, 1]
  have hs (i : Fin 4) : s i ^ 2 = 1 := by
    fin_cases i <;> norm_num [s]
  have ht (i : Fin 4) : t i ^ 2 = 1 := by
    fin_cases i <;> norm_num [t]
  have horder (i j : Fin 4) (hij : i < j) : weight (s i) (t i) + 7 / 10 < weight (s j) (t j) := by
    fin_cases i <;> fin_cases j <;> (try norm_num [Fin.lt_def] at hij) <;>
      norm_num [s, t, weight]
  choose f hf hlo hhi using fun i : Fin 4 => cap_max hgap hε hε' hsmall (hs i) (ht i)
  have hfmono : StrictMono f := by
    intro i j hij
    have hd := mul_lt_mul_of_pos_left (horder i j hij) (mul_pos hε a_pos)
    linarith only [hhi i, hlo j, hd]
  have hcard : (4 : ℕ∞) ≤ (Set.range f).encard := by
    simpa using hfmono.injective.encard_range
  exact ⟨ε, hcard.trans (Set.encard_le_encard (by rintro _ ⟨i, rfl⟩; exact hf i))⟩

private theorem counterexample : ¬ MaximaBound ℝ 3 3 := by
  intro h
  obtain ⟨ε, hfour⟩ := four_heights
  have hthree := h (pencil ε) (fun i => mat_hermitian _ _ _ _)
  exact (by decide : ¬ (4 : ℕ∞) ≤ 3) (hfour.trans hthree)

end OMA.Mo448003

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448003.main) := by
  intro h
  exact OMA.Mo448003.counterexample (h 3 3 (by decide) (by decide)).1
