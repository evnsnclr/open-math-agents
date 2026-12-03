import OMAStatements.S_mo_284573

/- Crux: For Γ = Gamma0(2) and h = 1, there exist weight-12 cusp forms f and g
on Γ with f(z) = Δ(z) and g(z) = Δ(2z) for every z in the upper half-plane.
For every n : ℕ both Fourier coefficients a_n(f), a_n(g) are rational,
a_1(f) = 1, a_2(g) = 1, and a_n(g) = 0 whenever n is odd.
-/

open UpperHalfPlane ModularForm ModularFormClass
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open CongruenceSubgroup ZMod MeasureTheory
open scoped UpperHalfPlane MatrixGroups ModularForm Pointwise NNReal ENNReal Manifold

noncomputable section

private abbrev qCoeff := OMA.S_mo_284573.fourierCoeff

private abbrev levelTwo : Subgroup (GL (Fin 2) ℝ) :=
  (Gamma0 2 : Subgroup SL(2, ℤ))

private def restrictCusp {G H : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (h : G ≤ H) (f : CuspForm H k) : CuspForm G k where
  toFun := f
  slash_action_eq' A hA := f.slash_action_eq' A (h hA)
  holo' := f.holo'
  zero_at_cusps' hc := f.zero_at_cusps' (hc.mono h)

private def deltaOne : CuspForm levelTwo 12 :=
  restrictCusp (by
    rintro _ ⟨A, _, rfl⟩
    exact ⟨A, rfl⟩) CuspForm.discriminant

private def dilate : GL (Fin 2) ℝ :=
  mkOfDetNeZero !![2, 0; 0, 1] (by norm_num [Matrix.det_fin_two])

private lemma dilate_det : dilate.det.val = 2 := by
  change Matrix.det !![(2 : ℝ), 0; 0, 1] = _
  norm_num [Matrix.det_fin_two]

private lemma dilate_map (z : ℍ) : ((dilate • z : ℍ) : ℂ) = 2 * (z : ℂ) := by
  rw [coe_smul_of_det_pos (g := dilate) (by rw [dilate_det]; norm_num)]
  change (((2 : ℝ) : ℂ) * z + (↑(0 : ℝ) : ℂ)) /
      ((↑(0 : ℝ) : ℂ) * z + (↑(1 : ℝ) : ℂ)) = _
  norm_num

private lemma dilate_level : levelTwo ≤ ConjAct.toConjAct dilate⁻¹ • 𝒮ℒ := by
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) 2).mp (Gamma0_mem.mp hA)
  let B : SL(2, ℤ) := ⟨!![A 0 0, 2 * A 0 1; c, A 1 1], by
    have hdet := A.det_coe
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.det_fin_two]
    change A 0 0 * A 1 1 - (2 * A 0 1) * c = 1
    rw [hc] at hdet
    linear_combination hdet⟩
  have hmul : dilate * mapGL ℝ A = mapGL ℝ B * dilate := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (dilate.val * (A.val.map (Int.castRingHom ℝ))) i j =
      ((B.val.map (Int.castRingHom ℝ)) * dilate.val) i j
    fin_cases i <;> fin_cases j <;>
      simp [dilate, B, Matrix.mul_apply, Fin.sum_univ_two, hc, Int.cast_mul] <;> ring
  rw [ConjAct.toConjAct_inv, Subgroup.mem_inv_pointwise_smul_iff]
  refine ⟨B, ?_⟩
  rw [ConjAct.toConjAct_smul, hmul, mul_assoc, mul_inv_cancel, mul_one]

private def deltaTwo : CuspForm levelTwo 12 :=
  ((2 : ℂ) ^ 11)⁻¹ •
    restrictCusp dilate_level (CuspForm.translate CuspForm.discriminant dilate)

private lemma deltaTwo_apply (z : ℍ) :
    deltaTwo z = ModularForm.discriminant (dilate • z) := by
  change ((2 : ℂ) ^ 11)⁻¹ * ((⇑CuspForm.discriminant) ∣[(12 : ℤ)] dilate) z = _
  rw [ModularForm.slash_apply, dilate_det]
  have hden : denom dilate z = 1 := by
    change (↑(0 : ℝ) : ℂ) * z + (↑(1 : ℝ) : ℂ) = 1
    simp
  have hs : σ dilate = ContinuousAlgEquiv.refl ℝ ℂ := by
    unfold σ
    rw [dilate_det]
    norm_num
  rw [hs, hden]
  norm_num
  ring

private lemma coeff_qexp_mul {K : IntermediateField ℚ ℂ}
    {x y : PowerSeries ℂ} (hx : ∀ n, x.coeff n ∈ K) (hy : ∀ n, y.coeff n ∈ K) :
    ∀ n, (x * y).coeff n ∈ K := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact sum_mem fun i _ ↦ K.mul_mem (hx i.1) (hy i.2)

private lemma coeff_E_mem (K : IntermediateField ℚ ℂ) {k : ℕ}
    (hk : 3 ≤ k) (he : Even k) (n : ℕ) :
    (qExpansion 1 (ModularForm.E hk)).coeff n ∈ K := by
  rw [EisensteinSeries.E_qExpansion_coeff hk he]
  split_ifs
  · exact K.one_mem
  · refine K.mul_mem (K.neg_mem (K.div_mem (K.mul_mem (K.natCast_mem 2) (K.natCast_mem k)) ?_))
      (K.natCast_mem _)
    exact K.algebraMap_mem _

private lemma deltaOne_coeff_mem (K : IntermediateField ℚ ℂ) (n : ℕ) :
    qCoeff 1 deltaOne n ∈ K := by
  let E4 := ModularForm.E₄
  let E6 := ModularForm.E₆
  let A : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (show (3 * 4 : ℤ) = 12 by norm_num) (E4.pow 3)
  let B : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (show (2 * 6 : ℤ) = 12 by norm_num) (E6.pow 2)
  have hfun : (deltaOne : ℍ → ℂ) = (1 / 1728 : ℂ) • ⇑(A - B) := by
    funext z
    change ModularForm.discriminant z = _
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq]
    simp only [A, B, ModularForm.coe_mcast, sub_apply, Pi.smul_apply, smul_eq_mul, E4, E6]
    rw [show (ModularForm.E₄.pow 3) z = ModularForm.E₄ z ^ 3 from
      congrFun (ModularForm.coe_pow ModularForm.E₄ 3) z,
      show (ModularForm.E₆.pow 2) z = ModularForm.E₆ z ^ 2 from
      congrFun (ModularForm.coe_pow ModularForm.E₆ 2) z]
    ring
  unfold qCoeff OMA.S_mo_284573.fourierCoeff
  rw [hfun, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, FunLike.coe_sub,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL]
  simp only [A, B, ModularForm.coe_mcast,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
    map_sub, smul_eq_mul, pow_succ, pow_zero, one_mul]
  exact K.mul_mem (K.div_mem K.one_mem (K.natCast_mem 1728)) <|
    K.sub_mem
      (coeff_qexp_mul (coeff_qexp_mul (coeff_E_mem K (by norm_num) ⟨2, rfl⟩)
        (coeff_E_mem K (by norm_num) ⟨2, rfl⟩)) (coeff_E_mem K (by norm_num) ⟨2, rfl⟩) n)
      (coeff_qexp_mul (coeff_E_mem K (by norm_num) ⟨3, rfl⟩)
        (coeff_E_mem K (by norm_num) ⟨3, rfl⟩) n)

private lemma deltaOne_coeff_one : qCoeff 1 deltaOne 1 = 1 :=
  ModularForm.discriminant_qExpansion_coeff_one

private lemma levelTwo_period : (1 : ℝ) ∈ levelTwo.strictPeriods := by
  simp

private lemma qParam_dilate (z : ℍ) :
    Function.Periodic.qParam 1 ((dilate • z : ℍ) : ℂ) = Function.Periodic.qParam 1 z ^ 2 := by
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, dilate_map, pow_two,
    ← Complex.exp_add]
  congr 1
  ring

private lemma deltaTwo_coeff (n : ℕ) :
    qCoeff 1 deltaTwo n =
      if n % 2 = 0 then qCoeff 1 deltaOne (n / 2) else 0 := by
  symm
  let a : ℕ → ℂ := fun j ↦ if j % 2 = 0 then qCoeff 1 deltaOne (j / 2) else 0
  change a n = (qExpansion 1 deltaTwo).coeff n
  refine ModularFormClass.qExpansion_coeff_unique (c := a) (f := deltaTwo)
    one_pos levelTwo_period ?_ n
  intro z
  change HasSum (fun j ↦ a j • Function.Periodic.qParam 1 z ^ j) (deltaTwo z)
  have hinj : Function.Injective (fun j : ℕ ↦ 2 * j) := by
    intro i j hij
    change 2 * i = 2 * j at hij
    omega
  rw [← hinj.hasSum_iff (fun j hj ↦ by
    have hj' : j % 2 ≠ 0 := by
      intro hj'
      apply hj
      exact ⟨j / 2, by change 2 * (j / 2) = j; omega⟩
    simp [a, hj'])]
  have hs := ModularForm.hasSum_qExpansion deltaOne one_pos levelTwo_period (dilate • z)
  rw [qParam_dilate] at hs
  rw [deltaTwo_apply]
  apply hs.congr_fun
  intro j
  have hdiv : 2 * j / 2 = j := by omega
  have hmod : 2 * j % 2 = 0 := by omega
  simp [a, hdiv, hmod, smul_eq_mul, pow_mul, qCoeff,
    OMA.S_mo_284573.fourierCoeff]

private lemma exists_normSq_not_mem :
    ∃ a : ℂ, (Complex.normSq a : ℂ) ∉ IntermediateField.adjoin ℚ {a} := by
  let f : ℝ → ℝ := fun x ↦ x ^ 3 - x - 1
  have hc : Continuous f := by fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (f (5 / 4)) (f 2) := by
    norm_num [f]
  obtain ⟨b, hb, hbroot⟩ :=
    intermediate_value_Icc (show (5 / 4 : ℝ) ≤ 2 by norm_num) hc.continuousOn hz
  have hb3 : b ^ 3 = b + 1 := by dsimp [f] at hbroot; linarith
  have hb2 : (5 / 4 : ℝ) ^ 2 ≤ b ^ 2 := by
    have hb' := hb.1
    gcongr
  have hypos : 0 < 3 * b ^ 2 / 4 - 1 := by linarith
  let y := Real.sqrt (3 * b ^ 2 / 4 - 1)
  have hy : y ^ 2 = 3 * b ^ 2 / 4 - 1 := Real.sq_sqrt hypos.le
  let a : ℂ := ⟨-b / 2, y⟩
  have haquad : a ^ 2 + (b : ℂ) * a + (b : ℂ) ^ 2 - 1 = 0 := by
    apply Complex.ext
    · simp [a, pow_two, Complex.mul_re, Complex.add_re, Complex.sub_re]
      nlinarith
    · simp [a, pow_two, Complex.mul_im, Complex.add_im, Complex.sub_im]
      ring
  have hb3c : (b : ℂ) ^ 3 = (b : ℂ) + 1 := by exact_mod_cast hb3
  have ha3 : a ^ 3 = a + 1 := by
    linear_combination (a - (b : ℂ)) * haquad + hb3c
  have hnorm : Complex.normSq a = b ^ 2 - 1 := by
    change (-b / 2) * (-b / 2) + y * y = _
    nlinarith
  have hprod : (b : ℂ) * (Complex.normSq a : ℂ) = 1 := by
    exact_mod_cast (show b * Complex.normSq a = 1 by rw [hnorm]; linear_combination hb3)
  refine ⟨a, fun h ↦ ?_⟩
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {a}
  let L : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {(b : ℂ)}
  have hle : L ≤ K := IntermediateField.adjoin_simple_le_iff.mpr <| by
    rw [eq_inv_of_mul_eq_one_left hprod]
    exact K.inv_mem h
  let p : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.X - 1
  have hp : p.Monic := by
    rw [show p = Polynomial.X ^ 3 - (Polynomial.X + 1) by dsimp [p]; ring]
    apply Polynomial.monic_X_pow_sub
    calc
      _ ≤ max (Polynomial.degree (Polynomial.X : Polynomial ℚ))
          (Polynomial.degree (1 : Polynomial ℚ)) := Polynomial.degree_add_le _ _
      _ < _ := by simp
  have pirr : Irreducible p := Polynomial.X_pow_sub_X_sub_one_irreducible_rat (by decide)
  have hpa : Polynomial.aeval a p = 0 := by simp [p, ha3]
  have hpb : Polynomial.aeval (b : ℂ) p = 0 := by simp [p, hb3c]
  have hintA : IsIntegral ℚ a := ⟨p, hp, hpa⟩
  have hintB : IsIntegral ℚ (b : ℂ) := ⟨p, hp, hpb⟩
  let _ : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hintA
  have heq : L = K := IntermediateField.eq_of_le_of_finrank_eq hle <| by
    change Module.finrank ℚ (IntermediateField.adjoin ℚ {(b : ℂ)}) =
      Module.finrank ℚ (IntermediateField.adjoin ℚ {a})
    rw [IntermediateField.adjoin.finrank hintA, IntermediateField.adjoin.finrank hintB,
      ← minpoly.eq_of_irreducible_of_monic pirr hpa hp,
      ← minpoly.eq_of_irreducible_of_monic pirr hpb hp]
  let R := (IsScalarTower.toAlgHom ℚ ℝ ℂ).fieldRange
  have hreal : L ≤ R := IntermediateField.adjoin_simple_le_iff.mpr ⟨b, rfl⟩
  rw [heq] at hreal
  obtain ⟨r, hr⟩ := hreal (IntermediateField.mem_adjoin_simple_self ℚ a)
  have hi : 0 = y := congrArg Complex.im hr
  exact (Real.sqrt_pos.2 hypos).ne' hi.symm

private def chi : DirichletCharacter ℂ 4 := χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chi_neg_one : chi (-1) = -1 := by
  rw [show (-1 : ZMod 4) = ((-1 : ℤ) : ZMod 4) by norm_num]
  change (Int.castRingHom ℂ) (χ₄ ((-1 : ℤ) : ZMod 4)) = _
  rw [χ₄_int_eq_if_mod_four]
  norm_num

private lemma chi_order : orderOf chi = 2 := by
  apply orderOf_eq_prime
  · unfold chi
    rw [MulChar.ringHomComp_pow, isQuadratic_χ₄.pow_even (by decide : Even 2),
      MulChar.ringHomComp_one]
  · intro h
    have he := congrArg (fun ψ : DirichletCharacter ℂ 4 ↦ ψ (-1)) h
    rw [chi_neg_one, MulChar.one_apply (isUnit_one.neg)] at he
    norm_num at he

private lemma chi_conductor : chi.conductor = 4 := by
  have hd := chi.conductor_dvd_level
  have hn := chi.conductor_ne_zero
  have hcases : chi.conductor = 1 ∨ chi.conductor = 2 ∨ chi.conductor = 4 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
    have hne : chi.conductor ≠ 3 := by
      intro h
      rw [h] at hd
      norm_num at hd
    omega
  have hp := chi.primitiveCharacter_apply_of_isCoprime (a := -1)
    (show IsCoprime (-1 : ℤ) (4 : ℤ) from ⟨-1, 0, by norm_num⟩)
  simp only [Int.cast_neg, Int.cast_one] at hp
  rcases hcases with h | h | h
  · have hh : (-1 : ZMod chi.conductor) = 1 := by rw [h]; decide
    rw [hh, map_one, chi_neg_one] at hp
    norm_num at hp
  · have hh : (-1 : ZMod chi.conductor) = 1 := by rw [h]; decide
    rw [hh, map_one, chi_neg_one] at hp
    norm_num at hp
  · exact h

private lemma changeLevel_nat_of_eq {m q : ℕ} [NeZero m] (h : q = m) (hd : q ∣ m)
    (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    DirichletCharacter.changeLevel hd ψ (n : ZMod m) = ψ (n : ZMod q) := by
  subst q
  rw [DirichletCharacter.changeLevel_self]

private lemma chi_primitive_nat (n : ℕ) :
    chi.primitiveCharacter (n : ZMod chi.conductor) = (χ₄ (n : ZMod 4) : ℂ) := by
  change chi.primitiveCharacter (n : ZMod chi.conductor) = chi (n : ZMod 4)
  rw [← changeLevel_nat_of_eq chi_conductor chi.conductor_dvd_level,
    DirichletCharacter.changeLevel_primitiveCharacter]

private def form (t : ℂ) : CuspForm levelTwo 12 := deltaOne + t • deltaTwo

private lemma form_coeff (t : ℂ) (n : ℕ) :
    qCoeff 1 (form t) n = qCoeff 1 deltaOne n + t * qCoeff 1 deltaTwo n := by
  unfold qCoeff OMA.S_mo_284573.fourierCoeff
  change (qExpansion 1 ((deltaOne : ℍ → ℂ) + ⇑(t • deltaTwo))).coeff n = _
  rw [ModularForm.qExpansion_add one_pos levelTwo_period deltaOne (t • deltaTwo)]
  change ((qExpansion 1 deltaOne) + qExpansion 1 (t • (deltaTwo : ℍ → ℂ))).coeff n = _
  rw [ModularForm.qExpansion_smul one_pos levelTwo_period t deltaTwo]
  simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]

private lemma form_ne_zero (t : ℂ) : form t ≠ 0 := by
  intro h
  have hc := form_coeff t 1
  rw [h, deltaOne_coeff_one, deltaTwo_coeff] at hc
  change (qExpansion 1 (0 : ℍ → ℂ)).coeff 1 = _ at hc
  norm_num [qExpansion_zero] at hc

private lemma form_field {K : IntermediateField ℚ ℂ} {t : ℂ} (ht : t ∈ K) :
    OMA.S_mo_284573.coefficientField 1 (form t) ≤ K := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨n, rfl⟩
  change qCoeff 1 (form t) n ∈ K
  rw [form_coeff, deltaTwo_coeff]
  refine K.add_mem (deltaOne_coeff_mem K n) (K.mul_mem ht ?_)
  split_ifs
  · exact deltaOne_coeff_mem K _
  · exact K.zero_mem

private lemma chi_fourier (n : ℕ) :
    chi.primitiveCharacter (n : ZMod chi.conductor) * (2 * Complex.I) =
      Complex.I ^ n - (-Complex.I) ^ n := by
  have hneg : (-Complex.I) ^ n = (-Complex.I) ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4]
    have h4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
    simp [pow_add, pow_mul, h4]
  rw [chi_primitive_nat, χ₄_nat_mod_four, Complex.I_pow_eq_pow_mod, hneg]
  have hlt : n % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases (n % 4) <;> norm_num [χ₄, Complex.I_sq, Complex.I_pow_three, neg_pow] <;> ring

private lemma qParam_vadd (x : ℝ) (z : ℍ) :
    Function.Periodic.qParam 1 (x +ᵥ z : ℍ) =
      Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) * Function.Periodic.qParam 1 z := by
  simp only [Function.Periodic.qParam, coe_vadd, Complex.ofReal_one, div_one,
    mul_add, Complex.exp_add]

private lemma exp_quarter : Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) =
    Complex.I := by
  rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
  exact Complex.exp_pi_div_two_mul_I

private lemma exp_neg_quarter :
    Complex.exp (2 * Real.pi * Complex.I * ((-(1 / 4) : ℝ) : ℂ)) = -Complex.I := by
  rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, exp_quarter, Complex.inv_I]

private def twistedDelta (z : ℍ) : ℂ :=
  (deltaOne ((1 / 4 : ℝ) +ᵥ z) - deltaOne ((-(1 / 4) : ℝ) +ᵥ z)) / (2 * Complex.I)

private lemma twistedDelta_hasSum (z : ℍ) :
    HasSum (fun n : ℕ ↦ chi.primitiveCharacter (n : ZMod chi.conductor) * qCoeff 1 deltaOne n *
      Function.Periodic.qParam 1 z ^ n) (twistedDelta z) := by
  have hp := ModularForm.hasSum_qExpansion deltaOne one_pos levelTwo_period ((1 / 4 : ℝ) +ᵥ z)
  have hm := ModularForm.hasSum_qExpansion deltaOne one_pos levelTwo_period ((-(1 / 4) : ℝ) +ᵥ z)
  rw [qParam_vadd, exp_quarter] at hp
  rw [qParam_vadd, exp_neg_quarter] at hm
  have hs := (hp.sub hm).div_const (2 * Complex.I)
  apply hs.congr_fun
  intro n
  rw [eq_div_iff (by simp [Complex.I_ne_zero] : (2 * Complex.I : ℂ) ≠ 0)]
  simp only [mul_pow, qCoeff, OMA.S_mo_284573.fourierCoeff]
  linear_combination ((PowerSeries.coeff n) (qExpansion 1 deltaOne) *
    Function.Periodic.qParam 1 z ^ n) * chi_fourier n

private lemma twist_form (t : ℂ) :
    OMA.S_mo_284573.quadraticTwist chi 1 (form t) = twistedDelta := by
  funext z
  unfold OMA.S_mo_284573.quadraticTwist
  rw [← (twistedDelta_hasSum z).tsum_eq]
  apply tsum_congr
  intro n
  change chi.primitiveCharacter (n : ZMod chi.conductor) * qCoeff 1 (form t) n * _ = _
  rw [form_coeff, deltaTwo_coeff]
  by_cases h : n % 2 = 0
  · rw [chi_primitive_nat, χ₄_nat_eq_if_mod_four, if_pos h]
    simp
  · simp [h]

private lemma twistedDelta_ne_zero : twistedDelta ≠ 0 := by
  intro h
  have hs (z : ℍ) : HasSum (fun n : ℕ ↦
      (chi.primitiveCharacter (n : ZMod chi.conductor) * qCoeff 1 deltaOne n) •
        Function.Periodic.qParam 1 z ^ n) ((0 : CuspForm levelTwo 12) z) := by
    simpa only [h, Pi.zero_apply, zero_apply, smul_eq_mul] using twistedDelta_hasSum z
  have hc := ModularFormClass.qExpansion_coeff_unique (f := (0 : CuspForm levelTwo 12))
    one_pos levelTwo_period hs 1
  rw [chi_primitive_nat, deltaOne_coeff_one] at hc
  change ((χ₄ (1 : ZMod 4) : ℤ) : ℂ) * 1 = (qExpansion 1 (0 : ℍ → ℂ)).coeff 1 at hc
  simp [qExpansion_zero] at hc

private lemma fd_volume_finite : (volume : Measure ℍ) ModularGroup.fd < ∞ := by
  let s := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let t := Set.Ioi (1 / 2 : ℝ)
  let e := Complex.measurableEquivRealProd
  let w : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (p.2 ^ (-2 : ℝ))
  have hsub : e '' ((↑) '' ModularGroup.fd : Set ℂ) ⊆ s ×ˢ t := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    change (-1 / 2 ≤ z.re ∧ z.re ≤ 1 / 2) ∧ 1 / 2 < z.im
    refine ⟨?_, ?_⟩
    · simpa only [neg_div] using abs_le.mp hz.2
    · have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
      by_contra! h'
      have hsq := (sq_le_sq₀ z.im_pos.le (by norm_num : (0 : ℝ) ≤ 1 / 2)).2 h'
      nlinarith
  have ht : MeasurableSet t := measurableSet_Ioi
  have hs : MeasurableSet s := measurableSet_Icc
  have he : (↑) '' ModularGroup.fd ⊆ e ⁻¹' (s ×ˢ t) := fun x hx ↦ hsub ⟨x, hx, rfl⟩
  rw [volume_eq_lintegral]
  refine (lintegral_mono_set he).trans_lt ?_
  rw [setLIntegral_congr_fun (e.measurable (hs.prod ht)) (g := fun z ↦ w (e z)) ?_,
    Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb e.measurableEmbedding,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
  · change (∫⁻ _ : ℝ in s, ∫⁻ y : ℝ in t, ENNReal.ofReal (y ^ (-2 : ℝ))) < ∞
    rw [lintegral_const]
    have hi := integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1 / 2) (by norm_num) (by norm_num)
    exact ENNReal.mul_lt_top hi.lintegral_lt_top
      (by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top)
  · exact (by fun_prop : Measurable w).aemeasurable
  · intro z hz
    have hz' : 0 < z.im := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hz.2
    change (↑((1 / ‖z.im‖₊) ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (z.im ^ (-2 : ℝ))
    rw [← ENNReal.ofReal_coe_nnreal, Real.rpow_neg hz'.le]
    push_cast
    simp [inv_pow]

private lemma petersson_re (F : ℍ → ℂ) (z : ℍ) :
    (petersson 12 F F z).re = Complex.normSq (F z) * z.im ^ 12 := by
  rw [petersson, ← Complex.normSq_eq_conj_mul_self]
  norm_cast

private lemma petersson_integrable {F : ℍ → ℂ} (hF : Continuous F)
    (hB : ∃ C : ℝ, ∀ z, ‖petersson 12 F F z‖ ≤ C) (g : SL(2, ℤ)) :
    IntegrableOn (fun z : ℍ ↦ (petersson 12 F F (g • z)).re) ModularGroup.fd := by
  obtain ⟨C, hC⟩ := hB
  have hcont : Continuous (fun z : ℍ ↦ (petersson 12 F F (g • z)).re) :=
    Complex.continuous_re.comp
      ((petersson_continuous 12 hF hF).comp (continuous_const_smul (mapGL ℝ g)))
  refine IntegrableOn.of_bound fd_volume_finite hcont.aestronglyMeasurable C ?_
  exact Filter.Eventually.of_forall fun z ↦ (Complex.abs_re_le_norm _).trans (hC (g • z))

private lemma form_petersson_integrable (f : CuspForm levelTwo 12) (g : SL(2, ℤ)) :
    IntegrableOn (fun z : ℍ ↦ (petersson 12 f f (g • z)).re) ModularGroup.fd :=
  petersson_integrable f.holo'.continuous (CuspFormClass.petersson_bounded_left 12 levelTwo f f) g

private lemma mdiff_vadd (x : ℝ) : MDiff (fun z : ℍ ↦ x +ᵥ z) := by
  let g : GL (Fin 2) ℝ := upperRightHom x
  have hdet : g.det.val = 1 := by
    simp [g, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hg : (fun z : ℍ ↦ g • z) = (fun z : ℍ ↦ x +ᵥ z) := by
    funext z
    apply UpperHalfPlane.ext
    rw [coe_smul_of_det_pos (by rw [hdet]; norm_num)]
    simp [g, num, denom, coe_vadd, add_comm]
  rw [← hg]
  apply mdifferentiable_smul
  rw [hdet]
  norm_num

private lemma twistedDelta_holo : MDiff twistedDelta := by
  have hp := deltaOne.holo'.comp (mdiff_vadd (1 / 4))
  have hm := deltaOne.holo'.comp (mdiff_vadd (-(1 / 4)))
  exact (hp.sub hm).div (mdifferentiable_const (c := 2 * Complex.I)) fun _ ↦ by
    simp [Complex.I_ne_zero]

private lemma twistedDelta_bound : ∃ C : ℝ, ∀ z, ‖petersson 12 twistedDelta twistedDelta z‖ ≤ C := by
  obtain ⟨C, hC⟩ := CuspFormClass.exists_bound deltaOne
  have hC' (z : ℍ) : ‖deltaOne z‖ ≤ C / z.im ^ 6 := by
    rw [← Real.rpow_natCast, show ((6 : ℕ) : ℝ) = ((12 : ℤ) / 2 : ℝ) by norm_num]
    exact hC z
  have hn (z : ℍ) : ‖twistedDelta z‖ ≤ C / z.im ^ 6 := by
    have h := (norm_sub_le _ _).trans (add_le_add
      (hC' ((1 / 4 : ℝ) +ᵥ z)) (hC' ((-(1 / 4) : ℝ) +ᵥ z)))
    simp only [vadd_im] at h
    rw [twistedDelta, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    linarith
  refine ⟨C ^ 2, fun z ↦ ?_⟩
  have hs := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans (hn z))).2 (hn z)
  calc
    ‖petersson 12 twistedDelta twistedDelta z‖ = ‖twistedDelta z‖ ^ 2 * z.im ^ 12 := by
      rw [petersson, ← Complex.normSq_eq_conj_mul_self, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Complex.normSq_nonneg _), norm_zpow, Complex.norm_real,
        Real.norm_of_nonneg z.im_pos.le, Complex.normSq_eq_norm_sq]
      norm_num
    _ ≤ (C / z.im ^ 6) ^ 2 * z.im ^ 12 := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = C ^ 2 := by field_simp [z.im_ne_zero]

private lemma volume_open_positive : (volume : Measure ℍ).IsOpenPosMeasure := by
  let _ := Measure.IsOpenPosMeasure.comap (volume : Measure ℂ) UpperHalfPlane.isOpenEmbedding_coe
  rw [volume_def]
  refine (withDensity_absolutelyContinuous' (μ := volume.comap UpperHalfPlane.coe)
    ?_ (Filter.Eventually.of_forall fun z ↦ ?_)).isOpenPosMeasure
  · apply Measurable.aemeasurable
    fun_prop
  · simp
    intro he
    exact (inv_ne_zero z.im_ne_zero) (congrArg (fun x : ℝ≥0 ↦ (x : ℝ)) he)

private lemma exists_nonzero_on_fdo {F : ℍ → ℂ} (hF : MDiff F) (hne : F ≠ 0)
    (g : GL (Fin 2) ℝ) : ∃ z ∈ ModularGroup.fdo, F (g • z) ≠ 0 := by
  by_contra! h
  let z : ℍ := ⟨2 * Complex.I, by simp⟩
  have hz : z ∈ ModularGroup.fdo := by
    change 1 < Complex.normSq ((2 : ℂ) * Complex.I) ∧ |((2 : ℂ) * Complex.I).re| < 1 / 2
    norm_num [Complex.normSq_mul, Complex.mul_re]
  let u := ((↑) : ℍ → ℂ) '' ((fun w : ℍ ↦ g • w) '' ModularGroup.fdo)
  have hu : IsOpen u := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _
    (isOpenMap_smul g _ ModularGroup.isOpen_fdo)
  have hm : ((g • z : ℍ) : ℂ) ∈ u := ⟨g • z, ⟨z, hz, rfl⟩, rfl⟩
  have he : (F ∘ UpperHalfPlane.ofComplex) =ᶠ[nhds ((g • z : ℍ) : ℂ)] (fun _ ↦ 0) := by
    filter_upwards [hu.mem_nhds hm] with w hw
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hw
    simpa [Function.comp_def, ofComplex_apply] using h v hv
  have ha := (UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_upperHalfPlaneSet
  have hall := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_halfSpace_im_gt 0).isPreconnected (im_pos (g • z)) he
  apply hne
  funext w
  simpa [Function.comp_def, ofComplex_apply] using hall (im_pos w)

open OMA.S_mo_284573 (peterssonSquare)

private lemma square_pos (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] {F : ℍ → ℂ}
    (hF : MDiff F) (hne : F ≠ 0)
    (hB : ∃ C : ℝ, ∀ z, ‖petersson 12 F F z‖ ≤ C) :
    0 < peterssonSquare Γ 12 F := by
  let _ := volume_open_positive
  let _ := Fintype.ofFinite (SL(2, ℤ) ⧸ Γ)
  unfold peterssonSquare
  apply div_pos _ (by exact_mod_cast Nat.pos_of_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := Γ)))
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro c _
  let p : ℍ → ℝ := fun z ↦ (petersson 12 F F (c.out⁻¹ • z)).re
  have hp : Continuous p := Complex.continuous_re.comp
    ((petersson_continuous 12 hF.continuous hF.continuous).comp
      (continuous_const_smul (mapGL ℝ c.out⁻¹)))
  have hpn (z : ℍ) : 0 ≤ p z := by
    dsimp [p]
    rw [petersson_re]
    exact mul_nonneg (Complex.normSq_nonneg _) (pow_nonneg (im_pos _).le _)
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hpn)
    (petersson_integrable hF.continuous hB c.out⁻¹)).mpr
  let u := ModularGroup.fdo ∩ {z | 0 < p z}
  have huo : IsOpen u := ModularGroup.isOpen_fdo.inter (isOpen_lt continuous_const hp)
  obtain ⟨z, hz, hfz⟩ := exists_nonzero_on_fdo hF hne (mapGL ℝ c.out⁻¹)
  have hpz : 0 < p z := by
    dsimp [p]
    rw [petersson_re]
    exact mul_pos (Complex.normSq_pos.mpr hfz) (pow_pos (im_pos _) _)
  exact (huo.measure_pos volume ⟨z, hz, hpz⟩).trans_le
    (measure_mono fun _ hx ↦ ⟨hx.2.ne', ModularGroup.fdo_subset_fd hx.1⟩)

private lemma deltaTwo_ne_zero : (deltaTwo : ℍ → ℂ) ≠ 0 := by
  intro h
  have hc := deltaTwo_coeff 2
  change qCoeff 1 (⇑deltaTwo) 2 = _ at hc
  rw [h, deltaOne_coeff_one] at hc
  norm_num [qCoeff, OMA.S_mo_284573.fourierCoeff, qExpansion_zero, deltaOne_coeff_one] at hc

private lemma form_apply (t : ℂ) (z : ℍ) : form t z = deltaOne z + t * deltaTwo z := rfl

private lemma square_parallelogram [(Gamma0 2).FiniteIndex] (t : ℂ) :
    peterssonSquare (Gamma0 2) 12 (form t) + peterssonSquare (Gamma0 2) 12 (form (-t)) =
      2 * peterssonSquare (Gamma0 2) 12 (form 0) +
        (2 * Complex.normSq t) * peterssonSquare (Gamma0 2) 12 deltaTwo := by
  let _ := Fintype.ofFinite (SL(2, ℤ) ⧸ Gamma0 2)
  let P (f : CuspForm levelTwo 12) (g : SL(2, ℤ)) (z : ℍ) :=
    (petersson 12 f f (g • z)).re
  have hi (g : SL(2, ℤ)) :
      (∫ z in ModularGroup.fd, P (form t) g z) + (∫ z in ModularGroup.fd, P (form (-t)) g z)
        = 2 * (∫ z in ModularGroup.fd, P (form 0) g z) +
          (2 * Complex.normSq t) * (∫ z in ModularGroup.fd, P deltaTwo g z) := by
    rw [← integral_add (form_petersson_integrable (form t) g)
      (form_petersson_integrable (form (-t)) g)]
    have he (z : ℍ) :
        P (form t) g z + P (form (-t)) g z =
          2 * P (form 0) g z + (2 * Complex.normSq t) * P deltaTwo g z := by
      simp only [P, petersson_re, form_apply, zero_mul, add_zero, neg_mul,
        ← sub_eq_add_neg, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul]
      ring
    change (∫ z in ModularGroup.fd, P (form t) g z + P (form (-t)) g z) = _
    simp_rw [he]
    rw [integral_add (f := fun z ↦ 2 * P (form 0) g z)
      (g := fun z ↦ (2 * Complex.normSq t) * P deltaTwo g z)
      ((form_petersson_integrable (form 0) g).const_mul _)
      ((form_petersson_integrable deltaTwo g).const_mul _), integral_const_mul, integral_const_mul]
  simp only [peterssonSquare]
  rw [← add_div, ← Finset.sum_add_distrib]
  change (∑ c : SL(2, ℤ) ⧸ Gamma0 2, ((∫ z in ModularGroup.fd, P (form t) c.out⁻¹ z) +
      (∫ z in ModularGroup.fd, P (form (-t)) c.out⁻¹ z))) / _ = _
  simp_rw [hi, Finset.sum_add_distrib, ← Finset.mul_sum, P]
  ring

private lemma levelTwo_width : levelTwo.widthInfty = 1 := by
  have hn : (-1 : GL (Fin 2) ℝ) ∈ levelTwo := by
    refine ⟨(-1 : SL(2, ℤ)), by simp [Matrix.SpecialLinearGroup.coe_neg], ?_⟩
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change ((((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ)) i j) =
      (-(1 : Matrix (Fin 2) (Fin 2) ℝ)) i j
    by_cases h : i = j <;> simp [Matrix.SpecialLinearGroup.coe_neg, h]
  rw [Subgroup.widthInfty, Subgroup.adjoinNegOne_eq_self_iff.mpr hn]
  exact strictWidthInfty_Gamma0 2

private lemma gamma_two_le : Gamma 2 ≤ Gamma0 2 := fun _ h ↦
  Gamma0_mem.mpr (Gamma_mem.mp h).2.2.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284573.main) := by
  intro h
  obtain ⟨a, ha⟩ := exists_normSq_not_mem
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {a}
  let _ : (Gamma0 2).FiniteIndex := Subgroup.finiteIndex_of_le gamma_two_le
  let D (t : ℂ) := peterssonSquare (Gamma0 2) 12 (form t)
  let B := peterssonSquare (Gamma0 2) 12 deltaTwo
  let C := peterssonSquare (Gamma (2 * 4 ^ 2)) 12 twistedDelta
  have hB : 0 < B := square_pos _ deltaTwo.holo' deltaTwo_ne_zero
    (CuspFormClass.petersson_bounded_left 12 levelTwo deltaTwo deltaTwo)
  have hC : 0 < C := square_pos _ twistedDelta_holo twistedDelta_ne_zero twistedDelta_bound
  have hr (t : ℂ) (ht : t ∈ K) : ((D t / C : ℝ) : ℂ) ∈ K := by
    have hm := h (Gamma0 2) 2 gamma_two_le 12 (form t) (form_ne_zero t) 4 chi chi_order
    have hw : (if Even (12 : ℤ) then levelTwo.widthInfty else levelTwo.strictWidthInfty) = 1 :=
      (if_pos (by decide)).trans levelTwo_width
    have hm' : ((C / D t : ℝ) : ℂ) ∈ OMA.S_mo_284573.coefficientField 1 (form t) := by
      simpa only [hw, chi_conductor, twist_form, C, D] using hm
    simpa only [Complex.ofReal_div, inv_div] using K.inv_mem (form_field ht hm')
  simp only [Complex.ofReal_div] at hr
  have hscaled (t : ℂ) (ht : t ∈ K) :
      (((2 * Complex.normSq t) * B / C : ℝ) : ℂ) ∈ K := by
    have hp : (2 * Complex.normSq t) * B = D t + D (-t) - 2 * D 0 := by
      have hq : D t + D (-t) = 2 * D 0 + (2 * Complex.normSq t) * B :=
        square_parallelogram t
      linarith
    rw [hp, show (D t + D (-t) - 2 * D 0) / C =
      D t / C + D (-t) / C - 2 * (D 0 / C) by ring]
    push_cast
    exact K.sub_mem (K.add_mem (hr t ht) (hr (-t) (K.neg_mem ht)))
      (K.mul_mem (K.natCast_mem 2) (hr 0 K.zero_mem))
  have hone : ((2 * B / C : ℝ) : ℂ) ∈ K := by simpa using hscaled 1 K.one_mem
  have ham := hscaled a (IntermediateField.mem_adjoin_simple_self ℚ a)
  have he : ((2 * Complex.normSq a) * B / C : ℝ) / (2 * B / C) = Complex.normSq a := by
    field_simp [hB.ne', hC.ne']
  apply ha
  rw [← he, Complex.ofReal_div]
  exact K.div_mem ham hone
