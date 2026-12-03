import OMAStatements.S_mo_233885

-- Crux. For every number field F, let v be a finite place of F over 2 and
-- suppose every finite place w distinct from v does not lie over 2. For every
-- continuous monoid homomorphism f from the product of the local integer unit
-- groups at all finite places of F to (v.adicCompletion F)ˣ, and every tuple a
-- of local integer units with a v = 1, suppose that for each finite place w
-- there is a positive integer m with ‖(a w)^m - 1‖_w < 1. Then f a has finite
-- multiplicative order.

open Filter Metric NumberField IsDedekindDomain Topology IsUltrametricDist
open scoped NumberField Topology RestrictedProduct Valued
open OMA.S_mo_233885

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem norm_pow_sub_one_le {x : K} (hx : ‖x - 1‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ ‖x - 1‖ := by
  have hnorm : ‖x‖ ≤ 1 := by
    simpa using (norm_add_le_max (x - 1) (1 : K)).trans (max_le hx (by simp))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x ^ (n + 1) - 1 = (x ^ n - 1) * x + (x - 1) by rw [pow_succ]; ring]
    exact (norm_add_le_max _ _).trans (max_le (by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right ih (norm_nonneg _)).trans
        (mul_le_of_le_one_right (norm_nonneg _) hnorm)) le_rfl)

private theorem norm_geom_sum_sub_le {x : K} (hx : ‖x - 1‖ ≤ 1) (n : ℕ) :
    ‖(∑ j ∈ Finset.range n, x ^ j) - (n : K)‖ ≤ ‖x - 1‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_sub_add_comm]
    exact (norm_add_le_max _ _).trans (max_le ih (norm_pow_sub_one_le hx n))

private theorem norm_pow_sub_one_bound {x : K} (hx : ‖x - 1‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - 1‖ ≤ ‖x - 1‖ * max ‖(n : K)‖ ‖x - 1‖ := by
  rw [← mul_geom_sum, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have := norm_geom_sum_sub_le hx n
  simpa only [sub_add_cancel] using
    (norm_add_le_max ((∑ j ∈ Finset.range n, x ^ j) - (n : K)) (n : K)).trans
      (max_le (this.trans (le_max_right _ _)) (le_max_left _ _))

private theorem norm_pow_sub_one_exact {x : K} {n : ℕ}
    (hx : ‖x - 1‖ ≤ 1) (hn : ‖x - 1‖ < ‖(n : K)‖) :
    ‖x ^ n - 1‖ = ‖x - 1‖ * ‖(n : K)‖ := by
  rw [← mul_geom_sum, norm_mul]
  congr 1
  have hd := (norm_geom_sum_sub_le hx n).trans_lt hn
  have he := norm_add_eq_max_of_norm_ne_norm
    (x := (∑ j ∈ Finset.range n, x ^ j) - (n : K)) (y := (n : K)) hd.ne
  simpa only [sub_add_cancel, max_eq_right hd.le] using he

private theorem pow_pow_tendsto_one (x : K) (q : ℕ)
    (hx : ‖x - 1‖ < 1) (hq : ‖(q : K)‖ < 1) :
    Tendsto (fun n : ℕ => x ^ (q ^ n)) atTop (𝓝 1) := by
  let r := max ‖(q : K)‖ ‖x - 1‖
  have hr₀ : 0 ≤ r := (norm_nonneg _).trans (le_max_left _ _)
  have hr₁ : r < 1 := max_lt hq hx
  have haux (n : ℕ) : ‖x ^ (q ^ n) - 1‖ ≤ ‖x - 1‖ * r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsmall := ih.trans (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ hr₀ hr₁.le))
      rw [pow_succ q, pow_mul, pow_succ r, ← mul_assoc]
      exact (norm_pow_sub_one_bound (hsmall.trans hx.le) q).trans
        (mul_le_mul ih (max_le (le_max_left _ _) (hsmall.trans (le_max_right _ _)))
          (by positivity) (by positivity))
  apply tendsto_iff_dist_tendsto_zero.mpr
  simp only [dist_eq_norm]
  exact squeeze_zero (fun _ => norm_nonneg _) haux (by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul ‖x - 1‖)

private theorem norm_odd (h₂ : ‖(2 : K)‖ < 1) (n : ℕ) (hn : n % 2 = 1) :
    ‖(n : K)‖ = 1 := by
  have he : n = 2 * (n / 2) + 1 := by omega
  have hmul : ‖(2 : K) * (↑(n / 2) : K)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_natCast_le_one K _)).trans_lt h₂
  conv_lhs => rw [he]
  push_cast
  rw [norm_add_eq_max_of_norm_ne_norm (by simpa using hmul.ne), norm_one, max_eq_right hmul.le]

private theorem close_torsion_eq_one (h₂ : ‖(2 : K)‖ < 1) {x : K}
    (hx : ‖x - 1‖ < ‖(2 : K)‖) {n : ℕ} (hn : 0 < n)
    (he : x ^ n = 1) : x = 1 := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn₂ : n % 2 = 1
    · have eqn := norm_pow_sub_one_exact ((hx.trans h₂).le : ‖x - 1‖ ≤ 1)
        (n := n) (by rw [norm_odd h₂ n hn₂]; exact hx.trans h₂)
      exact sub_eq_zero.mp (by simpa [he, norm_odd h₂ n hn₂] using eqn.symm)
    · have hnd : n = 2 * (n / 2) := by omega
      have hpow : (x ^ 2) ^ (n / 2) = 1 := by rw [← pow_mul, ← hnd, he]
      have hlt := (norm_pow_sub_one_le (hx.trans h₂).le 2).trans_lt hx
      have h := ih (n / 2) (by omega) hlt (by omega) hpow
      have eqn := norm_pow_sub_one_exact (n := 2) (hx.trans h₂).le hx
      exact sub_eq_zero.mp (by
        simpa [h, (show ‖(2 : K)‖ ≠ 0 from ne_of_gt (lt_of_le_of_lt (norm_nonneg _) hx))] using eqn.symm)

private theorem eq_one_of_pow_pow_tendsto (x : K) (q : ℕ)
    (hx : ‖x - 1‖ < 1) (hq : ‖(q : K)‖ = 1)
    (ht : Tendsto (fun n : ℕ => x ^ (q ^ n)) atTop (𝓝 1)) : x = 1 := by
  have he (n : ℕ) : ‖x ^ (q ^ n) - 1‖ = ‖x - 1‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ q, pow_mul, norm_pow_sub_one_exact (by rw [ih]; exact hx.le)
        (by rwa [ih, hq]), ih, hq, mul_one]
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique
    (tendsto_iff_dist_tendsto_zero.mp ht) (by simpa [dist_eq_norm, he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => ‖x - 1‖) atTop (𝓝 ‖x - 1‖)))).symm)
end

section
variable {F : Type*} [Field F] [NumberField F]

private theorem local_norm_nat (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    ‖(n : w.adicCompletion F)‖ ≤ 1 := by
  simpa [map_natCast] using FinitePlace.norm_le_one F w (n : 𝓞 F)

private theorem local_norm_nat_lt (w : HeightOneSpectrum (𝓞 F)) (n : ℕ)
    (hn : (n : 𝓞 F) ∈ w.asIdeal) :
    ‖(n : w.adicCompletion F)‖ < 1 := by
  simpa [map_natCast] using (FinitePlace.norm_lt_one_iff_mem F w (n : 𝓞 F)).mpr hn

set_option maxHeartbeats 1200000 in
private theorem local_units_tendsto (w : HeightOneSpectrum (𝓞 F))
    (u : (w.adicCompletionIntegers F)ˣ) (q m : ℕ)
    (hq : (q : 𝓞 F) ∈ w.asIdeal)
    (hm : ‖((↑(u ^ m) : w.adicCompletionIntegers F) : w.adicCompletion F) - 1‖ < 1) :
    Tendsto (fun n : ℕ => u ^ (m * q ^ n)) atTop (𝓝 1) := by
  letI : IsUltrametricDist (w.adicCompletion F) :=
    isUltrametricDist_of_forall_norm_natCast_le_one (local_norm_nat w)
  have h : Tendsto (fun n : ℕ =>
      ((↑(u ^ (m * q ^ n)) : w.adicCompletionIntegers F) : w.adicCompletion F))
      atTop (𝓝 1) := by
    simpa [pow_mul] using pow_pow_tendsto_one
      ((↑(u ^ m) : w.adicCompletionIntegers F) : w.adicCompletion F) q hm
      (local_norm_nat_lt w q hq)
  rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
  refine Tendsto.prodMk_nhds ?_ ?_
  · exact IsInducing.subtypeVal.tendsto_nhds_iff.mpr h
  · apply MulOpposite.continuous_op.continuousAt.tendsto.comp
    apply IsInducing.subtypeVal.tendsto_nhds_iff.mpr
    have hi := (continuousAt_inv₀ (show (1 : w.adicCompletion F) ≠ 0 from one_ne_zero)).tendsto.comp h
    change Tendsto (fun n => ((↑((u ^ (m * q ^ n))⁻¹) : w.adicCompletionIntegers F) :
      w.adicCompletion F)) atTop (𝓝 1)
    have hInv (x : (w.adicCompletionIntegers F)ˣ) :
        ((↑x⁻¹ : w.adicCompletionIntegers F) : w.adicCompletion F) =
        ((↑x : w.adicCompletionIntegers F) : w.adicCompletion F)⁻¹ := by
      let g := Units.map (w.adicCompletionIntegers F).subtype.toMonoidHom
      change (↑(g x⁻¹) : w.adicCompletion F) = (↑(g x) : w.adicCompletion F)⁻¹
      rw [map_inv, Units.val_inv_eq_inv_val]
    simpa only [inv_one, Function.comp_def, hInv] using hi

set_option maxHeartbeats 1200000 in
private theorem away_single_finOrder (v w : HeightOneSpectrum (𝓞 F))
    (hv : (2 : 𝓞 F) ∈ v.asIdeal) (hw : (2 : 𝓞 F) ∉ w.asIdeal)
    (f : (w.adicCompletionIntegers F)ˣ →* (v.adicCompletion F)ˣ) (hf : Continuous f)
    (u : (w.adicCompletionIntegers F)ˣ)
    (hu : ∃ m : ℕ, 0 < m ∧
      ‖((↑(u ^ m) : w.adicCompletionIntegers F) : w.adicCompletion F) - 1‖ < 1) :
    IsOfFinOrder (f u) := by
  letI : IsUltrametricDist (v.adicCompletion F) :=
    isUltrametricDist_of_forall_norm_natCast_le_one (local_norm_nat v)
  letI : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  obtain ⟨q, k, hk, hq, hqp, -⟩ := w.asIdeal.exists_prime_and_absNorm_eq_pow
  have hqo : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left (fun he => hw (by simpa [he] using hq))
  have hqn := norm_odd (local_norm_nat_lt v 2 hv) q hqo
  obtain ⟨m, hm, hum⟩ := hu
  have ht := (Units.continuous_val.comp hf).continuousAt.tendsto.comp
    (local_units_tendsto w u q m hq hum)
  have ht' : Tendsto (fun n : ℕ => (↑(f u) : v.adicCompletion F) ^ (m * q ^ n))
      atTop (𝓝 1) := by simpa [Function.comp_def] using ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp ht') 1 zero_lt_one)
  have hsmall : ‖((↑(f u) : v.adicCompletion F) ^ (m * q ^ N)) - 1‖ < 1 := by
    simpa [dist_eq_norm] using hN N le_rfl
  have ht'' : Tendsto
      (fun n : ℕ => ((↑(f u) : v.adicCompletion F) ^ (m * q ^ N)) ^ (q ^ n))
      atTop (𝓝 1) := by
    simpa [Function.comp_def, ← pow_mul, pow_add, mul_assoc, mul_comm (q ^ N)] using
      ht'.comp (tendsto_add_atTop_nat N)
  exact isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.mul_pos hm (pow_pos hqp.pos _), Units.ext (by
      simpa using eq_one_of_pow_pow_tendsto _ q hsmall hqn ht'')⟩

set_option maxHeartbeats 1200000 in
private theorem awayOfFinOrder (v : HeightOneSpectrum (𝓞 F)) (hv : (2 : 𝓞 F) ∈ v.asIdeal)
    (hunique : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → (2 : 𝓞 F) ∉ w.asIdeal)
    (f : (∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletionIntegers F)ˣ) →*
      (v.adicCompletion F)ˣ) (hf : Continuous f)
    (a : ∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletionIntegers F)ˣ)
    (ha : a v = 1)
    (hnear : ∀ w : HeightOneSpectrum (𝓞 F), ∃ m : ℕ, 0 < m ∧
      ‖((↑(a w ^ m) : w.adicCompletionIntegers F) : w.adicCompletion F) - 1‖ < 1) :
    IsOfFinOrder (f a) := by
  classical
  letI : IsUltrametricDist (v.adicCompletion F) :=
    isUltrametricDist_of_forall_norm_natCast_le_one (local_norm_nat v)
  have h₂ : ‖(2 : v.adicCompletion F)‖ < 1 := local_norm_nat_lt v 2 hv
  have h₂pos : 0 < ‖(2 : v.adicCompletion F)‖ := norm_pos_iff.mpr (by
    simpa only [map_ofNat] using
      (map_ne_zero (FinitePlace.embedding v)).mpr (show (2 : F) ≠ 0 by norm_num))
  let U := {z : ∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletionIntegers F)ˣ |
    ‖(↑(f z) : v.adicCompletion F) - 1‖ < ‖(2 : v.adicCompletion F)‖}
  have hU : IsOpen U := isOpen_lt
    (((Units.continuous_val.comp hf).sub continuous_const).norm) continuous_const
  have hU₁ : (1 : ∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletionIntegers F)ˣ) ∈ U := by
    simpa only [U, Set.mem_setOf_eq, map_one, Units.val_one, sub_self, norm_zero] using h₂pos
  have hU_nhds := hU.mem_nhds hU₁
  rw [nhds_pi, Filter.mem_pi'] at hU_nhds
  obtain ⟨s, t, ht, hst⟩ := hU_nhds
  have hs₁ (w : HeightOneSpectrum (𝓞 F)) : 1 ∈ t w := mem_of_mem_nhds (ht w)
  have hfin (w : HeightOneSpectrum (𝓞 F)) : IsOfFinOrder (f (Pi.mulSingle w (a w))) := by
    by_cases he : w = v
    · subst w
      simp [ha, IsOfFinOrder.one]
    · let g := f.comp (MonoidHom.mulSingle (fun i => (i.adicCompletionIntegers F)ˣ) w)
      have hg : Continuous g := hf.comp (continuous_mulSingle (A := fun i : HeightOneSpectrum (𝓞 F) => (i.adicCompletionIntegers F)ˣ) w)
      exact away_single_finOrder v w hv (hunique w he) g hg (a w) (hnear w)
  have hout (w : HeightOneSpectrum (𝓞 F)) (hw : w ∉ s) : f (Pi.mulSingle w (a w)) = 1 := by
    have hmem : Pi.mulSingle w (a w) ∈ (↑s : Set (HeightOneSpectrum (𝓞 F))).pi t := by
      intro i hi
      rw [Pi.mulSingle_eq_of_ne (show i ≠ w from fun e => hw (e ▸ hi))]
      exact hs₁ i
    have hsmall := hst hmem
    obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp (hfin w)
    exact Units.ext (close_torsion_eq_one h₂ hsmall hn (by
      simpa using congrArg (fun x : (v.adicCompletion F)ˣ => (x : v.adicCompletion F)) he))
  have hap : HasProd (fun w => Pi.mulSingle w (a w)) a := by
    apply Pi.hasProd.mpr
    intro w
    refine (hasProd_pi_single w (a w)).congr_fun fun i => ?_
    rcases eq_or_ne i w with rfl | hi
    · simp
    · simp [Pi.mulSingle_eq_of_ne, hi, Ne.symm hi]
  have hprod := hap.map f hf
  have htprod : Tendsto (fun l : Finset (HeightOneSpectrum (𝓞 F)) =>
      ∏ w ∈ l, f (Pi.mulSingle w (a w))) atTop (𝓝 (∏ w ∈ s, f (Pi.mulSingle w (a w)))) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨s, fun l hl => ?_⟩)
    exact Finset.prod_subset hl (fun w _ hws => hout w hws)
  rw [tendsto_nhds_unique hprod htprod]
  exact Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one (fun w _ => hfin w)
end

section
variable {F : Type*} [Field F] [NumberField F]

private abbrev FiniteIntegerUnits (F : Type*) [Field F] [NumberField F] :=
  ∀ w : HeightOneSpectrum (𝓞 F), (w.adicCompletionIntegers F)ˣ

private def finiteIntegerAdele (a : ∀ w : HeightOneSpectrum (𝓞 F),
    w.adicCompletionIntegers F) : FiniteAdeleRing (𝓞 F) F :=
  ⟨fun w => (a w : w.adicCompletion F), Filter.Eventually.of_forall fun w => (a w).2⟩

private theorem continuous_finiteIntegerAdele :
    Continuous (finiteIntegerAdele (F := F)) := by
  let l (a : ∀ w : HeightOneSpectrum (𝓞 F), w.adicCompletionIntegers F) :
      Πʳ w : HeightOneSpectrum (𝓞 F), [w.adicCompletion F, w.adicCompletionIntegers F]_[⊤] :=
    ⟨fun w => (a w : w.adicCompletion F), Filter.Eventually.of_forall fun w => (a w).2⟩
  have hl : Continuous l := RestrictedProduct.continuous_rng_of_top.mpr
    (continuous_pi fun w => continuous_subtype_val.comp (continuous_apply w))
  exact (RestrictedProduct.continuous_inclusion (show Filter.cofinite ≤ ⊤ from le_top)).comp hl

set_option maxHeartbeats 1200000 in
private noncomputable def integerUnitIdeles : FiniteIntegerUnits F →* Ideles F where
  toFun a := MulEquiv.prodUnits.symm (1, RestrictedProduct.mkUnit
    (fun w => Units.map (w.adicCompletionIntegers F).subtype.toMonoidHom (a w))
    (Filter.Eventually.of_forall fun w => ⟨(a w).val.property, (a w).inv.property⟩))
  map_one' := by
    apply Units.ext
    apply Prod.ext
    · rfl
    · apply FiniteAdeleRing.ext
      intro w
      rfl
  map_mul' a b := by
    apply Units.ext
    apply Prod.ext
    · exact (one_mul (1 : InfiniteAdeleRing F)).symm
    · apply FiniteAdeleRing.ext
      intro w
      rfl

set_option maxHeartbeats 1200000 in
private theorem continuous_integerUnitIdeles : Continuous (integerUnitIdeles (F := F)) := by
  apply Homeomorph.prodUnits.symm.continuous.comp
  apply continuous_const.prodMk
  apply Units.continuous_iff.mpr
  exact ⟨continuous_finiteIntegerAdele.comp (continuous_pi fun w =>
    Units.continuous_val.comp (continuous_apply w)),
    continuous_finiteIntegerAdele.comp (continuous_pi fun w =>
    Units.continuous_coe_inv.comp (continuous_apply w))⟩

set_option maxHeartbeats 1200000 in
private theorem ideles_single (w : HeightOneSpectrum (𝓞 F))
    (u : (w.adicCompletionIntegers F)ˣ) :
    letI := Classical.decEq (HeightOneSpectrum (𝓞 F))
    integerUnitIdeles (Pi.mulSingle w u) = localUnitIdele F w u := rfl

private noncomputable def globalLocals (u : (𝓞 F)ˣ) : FiniteIntegerUnits F :=
  fun w => Units.map (algebraMap (𝓞 F) (w.adicCompletionIntegers F)).toMonoidHom u

private theorem globalLocals_near (u : (𝓞 F)ˣ) (w : HeightOneSpectrum (𝓞 F)) :
    ∃ m : ℕ, 0 < m ∧
      ‖((↑(globalLocals u w ^ m) : w.adicCompletionIntegers F) : w.adicCompletion F) - 1‖ < 1 := by
  letI : Finite (𝓞 F ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  let u₀ := Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom u
  refine ⟨orderOf u₀, orderOf_pos u₀, ?_⟩
  have he₀ : (Ideal.Quotient.mk w.asIdeal) ((u ^ orderOf u₀ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
    exact congrArg Units.val (show Units.map (Ideal.Quotient.mk w.asIdeal).toMonoidHom
      (u ^ orderOf u₀) = 1 by rw [map_pow]; exact pow_orderOf_eq_one u₀)
  have hm : (↑(u ^ orderOf u₀) : 𝓞 F) - 1 ∈ w.asIdeal := by
    apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rwa [map_sub, map_one, sub_eq_zero]
  have he := (FinitePlace.norm_lt_one_iff_mem F w _).mpr hm
  let e := (FinitePlace.embedding w).comp (algebraMap (𝓞 F) F)
  change ‖e (_ - 1)‖ < 1 at he
  rw [map_sub, map_one] at he
  unfold globalLocals
  rw [← map_pow]
  exact he

set_option maxHeartbeats 1200000 in
private theorem global_idele_split (u : (𝓞 F)ˣ) :
    let uF := Units.map (algebraMap (𝓞 F) F).toMonoidHom u
    let uArch := Units.map (algebraMap F (InfiniteAdeleRing F)).toMonoidHom uF
    Units.map (algebraMap F (AdeleRing (𝓞 F) F)).toMonoidHom uF =
      archimedeanUnits F uArch * integerUnitIdeles (globalLocals u) := by
  intro uF uArch
  apply Units.ext
  apply Prod.ext
  · change (uArch : InfiniteAdeleRing F) = (uArch : InfiniteAdeleRing F) * 1
    rw [mul_one]
  · apply FiniteAdeleRing.ext
    intro w
    change (FinitePlace.embedding w (uF : F)) =
      1 * ((globalLocals u w : w.adicCompletionIntegers F) : w.adicCompletion F)
    rw [one_mul]
    rfl

set_option maxHeartbeats 1200000 in
private theorem globalLocals_injective (w : HeightOneSpectrum (𝓞 F)) :
    Function.Injective (fun u : (𝓞 F)ˣ =>
      Units.map (w.adicCompletionIntegers F).subtype.toMonoidHom (globalLocals u w)) := by
  let e := (FinitePlace.embedding w).comp (algebraMap (𝓞 F) F)
  change Function.Injective (Units.map e.toMonoidHom)
  apply Units.map_injective
  intro x y h
  apply FaithfulSMul.algebraMap_injective (𝓞 F) F
  apply (FinitePlace.embedding w).injective
  exact h
end

section
variable (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {8} ℚ K]

private theorem one_prime_over_two :
    ∃ v : HeightOneSpectrum (𝓞 K), (2 : 𝓞 K) ∈ v.asIdeal ∧
      ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → (2 : 𝓞 K) ∉ w.asIdeal := by
  letI : IsCyclotomicExtension {2 ^ (2 + 1)} ℚ K := inferInstanceAs (IsCyclotomicExtension {8} ℚ K)
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 8 ℚ K) (2 ^ (2 + 1)) :=
    IsCyclotomicExtension.zeta_spec 8 ℚ K
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨Ideal.span {hζ.toInteger - 1},
      IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one 2 2 hζ,
      IsCyclotomicExtension.Rat.span_zeta_sub_one_ne_bot 2 2 hζ⟩
  refine ⟨v, IsCyclotomicExtension.Rat.p_mem_span_zeta_sub_one 2 2 hζ, ?_⟩
  intro w hw hw₂
  letI : w.asIdeal.IsPrime := w.isPrime
  letI : w.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    refine Ideal.IsMaximal.eq_of_le (Int.ideal_span_isMaximal_of_prime 2) Ideal.IsPrime.ne_top' ?_
    rwa [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_ofNat]
  exact hw (HeightOneSpectrum.ext
    (IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver 2 2 K hζ w.asIdeal))

private theorem arch_units_connected (F : Type*) [Field F] [IsTotallyComplex F] :
    ConnectedSpace (InfiniteAdeleRing F)ˣ := by
  open InfinitePlace.Completion in
  letI (w : InfinitePlace F) : ConnectedSpace (w.Completion)ˣ := by
    let ew := isometryEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)
    let g := (ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)).symm
    have hg : Continuous g := ew.symm.continuous
    exact (Units.mapEquiv g.toMulEquiv).surjective.connectedSpace (hg.units_map _)
  exact ContinuousMulEquiv.piUnits.symm.surjective.connectedSpace
    ContinuousMulEquiv.piUnits.continuous_invFun

private theorem K_totally_complex : IsTotallyComplex K :=
  IsCyclotomicExtension.Rat.isTotallyComplex K (n := 8) (by decide)

set_option maxHeartbeats 1200000 in
private theorem K_infinite_unit : ∃ u : (𝓞 K)ˣ, ¬ IsOfFinOrder u := by
  letI := K_totally_complex K
  have hdim : Module.finrank ℚ K = 4 := by
    rw [IsCyclotomicExtension.Rat.finrank (k := 8)]
    decide
  have hc := IsTotallyComplex.finrank (K := K)
  have hcr := IsTotallyComplex.nrRealPlaces_eq_zero (K := K)
  have hr : 0 < NumberField.Units.rank K := by
    rw [NumberField.Units.rank, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces, hcr]
    omega
  let i : Fin (NumberField.Units.rank K) := ⟨0, hr⟩
  refine ⟨NumberField.Units.fundSystem K i, fun h => ?_⟩
  have hh : NumberField.Units.fundSystem K i ∈ NumberField.Units.torsion K :=
    (CommGroup.mem_torsion _).mpr h
  have he := (NumberField.Units.dirichletUnitTheorem.logEmbedding_eq_zero_iff).mpr hh
  rw [NumberField.Units.logEmbedding_fundSystem] at he
  exact (NumberField.Units.basisUnitLattice K).ne_zero i (Subtype.ext he)

end

set_option maxHeartbeats 1200000 in
private theorem globalUnitObstruction (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {8} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (hvu : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → (2 : 𝓞 K) ∉ w.asIdeal)
    (g : Ideles K →* (v.adicCompletion K)ˣ) (hg : Continuous g)
    (hkill : ∀ x : Ideles K, x ∈ ideleClassDenominator K → g x = 1)
    (hloc : ∀ x : (v.adicCompletionIntegers K)ˣ, g (localUnitIdele K v x) =
      Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom x) : False := by
  classical
  let χ := Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom
  obtain ⟨u, hu⟩ := K_infinite_unit K
  let uK := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  let uArch := Units.map (algebraMap K (InfiniteAdeleRing K)).toMonoidHom uK
  let d := Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom uK
  have hd : g d = 1 := by
    apply hkill
    apply (Subgroup.le_topologicalClosure _)
    exact Subgroup.mem_sup_left (show d ∈ (Units.map
      (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom).range from ⟨uK, rfl⟩)
  letI := K_totally_complex K
  letI := arch_units_connected K
  have hArch : g (archimedeanUnits K uArch) = 1 := by
    apply hkill
    apply (Subgroup.le_topologicalClosure _)
    apply Subgroup.mem_sup_right
    refine ⟨uArch, ?_, rfl⟩
    change uArch ∈ connectedComponent 1
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  let a := globalLocals u
  have hsplit : d = archimedeanUnits K uArch * integerUnitIdeles a := global_idele_split u
  let f := g.comp (integerUnitIdeles (F := K))
  have hf : Continuous f := hg.comp continuous_integerUnitIdeles
  have ha : f a = 1 := by
    rw [hsplit, map_mul, hArch, one_mul] at hd
    exact hd
  let b := a / Pi.mulSingle v (a v)
  have hb : b v = 1 := by simp [b]
  have hnear (w : HeightOneSpectrum (𝓞 K)) :
      ∃ m : ℕ, 0 < m ∧
        ‖((↑(b w ^ m) : w.adicCompletionIntegers K) : w.adicCompletion K) - 1‖ < 1 := by
    rcases eq_or_ne w v with rfl | hw
    · exact ⟨1, Nat.one_pos, by simp only [hb, one_pow, Units.val_one, OneMemClass.coe_one,
          sub_self, norm_zero, zero_lt_one]⟩
    · have hw' : b w = a w := by
        simp [b, Pi.mulSingle_eq_of_ne hw]
      rw [hw']
      exact globalLocals_near u w
  have hfinit := awayOfFinOrder v hv hvu f hf b hb hnear
  have hfb : f b = (χ (a v))⁻¹ := by
    change f (a / Pi.mulSingle v (a v)) = _
    rw [map_div, ha, one_div]
    congr 1
    change g (integerUnitIdeles (Pi.mulSingle v (a v))) = χ (a v)
    rw [ideles_single]
    exact hloc (a v)
  have hfu : IsOfFinOrder (χ (a v)) := by
    rwa [hfb, isOfFinOrder_inv_iff] at hfinit
  apply hu
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp hfu
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, globalLocals_injective v ?_⟩
  change χ (globalLocals (u ^ n) v) = χ (globalLocals 1 v)
  simpa [a, globalLocals, map_pow] using he

universe w

private theorem small_adicCompletion {F : Type*} [Field F] [NumberField F] [Small.{w} F]
    (v : HeightOneSpectrum (𝓞 F)) : Small.{w} (v.adicCompletion F) := by
  let A := WithVal (v.valuation F)
  letI : Small.{w} A := small_of_injective (WithVal.equiv (v.valuation F)).injective
  letI : Small.{w} (Filter A) :=
    small_of_injective (f := Filter.sets) (fun _ _ => Filter.filter_eq)
  letI : Small.{w} (CauchyFilter A) := by
    unfold CauchyFilter
    infer_instance
  letI : Small.{w} ((v.valuation F).Completion) := by
    change Small.{w} (UniformSpace.Completion A)
    unfold UniformSpace.Completion SeparationQuotient
    infer_instance
  exact small_of_injective (HeightOneSpectrum.adicCompletion.equivCompletion F v).injective

private theorem cyclotomic_of_ringEquiv {K : Type*} [Field K] [CharZero K]
    (e : CyclotomicField 8 ℚ ≃+* K) : IsCyclotomicExtension {8} ℚ K := by
  letI : NeZero ((8 : ℕ) : ℚ) := ⟨by norm_num⟩
  letI : IsCyclotomicExtension {8} ℚ (CyclotomicField 8 ℚ) :=
    CyclotomicField.isCyclotomicExtension 8 ℚ
  exact IsCyclotomicExtension.equiv {8} ℚ (CyclotomicField 8 ℚ) e.toRatAlgEquiv

set_option maxHeartbeats 1200000 in
private theorem no_extension_at_two (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {8} ℚ K]
    (v : HeightOneSpectrum (𝓞 K)) (hv : (2 : 𝓞 K) ∈ v.asIdeal)
    (hvu : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ v → (2 : 𝓞 K) ∉ w.asIdeal)
    (h : ∀ (E : Type w) [Field E] [Algebra (v.adicCompletion K) E]
      [FiniteDimensional (v.adicCompletion K) E],
      letI : MetricSpace E := spectralNorm.metricSpace (v.adicCompletion K) E
      ∀ (χ : (v.adicCompletionIntegers K)ˣ →* Eˣ), Continuous χ →
        ∃ ε : (Ideles K ⧸ ideleClassDenominator K) →* Eˣ, Continuous ε ∧
          ∀ u, ε (QuotientGroup.mk' (ideleClassDenominator K) (localUnitIdele K v u)) = χ u)
    (hSmall : Small.{w} K) : False := by
  classical
  let L := v.adicCompletion K
  -- The coefficient field may be in a different universe from the number field.
  letI : Small.{w} K := hSmall
  obtain ⟨E, ⟨eCopy⟩⟩ := (small_adicCompletion v : Small.{w} L).equiv_small
  letI : Field E := eCopy.symm.field
  letI : Algebra L E := eCopy.symm.algebra L
  let e : L ≃ₐ[L] E := (eCopy.symm.algEquiv L).symm
  letI : FiniteDimensional L E := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  specialize h E
  letI : MetricSpace E := spectralNorm.metricSpace L E
  have he : Isometry e := Isometry.of_dist_eq fun x y => by
    change spectralNorm L E (e x - e y) = dist x y
    rw [← map_sub]
    have hmap (z : L) : e z = algebraMap L E z := by
      simpa only [Algebra.algebraMap_self_apply] using e.commutes z
    rw [hmap, spectralNorm_extends, dist_eq_norm]
  have heSymm : Isometry e.symm := Isometry.of_dist_eq fun x y => by
    rw [← he.dist_eq (e.symm x) (e.symm y), e.apply_symm_apply, e.apply_symm_apply]
  have he' : Continuous e.symm := heSymm.continuous
  let χ₀ := Units.map (v.adicCompletionIntegers K).subtype.toMonoidHom
  let χ := (Units.map e.toMonoidHom).comp χ₀
  have hc : Continuous χ := (he.continuous.units_map e.toMonoidHom).comp
    (continuous_subtype_val.units_map (v.adicCompletionIntegers K).subtype.toMonoidHom)
  obtain ⟨ε, hε, hεχ⟩ := h χ hc
  let g := (Units.map e.symm.toMonoidHom).comp (ε.comp (QuotientGroup.mk' (ideleClassDenominator K)))
  have hg : Continuous g := (he'.units_map e.symm.toMonoidHom).comp
    (hε.comp QuotientGroup.continuous_mk)
  have hloc (u : (v.adicCompletionIntegers K)ˣ) : g (localUnitIdele K v u) = χ₀ u := by
    change Units.map e.symm.toMonoidHom (ε _) = _
    rw [hεχ]
    exact Units.ext (e.symm_apply_apply _)
  have hkill (x : Ideles K) (hx : x ∈ ideleClassDenominator K) : g x = 1 := by
    change Units.map e.symm.toMonoidHom
      (ε (QuotientGroup.mk' (ideleClassDenominator K) x)) = 1
    rw [show QuotientGroup.mk' (ideleClassDenominator K) x = 1 from
      (QuotientGroup.eq_one_iff x).mpr hx, map_one, map_one]
  exact globalUnitObstruction K v hv hvu g hg hkill hloc

private theorem small_of_equiv_cyclotomic (K : Type*) (e : K ≃ CyclotomicField 8 ℚ) :
    Small.{w} K :=
  Small.mk' (e.trans Equiv.ulift.{w}.symm)

set_option maxHeartbeats 1200000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233885.main) := by
  classical
  intro h
  let K := ULift (CyclotomicField 8 ℚ)
  let eK : CyclotomicField 8 ℚ ≃+* K := ULift.ringEquiv.symm
  letI : CharZero K := charZero_of_injective_ringHom (f := eK.toRingHom) eK.injective
  letI hCyclo := cyclotomic_of_ringEquiv eK
  letI : NumberField K := IsCyclotomicExtension.numberField {8} ℚ K
  specialize h K
  obtain ⟨v, hv, hvu⟩ := @one_prime_over_two K _ _ hCyclo
  exact @no_extension_at_two K _ _ hCyclo v hv hvu (h v)
    (small_of_equiv_cyclotomic K eK.symm.toEquiv)
