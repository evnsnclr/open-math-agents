import OMAStatements.S_mo_414931

/-
Crux (uniform quadratic cancellation). For every integer k ≠ 0 and every real
ε > 0, there is a natural M such that for every positive modulus N ≥ M
and every b : ZMod N,
  ‖(∑ x : ZMod N, ZMod.stdAddChar ((k : ZMod N) * x^2 + b * x)) / (N : ℂ)‖ < ε.
The finite bound for the square of the unnormalized norm is N * (2*k).natAbs.
Construction: the cyclic quadratic example in Gowers, arXiv:2004.07598, §1,
linked in the MathOverflow discussion.
-/

namespace OMA.MO414931

open Filter Finset AddChar
open scoped BigOperators ComplexConjugate ENNReal
open OMA.S_mo_414931 (fourAPCount FourierPseudorandom)

private theorem char_norm {N : ℕ} [NeZero N] (x : ZMod N) :
    ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

private theorem char_conj {N : ℕ} [NeZero N] (x : ZMod N) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, ← Circle.coe_inv_eq_conj,
    AddChar.map_neg_eq_inv]

private theorem sum_char {N : ℕ} [NeZero N] (a : ZMod N) :
    ∑ x : ZMod N, ZMod.stdAddChar (a * x) = if a = 0 then (N : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

private theorem card_mul_zero_nat {N : ℕ} [NeZero N] {m : ℕ} (hm : 0 < m) :
    (Finset.univ.filter fun x : ZMod N => (m : ZMod N) * x = 0).card ≤ m := by
  classical
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hd (x : ZMod N) (hx : (m : ZMod N) * x = 0) : N ∣ m * x.val := by
    have H : ((m * x.val : ℕ) : ZMod N) = 0 := by
      rwa [Nat.cast_mul, ZMod.natCast_zmod_val]
    apply Nat.dvd_of_mod_eq_zero
    rw [← ZMod.val_natCast, H, ZMod.val_zero]
  have hmul (x : ZMod N) (hx : (m : ZMod N) * x = 0) :
      m * x.val / N * N = m * x.val :=
    Nat.div_mul_cancel (hd x hx)
  apply le_trans ?_ (Finset.card_range m).le
  apply Finset.card_le_card_of_injOn (fun x : ZMod N => m * x.val / N)
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_range]
    exact (Nat.div_lt_iff_lt_mul hN).2 (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) hm)
  · intro x hx y hy h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h' := congrArg (fun z : ℕ => z * N) h
    change m * x.val / N * N = m * y.val / N * N at h'
    rw [hmul x hx, hmul y hy] at h'
    have hv := Nat.eq_of_mul_eq_mul_left hm h'
    rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, hv]

private theorem card_mul_zero_int {N : ℕ} [NeZero N] {m : ℤ} (hm : m ≠ 0) :
    (Finset.univ.filter fun x : ZMod N => (m : ZMod N) * x = 0).card ≤ m.natAbs := by
  cases m with
  | ofNat m =>
      have hm' : m ≠ 0 := fun h => hm (by simp [h])
      simpa using card_mul_zero_nat (N := N) (Nat.pos_of_ne_zero hm')
  | negSucc m =>
      have he : (Int.negSucc m : ZMod N) = -((m+1 : ℕ) : ZMod N) := by
        simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      simpa only [he, neg_mul, neg_eq_zero, Int.natAbs_negSucc] using
        card_mul_zero_nat (N := N) (m := m+1) (Nat.succ_pos m)

private theorem quadratic_bound {N : ℕ} [NeZero N] {k : ℤ} (hk : k ≠ 0) (b : ZMod N) :
    ‖∑ x : ZMod N, ZMod.stdAddChar ((k : ZMod N) * x^2 + b * x)‖ ^ 2 ≤
      (N : ℝ) * ((2*k).natAbs : ℝ) := by
  classical
  let p (x : ZMod N) := (k : ZMod N) * x^2 + b * x
  let a : ZMod N := (2*k : ℤ)
  let q (h : ZMod N) := ZMod.stdAddChar (p h)
  have hdiff (x h : ZMod N) : p (x + h) - p x = (a * h) * x + p h := by
    simp only [p, a, Int.cast_mul, Int.cast_ofNat]
    ring
  have hsq :
      ((‖∑ x, ZMod.stdAddChar (p x)‖ ^ 2 : ℝ) : ℂ) =
        ∑ h : ZMod N, q h * (if a*h = 0 then (N : ℂ) else 0) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum, char_conj, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    rw [Finset.sum_comm]
    calc
      (∑ x : ZMod N, ∑ y : ZMod N, ZMod.stdAddChar (p y - p x)) =
          ∑ x : ZMod N, ∑ h : ZMod N, ZMod.stdAddChar (p (x + h) - p x) := by
        apply Finset.sum_congr rfl
        intro x _
        exact (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl).symm
      _ = ∑ h : ZMod N, ∑ x : ZMod N, q h * ZMod.stdAddChar ((a*h)*x) := by
        rw [Finset.sum_comm]
        simp_rw [hdiff, AddChar.map_add_eq_mul, q]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = _ := by simp_rw [← Finset.mul_sum, sum_char]
  calc
    _ = ‖∑ h : ZMod N, q h * (if a*h = 0 then (N : ℂ) else 0)‖ := by
      rw [← hsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    _ ≤ ∑ h : ZMod N, ‖q h * (if a*h = 0 then (N : ℂ) else 0)‖ :=
      norm_sum_le _ _
    _ = ((Finset.univ.filter fun h : ZMod N => a*h = 0).card : ℝ) * N := by
      simp only [norm_mul, q, char_norm, one_mul]
      simp_rw [apply_ite norm, Complex.norm_natCast, norm_zero, ← Finset.sum_filter]
      simp [nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm (N : ℝ)]
      gcongr
      exact_mod_cast card_mul_zero_int (N := N) (m := 2*k) (mul_ne_zero (by norm_num) hk)

private theorem quadratic_small {k : ℤ} (hk : k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ b : ZMod (j+1),
      ‖(∑ x : ZMod (j+1), ZMod.stdAddChar ((k : ZMod (j+1)) * x^2 + b * x)) /
        ((j+1 : ℕ) : ℂ)‖ < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (((2*k).natAbs : ℝ) / ε^2)
  filter_upwards [eventually_ge_atTop M] with j hj b
  have hN : (0 : ℝ) < ((j+1 : ℕ) : ℝ) := by positivity
  have hlt : ((2*k).natAbs : ℝ) < ε^2 * ((j+1 : ℕ) : ℝ) := by
    have hMj : (M : ℝ) ≤ ((j+1 : ℕ) : ℝ) := by exact_mod_cast hj.trans (Nat.le_succ _)
    simpa only [mul_comm (ε^2)] using (div_lt_iff₀ (sq_pos_of_pos hε)).mp (hM.trans_le hMj)
  rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hN]
  have hq := quadratic_bound hk b
  by_contra! hn
  have hsq : (ε * ((j+1 : ℕ) : ℝ))^2 ≤
      ‖∑ x : ZMod (j+1), ZMod.stdAddChar ((k : ZMod (j+1)) * x^2 + b * x)‖^2 :=
    pow_le_pow_left₀ (by positivity) hn 2
  have h := mul_lt_mul_of_pos_left hlt hN
  nlinarith only [hsq, hq, h]

private theorem quadratic_pair_small_left (a b c : ℤ) (ha : a ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      ‖(∑ y : ZMod (j+1), ∑ x : ZMod (j+1),
        ZMod.stdAddChar ((a : ZMod (j+1))*x^2 + (b : ZMod (j+1))*y*x +
          (c : ZMod (j+1))*y^2)) / ((j+1 : ℕ) : ℂ)^2‖ < ε := by
  filter_upwards [quadratic_small ha hε] with j hj
  let N := j+1
  change ‖(∑ y : ZMod N, ∑ x : ZMod N,
    ZMod.stdAddChar ((a : ZMod N)*x^2 + (b : ZMod N)*y*x +
      (c : ZMod N)*y^2)) / (N : ℂ)^2‖ < ε
  have hN : 0 < (N : ℝ) := by dsimp [N]; positivity
  rw [norm_div, norm_pow, Complex.norm_natCast, div_lt_iff₀ (sq_pos_of_pos hN)]
  calc
    _ ≤ ∑ y : ZMod N, ‖∑ x : ZMod N, ZMod.stdAddChar
        ((a : ZMod N)*x^2 + (b : ZMod N)*y*x + (c : ZMod N)*y^2)‖ := norm_sum_le _ _
    _ < ∑ _y : ZMod N, ε * (N : ℝ) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro y _
      have hy := hj ((b : ZMod N)*y)
      rw [norm_div, Complex.norm_natCast, div_lt_iff₀ hN] at hy
      have he (x : ZMod N) : ZMod.stdAddChar
          ((a : ZMod N)*x^2 + (b : ZMod N)*y*x + (c : ZMod N)*y^2) =
          ZMod.stdAddChar ((a : ZMod N)*x^2 + (b : ZMod N)*y*x) *
            ZMod.stdAddChar ((c : ZMod N)*y^2) := AddChar.map_add_eq_mul ..
      simp_rw [he, ← Finset.sum_mul, norm_mul, char_norm, mul_one]
      exact hy
    _ = _ := by simp [ZMod.card, nsmul_eq_mul]; ring

private theorem quadratic_pair_small (a b c : ℤ) (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      ‖(∑ y : ZMod (j+1), ∑ x : ZMod (j+1),
        ZMod.stdAddChar ((a : ZMod (j+1))*x^2 + (b : ZMod (j+1))*y*x +
          (c : ZMod (j+1))*y^2)) / ((j+1 : ℕ) : ℂ)^2‖ < ε := by
  by_cases ha : a = 0
  · by_cases hc : c = 0
    · have hb : b ≠ 0 := by tauto
      have habc : a+b+c ≠ 0 := by simpa [ha, hc] using hb
      filter_upwards [quadratic_pair_small_left (a+b+c) (b+2*c) c habc hε] with j hj
      have he :
          (∑ y : ZMod (j+1), ∑ x : ZMod (j+1),
            ZMod.stdAddChar ((a : ZMod (j+1))*x^2 + (b : ZMod (j+1))*y*x +
              (c : ZMod (j+1))*y^2)) =
          ∑ y : ZMod (j+1), ∑ x : ZMod (j+1),
            ZMod.stdAddChar (((a+b+c : ℤ) : ZMod (j+1))*x^2 +
              ((b+2*c : ℤ) : ZMod (j+1))*y*x + (c : ZMod (j+1))*y^2) := by
        rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x _
        apply Fintype.sum_equiv (Equiv.subRight x)
        intro y
        change ZMod.stdAddChar _ = ZMod.stdAddChar
          (((a+b+c : ℤ) : ZMod (j+1))*x^2 +
            ((b+2*c : ℤ) : ZMod (j+1))*(y-x)*x + (c : ZMod (j+1))*(y-x)^2)
        congr 1
        push_cast
        ring
      rwa [he]
    · filter_upwards [quadratic_pair_small_left c b a hc hε] with j hj
      rw [Finset.sum_comm]
      have he (x y : ZMod (j+1)) :
          (a : ZMod (j+1))*y^2 + (b : ZMod (j+1))*x*y + (c : ZMod (j+1))*x^2 =
          (c : ZMod (j+1))*x^2 + (b : ZMod (j+1))*y*x + (a : ZMod (j+1))*y^2 := by ring
      simpa only [he] using hj
  · exact quadratic_pair_small_left a b c ha hε

noncomputable section

open MeasureTheory Set
open UnitAddTorus (mFourier)

private def quadPoint {N : ℕ} [NeZero N] (x : ZMod N) : UnitAddCircle :=
  ZMod.toAddCircle (x^2)

private def triplePoint {N : ℕ} [NeZero N] (p : ZMod N × ZMod N) : UnitAddTorus (Fin 3) :=
  fun i => quadPoint (p.1 + (i.val : ZMod N) * p.2)

private def fourthPoint (t : UnitAddTorus (Fin 3)) : UnitAddCircle :=
  t 0 - (3 : ℕ) • t 1 + (3 : ℕ) • t 2

private theorem fourthPoint_triple {N : ℕ} [NeZero N] (x r : ZMod N) :
    fourthPoint (triplePoint (x,r)) = quadPoint (x + 3*r) := by
  simp only [fourthPoint, triplePoint, quadPoint, ← map_nsmul, ← map_sub, ← map_add]
  congr 1
  simp [nsmul_eq_mul]
  ring

private theorem fourier_quadPoint {N : ℕ} [NeZero N] (k : ℤ) (x : ZMod N) :
    fourier k (quadPoint x) = ZMod.stdAddChar ((k : ZMod N) * x^2) := by
  rw [fourier_apply, quadPoint, ← map_zsmul, zsmul_eq_mul]
  rfl

private theorem mFourier_triplePoint {N : ℕ} [NeZero N]
    (k : Fin 3 → ℤ) (x r : ZMod N) :
    mFourier k (triplePoint (x,r)) =
      ZMod.stdAddChar ((((k 0+k 1+k 2 : ℤ) : ZMod N)*x^2) +
        (((2*k 1+4*k 2 : ℤ) : ZMod N)*x*r) +
        (((k 1+4*k 2 : ℤ) : ZMod N)*r^2)) := by
  simp only [mFourier, ContinuousMap.coe_mk, triplePoint, fourier_quadPoint,
    Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, ← AddChar.map_add_eq_mul]
  congr 1
  norm_num
  ring

private theorem triple_cancellation (k : Fin 3 → ℤ) (hk : k ≠ 0) :
    Tendsto (fun j : ℕ =>
      (∑ p : ZMod (j+1) × ZMod (j+1), mFourier k (triplePoint p)) /
        ((j+1 : ℕ) : ℂ)^2) atTop (nhds 0) := by
  have hk' : k 0+k 1+k 2 ≠ 0 ∨ 2*k 1+4*k 2 ≠ 0 ∨ k 1+4*k 2 ≠ 0 := by
    by_contra! h
    apply hk
    ext i
    fin_cases i
    · change k 0 = 0
      linarith [h.1,h.2.1,h.2.2]
    · change k 1 = 0
      linarith [h.1,h.2.1,h.2.2]
    · change k 2 = 0
      linarith [h.1,h.2.1,h.2.2]
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [quadratic_pair_small _ _ _ hk' hε] with j hj
  rw [dist_zero_right, ← Finset.univ_product_univ, Finset.sum_product, Finset.sum_comm]
  simp_rw [mFourier_triplePoint]
  convert hj using 1
  congr 2
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ring

private theorem eventually_small_of_dense_span {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {K : ℕ → Type*} (L : (j : ℕ) → K j → E →ₗ[ℂ] ℂ)
    (hbound : ∀ j k f, ‖L j k f‖ ≤ 2 * ‖f‖) {S : Set E}
    (hdense : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (hS : ∀ f ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ k, ‖L j k f‖ < ε)
    (f : E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ k, ‖L j k f‖ < ε := by
  have hspan (g : E) (hg : g ∈ Submodule.span ℂ S) :
      ∀ η > (0 : ℝ), ∀ᶠ j in atTop, ∀ k, ‖L j k g‖ < η := by
    induction hg using Submodule.span_induction with
    | mem g hg => exact hS g hg
    | zero => exact fun η hη => Eventually.of_forall (fun _ _ => by simpa using hη)
    | add g h hg hh ihg ihh =>
      intro η hη
      filter_upwards [ihg (η/2) (by positivity), ihh (η/2) (by positivity)] with j h₁ h₂ k
      rw [map_add]
      exact (norm_add_le _ _).trans_lt (by linarith [h₁ k, h₂ k])
    | smul a g hg ihg =>
      intro η hη
      filter_upwards [ihg (η/(‖a‖+1)) (by positivity)] with j hj k
      rw [map_smul, norm_smul]
      have H := (lt_div_iff₀ (by positivity : 0 < ‖a‖+1)).mp (hj k)
      nlinarith only [H, norm_nonneg (L j k g)]
  have hf : f ∈ closure (↑(Submodule.span ℂ S) : Set E) := by
    rw [← Submodule.topologicalClosure_coe, hdense]
    trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 hf (ε/4) (by positivity)
  rw [dist_eq_norm] at hd
  filter_upwards [hspan g hg (ε/2) (by positivity)] with j hj k
  have he : L j k f = L j k (f-g) + L j k g := by rw [← map_add, sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans_lt (by linarith [hbound j k (f-g), hj k])

private def empirical {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    (p : ι → X) : ProbabilityMeasure X :=
  ⟨(Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (p i),
    ⟨by
      rw [Measure.smul_apply, Measure.finsetSum_apply]
      have h : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [ENNReal.inv_mul_cancel, h]⟩⟩

private theorem integral_empirical {ι X : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace X]
    [MeasurableSingletonClass X] (p : ι → X) (f : X → ℂ) :
    ∫ x, f x ∂(empirical p : Measure X) = (∑ i, f (p i)) / (Fintype.card ι : ℂ) := by
  change ∫ x, f x ∂((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (p i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp [integral_dirac, div_eq_mul_inv, mul_comm]

open scoped Classical in
private theorem empirical_real {ι X : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace X] (p : ι → X) {s : Set X} (hs : MeasurableSet s) :
    (empirical p : Measure X).real s =
      ((Finset.univ.filter fun i => p i ∈ s).card : ℝ) / Fintype.card ι := by
  classical
  unfold Measure.real
  change (((Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (p i)) s).toReal = _
  rw [Measure.smul_apply, Measure.finsetSum_apply]
  simp_rw [Measure.dirac_apply' _ hs, Set.indicator_apply, Pi.one_apply, ← Finset.sum_filter]
  simp [ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv, mul_comm]

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

private def torusMeasure (d : Type*) [Fintype d] : ProbabilityMeasure (UnitAddTorus d) :=
  ⟨volume, inferInstance⟩

private def integralLinear {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) :
    C(X, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂(μ : Measure X)
  map_add' f g := by
    exact integral_add (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' a f := integral_smul a _

private theorem integralLinear_bound {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) (f : C(X, ℂ)) : ‖integralLinear μ f‖ ≤ ‖f‖ := by
  change ‖∫ x, f x ∂(μ : Measure X)‖ ≤ ‖f‖
  simpa using
    (norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
      (Filter.Eventually.of_forall f.norm_coe_le_norm))

private theorem integral_fourier_ne {k : ℤ} (hk : k ≠ 0) :
    ∫ x : UnitAddCircle, fourier k x = 0 := by
  exact integral_eq_zero_of_add_right_eq_neg (μ := volume)
    (fourier_add_half_inv_index hk one_pos)

private theorem integral_mFourier_ne {d : Type*} [Fintype d] (k : d → ℤ) (hk : k ≠ 0) :
    ∫ x : UnitAddTorus d, mFourier k x = 0 := by
  classical
  have ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by simpa [funext_iff] using hk
  change (∫ x : UnitAddTorus d, ∏ i, fourier (k i) (x i)) = 0
  rw [integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_fourier_ne hi)

private theorem triple_equidistributed :
    Tendsto (fun j : ℕ => empirical (triplePoint (N := j+1))) atTop
      (nhds (torusMeasure (Fin 3))) := by
  let L (j : ℕ) (_ : Unit) :=
    integralLinear (empirical (triplePoint (N := j+1))) - integralLinear (torusMeasure (Fin 3))
  have hb : ∀ j u f, ‖L j u f‖ ≤ 2 * ‖f‖ := by
    intro j u f
    exact (norm_sub_le _ _).trans (by
      linarith [integralLinear_bound (empirical (triplePoint (N := j+1))) f,
        integralLinear_bound (torusMeasure (Fin 3)) f])
  have hf : ∀ f ∈ Set.range (mFourier (d := Fin 3)), ∀ ε > (0 : ℝ),
      ∀ᶠ j in atTop, ∀ u, ‖L j u f‖ < ε := by
    rintro _ ⟨k,rfl⟩ ε hε
    by_cases hk : k = 0
    · subst k
      exact Eventually.of_forall fun j u => by
        change ‖(∫ x, mFourier 0 x ∂(empirical (triplePoint (N := j+1))).toMeasure) -
          (∫ x, mFourier 0 x ∂(torusMeasure (Fin 3)).toMeasure)‖ < ε
        simpa [UnitAddTorus.mFourier_zero] using hε
    · have h := Metric.tendsto_nhds.1 (triple_cancellation k hk) ε hε
      filter_upwards [h] with j hj u
      change ‖(∫ x, mFourier k x ∂(empirical (triplePoint (N := j+1)) : Measure _)) -
        (∫ x, mFourier k x)‖ < ε
      rw [integral_mFourier_ne k hk, sub_zero, integral_empirical, Fintype.card_prod, ZMod.card,
        Nat.cast_mul, ← pow_two]
      simpa only [dist_zero_right] using hj
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).2 (fun f => ?_)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := eventually_small_of_dense_span L hb UnitAddTorus.span_mFourier_closure_eq_top
    hf f.toContinuousMap ε hε
  filter_upwards [h] with j hj
  rw [dist_eq_norm]
  exact hj ()

private def weighted {N : ℕ} [NeZero N] (f : UnitAddCircle → ℂ) (ξ : ZMod N) : ℂ :=
  (∑ x : ZMod N, ZMod.stdAddChar (-(x*ξ)) * f (quadPoint x)) / (N : ℂ)

private def weightedLinear (j : ℕ) (ξ : {ξ : ZMod (j+1) // ξ ≠ 0}) :
    C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ where
  toFun f := weighted f ξ.val
  map_add' f g := by
    simp only [weighted, ContinuousMap.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  map_smul' a f := by
    simp only [weighted, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    simp_rw [mul_left_comm (ZMod.stdAddChar _) a, ← Finset.mul_sum, mul_div_assoc]

private theorem weighted_bound {N : ℕ} [NeZero N] (f : UnitAddCircle → ℂ) (ξ : ZMod N) {B : ℝ}
    (hB : ∀ x : ZMod N, ‖f (quadPoint x)‖ ≤ B) : ‖weighted f ξ‖ ≤ B := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  rw [weighted, norm_div, Complex.norm_natCast, div_le_iff₀ hN]
  calc
    _ ≤ ∑ x : ZMod N, ‖ZMod.stdAddChar (-(x*ξ)) * f (quadPoint x)‖ := norm_sum_le _ _
    _ ≤ ∑ _x : ZMod N, B := by
      apply Finset.sum_le_sum
      intro x _
      simpa [norm_mul, char_norm] using hB x
    _ = _ := by simp [ZMod.card, nsmul_eq_mul, mul_comm]

private theorem weighted_continuous_small (f : C(UnitAddCircle, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ ξ : ZMod (j+1), ξ ≠ 0 → ‖weighted f ξ‖ < ε := by
  have hb j k f : ‖weightedLinear j k f‖ ≤ 2 * ‖f‖ := by
    exact (weighted_bound f k.val (fun x => f.norm_coe_le_norm (quadPoint x))).trans
      (by linarith [norm_nonneg f])
  have hS : ∀ f ∈ Set.range (fourier (T := (1 : ℝ))), ∀ η > (0 : ℝ),
      ∀ᶠ j in atTop, ∀ k, ‖weightedLinear j k f‖ < η := by
    rintro _ ⟨a, rfl⟩ η hη
    by_cases ha : a = 0
    · subst a
      exact Eventually.of_forall fun j k => by
        change ‖weighted (fourier 0) k.val‖ < η
        simp only [weighted, fourier_zero, mul_one]
        have he (x : ZMod (j+1)) : -(x*k.val) = (-k.val)*x := by ring
        simp only [he, sum_char, neg_eq_zero, k.property, if_false, zero_div, norm_zero]
        exact hη
    · filter_upwards [quadratic_small ha hη] with j hj k
      change ‖weighted (fourier a) k.val‖ < η
      simp only [weighted, fourier_quadPoint, ← AddChar.map_add_eq_mul]
      have he (x : ZMod (j+1)) :
          -(x*k.val) + (a : ZMod (j+1))*x^2 = (a : ZMod (j+1))*x^2 + (-k.val)*x := by ring
      simpa only [he] using hj (-k.val)
  have h := eventually_small_of_dense_span weightedLinear hb
    (span_fourier_closure_eq_top (T := (1 : ℝ))) hS f ε hε
  filter_upwards [h] with j hj ξ hξ
  exact hj ⟨ξ, hξ⟩

private def band (r : ℝ) : Set UnitAddCircle := Metric.ball 0 r

private theorem band_volume {r : ℝ} (hr : 2*r ≤ 1) :
    (volume : Measure UnitAddCircle) (band r) = ENNReal.ofReal (2*r) := by
  rw [band, ← measure_congr AddCircle.closedBall_ae_eq_ball, AddCircle.volume_closedBall,
    min_eq_right hr]

private theorem band_frontier (r : ℝ) :
    (volume : Measure UnitAddCircle) (frontier (band r)) = 0 := by
  apply measure_mono_null (Metric.frontier_ball_subset_sphere :
    frontier (Metric.ball (0 : UnitAddCircle) r) ⊆ Metric.sphere 0 r)
  rw [← Metric.closedBall_sdiff_ball]
  exact (ae_eq_set.mp AddCircle.closedBall_ae_eq_ball).1

private theorem preimage_frontier {f : UnitAddTorus (Fin 3) → UnitAddCircle}
    (hc : Continuous f) (hm : MeasurePreserving f volume volume) (r : ℝ) :
    (volume : Measure (UnitAddTorus (Fin 3))) (frontier (f ⁻¹' band r)) = 0 := by
  apply measure_mono_null (hc.frontier_preimage_subset _)
  rw [hm.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet, band_frontier]

private theorem coord_preserving (i : Fin 3) :
    MeasurePreserving (fun t : UnitAddTorus (Fin 3) => t i) volume volume :=
  measurePreserving_eval (fun _ : Fin 3 => (volume : Measure UnitAddCircle)) i

private theorem fourth_continuous : Continuous fourthPoint := by
  unfold fourthPoint
  fun_prop

private theorem fourth_preserving : MeasurePreserving fourthPoint volume volume := by
  let f : UnitAddTorus (Fin 3) →+ UnitAddCircle :=
    { toFun := fourthPoint
      map_zero' := by simp [fourthPoint]
      map_add' := fun x y => by
        simp only [fourthPoint, Pi.add_apply, nsmul_add]
        abel }
  change MeasurePreserving f volume volume
  apply AddMonoidHom.measurePreserving fourth_continuous
  · intro z
    refine ⟨Pi.single 0 z, ?_⟩
    change fourthPoint (Pi.single 0 z) = z
    simp [fourthPoint]
  · simp

private def region (r : ℝ) : Set (UnitAddTorus (Fin 3)) :=
  ((((fun t : UnitAddTorus (Fin 3) => t 0) ⁻¹' band r) ∩
     ((fun t : UnitAddTorus (Fin 3) => t 1) ⁻¹' band r)) ∩
     ((fun t : UnitAddTorus (Fin 3) => t 2) ⁻¹' band r)) ∩ (fourthPoint ⁻¹' band r)

private theorem region_open (r : ℝ) : IsOpen (region r) :=
  (((Metric.isOpen_ball.preimage (continuous_apply 0)).inter
    (Metric.isOpen_ball.preimage (continuous_apply 1))).inter
    (Metric.isOpen_ball.preimage (continuous_apply 2))).inter
    (Metric.isOpen_ball.preimage fourth_continuous)

private theorem region_frontier (r : ℝ) :
    (volume : Measure (UnitAddTorus (Fin 3))) (frontier (region r)) = 0 := by
  have hi (i : Fin 3) := preimage_frontier (continuous_apply i) (coord_preserving i) r
  have hh := preimage_frontier fourth_continuous fourth_preserving r
  have inter_null {s t : Set (UnitAddTorus (Fin 3))}
      (hs : (volume : Measure (UnitAddTorus (Fin 3))) (frontier s) = 0)
      (ht : (volume : Measure (UnitAddTorus (Fin 3))) (frontier t) = 0) :
      (volume : Measure (UnitAddTorus (Fin 3))) (frontier (s ∩ t)) = 0 :=
    measure_mono_null (frontier_inter_subset s t)
      (measure_union_null (measure_mono_null Set.inter_subset_left hs)
        (measure_mono_null Set.inter_subset_right ht))
  exact inter_null (inter_null (inter_null (hi 0) (hi 1)) (hi 2)) hh

open scoped Classical in
private def sampleSet (s : Set (UnitAddTorus (Fin 3))) (j : ℕ) :
    Finset (ZMod (j+1) × ZMod (j+1)) :=
  Finset.univ.filter fun p => triplePoint p ∈ s

private theorem sample_tendsto_card {s : Set (UnitAddTorus (Fin 3))}
    (hs : MeasurableSet s)
    (hf : (volume : Measure (UnitAddTorus (Fin 3))) (frontier s) = 0) :
    Tendsto (fun j : ℕ =>
      ((sampleSet s j).card : ℝ) /
        ((j : ℝ)+1)^2) atTop (nhds ((volume : Measure (UnitAddTorus (Fin 3))).real s)) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    triple_equidistributed hf
  have hreal := (ENNReal.continuousAt_toReal (measure_ne_top volume s)).tendsto.comp h
  change Tendsto (fun j : ℕ => (empirical (triplePoint (N := j+1)) : Measure _).real s)
    atTop (nhds ((volume : Measure (UnitAddTorus (Fin 3))).real s)) at hreal
  simpa only [empirical_real _ hs, sampleSet, Fintype.card_prod, ZMod.card, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_two] using hreal

open scoped Classical in
private def rawSet (r : ℝ) (j : ℕ) : Finset (ZMod (j+1)) :=
  Finset.univ.filter fun x => quadPoint x ∈ band r

private theorem mem_rawSet {r : ℝ} {j : ℕ} {x : ZMod (j+1)} :
    x ∈ rawSet r j ↔ quadPoint x ∈ band r := by
  simp [rawSet]

private def density (r : ℝ) (j : ℕ) : ℝ := ((rawSet r j).card : ℝ) / ((j : ℝ)+1)

private theorem raw_density {r : ℝ} (hr : 0 < r) (hr' : 2*r ≤ 1) :
    Tendsto (density r) atTop (nhds (2*r)) := by
  classical
  let f : UnitAddTorus (Fin 3) → UnitAddCircle := fun t => t 0
  have hm := (Metric.isOpen_ball : IsOpen (band r)).measurableSet
  have hv : (volume : Measure (UnitAddTorus (Fin 3))).real (f ⁻¹' band r) = 2*r := by
    unfold Measure.real
    have he := (coord_preserving 0).measure_preimage (s := band r) hm.nullMeasurableSet
    change (volume : Measure (UnitAddTorus (Fin 3))) (f ⁻¹' band r) = _ at he
    rw [he, band_volume hr',
      ENNReal.toReal_ofReal (by positivity)]
  have h := sample_tendsto_card (s := f ⁻¹' band r) (hm.preimage (measurable_pi_apply 0))
    (preimage_frontier (continuous_apply 0) (coord_preserving 0) r)
  rw [hv] at h
  convert h using 1
  funext j
  rw [density]
  have he : sampleSet (f ⁻¹' band r) j =
      (rawSet r j) ×ˢ (Finset.univ : Finset (ZMod (j+1))) := by
    ext p
    simp [sampleSet, f, triplePoint, mem_rawSet]
  rw [he, Finset.card_product, Finset.card_univ, ZMod.card, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hp : (j : ℝ)+1 ≠ 0 := by positivity
  field_simp

private theorem raw_progressions (r : ℝ) :
    Tendsto (fun j : ℕ => (fourAPCount (rawSet r j) : ℝ) / ((j : ℝ)+1)^2) atTop
      (nhds ((volume : Measure (UnitAddTorus (Fin 3))).real (region r))) := by
  classical
  have h := sample_tendsto_card (region_open r).measurableSet (region_frontier r)
  convert h using 1
  funext j
  congr 2
  unfold fourAPCount sampleSet
  congr 1
  ext ⟨x,d⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, region, Set.mem_inter_iff,
    Set.mem_preimage, fourthPoint_triple, mem_rawSet]
  simp only [triplePoint, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
  norm_num [Fin.val_one, Fin.val_two]
  change (_ ∧ _ ∧ _ ∧ _) ↔ (((quadPoint x ∈ band r ∧ quadPoint (x + d) ∈ band r) ∧
    quadPoint (x + 2*d) ∈ band r) ∧ quadPoint (x + 3*d) ∈ band r)
  tauto

private def realFourth (x : Fin 3 → ℝ) : ℝ := x 0 - 3*x 1 + 3*x 2

private def realRegion (r : ℝ) : Set (Fin 3 → ℝ) :=
  {x | (∀ i, |x i| < r) ∧ |realFourth x| < r}

private theorem realRegion_open (r : ℝ) : IsOpen (realRegion r) := by
  have h : Continuous realFourth := by unfold realFourth; fun_prop
  have he : realRegion r = (⋂ i : Fin 3, {x : Fin 3 → ℝ | |x i| < r}) ∩
      {x | |realFourth x| < r} := by ext x; simp [realRegion]
  rw [he]
  exact (isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const).inter
    (isOpen_lt h.abs continuous_const)

private def fundamentalCube : Set (Fin 3 → ℝ) :=
  Set.univ.pi (fun _ => Set.Ioc (-(1/2) : ℝ) (-(1/2)+1))

private def quotientCoords (x : Fin 3 → ℝ) : UnitAddTorus (Fin 3) :=
  fun i => (x i : UnitAddCircle)

private theorem quotientCoords_preserving :
    MeasurePreserving quotientCoords ((volume : Measure (Fin 3 → ℝ)).restrict fundamentalCube)
      volume := by
  change MeasurePreserving quotientCoords ((Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ))).restrict
    fundamentalCube) (Measure.pi (fun _ : Fin 3 => (volume : Measure UnitAddCircle)))
  rw [fundamentalCube, Measure.restrict_pi_pi]
  exact measurePreserving_pi _ _ (fun _ => UnitAddCircle.measurePreserving_mk (-(1/2)))

private theorem norm_quotient_of_abs_le {a : ℝ} (ha : |a| ≤ 1/2) :
    ‖(a : UnitAddCircle)‖ = |a| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using ha)

private theorem mem_band_norm {y : UnitAddCircle} {r : ℝ} :
    y ∈ band r ↔ ‖y‖ < r := by
  simp [band, Metric.mem_ball, dist_zero_right]

private theorem fourth_quotient (x : Fin 3 → ℝ) :
    fourthPoint (quotientCoords x) = (realFourth x : UnitAddCircle) := by
  change (x 0 : UnitAddCircle) - (3 : ℕ) • (x 1 : UnitAddCircle) +
    (3 : ℕ) • (x 2 : UnitAddCircle) = _
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub, ← AddCircle.coe_add]
  simp [realFourth, nsmul_eq_mul]

private theorem realFourth_abs_le_half {x : Fin 3 → ℝ} {r : ℝ}
    (hr : 7*r < 1/2) (hx : ∀ i, |x i| < r) : |realFourth x| ≤ 1/2 := by
  have h0 := abs_lt.mp (hx 0)
  have h1 := abs_lt.mp (hx 1)
  have h2 := abs_lt.mp (hx 2)
  unfold realFourth
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem region_preimage {r : ℝ} (hr : 7*r < 1/2) :
    quotientCoords ⁻¹' region r ∩ fundamentalCube = realRegion r := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, fundamentalCube, Set.mem_univ_pi,
    Set.mem_Ioc, realRegion, Set.mem_ofPred_eq]
  have he : quotientCoords x ∈ region r ↔
      (∀ i, quotientCoords x i ∈ band r) ∧ fourthPoint (quotientCoords x) ∈ band r := by
    simp only [region, Set.mem_inter_iff, Set.mem_preimage, Fin.forall_fin_succ,
      Fin.forall_fin_zero, and_true]
    tauto
  rw [he]
  constructor
  · rintro ⟨⟨hc,hf⟩,hb⟩
    have ha (i : Fin 3) : |x i| < r := by
      have hi := hb i
      have hnorm := norm_quotient_of_abs_le (a := x i) (abs_le.mpr ⟨hi.1.le, by linarith [hi.2]⟩)
      have h := mem_band_norm.mp (hc i)
      change ‖(x i : UnitAddCircle)‖ < r at h
      rwa [hnorm] at h
    refine ⟨ha, ?_⟩
    have h := mem_band_norm.mp hf
    rwa [fourth_quotient, norm_quotient_of_abs_le (realFourth_abs_le_half hr ha)] at h
  · rintro ⟨ha,hf⟩
    refine ⟨⟨fun i => mem_band_norm.mpr ?_, mem_band_norm.mpr ?_⟩, fun i => ?_⟩
    · change ‖(x i : UnitAddCircle)‖ < r
      have hi := ha i
      rw [norm_quotient_of_abs_le (by linarith : |x i| ≤ 1/2)]
      exact hi
    · rwa [fourth_quotient, norm_quotient_of_abs_le (realFourth_abs_le_half hr ha)]
    · have hi := abs_lt.mp (ha i)
      exact ⟨by linarith, by linarith⟩

private theorem realRegion_scale {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Fin 3 → ℝ)) (realRegion r) =
      ENNReal.ofReal (r^3) * volume (realRegion 1) := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal (fun _ => r⁻¹)
  have hdet : Matrix.det M = (r⁻¹)^3 := by simp [M, Matrix.det_diagonal]
  have hM : Matrix.det M ≠ 0 := by rw [hdet]; positivity
  have happ (x : Fin 3 → ℝ) (i : Fin 3) : Matrix.toLin' M x i = x i / r := by
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    exact (inv_mul_eq_div _ _).trans (by ring)
  have he : (Matrix.toLin' M) ⁻¹' realRegion 1 = realRegion r := by
    ext x
    have hfour : realFourth (Matrix.toLin' M x) = realFourth x / r := by
      simp only [realFourth, happ]
      ring
    simp only [Set.mem_preimage, realRegion, Set.mem_ofPred_eq, happ, hfour, abs_div,
      abs_of_pos hr, div_lt_iff₀ hr, one_mul]
  have hmap := congrArg (fun μ : Measure (Fin 3 → ℝ) => μ (realRegion 1))
    (Real.map_matrix_volume_pi_eq_smul_volume_pi hM)
  change ((volume : Measure (Fin 3 → ℝ)).map (Matrix.toLin' M)) (realRegion 1) = _ at hmap
  rw [Measure.map_apply (Matrix.toLin' M).continuous_on_pi.measurable
      (realRegion_open 1).measurableSet, he, Measure.smul_apply, smul_eq_mul, hdet,
      ← inv_pow, inv_inv, abs_of_pos (pow_pos hr _)] at hmap
  exact hmap

private def regionConstant : ℝ := (volume : Measure (Fin 3 → ℝ)).real (realRegion 1)

private theorem regionConstant_pos : 0 < regionConstant := by
  have hnon : (realRegion 1).Nonempty := ⟨0, by norm_num [realRegion, realFourth]⟩
  have hpos := (realRegion_open 1).measure_pos (volume : Measure (Fin 3 → ℝ)) hnon
  have hcompact : IsCompact (Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : realRegion 1 ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-1 : ℝ) 1) := by
    intro x hx
    exact Set.mem_univ_pi.mpr fun i => abs_le.mp (le_of_lt (hx.1 i))
  exact ENNReal.toReal_pos hpos.ne' ((measure_mono hsub).trans_lt
    (hcompact.measure_lt_top (μ := volume))).ne

private theorem region_volume {r : ℝ} (hr : 0 < r) (hr' : 7*r < 1/2) :
    (volume : Measure (UnitAddTorus (Fin 3))).real (region r) = regionConstant * r^3 := by
  have hm := (region_open r).measurableSet
  have he := quotientCoords_preserving.measure_preimage hm.nullMeasurableSet
  rw [Measure.restrict_apply (quotientCoords_preserving.measurable hm), region_preimage hr',
    realRegion_scale hr] at he
  unfold regionConstant Measure.real
  rw [← he, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), mul_comm]

open scoped Classical in
private def bandIndicator (r : ℝ) (z : UnitAddCircle) : ℂ :=
  if z ∈ band r then 1 else 0

private def cutoff (s r : ℝ) : C(UnitAddCircle, ℂ) :=
  ⟨fun z => ((max 0 (min 1 ((r - ‖z‖) / (r-s))) : ℝ) : ℂ), by
    fun_prop⟩

open scoped Classical in
private theorem cutoff_error {s r : ℝ} (hsr : s < r) (z : UnitAddCircle) :
    ‖bandIndicator r z - cutoff s r z‖ ≤
      if z ∈ band r ∧ z ∉ band s then (1 : ℝ) else 0 := by
  classical
  have hp : 0 < r-s := sub_pos.mpr hsr
  by_cases h₁ : z ∈ band r
  · by_cases h₂ : z ∈ band s
    · have h : 1 ≤ (r - ‖z‖) / (r-s) :=
        (le_div_iff₀ hp).2 (by linarith [mem_band_norm.mp h₂])
      simp [bandIndicator, cutoff, h₁, h₂, min_eq_left h]
    · have hlo : 0 ≤ max 0 (min 1 ((r - ‖z‖) / (r-s))) := le_max_left _ _
      have hhi : max 0 (min 1 ((r - ‖z‖) / (r-s))) ≤ 1 :=
        max_le zero_le_one (min_le_left _ _)
      simp only [bandIndicator, cutoff, ContinuousMap.coe_mk, h₁, h₂, not_false_eq_true,
        and_self, if_true]
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hhi)]
      linarith
  · have h : (r - ‖z‖) / (r-s) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt (mt mem_band_norm.mpr h₁))) hp.le
    have h' : min 1 ((r - ‖z‖) / (r-s)) ≤ 0 := (min_le_right _ _).trans h
    simp [bandIndicator, cutoff, h₁, max_eq_left h']

private theorem raw_mono {s r : ℝ} (h : s ≤ r) (j : ℕ) :
    rawSet s j ⊆ rawSet r j := by
  intro x hx
  exact mem_rawSet.mpr (mem_band_norm.mpr ((mem_band_norm.mp (mem_rawSet.mp hx)).trans_le h))

private theorem weighted_cutoff_error {s r : ℝ} (hsr : s < r) (j : ℕ) (ξ : ZMod (j+1)) :
    ‖weighted (bandIndicator r) ξ - weighted (cutoff s r) ξ‖ ≤ density r j - density s j := by
  classical
  have hN : 0 < (j : ℝ)+1 := by positivity
  rw [weighted, weighted, ← sub_div, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [norm_div, Complex.norm_natCast, Nat.cast_add, Nat.cast_one, density, density, ← sub_div]
  apply div_le_div_of_nonneg_right _ hN.le
  have he : (Finset.univ.filter fun x : ZMod (j+1) =>
      quadPoint x ∈ band r ∧ quadPoint x ∉ band s) = rawSet r j \ rawSet s j := by
    ext x
    simp [mem_rawSet]
  calc
    _ ≤ ∑ x : ZMod (j+1), ‖ZMod.stdAddChar (-(x*ξ)) *
        (bandIndicator r (quadPoint x) - cutoff s r (quadPoint x))‖ := norm_sum_le _ _
    _ ≤ ∑ x : ZMod (j+1), if quadPoint x ∈ band r ∧ quadPoint x ∉ band s then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro x _
      simpa only [norm_mul, char_norm, one_mul] using cutoff_error hsr (quadPoint x)
    _ = _ := by
      rw [← Finset.sum_filter, he]
      simp [Finset.card_sdiff_of_subset (raw_mono hsr.le j),
        Nat.cast_sub (Finset.card_le_card (raw_mono hsr.le j))]

private theorem raw_pseudorandom {r : ℝ} (hr : 0 < r) (hr' : 2*r ≤ 1) :
    FourierPseudorandom (rawSet r) := by
  classical
  intro ε hε
  let s := r - min (r/2) (ε/16)
  have hs : 0 < s := by
    have h := min_le_left (r/2) (ε/16)
    dsimp [s]
    linarith
  have hsr : s < r := sub_lt_self _ (lt_min (by positivity) (by positivity))
  have hsmall : 2*r - 2*s < ε/2 := by
    have h := min_le_right (r/2) (ε/16)
    dsimp [s]
    linarith
  have hd := (raw_density hr hr').sub (raw_density hs (by linarith))
  filter_upwards [hd.eventually (gt_mem_nhds hsmall),
    weighted_continuous_small (cutoff s r) (ε/2) (by positivity)] with j hj hc ξ hξ
  have he : OMA.S_mo_414931.fourierCoeff (rawSet r j) ξ = weighted (bandIndicator r) ξ := by
    simp only [OMA.S_mo_414931.fourierCoeff, ZMod.dft_apply, smul_eq_mul, weighted,
      bandIndicator, mem_rawSet]
  have hb := weighted_cutoff_error hsr j ξ
  have hh := hc ξ hξ
  rw [he, ← sub_add_cancel (weighted (bandIndicator r) ξ) (weighted (cutoff s r) ξ)]
  exact (norm_add_le _ _).trans_lt (by linarith)

end

end OMA.MO414931

open OMA.MO414931 Filter in
theorem OMA.solution : type_of% @OMA.S_mo_414931.main := by
  classical
  refine ⟨regionConstant / 4^3, by positivity [regionConstant_pos], 1/4, by norm_num,
    fun δ hδ _ hδ' => ?_⟩
  let r := δ/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : 2*r ≤ 1 := by dsimp [r]; linarith
  have hr₂ : 7*r < 1/2 := by dsimp [r]; linarith
  let A (j : ℕ) : Finset (ZMod (j+1)) :=
    if ((rawSet r j).card : ℝ) ≤ δ * ((j : ℝ)+1) then rawSet r j else ∅
  have hm : ∀ j : ℕ, ((A j).card : ℝ) ≤ δ * ((j : ℝ)+1) := by
    intro j
    dsimp [A]
    split_ifs with h
    · exact h
    · simp
      positivity
  have he : ∀ᶠ j in atTop, A j = rawSet r j := by
    have hl : 2*r < δ := by dsimp [r]; linarith
    filter_upwards [(raw_density hr hr₁).eventually (gt_mem_nhds hl)] with j hj
    change density r j < δ at hj
    have h := (div_lt_iff₀ (by positivity : 0 < (j : ℝ)+1)).mp hj
    exact if_pos h.le
  refine ⟨A, hm, ?_, ?_⟩
  · intro ε hε
    filter_upwards [he, raw_pseudorandom hr hr₁ ε hε] with j hj hf ξ hξ
    rw [hj]
    exact hf ξ hξ
  · have h := raw_progressions r
    rw [region_volume hr hr₂] at h
    have hc : regionConstant * r^3 = regionConstant / 4^3 * δ^3 := by dsimp [r]; ring
    rw [hc] at h
    apply h.congr'
    filter_upwards [he] with j hj
    rw [hj]
