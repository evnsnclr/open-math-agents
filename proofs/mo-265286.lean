import OMAStatements.S_mo_265286

/-
Crux. For every field A, variable type S, polynomial
g in MvPolynomial S (Polynomial A), and natural numbers d, c, m, assume that
g has total degree at most d, its constant coefficient is zero, and for
every exponent a in its support the coefficient g.coeff a has natural degree at most c. Then there is a family Q indexed by Fin (c + d * m + 1) of polynomials
over A in the variables S × Fin (m + 1), each of total degree at most d
and constant coefficient zero, such that for every tuple y of these
variables over A, all Q evaluated at y vanish if and only if g vanishes at
the tuple s ↦ ∑ j : Fin (m + 1), Polynomial.monomial j (y (s, j)).
-/

namespace OMA.Mo265286

open MvPolynomial
open scoped BigOperators

private noncomputable def parameter {A S : Type*} [CommRing A] (m : ℕ)
    (y : S × Fin (m + 1) → A) (s : S) : Polynomial A :=
  ∑ j : Fin (m + 1), Polynomial.monomial j.val (y (s, j))

private lemma map_parameter {A B S : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (m : ℕ) (y : S × Fin (m + 1) → A) (s : S) :
    Polynomial.map f (parameter m y s) = parameter m (f ∘ y) s := by
  simp [parameter, Polynomial.map_sum, Polynomial.map_monomial]

private lemma natDegree_parameter {A S : Type*} [CommRing A] (m : ℕ)
    (y : S × Fin (m + 1) → A) (s : S) : (parameter m y s).natDegree ≤ m := by
  unfold parameter
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ j.isLt)

private lemma coeffDegree_mul {A S : Type*} [CommRing A]
    {p q : Polynomial (MvPolynomial S A)} {a b : ℕ}
    (hp : ∀ j, (p.coeff j).totalDegree ≤ a) (hq : ∀ j, (q.coeff j).totalDegree ≤ b) :
    ∀ j, ((p * q).coeff j).totalDegree ≤ a + b := by
  intro j
  rw [Polynomial.coeff_mul]
  exact totalDegree_finsetSum_le fun z _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp z.1) (hq z.2))

private lemma coeffDegree_prod {A S I : Type*} [CommRing A]
    (s : Finset I) (p : I → Polynomial (MvPolynomial S A)) (b : I → ℕ)
    (h : ∀ i ∈ s, ∀ j, ((p i).coeff j).totalDegree ≤ b i) :
    ∀ j, ((∏ i ∈ s, p i).coeff j).totalDegree ≤ ∑ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro j
      simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
      split <;> simp
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact coeffDegree_mul (h i (Finset.mem_insert_self _ _))
        (ih fun a ha => h a (Finset.mem_insert_of_mem ha))

private lemma coeffDegree_pow {A S : Type*} [CommRing A]
    {p : Polynomial (MvPolynomial S A)} {a : ℕ}
    (h : ∀ j, (p.coeff j).totalDegree ≤ a) (e j : ℕ) :
    ((p ^ e).coeff j).totalDegree ≤ e * a := by
  simpa using coeffDegree_prod (Finset.range e) (fun _ => p) (fun _ => a)
    (fun _ _ => h) j

set_option maxHeartbeats 1100000 in
private lemma coefficient_system {A S : Type*} [Field A]
    (g : MvPolynomial S (Polynomial A)) (d c m : ℕ)
    (hd : g.totalDegree ≤ d)
    (hc : ∀ a ∈ g.support, (g.coeff a).natDegree ≤ c)
    (h0 : constantCoeff g = 0) :
    ∃ Q : Fin (c + d * m + 1) → MvPolynomial (S × Fin (m + 1)) A,
      (∀ j, (Q j).totalDegree ≤ d) ∧ (∀ j, constantCoeff (Q j) = 0) ∧
      ∀ y, (∀ j, eval y (Q j) = 0) ↔ eval (parameter m y) g = 0 := by
  classical
  let C' : Polynomial A →+* Polynomial (MvPolynomial (S × Fin (m + 1)) A) :=
    Polynomial.mapRingHom C
  let T : S → Polynomial (MvPolynomial (S × Fin (m + 1)) A) := parameter m X
  let P := eval₂ C' T g
  have hP : P = ∑ a ∈ g.support, C' (g.coeff a) * a.prod (fun s e => T s ^ e) := by
    change eval₂ C' T g = _
    conv_lhs => rw [g.as_sum]
    simp only [eval₂_sum, eval₂_monomial]
  have hdeg (a : S →₀ ℕ) (ha : a ∈ g.support) : (a.sum fun _ e => e) ≤ d :=
    (le_totalDegree ha).trans hd
  have hpdegree : P.natDegree ≤ c + d * m := by
    rw [hP]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro a ha
    apply Polynomial.natDegree_mul_le.trans
    apply Nat.add_le_add
    · exact Polynomial.natDegree_map_le.trans (hc a ha)
    · unfold Finsupp.prod
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      calc
        _ ≤ ∑ s ∈ a.support, a s * m := Finset.sum_le_sum fun s _ =>
          Polynomial.natDegree_pow_le_of_le _ (natDegree_parameter m (X : S × Fin (m + 1) → MvPolynomial (S × Fin (m + 1)) A) s)
        _ = (a.sum fun _ e => e) * m := by rw [Finsupp.sum, Finset.sum_mul]
        _ ≤ d * m := Nat.mul_le_mul_right _ (hdeg a ha)
  have hparam (s : S) (j : ℕ) : ((T s).coeff j).totalDegree ≤ 1 := by
    unfold T parameter
    rw [Polynomial.finsetSum_coeff]
    apply totalDegree_finsetSum_le
    intro l _
    rw [Polynomial.coeff_monomial]
    split <;> simp
  have hpcoeff (j : ℕ) : (P.coeff j).totalDegree ≤ d := by
    rw [hP, Polynomial.finsetSum_coeff]
    apply totalDegree_finsetSum_le
    intro a ha
    refine (coeffDegree_mul (a := 0) (b := a.sum fun _ e => e) ?_ ?_ j).trans ?_
    · intro l
      simp [C', Polynomial.coeff_map]
    · exact coeffDegree_prod a.support (fun s => T s ^ a s) (fun s => a s)
        (fun s _ l => by simpa using coeffDegree_pow (hparam s) (a s) l)
    · simpa using hdeg a ha
  have hspecial (y : S × Fin (m + 1) → A) :
      P.map (eval y) = eval (parameter m y) g := by
    change Polynomial.mapRingHom (eval y) (eval₂ C' T g) = _
    rw [eval₂_comp_left, ← eval₂_id]
    congr 1
    · apply RingHom.ext
      intro p
      apply Polynomial.ext
      intro j
      simp [C', Polynomial.coeff_map]
    · funext s
      simpa [T, Function.comp_def] using map_parameter (eval y) m X s
  refine ⟨fun j => P.coeff j, fun j => hpcoeff j, ?_, ?_⟩
  · intro j
    rw [← eval_zero]
    have hz : parameter m (0 : S × Fin (m + 1) → A) = 0 := by
      funext s
      simp [parameter]
    have h := congrArg (fun p : Polynomial A => p.coeff j.val) (hspecial 0)
    simpa [Polynomial.coeff_map, hz, eval_zero, h0] using h
  · intro y
    rw [← hspecial]
    constructor
    · intro hy
      ext j
      by_cases hj : j < c + d * m + 1
      · simpa [Polynomial.coeff_map] using hy ⟨j, hj⟩
      · rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt
          (hpdegree.trans_lt (by omega)), map_zero, Polynomial.coeff_zero]
    · intro h j
      simpa [Polynomial.coeff_map] using congrArg (fun p : Polynomial A => p.coeff j.val) h

-- Degree bounds allow zero equations among the coefficients of a substituted system.
private def Systems (A : Type*) [Field A] (k : ℕ) : Prop :=
  ∀ (S I : Type) [Fintype S] [Fintype I] (f : I → MvPolynomial S A) (d : I → ℕ),
    (∀ i, (f i).totalDegree ≤ d i) → (∀ i, constantCoeff (f i) = 0) →
    (∑ i, d i ^ k) < Fintype.card S →
    ∃ x : S → A, x ≠ 0 ∧ ∀ i, eval x (f i) = 0

private lemma parameter_coeff {A S : Type*} [CommRing A] (m : ℕ)
    (y : S × Fin (m + 1) → A) (s : S) (j : Fin (m + 1)) :
    (parameter m y s).coeff j.val = y (s, j) := by
  classical
  rw [parameter, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro l _ h
    have hl : l.val ≠ j.val := fun hval => h (Fin.ext hval)
    simp [Polynomial.coeff_monomial, hl]
  · simp

private lemma clear_denominators {R B S : Type*} [CommRing R] [IsDomain R] [Field B]
    [Algebra R B] [IsFractionRing R B] (f : MvPolynomial S B) (h0 : constantCoeff f = 0) :
    ∃ g : MvPolynomial S R, g.totalDegree ≤ f.totalDegree ∧ constantCoeff g = 0 ∧
      ∀ y : S → R, eval y g = 0 → eval (algebraMap R B ∘ y) f = 0 := by
  classical
  let : Algebra (MvPolynomial S R) (MvPolynomial S B) := MvPolynomial.algebraMvPolynomial
  let M := (nonZeroDivisors R).map (C : R →+* MvPolynomial S R)
  obtain ⟨⟨_, q, hq, rfl⟩, ⟨g, hg⟩⟩ := IsLocalization.exists_integer_multiple M f
  rw [Algebra.smul_def, MvPolynomial.algebraMap_def, map_C] at hg
  have hinj := IsFractionRing.injective R B
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [totalDegree]
    apply Finset.sup_le
    intro a ha
    apply le_totalDegree
    rw [mem_support_iff] at ha ⊢
    intro hf
    apply ha
    apply hinj
    have h := congrArg (coeff a) hg
    simpa [coeff_map, hf] using h
  · apply hinj
    have h := congrArg (constantCoeff : MvPolynomial S B →+* B) hg
    simpa [constantCoeff_map, h0] using h
  · intro y hy
    have hf := congrArg (eval (algebraMap R B ∘ y)) hg
    have hq' : algebraMap R B q ≠ 0 := fun h => nonZeroDivisors.ne_zero hq (hinj (by simpa using h))
    rw [eval_map, ← eval₂_comp, hy, map_zero, map_mul, eval_C] at hf
    exact (mul_eq_zero.mp hf.symm).resolve_left hq'

private lemma systems_ratFunc {A : Type*} [Field A] {k : ℕ} (h : Systems A k) :
    Systems (RatFunc A) (k + 1) := by
  classical
  intro S I _ _ f d hd h0 hb
  choose g hg hg0 hge using fun i => clear_denominators (R := Polynomial A) (f i) (h0 i)
  let c (i : I) := (g i).support.sup (fun a => ((g i).coeff a).natDegree)
  -- The strict inequality in the original bound absorbs the coefficient degrees.
  let m := ∑ i, (c i + 1) * d i ^ k
  choose Q hQ hQ0 hQeval using fun i => coefficient_system (g i) (d i) (c i) m
    ((hg i).trans (hd i)) (fun a ha => Finset.le_sup (f := fun a => ((g i).coeff a).natDegree) ha) (hg0 i)
  let J := Σ i : I, Fin (c i + d i * m + 1)
  have hcount : (∑ j : J, d j.1 ^ k) < Fintype.card (S × Fin (m + 1)) := by
    let b := ∑ i, d i ^ (k + 1)
    have hs : (b + 1) * (m + 1) ≤ Fintype.card S * (m + 1) :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hb)
    rw [Fintype.card_prod, Fintype.card_fin]
    calc
      (∑ j : J, d j.1 ^ k) = ∑ i, (c i + d i * m + 1) * d i ^ k := by
        rw [Fintype.sum_sigma]
        simp
      _ = m + b * m := by
        calc
          _ = ∑ i, ((c i + 1) * d i ^ k + d i ^ (k + 1) * m) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [pow_succ]
            ring
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]
      _ < _ := by nlinarith
  obtain ⟨y, hy, hyQ⟩ := h (S × Fin (m + 1)) J (fun j => Q j.1 j.2) (fun j => d j.1)
    (fun j => hQ j.1 j.2) (fun j => hQ0 j.1 j.2) hcount
  refine ⟨algebraMap (Polynomial A) (RatFunc A) ∘ parameter m y, ?_, ?_⟩
  · intro hz
    apply hy
    funext ⟨s, j⟩
    have hs := congrFun hz s
    have hp : parameter m y s = 0 := (IsFractionRing.injective (Polynomial A) (RatFunc A))
      (by simpa using hs)
    simpa [hp] using (parameter_coeff m y s j).symm
  · intro i
    apply hge i
    exact (hQeval i y).mp (fun j => hyQ ⟨i, j⟩)

private lemma totalDegree_linearSubst {A S T : Type*} [Field A]
    (g : MvPolynomial S A) (x : S → MvPolynomial T A)
    (hx : ∀ s, (x s).totalDegree ≤ 1) :
    (eval₂ C x g).totalDegree ≤ g.totalDegree := by
  classical
  conv_lhs => arg 1; rw [g.as_sum]
  simp only [eval₂_sum, eval₂_monomial]
  apply totalDegree_finsetSum_le
  intro a ha
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun s _ => (totalDegree_pow (x s) (a s)).trans
    (Nat.mul_le_mul_left _ (hx s))) ?_
  simpa [Finsupp.sum] using le_totalDegree ha

private noncomputable def applyCoefficient {L F T : Type*} [Field L] [Field F] [Algebra L F]
    (φ : F →ₗ[L] L) (p : MvPolynomial T F) : MvPolynomial T L :=
  AddMonoidAlgebra.ofCoeff ((AddMonoidAlgebra.coeff p).mapRange φ (map_zero φ))

private lemma applyCoefficient_coeff {L F T : Type*} [Field L] [Field F] [Algebra L F]
    (φ : F →ₗ[L] L) (p : MvPolynomial T F) (a : T →₀ ℕ) :
    coeff a (applyCoefficient φ p) = φ (coeff a p) := rfl

set_option maxHeartbeats 1000000 in
private lemma systems_finite {L F : Type*} [Field L] [Field F] [Algebra L F]
    [Module.Finite L F] {k : ℕ} (h : Systems L k) : Systems F k := by
  classical
  intro S I _ _ f d hd h0 hb
  -- A basis over L expands the variables and equations by the same factor.
  let n := Module.finrank L F
  let b := Module.finBasis L F
  let z (s : S) : MvPolynomial (S × Fin n) F := ∑ l, C (b l) * X (s, l)
  let p (i : I) := eval₂ C z (f i)
  let g (j : I × Fin n) := applyCoefficient (b.coord j.2) (p j.1)
  have hp (i : I) : (p i).totalDegree ≤ d i := by
    refine (totalDegree_linearSubst _ _ ?_).trans (hd i)
    intro s
    apply totalDegree_finsetSum_le
    intro l _
    simpa using totalDegree_mul (C (b l)) (X (s, l) : MvPolynomial (S × Fin n) F)
  have hp0 (i : I) : constantCoeff (p i) = 0 := by
    change constantCoeff (eval₂ C z (f i)) = 0
    rw [eval₂_comp_left]
    have hz : constantCoeff ∘ z = 0 := by
      funext s
      simp [z]
    rw [hz]
    change eval₂Hom _ 0 (f i) = 0
    rw [eval₂Hom_zero]
    simp [h0 i]
  have hg (j : I × Fin n) : (g j).totalDegree ≤ d j.1 := by
    rw [totalDegree]
    apply Finset.sup_le
    intro a ha
    refine (le_totalDegree (p := p j.1) ?_).trans (hp j.1)
    rw [mem_support_iff] at ha ⊢
    intro hz
    apply ha
    simp [g, applyCoefficient_coeff, hz]
  have hg0 (j : I × Fin n) : constantCoeff (g j) = 0 := by
    change coeff 0 (applyCoefficient (b.coord j.2) (p j.1)) = 0
    rw [applyCoefficient_coeff]
    change b.coord j.2 (constantCoeff (p j.1)) = 0
    rw [hp0, map_zero]
  have hcount : ∑ j : I × Fin n, d j.1 ^ k < Fintype.card (S × Fin n) := by
    rw [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_fin]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    simpa [Nat.mul_comm] using Nat.mul_lt_mul_of_pos_left hb (Module.finrank_pos (R := L) (M := F))
  obtain ⟨y, hy, hy0⟩ := h (S × Fin n) (I × Fin n) g (fun j => d j.1) hg hg0 hcount
  let x (s : S) := ∑ l : Fin n, y (s, l) • b l
  refine ⟨x, ?_, ?_⟩
  · intro hx
    apply hy
    funext ⟨s,l⟩
    apply (Fintype.linearIndependent_iff.mp b.linearIndependent (fun a => y (s,a)) ?_) l
    exact congrFun hx s
  · intro i
    have hsplit : (∑ l : Fin n, C (b l) * map (algebraMap L F) (g (i, l))) = p i := by
      apply MvPolynomial.ext
      intro a
      simp only [coeff_sum, coeff_C_mul, coeff_map, g, applyCoefficient_coeff]
      simpa [Algebra.smul_def, mul_comm] using b.sum_repr (coeff a (p i))
    have hv : eval (algebraMap L F ∘ y) (p i) = eval x (f i) := by
      change eval (algebraMap L F ∘ y) (eval₂ C z (f i)) = _
      rw [eval_eval₂, ← eval₂_id]
      congr 1
      · ext c
        simp
      · funext s
        simp only [z, map_sum, map_mul, eval_C, eval_X, Function.comp_apply, x, Algebra.smul_def]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [← hv, ← hsplit, map_sum]
    apply Finset.sum_eq_zero
    intro l _
    rw [map_mul, eval_map, ← eval₂_comp, hy0 (i, l), map_zero, mul_zero]

private lemma systems_equiv {L F : Type*} [Field L] [Field F] {k : ℕ}
    (e : L ≃+* F) (h : Systems L k) : Systems F k := by
  classical
  intro S I _ _ f d hd h0 hb
  let g (i : I) := map e.symm.toRingHom (f i)
  have hg (i : I) : (g i).totalDegree ≤ d i := by
    rw [totalDegree]
    apply Finset.sup_le
    intro a ha
    exact (le_totalDegree (support_map_subset _ _ ha)).trans (hd i)
  have hg0 (i : I) : constantCoeff (g i) = 0 := by simp [g, h0]
  obtain ⟨y, hy, hy0⟩ := h S I g d hg hg0 hb
  refine ⟨e ∘ y, ?_, ?_⟩
  · intro he
    apply hy
    funext s
    apply e.injective
    simpa using congrFun he s
  · intro i
    have he : map e.toRingHom (g i) = f i := by
      apply MvPolynomial.ext
      intro a
      simp [g, coeff_map]
    rw [← he, eval_map]
    change eval₂ e.toRingHom (e.toRingHom ∘ y) (g i) = 0
    rw [← eval₂_comp, hy0 i, map_zero]

private lemma origin_height_fin (A : Type*) [Field A] (n : ℕ) :
    (vanishingIdeal A ({(0 : Fin n → A)} : Set (Fin n → A))).height = n := by
  induction n with
  | zero =>
    have he : vanishingIdeal A ({(0 : Fin 0 → A)} : Set _) = ⊥ := by
      ext p
      obtain ⟨a, rfl⟩ := C_surjective (Fin 0) p
      rw [mem_vanishingIdeal_singleton_iff, aeval_C, Ideal.mem_bot]
      simp
    rw [he, Ideal.height_bot]
    rfl
  | succ n ih =>
    let P := vanishingIdeal A ({(0 : Fin (n + 1) → A)} : Set _)
    let p := vanishingIdeal A ({(0 : Fin n → A)} : Set _)
    let e := (MvPolynomial.finSuccEquiv A n).toRingEquiv
    let Q := Ideal.map e P
    have : P.IsMaximal := inferInstance
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    have he : e.toRingHom.comp (rename (R := A) (Fin.succ : Fin n → Fin (n + 1))).toRingHom =
        Polynomial.C := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [e, finSuccEquiv_apply]
      · intro j
        simp [e, finSuccEquiv_X_succ]
    have : Q.LiesOver p := by
      constructor
      change p = Ideal.comap Polynomial.C (Ideal.map e.toRingHom P)
      rw [← he, ← Ideal.comap_comap, Ideal.comap_map_of_bijective e.toRingHom e.bijective]
      ext f
      simp [P, p, Ideal.mem_comap, aeval_eq_eval,
        eval_rename, Function.comp_def]
    change P.height = _
    rw [← e.height_map P]
    change Q.height = _
    rw [Polynomial.height_eq_height_add_one p Q]
    change (vanishingIdeal A ({(0 : Fin n → A)} : Set _)).height + 1 = _
    rw [ih, Nat.cast_succ]

private lemma origin_height (A S : Type*) [Field A] [Fintype S] :
    (vanishingIdeal A ({(0 : S → A)} : Set (S → A))).height = Fintype.card S := by
  let e := (renameEquiv A (Fintype.equivFin S)).toRingEquiv
  let P := vanishingIdeal A ({(0 : S → A)} : Set _)
  let Q := vanishingIdeal A ({(0 : Fin (Fintype.card S) → A)} : Set _)
  have hPQ : Ideal.map e P = Q := by
    have hQP : Ideal.comap e Q = P := by
      ext f
      simp [P, Q, e, Ideal.mem_comap, aeval_eq_eval,
        renameEquiv_apply, eval_rename, Function.comp_def]
    rw [← hQP]
    exact Ideal.map_comap_of_surjective e.toRingHom e.surjective Q
  change P.height = _
  rw [← e.height_map P, hPQ]
  exact origin_height_fin A _

private lemma systems_base {A : Type*} [Field A] [IsAlgClosed A] : Systems A 0 := by
  classical
  intro S I _ _ f d _ h0 hb
  by_contra hn
  let s := Finset.univ.image f
  let J := Ideal.span (Set.range f)
  let P := vanishingIdeal A ({(0 : S → A)} : Set _)
  have hz : zeroLocus A J = {(0 : S → A)} := by
    ext x
    rw [show J = Ideal.span (Set.range f) from rfl, zeroLocus_span,
      Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hx
      exact hn ⟨x, hx, fun i => h (f i) ⟨i, rfl⟩⟩
    · rintro rfl _ ⟨i, rfl⟩
      change eval (0 : S → A) (f i) = 0
      rw [eval_zero, h0 i]
  -- If the origin is the only zero, its maximal ideal is minimal over J.
  have hr : J.radical = P := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := A) J, hz]
  have hmin : P ∈ J.minimalPrimes := by
    refine ⟨⟨inferInstance, hr ▸ Ideal.le_radical⟩, fun M hM _ => ?_⟩
    rw [← hr]
    exact hM.1.radical_le_iff.mpr hM.2
  have hs : (↑s : Set (MvPolynomial S A)) = Set.range f := by
    ext p
    simp [s]
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := s) (p := P) (by rwa [hs])
  have hc : s.card ≤ Fintype.card I := Finset.card_image_le.trans (by simp)
  change (vanishingIdeal A ({(0 : S → A)} : Set _)).height ≤ _ at hh
  rw [origin_height] at hh
  have hSI : Fintype.card I < Fintype.card S := by simpa using hb
  exact (not_lt_of_ge (show Fintype.card S ≤ s.card by exact_mod_cast hh)) (hc.trans_lt hSI)

open scoped IntermediateField.algebraAdjoinAdjoin

universe u v

private lemma systems_trdeg (K : Type u) [Field K] [IsAlgClosed K] (k : ℕ) :
    ∀ (F : Type v) [Field F] [Algebra K F] [Algebra.EssFiniteType K F],
      Algebra.trdeg K F = (k : Cardinal) → Systems F k := by
  induction k with
  | zero =>
    intro F _ _ _ ht
    let : Algebra.IsAlgebraic K F := trdeg_eq_zero_iff.mp (by simpa using ht)
    exact systems_equiv (RingEquiv.ofBijective (algebraMap K F)
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := F))) systems_base
  | succ k ih =>
    intro F _ _ _ ht
    obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K F
    have hcard : Cardinal.mk s = ((k + 1 : ℕ) : Cardinal) := hs.cardinalMk_eq_trdeg.trans ht
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.mp hcard
    let t : Fin (k + 1) → F := Subtype.val ∘ e.symm
    have ht' : IsTranscendenceBasis K t := hs.comp_equiv e.symm
    -- Separate the first basis element to exhibit a rational function extension.
    let S := Set.range (t ∘ Fin.succ)
    let L := IntermediateField.adjoin K S
    let a := t 0
    let T := IntermediateField.adjoin L ({a} : Set F)
    let : Algebra.EssFiniteType K L := IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range _))
    have ind : AlgebraicIndependent K (t ∘ Fin.succ) := ht'.1.comp Fin.succ (Fin.succ_injective k)
    have hL : Algebra.trdeg K L = (k : Cardinal) := by
      have hb := ind.aevalEquiv.isTranscendenceBasis (IsTranscendenceBasis.mvPolynomial (Fin k) K)
      have hb' := hb.algebraMap_comp (A := L)
      simpa using hb'.lift_cardinalMk_eq_trdeg.symm
    have ha : Transcendental L a := by
      apply (IntermediateField.transcendental_adjoin_iff (F := K) (s := S)).mpr
      have hh := ht'.1.transcendental_adjoin (s := Set.range (Fin.succ : Fin k → Fin (k + 1)))
        (i := (0 : Fin (k + 1))) (by simp)
      change Transcendental (Algebra.adjoin K (Set.range (t ∘ Fin.succ))) (t 0)
      rwa [Set.range_comp]
    have htT : T.restrictScalars K = IntermediateField.adjoin K (Set.range t) := by
      change (IntermediateField.adjoin (IntermediateField.adjoin K S) {a}).restrictScalars K = _
      rw [IntermediateField.adjoin_adjoin_left, Fin.range_fin_succ]
      congr 1
      rw [Set.union_comm, Set.singleton_union]
      rfl
    have halg : Algebra.IsAlgebraic (T.restrictScalars K) F := htT.symm ▸ ht'.isAlgebraic_field
    let : Algebra.IsAlgebraic T F := halg
    let : Algebra.EssFiniteType T F :=
      Algebra.EssFiniteType.of_comp K (T.restrictScalars K) F
    let : Module.Finite T F := Algebra.finite_of_essFiniteType_of_isAlgebraic
    have hsysT : Systems T (k + 1) :=
      systems_equiv (RatFunc.algEquivOfTranscendental a ha).toRingEquiv (systems_ratFunc (ih L hL))
    exact systems_finite hsysT

end OMA.Mo265286

theorem OMA.solution : type_of% @OMA.S_mo_265286.main := by
  intro K F _ _ _ _ _ k n r htrdeg f d _ hdegree hconstant hbound
  exact OMA.Mo265286.systems_trdeg K k F htrdeg (Fin n) (Fin r) f d
    (fun i => (hdegree i).le) hconstant (by simpa using hbound)
