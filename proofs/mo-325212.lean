import OMAStatements.S_mo_325212

/-
Crux: For every natural number t, let λ be the partition of t + 2 with
parts t + 1 and 1, and let σ be the swap of 0 and 1 in Fin 2. Then
character λ (extendedCycleType (t + 2) σ) = (t : ℂ) - 1, and
character λ (Multiset.replicate (t + 2) 1) = (t : ℂ) + 1.
-/

namespace OMA.Mo325212

open OMA.S_mo_325212 MvPolynomial
open scoped BigOperators

private noncomputable def exponent (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma exponent_add_first (a b r : ℕ) :
    exponent (a + r) b = exponent a b + Finsupp.single 0 r := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [exponent]

private lemma exponent_add_second (a b r : ℕ) :
    exponent a (b + r) = exponent a b + Finsupp.single 1 r := by
  apply Finsupp.ext
  intro i
  fin_cases i <;> simp [exponent]

private lemma coeff_first_power (a b r : ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    coeff (exponent (a + r) b) (p * X 0 ^ r) = coeff (exponent a b) p := by
  rw [exponent_add_first, X_pow_eq_monomial, coeff_mul_monomial, mul_one]

private lemma coeff_second_power (a b r : ℕ) (p : MvPolynomial (Fin 2) ℂ) :
    coeff (exponent a (b + r)) (p * X 1 ^ r) = coeff (exponent a b) p := by
  rw [exponent_add_second, X_pow_eq_monomial, coeff_mul_monomial, mul_one]

private lemma coeff_second_power_zero (a b r : ℕ) (p : MvPolynomial (Fin 2) ℂ)
    (h : b < r) : coeff (exponent a b) (p * X 1 ^ r) = 0 := by
  rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
  simpa [Finsupp.single_le_iff, exponent] using (not_le.mpr h)

private noncomputable def rowPolynomial (t : ℕ) : MvPolynomial (Fin 2) ℂ :=
  (X 0 - X 1) * (X 0 + X 1) ^ t

private lemma rowPolynomial_succ (t : ℕ) :
    rowPolynomial (t + 1) = rowPolynomial t * X 0 + rowPolynomial t * X 1 := by
  simp only [rowPolynomial, pow_succ, mul_assoc, mul_add]

private lemma rowPolynomial_coefficients (t : ℕ) :
    coeff (exponent (t + 1) 0) (rowPolynomial t) = 1 ∧
    coeff (exponent t 1) (rowPolynomial t) = (t : ℂ) - 1 := by
  induction t with
  | zero =>
    norm_num [rowPolynomial, exponent, coeff_sub, coeff_single_X]
  | succ t ih =>
    constructor
    · rw [rowPolynomial_succ, coeff_add, ← pow_one (X (R := ℂ) (0 : Fin 2)),
        ← pow_one (X (R := ℂ) (1 : Fin 2)), coeff_first_power,
        coeff_second_power_zero _ _ _ _ (by decide), add_zero]
      exact ih.1
    · rw [rowPolynomial_succ, coeff_add, ← pow_one (X (R := ℂ) (0 : Fin 2)),
        ← pow_one (X (R := ℂ) (1 : Fin 2)), coeff_first_power]
      rw [coeff_second_power (t + 1) 0 1, ih.1, ih.2]
      push_cast
      ring

private def twoRows (t : ℕ) : Nat.Partition (t + 2) where
  parts := ([t + 1, 1] : List ℕ)
  parts_pos := by
    intro i hi
    simp at hi
    rcases hi with rfl | rfl <;> omega
  parts_sum := by simp [Nat.add_assoc]

private lemma twoRows_card (t : ℕ) : (twoRows t).parts.card = 2 := rfl

private lemma twoRows_sorted (t : ℕ) :
    (twoRows t).parts.sort (· ≥ ·) = [t + 1, 1] := by
  change (Multiset.cons (t + 1) {1}).sort (· ≥ ·) = _
  rw [Multiset.sort_cons, Multiset.sort_singleton]
  simp

private lemma twoRows_first (t : ℕ) : rowLength (twoRows t) 0 = t + 1 := by
  simp [rowLength, twoRows_sorted]

private lemma twoRows_second (t : ℕ) : rowLength (twoRows t) 1 = 1 := by
  simp [rowLength, twoRows_sorted]

private def transposition : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private lemma transposition_type (t : ℕ) :
    extendedCycleType (t + 2) transposition = {2} + Multiset.replicate t 1 := by
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hs : transposition.support.card = 2 := Equiv.Perm.card_support_swap hne
  have hc : transposition.IsCycle := Equiv.Perm.isCycle_swap hne
  rw [extendedCycleType, hc.cycleType, hs]
  simp

private lemma twoRows_character (t : ℕ) (cycles : Multiset ℕ) :
    character (twoRows t) cycles =
      coeff (exponent (t + 2) 1)
        ((X 0 - X 1) *
          (cycles.map (fun r => X (R := ℂ) (0 : Fin 2) ^ r + X 1 ^ r)).prod) := by
  let vandermonde : MvPolynomial (Fin 2) ℂ :=
    ∏ i : Fin 2, ∏ j ∈ Finset.univ.filter (fun j : Fin 2 => i < j), (X i - X j)
  let powers : MvPolynomial (Fin 2) ℂ :=
    (cycles.map fun r => ∑ i : Fin 2, X i ^ r).prod
  unfold character
  change coeff (Finsupp.equivFunOnFinite.symm
      (fun i : Fin 2 => rowLength (twoRows t) i + (2 - 1 - i.val)))
      (vandermonde * powers) = _
  have he : Finsupp.equivFunOnFinite.symm
      (fun i : Fin 2 => rowLength (twoRows t) i + (2 - 1 - i.val)) =
        exponent (t + 2) 1 := by
    apply Finsupp.ext
    intro i
    fin_cases i
    · simp [exponent, twoRows_first, show t + 1 + 1 = t + 2 by omega]
    · simp [exponent, twoRows_second]
  have hzero : Finset.univ.filter (fun j : Fin 2 => 0 < j) = {1} := by decide
  have hone : Finset.univ.filter (fun j : Fin 2 => 1 < j) = ∅ := by decide
  rw [he]
  simp [vandermonde, powers, Fin.prod_univ_two, Fin.sum_univ_two, hzero, hone]

private lemma character_identity (t : ℕ) :
    character (twoRows t) (Multiset.replicate (t + 2) 1) = (t : ℂ) + 1 := by
  rw [twoRows_character]
  simp only [Multiset.map_replicate, Multiset.prod_replicate, pow_one]
  have h := (rowPolynomial_coefficients (t + 2)).2
  push_cast at h
  unfold rowPolynomial at h
  linear_combination h

private lemma character_transposition (t : ℕ) :
    character (twoRows t) (extendedCycleType (t + 2) transposition) = (t : ℂ) - 1 := by
  rw [transposition_type, twoRows_character]
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.map_replicate,
    Multiset.prod_add, Multiset.prod_singleton, Multiset.prod_replicate, pow_one]
  rw [show (X (R := ℂ) (0 : Fin 2) - X 1) *
      ((X 0 ^ 2 + X 1 ^ 2) * (X 0 + X 1) ^ t) =
        rowPolynomial t * X 0 ^ 2 + rowPolynomial t * X 1 ^ 2 by
      unfold rowPolynomial
      ring]
  rw [coeff_add, coeff_first_power, coeff_second_power_zero _ _ _ _ (by decide), add_zero]
  exact (rowPolynomial_coefficients t).2

private lemma shifted_point (t : ℕ) :
    (fun i : Fin 2 => (rowLength (twoRows t) i : ℂ) - ((i.val : ℂ) + 1)) =
      ![(t : ℂ), -1] := by
  funext i
  fin_cases i
  · simp [twoRows_first]
  · norm_num [twoRows_second]

private lemma no_polynomial (p : MvPolynomial (Fin 2) ℂ)
    (h : ∀ t : ℕ, eval ![(t : ℂ), -1] p = ((t : ℂ) - 1) / ((t : ℂ) + 1)) :
    False := by
  let s : Fin 2 → Polynomial ℂ := ![Polynomial.X, Polynomial.C (-1)]
  let q : Polynomial ℂ := eval₂Hom Polynomial.C s p
  have hq (x : ℂ) : q.eval x = eval ![x, -1] p := by
    change Polynomial.evalRingHom x (eval₂Hom Polynomial.C s p) = _
    rw [map_eval₂Hom]
    have hc : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id ℂ := by
      apply RingHom.ext
      intro z
      simp [Polynomial.evalRingHom]
    rw [hc]
    change eval (fun i => Polynomial.evalRingHom x (s i)) p = _
    have hs : (fun i => Polynomial.evalRingHom x (s i)) = ![x, -1] := by
      funext i
      fin_cases i <;> simp [s, Polynomial.evalRingHom]
    rw [hs]
  have heq : (Polynomial.X + 1) * q = Polynomial.X - 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨t, rfl⟩
    change Polynomial.eval (t : ℂ) ((Polynomial.X + 1) * q) =
      Polynomial.eval (t : ℂ) (Polynomial.X - 1)
    have ht : (t : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero t)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_one, hq, h]
    rw [mul_comm, div_mul_cancel₀ _ ht]
  have hf := congrArg (Polynomial.eval (-1 : ℂ)) heq
  norm_num at hf

end OMA.Mo325212

open OMA.S_mo_325212 OMA.Mo325212 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325212.main) := by
  intro h
  obtain ⟨_, p, _, _, _, hp⟩ := h 2 transposition
  apply no_polynomial (p 2)
  intro t
  have ht := hp (t + 2) (by omega) (twoRows t) 2 (twoRows_card t).le
  rw [shifted_point, character_identity, character_transposition] at ht
  exact ht
