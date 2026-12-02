import OMAStatements.S_mo_401350

/- Crux: ∀ (k : Type*) [Field k],
    OMA.S_mo_401350.projectiveDimension
      (⊥ : Ideal (MvPolynomial (Fin (0 + 1)) k)) ≠ ⊥.
   The zero ideal gives a projective point because the degree-one variable
   lies in the irrelevant ideal and is nonzero. -/

open OMA.S_mo_401350

noncomputable local instance (k : Type*) [Field k] :
    GradedRing (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) k) :=
  MvPolynomial.gradedAlgebra

private theorem projectiveDimension_zeroIdeal_ne_bot (k : Type*) [Field k] :
    projectiveDimension (⊥ : Ideal (MvPolynomial (Fin (0 + 1)) k)) ≠ ⊥ := by
  unfold projectiveDimension topologicalKrullDim
  apply Order.krullDim_ne_bot_iff.mpr
  let x : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) k) :=
    { asHomogeneousIdeal := ⊥
      isPrime := Ideal.isPrime_bot
      not_irrelevant_le := by
        intro h
        have hx := HomogeneousIdeal.mem_irrelevant_of_mem
          (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) k) (Nat.zero_lt_succ 0)
          (MvPolynomial.isHomogeneous_X k (0 : Fin (0 + 1)))
        exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp (h hx)) }
  let y : ProjectiveSpectrum.zeroLocus
      (MvPolynomial.homogeneousSubmodule (Fin (0 + 1)) k)
      ((⊥ : Ideal (MvPolynomial (Fin (0 + 1)) k)) : Set _) :=
    ⟨x, (ProjectiveSpectrum.mem_zeroLocus _ _ _).mpr (by
      intro f hf
      exact (Ideal.mem_bot.mp hf).symm ▸ zero_mem x.asHomogeneousIdeal)⟩
  exact ⟨⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401350.main) := by
  intro h
  obtain ⟨p, _, hDegree, M, hEval⟩ :=
    h (ULift ℚ) 0 ⊥ (Ideal.IsHomogeneous.bot _) (fun _ => 0)
  have hp : p = 0 := by
    apply p.eq_zero_of_infinite_isRoot
    let f (t : ℕ) : ℚ := (M + t : ℕ)
    have hf : Function.Injective f := by
      intro a b hab
      exact Nat.add_left_cancel (Nat.cast_injective (R := ℚ) hab)
    apply (Set.infinite_range_of_injective hf).mono
    rintro _ ⟨t, rfl⟩
    change p.eval (↑(M + t)) = 0
    rw [hEval (M + t) (Nat.le_add_right M t), Int.cast_eq_zero]
    unfold filtrationWeight
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    simp [monomialWeight]
  have hDim := hDegree.symm
  simp only [hp, Polynomial.degree_zero, WithBot.map_bot, WithBot.add_eq_bot,
    WithBot.one_ne_bot, or_false] at hDim
  exact projectiveDimension_zeroIdeal_ne_bot _ hDim
