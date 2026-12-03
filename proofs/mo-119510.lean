import OMAStatements.S_mo_119510

-- Crux: ∀ (T S : ℤ →ₗ[ℤ] ℤ) (z : ℤ), S (T z) = T (S z).

open OMA.S_mo_119510

private theorem integerLinearMapsCommute (T S : ℤ →ₗ[ℤ] ℤ) (z : ℤ) :
    S (T z) = T (S z) := by
  have apply_eq (A : ℤ →ₗ[ℤ] ℤ) (x : ℤ) : A x = x * A 1 := by
    calc
      A x = A (x • (1 : ℤ)) := by simp
      _ = x * A 1 := by rw [map_smul, smul_eq_mul]
  rw [apply_eq S (T z), apply_eq T (S z), apply_eq S z, apply_eq T z]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_119510.main := by
  intro n U origin_mem f smooth fixedPoints first second
  have compare (d : localHomology n U ⟨0, origin_mem⟩ →ₗ[ℤ]
      localHomology n (Coordinates n) 0) :
      first.coordinates (d (first.neighborhood.symm 1)) =
        second.coordinates (d (second.neighborhood.symm 1)) := by
    let T : ℤ →ₗ[ℤ] ℤ :=
      first.coordinates.toLinearMap.comp (d.comp first.neighborhood.symm.toLinearMap)
    let S : ℤ →ₗ[ℤ] ℤ :=
      second.coordinates.toLinearMap.comp first.coordinates.symm.toLinearMap
    have transport (c : localHomology n U ⟨0, origin_mem⟩) :
        S (first.neighborhood c) = second.neighborhood c := by
      change second.coordinates (first.coordinates.symm (first.neighborhood c)) = _
      rw [← first.compatible c, LinearEquiv.symm_apply_apply, second.compatible]
    let z : ℤ := first.neighborhood (second.neighborhood.symm 1)
    have hz : S z = 1 := by
      change S (first.neighborhood (second.neighborhood.symm 1)) = 1
      rw [transport, LinearEquiv.apply_symm_apply]
    calc
      first.coordinates (d (first.neighborhood.symm 1)) = T 1 := rfl
      _ = T (S z) := congrArg T hz.symm
      _ = S (T z) := (integerLinearMapsCommute T S z).symm
      _ = second.coordinates (d (second.neighborhood.symm 1)) := by
        simp [S, T, z]
  exact compare _
