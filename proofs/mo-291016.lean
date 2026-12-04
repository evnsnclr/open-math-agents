import OMAStatements.S_mo_291016

-- Crux (a closed statement): OMA.S_mo_291016.spinFreeRank 8 = 2.
-- In degree 8 the quaternionic projective plane represents a nonzero kernel class.
-- https://mathoverflow.net/questions/291016

open OMA.S_mo_291016

private theorem spinFreeRank_eight : spinFreeRank 8 = 2 := by
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291016.main) := by
  intro h
  have hinj := h 8 (Or.inl rfl)
  let x : SpinBordism 8 := (0, 0, 0)
  let y : SpinBordism 8 := (0, fun _ => 1, 0)
  have hxy : x = y := hinj (show alpha 8 x = alpha 8 y from rfl)
  let i : Fin (spinFreeRank 8 - koFreeRank 8) := ⟨0, by
    rw [spinFreeRank_eight]
    decide⟩
  have h01 : (0 : ℤ) = 1 :=
    congrArg (fun z : SpinBordism 8 => z.2.1 i) hxy
  exact zero_ne_one h01
