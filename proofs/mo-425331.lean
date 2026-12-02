import OMAStatements.S_mo_425331

/-
Crux: For every A B C : Block and a b c : Fin 3 → ℝ, if A.trace = C.trace
and a, b, c are respectively the ordered eigenvalues of A, ordered
nonnegative singular values of B, and ordered eigenvalues of C, then
‖tracelessPart (curvatureMatrix A B C)‖ ≤
  3 * ((a 2 - a 0) + (c 2 - c 0) + 2 * (b 1 + b 2)).
-/

namespace OMA.S_mo_425331

open scoped Matrix.Norms.Frobenius BigOperators
open Matrix Filter Topology

private theorem frobenius_sq_entries {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  · positivity

private theorem frobenius_sq_trace {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) : ‖M‖ ^ 2 = (M.transpose * M).trace := by
  rw [frobenius_sq_entries, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, pow_two]
  exact Finset.sum_comm

private theorem frobenius_sq_orthogonal {M U V : Block}
    (hU : U ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hV : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ‖U.transpose * M * V‖ ^ 2 = ‖M‖ ^ 2 := by
  rw [frobenius_sq_trace, frobenius_sq_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have hU' := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hU
  have hV' := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hV
  calc
    _ = (V.transpose * (M.transpose * ((U * U.transpose) * M)) * V).trace := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hU', Matrix.one_mul, Matrix.trace_mul_cycle, hV', Matrix.one_mul]

private theorem frobenius_sq_blocks (A B C D : Block) :
    ‖Matrix.fromBlocks A B C D‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 + ‖D‖ ^ 2 := by
  simp only [frobenius_sq_entries, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Finset.sum_add_distrib]
  ring

private theorem frobenius_sq_diagonal_bound {v : Fin 3 → ℝ} {d : ℝ}
    (h : ∀ i, |v i| ≤ d) : ‖Matrix.diagonal v‖ ^ 2 ≤ 3 * d ^ 2 := by
  have hd : 0 ≤ d := (abs_nonneg (v 0)).trans (h 0)
  rw [Matrix.frobenius_norm_diagonal, PiLp.norm_eq_of_L2, Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
    calc
      (∑ i, (v i) ^ 2) ≤ ∑ _ : Fin 3, d ^ 2 :=
        Finset.sum_le_sum fun i _ => sq_le_sq.mpr (by simpa only [abs_of_nonneg hd] using h i)
      _ = 3 * d ^ 2 := by simp
  · positivity

private theorem trace_diagonalization {A Q : Block} {a : Fin 3 → ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (h : Q.transpose * A * Q = Matrix.diagonal a) :
    A.trace = ∑ i, a i := by
  have htrace := congrArg Matrix.trace h
  rwa [Matrix.trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hQ, Matrix.one_mul,
    Matrix.trace_diagonal] at htrace

private theorem trace_curvature (A B C : Block) :
    (curvatureMatrix A B C).trace = A.trace + C.trace := by
  simp only [curvatureMatrix, Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]

private theorem ordered_bounds {v : Fin 3 → ℝ} (hv : Monotone v) (i : Fin 3) :
    v 0 ≤ v i ∧ v i ≤ v 2 :=
  ⟨hv (Fin.zero_le i), hv (by omega)⟩

private theorem average_bounds {v : Fin 3 → ℝ} (hv : Monotone v) :
    v 0 ≤ (∑ i, v i) / 3 ∧ (∑ i, v i) / 3 ≤ v 2 := by
  rw [Fin.sum_univ_three]
  have h₀ := ordered_bounds hv 0
  have h₁ := ordered_bounds hv 1
  constructor <;> linarith [h₀.2, h₁.1, h₁.2]

private theorem centered_sq_bound {A Q : Block} {a : Fin 3 → ℝ}
    (ha : Monotone a) (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hD : Q.transpose * A * Q = Matrix.diagonal a) :
    ‖A - (A.trace / 3) • (1 : Block)‖ ^ 2 ≤ 3 * (a 2 - a 0) ^ 2 := by
  let q := A.trace / 3
  have hcenter : Q.transpose * (A - q • (1 : Block)) * Q =
      Matrix.diagonal (fun i => a i - q) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hQ, Matrix.smul_one_eq_diagonal,
      Matrix.diagonal_sub]
  change ‖A - q • (1 : Block)‖ ^ 2 ≤ _
  rw [← frobenius_sq_orthogonal hQ hQ, hcenter]
  apply frobenius_sq_diagonal_bound
  have hq : a 0 ≤ q ∧ q ≤ a 2 := by
    simpa only [q, trace_diagonalization hQ hD] using average_bounds ha
  intro i
  obtain ⟨hi₀, hi₂⟩ := ordered_bounds ha i
  exact abs_le.mpr ⟨by linarith [hq.2], by linarith [hq.1]⟩

private theorem traceless_bound (A B C : Block) (a b c : Fin 3 → ℝ)
    (heq : A.trace = C.trace) (ha : HasOrderedEigenvalues A a)
    (hb : HasOrderedSingularValues B b) (hc : HasOrderedEigenvalues C c) :
    ‖tracelessPart (curvatureMatrix A B C)‖ ≤
      3 * ((a 2 - a 0) + (c 2 - c 0) + 2 * (b 1 + b 2)) := by
  rcases ha with ⟨ha, Q, hQ, hA⟩
  rcases hc with ⟨hc, P, hP, hC⟩
  rcases hb with ⟨hb₀, hb, U, V, hU, hV, hB⟩
  have hcut : (curvatureMatrix A B C).trace / 6 = A.trace / 3 := by
    rw [trace_curvature, ← heq]
    ring
  have hblocks : tracelessPart (curvatureMatrix A B C) =
      Matrix.fromBlocks (A - (A.trace / 3) • (1 : Block)) B B.transpose
        (C - (C.trace / 3) • (1 : Block)) := by
    rw [tracelessPart, hcut, ← heq, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [curvatureMatrix, Matrix.sub_apply]
  have hAsq := centered_sq_bound ha hQ hA
  have hCsq := centered_sq_bound hc hP hC
  have hb₁ : 0 ≤ b 1 := hb₀.trans (ordered_bounds hb 1).1
  have hb₂ : 0 ≤ b 2 := hb₀.trans (ordered_bounds hb 2).1
  have hBsq : ‖B‖ ^ 2 ≤ 3 * (b 1 + b 2) ^ 2 := by
    rw [← frobenius_sq_orthogonal hU hV, hB]
    apply frobenius_sq_diagonal_bound
    intro i
    obtain ⟨hi₀, hi₂⟩ := ordered_bounds hb i
    rw [abs_of_nonneg (hb₀.trans hi₀)]
    linarith
  have ha' : 0 ≤ a 2 - a 0 := sub_nonneg.mpr (ordered_bounds ha 0).2
  have hc' : 0 ≤ c 2 - c 0 := sub_nonneg.mpr (ordered_bounds hc 0).2
  have hb' : 0 ≤ b 1 + b 2 := add_nonneg hb₁ hb₂
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hblocks, frobenius_sq_blocks, Matrix.frobenius_norm_transpose]
  nlinarith only [hAsq, hBsq, hCsq, sq_nonneg (a 2 - a 0), sq_nonneg (c 2 - c 0),
    sq_nonneg (b 1 + b 2), mul_nonneg ha' hc', mul_nonneg ha' hb', mul_nonneg hc' hb']

private theorem eigenvalues_nonneg {A Q : Block} {a : Fin 3 → ℝ}
    (hA : A.PosSemidef) (hD : Q.transpose * A * Q = Matrix.diagonal a) (i : Fin 3) :
    0 ≤ a i := by
  have h := hA.conjTranspose_mul_mul_same Q
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hD] at h
  simpa only [Matrix.diagonal_apply_eq] using h.diag_nonneg (i := i)

private theorem affine_rpow {p k η : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hk : 0 < k) (hη : 0 < η) :
    ∃ D : ℝ, ∀ t : ℝ, 0 ≤ t → k * t ^ p ≤ η * t + D := by
  have h := (tendsto_rpow_neg_atTop (show 0 < 1 - p by linarith)).eventually
    (eventually_lt_nhds (div_pos hη hk))
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp h
  let T := max 1 R
  have hT : 0 < T := (show (0 : ℝ) < 1 by norm_num).trans_le (le_max_left _ _)
  refine ⟨k * T ^ p, fun t ht => ?_⟩
  by_cases htT : T ≤ t
  · have hratio : t ^ (-(1 - p)) < η / k := hR t ((le_max_right (1 : ℝ) R).trans htT)
    have hratio' : k * t ^ (-(1 - p)) ≤ η := by
      rw [mul_comm]
      exact (lt_div_iff₀ hk).mp hratio |>.le
    have hpow : t ^ p = t * t ^ (-(1 - p)) := by
      calc
        _ = t ^ ((1 : ℝ) + -(1 - p)) := by rw [show (1 : ℝ) + -(1 - p) = p by ring]
        _ = _ := by rw [Real.rpow_add (hT.trans_le htT), Real.rpow_one]
    calc
      k * t ^ p = t * (k * t ^ (-(1 - p))) := by rw [hpow]; ring
      _ ≤ t * η := mul_le_mul_of_nonneg_left hratio' ht
      _ ≤ _ := by rw [mul_comm t η]; exact le_add_of_nonneg_right (by positivity)
  · have hpow := Real.rpow_le_rpow ht (le_of_not_ge htT) hp
    exact (mul_le_mul_of_nonneg_left hpow hk.le).trans
      (le_add_of_nonneg_left (mul_nonneg hη.le ht))

end OMA.S_mo_425331

open OMA.S_mo_425331
open scoped Matrix.Norms.Frobenius BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_425331.main := by
  refine ⟨1, by norm_num, fun G _ => ?_⟩
  refine ⟨1, by norm_num, fun H hH => ?_⟩
  refine ⟨1, by norm_num, fun δ _ _ => ?_⟩
  refine ⟨1, by norm_num, fun J _ => ?_⟩
  refine ⟨1, by norm_num, fun ε₀ hε₀ _ => ?_⟩
  refine ⟨1, by norm_num, fun K hK => ?_⟩
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨min 1 (1 / (6 * H)), lt_min (by norm_num) (by positivity), le_rfl,
    fun θ hθ hθmax => ?_⟩
  have hθ' : θ < 1 := hθmax.trans_le (min_le_left _ _)
  refine ⟨1, by norm_num, fun L hL ε hε => ?_⟩
  have hL' : 0 < L := zero_lt_one.trans_le hL
  let q : ℝ := (2 + ε₀)⁻¹
  have hden : 0 < 2 + ε₀ := by positivity
  have hq : 0 < q := inv_pos.mpr hden
  have hq' : 2 * q < 1 := by
    change 2 * (2 + ε₀)⁻¹ < 1
    rw [← div_eq_mul_inv]
    exact (div_lt_one hden).mpr (by linarith)
  obtain ⟨D, hD⟩ := affine_rpow (p := 1 - θ) (k := 6 * L)
    (sub_nonneg.mpr hθ'.le) (by linarith) (by positivity) hε
  obtain ⟨E, hE⟩ := affine_rpow (p := 2 * q) (k := 6 * K ^ q)
    (by positivity) hq' (by positivity) hε
  refine ⟨D + E, fun A B C hpinched => ?_⟩
  rcases hpinched with ⟨hpos, heq, a, b, c, ha, hb, hc, _, _, _, _, hpower, hgapA, hgapC⟩
  have hnorm := traceless_bound A B C a b c heq ha hb hc
  let t := A.trace
  let s := b 1 + b 2
  obtain ⟨_, QA, hQA, hAd⟩ := ha
  obtain ⟨_, QC, hQC, hCd⟩ := hc
  have hposA : A.PosSemidef := hpos.submatrix (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 3)
  have hposC : C.PosSemidef := hpos.submatrix (Sum.inr : Fin 3 → Fin 3 ⊕ Fin 3)
  have ha₀ := eigenvalues_nonneg hposA hAd
  have hc₀ := eigenvalues_nonneg hposC hCd
  have hat : a 0 ≤ t := by
    change a 0 ≤ A.trace
    rw [trace_diagonalization hQA hAd, Fin.sum_univ_three]
    linarith [ha₀ 1, ha₀ 2]
  have hct : c 0 ≤ t := by
    change c 0 ≤ A.trace
    rw [heq, trace_diagonalization hQC hCd, Fin.sum_univ_three]
    linarith [hc₀ 1, hc₀ 2]
  have ht : 0 ≤ t := (ha₀ 0).trans hat
  have hs : 0 ≤ s := add_nonneg (hb.1.trans (ordered_bounds hb.2.1 1).1)
    (hb.1.trans (ordered_bounds hb.2.1 2).1)
  have hsPow : s ^ (2 + ε₀) ≤ K * t ^ 2 := calc
    _ ≤ K * a 0 * c 0 := hpower
    _ = K * (a 0 * c 0) := by ring
    _ ≤ _ := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hat hct (hc₀ 0) ht) hK'.le
  have hsBound : s ≤ K ^ q * t ^ (2 * q) := by
    calc
      s = (s ^ (2 + ε₀)) ^ q := (Real.rpow_rpow_inv hs hden.ne').symm
      _ ≤ (K * t ^ 2) ^ q := Real.rpow_le_rpow (Real.rpow_nonneg hs _) hsPow hq.le
      _ = _ := by
        rw [Real.mul_rpow hK'.le (sq_nonneg t)]
        congr 1
        exact (Real.rpow_natCast_mul ht 2 q).symm
  have haBound : a 2 - a 0 ≤ L * t ^ (1 - θ) := by
    have h := Real.rpow_le_rpow (ha₀ 0) hat (sub_nonneg.mpr hθ'.le)
    linarith only [hgapA, mul_le_mul_of_nonneg_left h hL'.le]
  have hcBound : c 2 - c 0 ≤ L * t ^ (1 - θ) := by
    have h := Real.rpow_le_rpow (hc₀ 0) hct (sub_nonneg.mpr hθ'.le)
    linarith only [hgapC, mul_le_mul_of_nonneg_left h hL'.le]
  change b 1 + b 2 ≤ _ at hsBound
  rw [trace_curvature, ← heq]
  change ‖tracelessPart (curvatureMatrix A B C)‖ ≤ ε * (t + t) + (D + E)
  linarith only [hnorm, haBound, hcBound, hsBound, hD t ht, hE t ht]
