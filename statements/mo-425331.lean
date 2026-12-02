import Mathlib

namespace OMA.S_mo_425331

open scoped Matrix.Norms.Frobenius

abbrev Block := Matrix (Fin 3) (Fin 3) ℝ

abbrev CurvatureMatrix := Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ

def curvatureMatrix (A B C : Block) : CurvatureMatrix :=
  Matrix.fromBlocks A B B.transpose C

def HasOrderedEigenvalues (A : Block) (a : Fin 3 → ℝ) : Prop :=
  Monotone a ∧
    ∃ Q : Block, Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      Q.transpose * A * Q = Matrix.diagonal a

def HasOrderedSingularValues (B : Block) (b : Fin 3 → ℝ) : Prop :=
  0 ≤ b 0 ∧ Monotone b ∧
    ∃ U V : Block, U ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      V ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      U.transpose * B * V = Matrix.diagonal b

def HamiltonPinched (G H δ J ε₀ K θ L : ℝ) (A B C : Block) : Prop :=
  (curvatureMatrix A B C).PosSemidef ∧ A.trace = C.trace ∧
  ∃ a b c : Fin 3 → ℝ,
    HasOrderedEigenvalues A a ∧ HasOrderedSingularValues B b ∧
    HasOrderedEigenvalues C c ∧
    let s := b 1 + b 2
    s ^ (2 : ℕ) ≤ G * a 0 * c 0 ∧
    a 2 ≤ H * a 0 ∧ c 2 ≤ H * c 0 ∧
    s ^ (2 + δ) ≤ J * a 0 * c 0 * (A.trace - 2 * (∑ i, b i) + C.trace) ^ δ ∧
    s ^ (2 + ε₀) ≤ K * a 0 * c 0 ∧
    a 2 ≤ a 0 + L * a 0 ^ (1 - θ) ∧
    c 2 ≤ c 0 + L * c 0 ^ (1 - θ)

noncomputable def tracelessPart (M : CurvatureMatrix) : CurvatureMatrix :=
  M - (M.trace / 6) • (1 : CurvatureMatrix)

/--
Matheus Horácio, https://mathoverflow.net/questions/425331.

The question asks how the preceding estimates imply that, for every positive
ε, the norm of the traceless curvature operator is at most ε times the scalar
curvature plus a finite constant. For the fixed pinching constants, one real
constant works at every curvature operator in the pinching set, hence at every
point and time where the Ricci flow satisfies those inequalities.

The first sentence gives the two three-dimensional blocks on the self-dual
and anti-self-dual two-forms. The sentence about diagonal form uses the
separate orthonormal basis choices of Hamilton §6 and Cao–Zhu §5.2. Thus
aᵢ and cᵢ are increasing eigenvalues and bᵢ are increasing nonnegative
singular values. Lean indices 0, 1, 2 correspond to 1, 2, 3 in the question.
The inequality with a − 2b + c uses the traces of A and C and the sum of the
singular values of B, as in those sources. Equality of the two traces is the
first Bianchi identity in this four-dimensional block description. The quoted
nonnegativity condition is positive semidefiniteness of the full operator.

For R in the final displayed estimate, the curvature matrix normalization
is that of Hamilton §2 and Cao–Zhu §1.3, in which R = tr(Rm). The traceless
part in Corollary 5.2.7 subtracts (R / 6) times the identity. The norm is
the Hilbert–Schmidt norm in the orthonormal block basis. The five displayed
estimates form the explicit hypothesis `HamiltonPinched`. The constants
are fixed before choosing the slope ε, and ε₀ denotes the exponent in
the fourth pinching inequality. The quoted successive choices are expressed
by a positive threshold for each parameter, chosen after the preceding
parameters. Large choices are at least their threshold and small choices
are strictly between zero and their threshold. The threshold for θ is at
most both 1 and 1 / (6H), as in the proof of Cao–Zhu Proposition 5.2.6.

Not stated here: preservation under the ODE and the Ricci flow is the quoted
input. This states the deduction from the five pointwise inequalities.

Numerical controls: with (G, H, δ, J, ε₀, K, θ, L) =
(4, 14, 0.01, 4, 0.1, 4, 0.01, 3), checked the five inequalities and compared
the trace and the projected matrix norm for zero curvature, the round matrix 3I
(with R = 18 and norm zero), and A = diag(1, 2, 3), C = 2I, with B having
first column (0.3, 0.4, 0) and all other entries zero. In the last case
R = 12, the singular values are 0, 0, 0.5, and the norm is √(5/2).
At H = 14, checked that the cap 1 / 84 lies above 0.01 and below 1 / 2.
-/
theorem main :
    ∃ Gmin : ℝ, 0 < Gmin ∧ ∀ G : ℝ, Gmin ≤ G →
    ∃ Hmin : ℝ, 0 < Hmin ∧ ∀ H : ℝ, Hmin ≤ H →
    ∃ δmax : ℝ, 0 < δmax ∧ ∀ δ : ℝ, 0 < δ → δ < δmax →
    ∃ Jmin : ℝ, 0 < Jmin ∧ ∀ J : ℝ, Jmin ≤ J →
    ∃ ε₀max : ℝ, 0 < ε₀max ∧ ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ < ε₀max →
    ∃ Kmin : ℝ, 0 < Kmin ∧ ∀ K : ℝ, Kmin ≤ K →
    ∃ θmax : ℝ, 0 < θmax ∧ θmax ≤ min 1 (1 / (6 * H)) ∧
      ∀ θ : ℝ, 0 < θ → θ < θmax →
    ∃ Lmin : ℝ, 0 < Lmin ∧ ∀ L : ℝ, Lmin ≤ L →
    ∀ ε : ℝ, 0 < ε →
      ∃ Cε : ℝ, ∀ A B C : Block, HamiltonPinched G H δ J ε₀ K θ L A B C →
        ‖tracelessPart (curvatureMatrix A B C)‖ ≤ ε * (curvatureMatrix A B C).trace + Cε := by
  sorry

end OMA.S_mo_425331

