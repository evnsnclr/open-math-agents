import Mathlib

/-!
# The value of L(1, χ₉₅₂₉) and Littlewood’s bound

Michael Beeson asked this question at https://mathoverflow.net/questions/434445.

The normalized Dirichlet L-value at 1 for the real quadratic field ℚ(√9529)
strictly exceeds exp(γ), where γ is the Euler–Mascheroni constant. This is the
comparison in the question’s sentences giving d = 9529 and the two normalized
numerical values. Both logarithms are natural. The decimals in the question
are approximations, and the comparison uses the exact threshold exp(γ).
The question invokes GRH for Littlewood’s upper bound. The comparison at
9529 is unconditional.

The question specifies the Dirichlet series with Kronecker-symbol coefficients.
The field discriminant is 9529 = 13 × 733, with both primes congruent to 1 mod 4.
By quadratic reciprocity, its Kronecker character is the product of the Legendre
characters modulo 13 and 733, taken at level 9529. Mathlib’s complex Dirichlet
L-function gives the value at 1. The real part expresses the comparison of this
real value with the real threshold.

In PARI/GP, the factorized character agreed with the Kronecker symbol on every
residue modulo 9529. For d = 5, 13, 17, and 9529, the series summed through four
periods with a summation-by-parts tail bound enclosed the corresponding PARI/GP
L-value. At 9529 the normalized value was about 1.783907699950, agreeing with
Henri Cohen’s comment, compared with exp(γ) about 1.781072417990. The series
check used 38116 terms and a maximum absolute character prefix sum of 53.
https://mathoverflow.net/questions/434445#comment1119032_434445

Not stated here: the existence of a negative-Pell-solvable radicand exceeding
the threshold is the broader question for which Beeson supplies 9529 as a
candidate. The candidate’s Pell solvability is given in the question and was
also checked by computing the continued-fraction period, which is 89. The
requests for a computational method and for an explanation of the empirical
period pattern are open-ended.
-/

namespace OMA.S_mo_434445

noncomputable def chi9529 : DirichletCharacter ℂ 9529 := by
  letI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  letI : Fact (Nat.Prime 733) := ⟨by norm_num⟩
  let chi13 := (quadraticChar (ZMod 13)).ringHomComp (Int.castRingHom ℂ)
  let chi733 := (quadraticChar (ZMod 733)).ringHomComp (Int.castRingHom ℂ)
  exact DirichletCharacter.changeLevel (by decide : 13 ∣ 9529) chi13 *
    DirichletCharacter.changeLevel (by decide : 733 ∣ 9529) chi733

theorem main :
    (chi9529.LFunction 1).re / Real.log (Real.log 9529) >
      Real.exp Real.eulerMascheroniConstant := by
  sorry

end OMA.S_mo_434445
