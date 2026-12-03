import Mathlib

/-!
# Fourier pseudorandomness and four-term arithmetic progressions

Source: https://mathoverflow.net/questions/414931
Asked by Killua Zoldyck.
Credit: @evnsnclr

For every sufficiently small positive δ there is a family of Fourier-pseudorandom
subsets of the cyclic groups whose four-term progression count is
(c δ³ + o(1)) N² for an absolute positive constant c. For δ smaller than c,
the limiting normalized count exceeds the random benchmark δ⁴ in the question.

The opening density bound is used as written, |A| ≤ δN. The small positive
range for δ and the absolute constant come from the cited Exercise 1.3.5.
The displayed count (*) ranges over every cyclic pair (n, r), including r = 0
and progressions that wrap around. The index j uses modulus N = j + 1 so that
the family runs over the positive moduli in the limit N → ∞.
The Fourier transform of the indicator uses the normalized convention of
the cited text, dividing Mathlib's discrete Fourier transform by N. The
question's supremum over nonzero frequencies tending to zero is expressed as
an eventual upper bound by each positive ε, uniform over those frequencies.

Not stated here: the exercises for Tao's specific irrational-quadratic family
and the requests for references, hints, and mentoring. The theorem states
the cyclic existence claim in the question's title and body.

Numerical controls compared the pair count with enumeration of quadruples
having equal consecutive differences modulo N. In modulus 4, {0} and
{0, 2} gave counts 1 and 4. In modulus 5, the whole group and {0, 1, 2, 3}
gave 25 and 8. Direct evaluation of the normalized Fourier sum gave magnitude
1/4 at each nonzero frequency for the singleton in modulus 4 and zero to
floating-point precision for the whole group in modulus 5.
-/

namespace OMA.S_mo_414931

open Filter

def fourAPCount {N : ℕ} [NeZero N] (A : Finset (ZMod N)) : ℕ :=
  ((Finset.univ : Finset (ZMod N × ZMod N)).filter fun (n, r) =>
    n ∈ A ∧ n + r ∈ A ∧ n + 2 * r ∈ A ∧ n + 3 * r ∈ A).card

noncomputable def fourierCoeff {N : ℕ} [NeZero N]
    (A : Finset (ZMod N)) (ξ : ZMod N) : ℂ :=
  ZMod.dft (fun x : ZMod N => if x ∈ A then (1 : ℂ) else 0) ξ / (N : ℂ)

def FourierPseudorandom (A : (j : ℕ) → Finset (ZMod (j + 1))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    ∀ ξ : ZMod (j + 1), ξ ≠ 0 → ‖fourierCoeff (A j) ξ‖ < ε

theorem main :
    ∃ c : ℝ, 0 < c ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → δ < δ₀ →
        ∃ A : (j : ℕ) → Finset (ZMod (j + 1)),
          (∀ j : ℕ, ((A j).card : ℝ) ≤ δ * ((j : ℝ) + 1)) ∧
          FourierPseudorandom A ∧
          Tendsto (fun j : ℕ => (fourAPCount (A j) : ℝ) / ((j : ℝ) + 1)^2)
            atTop (nhds (c * δ^3)) := by
  sorry

end OMA.S_mo_414931

