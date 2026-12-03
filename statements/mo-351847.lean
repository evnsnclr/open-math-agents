import Mathlib

/-!
# Two questions around the abc-conjecture

Source: https://mathoverflow.net/questions/351847
Asked by user6671. Formalization credit to @evnsnclr.

Part 3 asks whether the real matrix G_n in the edit is positive definite
for every positive integer n. The edit introduces this as a more precise
version of part 2 and asks whether G_n as defined there is positive definite.

The displayed range 1 ≤ a,b ≤ n is represented by adding one to each
index in Fin n. In the displayed formula for R(a,b), the quotient is exact
in the natural numbers because gcd(a,b) divides a, b, and a+b. The radical
is the product of the distinct prime divisors of that quotient. The edit
presents G_n as a Gram matrix of real inner products and asks for positive
definiteness, interpreted as symmetry and a strictly positive quadratic
form on every nonzero real vector.

Not stated here: Part 1 asks broadly about applications of the abc-conjecture.
Part 2 asks about Euclidean embeddability for all positive exponents. This
file follows the edit's precise matrix question at exponent one. The
explicit abc inequality in the setup is also outside part 3.

Controls: For 1 ≤ a,b ≤ 20, checked the quotient against x*y*(x+y), with
x=a/gcd(a,b) and y=b/gcd(a,b), and the entry against (1-D_1(a,b)^2)/2 using
exact rational arithmetic. Checked symmetry, diagonal entries equal to
1/2, and positive leading elimination pivots through size 20.
-/

namespace OMA.S_mo_351847

noncomputable def R (a b : ℕ) : ℕ :=
  UniqueFactorizationMonoid.radical (a * b * (a + b) / (Nat.gcd a b) ^ 3)

noncomputable def G (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    let r : ℝ := R (i.val + 1) (j.val + 1)
    (-2 / r ^ 2) * (4 / r ^ 2 - 2)

theorem main : ∀ n : ℕ, 0 < n → (G n).PosDef := by
  sorry

end OMA.S_mo_351847
