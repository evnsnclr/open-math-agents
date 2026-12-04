import Mathlib

namespace OMA.S_mo_188681

universe u

/-- The Grassmannian of vector subspaces of dimension `r` in `K^d`. -/
structure Grassmannian (K : Type u) [Field K] (r d : ℕ) where
  subspace : Submodule K (Fin d → K)
  finrank_subspace : Module.finrank K subspace = r

/-- An increasing selection of the rows of a maximal minor. -/
abbrev PluckerIndex (r d : ℕ) := Fin r ↪o Fin d

/-- Maximal minors of a basis matrix. Changing basis multiplies all coordinates by the
same nonzero scalar, so vanishing of homogeneous polynomials is independent of the basis. -/
noncomputable def pluckerCoordinates {K : Type u} [Field K] {r d : ℕ}
    (U : Grassmannian K r d) (I : PluckerIndex r d) : K :=
  let basis := Module.finBasisOfFinrankEq K U.subspace U.finrank_subspace
  Matrix.det (fun i j : Fin r => (basis j).val (I i))

/-- The pullback of the projective Zariski topology in Plücker coordinates. -/
instance {K : Type u} [Field K] {r d : ℕ} : TopologicalSpace (Grassmannian K r d) :=
  TopologicalSpace.generateFrom
    {S | ∃ (p : MvPolynomial (PluckerIndex r d) K) (m : ℕ), p.IsHomogeneous m ∧
      S = {U | MvPolynomial.eval (pluckerCoordinates U) p ≠ 0}}

/--
MathOverflow question by peter, https://mathoverflow.net/questions/188681.

In projective space of dimension `2k+1` over an algebraically closed field of
characteristic zero, must a closed irreducible family of pairwise intersecting
projective `k`-planes, of Zariski dimension exactly `k` and with no common point,
lie in one projective hyperplane?

The opening paragraph specifies the field, projective ambient space and range
`1 ≤ l ≤ n-1`. The final question sets `n = 2k+1`, `l = k` and asks about
dimension equal to `k`, so the range becomes `1 ≤ k`.
The opening paragraph uses `Gr(l+1,n+1)`, so the planes are represented by
vector subspaces of dimension `k+1` in a vector space of dimension `2k+2`.
A projective intersection is nonempty exactly when the vector intersection
contains a nonzero vector. The target `P^(2k)` is represented by a vector
subspace of dimension `2k+1`.
The edit excludes base points and requires `X` to be closed and irreducible in
the Grassmannian. Thus the intersection of all vector subspaces is zero, and
the dimension of the Zariski closure from the opening paragraph is the
topological Krull dimension of `X` itself in the Plücker Zariski topology.

Not stated here: The maximum dimension for general `n, l` and the separate
question about families attaining that maximum. The final implication
singled out by the asker uses the specific dimension `k`.

Controls over the rationals checked vector ranks for two configurations at
`k = 1`. Three sides of a coordinate triangle have pairwise intersection
dimension 1, common intersection dimension 0, and span dimension 3. Three
lines through a coordinate point spanning the ambient space have the same
pairwise intersection dimensions, common dimension 1, and span dimension 4.

At `k = 2`, the tangent planes to the Veronese surface give a closed
irreducible family isomorphic to the projective plane
(https://arxiv.org/abs/1203.0213, Theorem 3 and Remark 4(a)).
In the model of ternary quadratics, the plane indexed by a nonzero linear form
consists of its products with linear forms. Exact rank checks for the three
coordinate forms gave plane dimensions 3, pairwise vector intersection
dimensions 1, common intersection dimension 0, and span dimension 6.
The matrix of coefficients of the maximal minors has rank 10 against the
10 ternary cubic monomials, as expected for the cubic Veronese parametrization
in Plücker coordinates.
-/
theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
      (k : ℕ) (_ : 1 ≤ k) (X : Set (Grassmannian K (k + 1) (2 * k + 2))),
    IsClosed X →
    IsIrreducible X →
    (∀ U ∈ X, ∀ V ∈ X, U.subspace ⊓ V.subspace ≠ ⊥) →
    (⨅ U : X, U.val.subspace) = ⊥ →
    topologicalKrullDim X = (k : WithBot ℕ∞) →
    ∃ H : Submodule K (Fin (2 * k + 2) → K),
      Module.finrank K H = 2 * k + 1 ∧ ∀ U ∈ X, U.subspace ≤ H := by
  sorry

end OMA.S_mo_188681
