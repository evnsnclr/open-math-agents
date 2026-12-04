import Mathlib

namespace OMA.S_mo_448003

open scoped Quaternion

/-- The spectral norm is the supremum of the Euclidean lengths of the images
of unit vectors. `EuclideanSpace` uses the finite product ℓ² norm, also over ℍ. -/
noncomputable def spectralNorm {K : Type*} [NormedRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) : ℝ :=
  sSup {t : ℝ | ∃ u : EuclideanSpace K (Fin n), ‖u‖ = 1 ∧
    t = ‖WithLp.toLp 2 (A.mulVec (WithLp.ofLp u))‖}

noncomputable def pencilValue {K : Type*} [NormedRing K] [NormedAlgebra ℝ K]
    {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) K)
    (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  spectralNorm (∑ i, x i • A i) / ‖x‖

def localMaximumValues {K : Type*} [NormedRing K] [NormedAlgebra ℝ K]
    {n r : ℕ} (A : Fin r → Matrix (Fin n) (Fin n) K) : Set ℝ :=
  let sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin r)) 1
  pencilValue A '' {x ∈ sphere | IsLocalMaxOn (pencilValue A) sphere x}

def MaximaBound (K : Type*) [NormedRing K] [NormedAlgebra ℝ K] [Star K]
    (n r : ℕ) : Prop :=
  ∀ A : Fin r → Matrix (Fin n) (Fin n) K,
    (∀ i, (A i).IsHermitian) → (localMaximumValues A).encard ≤ (n : ℕ∞)

/--
MathOverflow https://mathoverflow.net/questions/448003, asked by Joseph Van Name.

For each of the real, complex, and quaternionic fields, does the spectral norm
of a Hermitian matrix pencil divided by the Euclidean norm of its real
coefficient vector have at most n distinct local maximum values on real
projective space, where n is the size of the matrices?

The displayed formula takes r real coordinates [x₁, …, xᵣ], so the domain is
real projective (r−1)-space (the displayed n−1 is read as r−1). The formula
presupposes a positive coefficient count r and its unit-vector supremum
definition presupposes a positive matrix size n. Each projective point has
two antipodal unit representatives. The projection from the unit sphere is
an open quotient map and the ratio is invariant under sign, so local
maximality can be tested on the sphere. The question explicitly asks for
local maximum values f([x]), so the image counts equal heights once, including
the common height in the author's projection example. Local maximality uses
the usual non-strict inequality. The spectral norm is taken directly over K
as in the displayed supremum, with the original size n also over ℍ.

Numerical controls over ℝ. For r = n = 3, the coordinate projections had
axis heights (1, 1, 1), and scaling them by (1, 2, 3) gave heights (1, 2, 3).
The heights exceeded those at the sampled nearby sphere points in the
coordinate planes, and antipodal representatives agreed. A single scalar
pencil gave one height on the two-point unit sphere.

For r = n = 3, also let the off-diagonal entries in positions (1,2), (1,3),
(2,3) be x, y, z, respectively, with their symmetric counterparts, and add
(x + 2y + 4z)I/1000. Computing the spectral norm from the cubic
λ³ − λ − 2xyz for the unshifted pencil on the sphere, a grid of 151 radii
and 720 angles in each spherical cap of angular radius 0.15 about
(1, ±1, ±1)/√3 gave cap maxima approximately 1.158745, 1.155291, 1.152980,
and 1.151822, respectively. Each sampled boundary maximum was lower than
its center value. This is a numerical control for four distinct heights in
positive dimensions.

Not stated here: The subsequent request for the maximum possible number if
the proposed bound fails is a separate extremal question.
-/
theorem main : ∀ n r : ℕ, 0 < n → 0 < r →
    MaximaBound ℝ n r ∧ MaximaBound ℂ n r ∧ MaximaBound ℍ n r := by
  sorry

end OMA.S_mo_448003
