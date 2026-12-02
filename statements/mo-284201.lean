import Mathlib

/-!
# On triangle comparison in Riemannian manifolds with upper sectional curvature bound

Source: https://mathoverflow.net/questions/284201, asked by Changyu Guo.
Credit: @evnsnclr

Does a positive constant depending only on the positive sectional curvature bound
and the fraction control the distance between the two fractional points by the
ambient distance between their endpoints?

The opening assumption of a complete smooth Riemannian manifold is expressed
using a Hausdorff, second-countable, finite-dimensional real smooth manifold
without boundary, with a smooth tangent inner product and its complete
Riemannian distance. Sectional
curvature is computed from the smooth metric-compatible torsion-free connection.
The sign convention is that the unit sphere has curvature +1, with
R(X,Y)Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z. The curvature bound tests smooth
vector fields, whose values realize arbitrary tangent vectors at each point,
and uses the positive Gram determinant of each spanning pair.

The sentence fixing B is read as specifying an open metric ball with positive
radius strictly below π / (2 √k). The following sentence specifies the two
unique geodesics in B from P to Q and from P to R. Its second segment is called
PR, consistent with its stated endpoints and the next paragraph. Uniqueness
in that sentence ranges over all constant-speed geodesic segments with image
in B. On a smooth Riemannian manifold these are the curves that locally
realize ambient distance at a fixed speed. The fractional-point equations
use ambient distances, so the two selected segments realize ambient distance
on the whole interval. The domain is [0,1], including the two endpoints,
and evaluation at t gives the two points in those equations.
The notation c(k,t) in the question makes the constant uniform
over manifolds, balls and point triples. The right-hand distance is d(R,Q), as
confirmed in the first two comments.

Numerical controls used t = 0, 1/2, 1. In the Euclidean plane, with endpoints
(1,0) and (0,1) and common start (0,0), the squared distance ratio was t².
On the flat torus with periods 2 and 6, for k = 1 and radius 1 about the origin,
we compared squared lengths of translated endpoint lifts to check uniqueness
of the shortest lifts from P and both fractional-point equations. Each other
straight lift crosses the boundary of B at a horizontal displacement of
absolute value 1 or leaves B before reaching a vertical displacement of
absolute value 3. For opposite
endpoint lifts ±(1 - ε, 0) and ε = 0.1, 0.01, 0.001, the midpoint distance
divided by the ambient endpoint distance was 4.5, 49.5, 499.5, respectively.
This tests the configuration in valeri's comment. With radius 5/4 instead,
we checked the arcs from P to the point at horizontal displacement 0.9.
They have lengths 0.9 and 1.1 and both lie in B, so uniqueness fails.
https://mathoverflow.net/questions/284201#comment701907_284201

Not stated here: the remark about k = 0 is background to the positive-k question.
-/

namespace OMA.S_mo_284201

open Bundle
open scoped ContDiff Manifold

universe u v

section Curvature

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

noncomputable def curvatureOnFields
    (cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type u))
    (X Y Z : (x : M) → TangentSpace 𝓘(ℝ, E) x) (p : M) :
    TangentSpace 𝓘(ℝ, E) p :=
  cov (fun x ↦ cov Z x (Y x)) p (X p) -
    cov (fun x ↦ cov Z x (X x)) p (Y p) -
    cov Z p (VectorField.mlieBracket 𝓘(ℝ, E) X Y p)

variable [FiniteDimensional ℝ E]
  [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type u)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type u)]

def HasSectionalCurvatureAtMost (k : ℝ) : Prop :=
  ∃ cov : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type u),
    CovariantDerivative.ContMDiffCovariantDerivative cov ∞ ∧
    cov.IsMetricCompatible ∧ cov.torsion = 0 ∧
    ∀ (X Y : (x : M) → TangentSpace 𝓘(ℝ, E) x),
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      ∀ p : M,
        let gram := inner ℝ (X p) (X p) * inner ℝ (Y p) (Y p) - (inner ℝ (X p) (Y p)) ^ 2
        0 < gram → inner ℝ (curvatureOnFields cov X Y Y p) (X p) ≤ k * gram

end Curvature

def IsMinimizingSegmentIn {M : Type v} [MetricSpace M] (B : Set M) (P Q : M)
    (γ : unitInterval → M) : Prop :=
  γ 0 = P ∧ γ 1 = Q ∧ Set.range γ ⊆ B ∧
    ∀ s t : unitInterval, dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * dist P Q

def IsGeodesicSegmentIn {M : Type v} [MetricSpace M] (B : Set M) (P Q : M)
    (γ : unitInterval → M) : Prop :=
  γ 0 = P ∧ γ 1 = Q ∧ Set.range γ ⊆ B ∧
    ∃ speed : ℝ, 0 ≤ speed ∧
      ∀ a : unitInterval, ∃ ε : ℝ, 0 < ε ∧
        ∀ s t : unitInterval, |(s : ℝ) - (a : ℝ)| < ε → |(t : ℝ) - (a : ℝ)| < ε →
          dist (γ s) (γ t) = |(s : ℝ) - (t : ℝ)| * speed

def IsUniqueGeodesicSegmentIn {M : Type v} [MetricSpace M] (B : Set M) (P Q : M)
    (γ : unitInterval → M) : Prop :=
  IsMinimizingSegmentIn B P Q γ ∧
    ∀ η : unitInterval → M, IsGeodesicSegmentIn B P Q η → η = γ

theorem main :
    ∀ k : ℝ, 0 < k → ∀ t : unitInterval,
      ∃ c : ℝ, 0 < c ∧
        ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
          (M : Type v) [MetricSpace M] [CompleteSpace M] [SecondCountableTopology M]
          [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
          [RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type u)]
          [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (TangentSpace 𝓘(ℝ, E) : M → Type u)]
          [IsRiemannianManifold 𝓘(ℝ, E) M],
          HasSectionalCurvatureAtMost (E := E) (M := M) k →
          ∀ (o : M) (r : ℝ), 0 < r → r < Real.pi / (2 * Real.sqrt k) →
            let B := Metric.ball o r
            ∀ P Q R : M, P ∈ B → Q ∈ B → R ∈ B →
              ∀ γ η : unitInterval → M,
                IsUniqueGeodesicSegmentIn B P Q γ →
                IsUniqueGeodesicSegmentIn B P R η →
                dist (γ t) (η t) ≤ c * dist R Q := by
  sorry

end OMA.S_mo_284201

