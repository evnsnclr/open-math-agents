import Mathlib

/-!
# Existence of homotopy that is a variation through geodesics

Source https://mathoverflow.net/questions/491730
Asked by Amr. Formalization credit @evnsnclr.

Given two equal-length geodesic segments on a simply connected Riemannian manifold
with the same initial and terminal points and with no conjugate pair other than
possibly the two endpoints, must there be a variation through geodesics joining them
and keeping the initial and terminal points fixed?

The opening sentence allows incomplete manifolds. We use the usual finite-dimensional
Hausdorff, second-countable smooth Riemannian manifold without boundary, with a
smooth positive-definite metric on its tangent bundle. The two geodesics on
`[0,1]` use affine parameters, as in the usual Riemannian meaning of geodesic.
Their lengths use the given metric. The phrase about conjugate points allows
conjugacy of the two endpoints but does not require it. Conjugacy is tested
by a nonzero Jacobi field vanishing at the two times, represented here as
the transverse derivative of a smooth variation through geodesics.

We use the smooth meaning of variation through geodesics on the closed square.
Amr confirms in comment 1282887 that every fixed first parameter gives a geodesic.
The three displayed conditions of the question give the four boundary restrictions.
Maps on closed real parameter sets are represented by ambient maps with smoothness
and equations imposed only on the indicated sets.

Not stated here: the completeness-restricted claim on its own. The question
allows completeness as an optional restriction and explicitly asks about the
noncomplete case.

Controls. On the round unit sphere, remove the closed great semicircle from
e₁ to −e₁ through (e₂ + e₃) / √2. Stereographic projection from e₁ identifies
the complement with a plane slit along a ray, which is simply connected.
For the two semicircles from e₃ to −e₃ through ±e₂, 1000-chord sums both gave
3.1415913617, compared with the exact length π. The sampled endpoints and midpoints
matched the prescribed poles and ±e₂. Samples of the removed arc projected onto
the positive diagonal ray. For sample time differences Δ = k / 1000, the
Jacobi determinant up to a positive scale, Δ sin(πΔ), was positive for
0 < k < 1000 and zero within numerical tolerance for k = 1000.
Every affinely parametrized round geodesic joining the poles has its midpoint
on the equator. The removed points ±e₁ split that equator into two components,
so a continuous path of such midpoints cannot join e₂ to −e₂.
-/

namespace OMA.S_mo_491730

open Set Manifold Bundle
open scoped ContDiff ENNReal

noncomputable section

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev SmoothMetric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓘(ℝ, Model n)) ∞ M] :=
  ContMDiffRiemannianMetric (𝓘(ℝ, Model n)) ∞ (Model n)
    (fun x : M => TangentSpace (𝓘(ℝ, Model n)) x)

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Model n) M] [IsManifold (𝓘(ℝ, Model n)) ∞ M]

def timeInterval : Set ℝ := Icc 0 1

/-- The metric pulled back along the inverse of the extended chart at p. -/
def coordinateMetric (g : SmoothMetric n M) (p : M) (x v w : Model n) : ℝ :=
  let inverseChart := (extChartAt (𝓘(ℝ, Model n)) p).symm
  let d := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, Model n)) inverseChart x
  g.inner (inverseChart x) (d v) (d w)

/-- The geodesic equation in coordinates, written in Euler–Lagrange form. -/
def IsGeodesic (g : SmoothMetric n M) (γ : ℝ → M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Model n)) ∞ γ timeInterval ∧
    ∀ t ∈ Ioo (0 : ℝ) 1,
      let q := extChartAt (𝓘(ℝ, Model n)) (γ t) ∘ γ
      let x := q t
      let v := deriv q t
      let a := deriv (deriv q) t
      ∀ w : Model n,
        coordinateMetric g (γ t) x a w +
          fderiv ℝ (fun y => coordinateMetric g (γ t) y v w) x v =
          (1 / 2 : ℝ) * fderiv ℝ (fun y => coordinateMetric g (γ t) y v v) x w

def IsGeodesicVariation (g : SmoothMetric n M) (S : Set ℝ) (Γ : ℝ × ℝ → M) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, Model n)) ∞ Γ (S ×ˢ timeInterval) ∧
    ∀ s ∈ S, IsGeodesic g (fun t => Γ (s, t))

def variationField (Γ : ℝ × ℝ → M) (t : ℝ) :
    TangentSpace (𝓘(ℝ, Model n)) (Γ (0, t)) :=
  mfderiv (𝓘(ℝ, ℝ)) (𝓘(ℝ, Model n)) (fun s => Γ (s, t)) 0 1

/-- On a compact geodesic segment, the Jacobi fields are the infinitesimal
fields of local variations through geodesics. -/
def ConjugateAlong (g : SmoothMetric n M) (γ : ℝ → M) (r t : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ Γ : ℝ × ℝ → M,
    IsGeodesicVariation g (Ioo (-ε) ε) Γ ∧
    (∀ u ∈ timeInterval, Γ (0, u) = γ u) ∧
    variationField (n := n) Γ r = 0 ∧ variationField (n := n) Γ t = 0 ∧
    ∃ u ∈ Icc r t, variationField (n := n) Γ u ≠ 0

def NoConjugatePairExceptEndpoints (g : SmoothMetric n M) (γ : ℝ → M) : Prop :=
  ∀ r ∈ timeInterval, ∀ t ∈ timeInterval, r < t →
    ConjugateAlong g γ r t → r = 0 ∧ t = 1

def geodesicLength (g : SmoothMetric n M) (γ : ℝ → M) : ℝ≥0∞ :=
  letI : RiemannianBundle (fun x : M => TangentSpace (𝓘(ℝ, Model n)) x) :=
    ⟨g.toRiemannianMetric⟩
  pathELength (𝓘(ℝ, Model n)) γ 0 1

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [SimplyConnectedSpace M]
    (g : SmoothMetric n M) (γ₁ γ₂ : ℝ → M)
    (h₁ : IsGeodesic g γ₁) (h₂ : IsGeodesic g γ₂)
    (hlength : geodesicLength g γ₁ = geodesicLength g γ₂)
    (hconj₁ : NoConjugatePairExceptEndpoints g γ₁)
    (hconj₂ : NoConjugatePairExceptEndpoints g γ₂)
    (hstart : γ₁ 0 = γ₂ 0) (hend : γ₁ 1 = γ₂ 1),
    ∃ Γ : ℝ × ℝ → M,
      IsGeodesicVariation g timeInterval Γ ∧
      (∀ s ∈ timeInterval, Γ (s, 0) = γ₁ 0 ∧ Γ (s, 1) = γ₁ 1) ∧
      (∀ t ∈ timeInterval, Γ (0, t) = γ₁ t ∧ Γ (1, t) = γ₂ t) := by
  sorry

end

end OMA.S_mo_491730
