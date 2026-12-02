import Mathlib

/-!
# Extension of the projectivized gradient of a harmonic function

Source: https://mathoverflow.net/questions/206271
Asker: jesus
Credit: @evnsnclr

Does the direction of the gradient of every real-valued Laplace eigenfunction on a
Riemannian manifold extend to a smooth tangent line field over the entire manifold?

The opening sentence supplies an arbitrary smooth finite-dimensional Riemannian manifold,
using the usual Hausdorff, second-countable convention without boundary. The model space
is Fin n → ℝ in arbitrary dimension. The same sentence gives the associated
Laplace–Beltrami operator. We use the sign div_g grad_g, expressed in coordinates
using the metric volume density. Changing its sign only changes the sign of the
eigenvalue. The gradient is specified by g(grad f, v) = df(v).
The real-valued eigenfunctions in the opening sentence are smooth functions that are
nonzero as functions and satisfy the eigenvalue equation for some real eigenvalue,
including zero. The phrase *for every i* quantifies over each such function.

The question identifies the fibers of the projectivized tangent bundle with real
projective spaces, so directions are unoriented lines. The class of a nonzero gradient
equals the class of its normalization. The sentence asking about the zeros of the
gradient is expressed by requiring a smooth section everywhere with agreement wherever
the gradient is nonzero. Smoothness is expressed by local smooth nonvanishing tangent
lifts. In each affine projective chart one can choose a smooth representative by
setting a nonzero coordinate to one.

Numerical controls used the flat torus example sin x sin y. At signed steps
of magnitude 0.1, 0.01 and 0.001 from the origin, the projectors onto the
gradient lines on the two coordinate axes were distinct constant matrices,
and the diagonal path gave the projector onto the line of (1, 1). Centered
finite differences with step 0.0001 agreed with eigenvalue −2 at four sample
points to absolute error below 0.0000001. For sin x on the flat circle, the
projector was the identity on both sides of the critical point π/2 at the same
three step sizes.

Not stated here: the reference request and the ancillary claims in the edit, since the
central question asks for the universal extension property.
-/

namespace OMA.S_mo_206271

open Bundle
open scoped Manifold ContDiff BigOperators

abbrev Coordinates (n : ℕ) := Fin n → ℝ

noncomputable abbrev model (n : ℕ) := 𝓘(ℝ, Coordinates n)

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (model n) ∞ M]

abbrev Metric :=
  ContMDiffRiemannianMetric (model n) ∞ (Coordinates n) (TangentSpace (model n) : M → Type)

def IsGradient (g : Metric (n := n) (M := M)) (f : M → ℝ)
    (grad : ∀ x : M, TangentSpace (model n) x) : Prop :=
  ∀ (x : M) (v : TangentSpace (model n) x),
    g.inner x (grad x) v = mfderiv (model n) 𝓘(ℝ) f x v

/-- The Riemannian volume density as a function of the coordinates in the
preferred chart at p. -/
noncomputable def volumeDensity (g : Metric (n := n) (M := M)) (p : M)
    (y : Coordinates n) : ℝ :=
  let x := (extChartAt (model n) p).symm y
  let frame : Fin n → TangentSpace (model n) x := fun i =>
    (trivializationAt (Coordinates n) (TangentSpace (model n)) p).symmL ℝ x (Pi.single i 1)
  let metricMatrix : Matrix (Fin n) (Fin n) ℝ := fun i j => g.inner x (frame i) (frame j)
  Real.sqrt metricMatrix.det

/-- Divergence in coordinates, using the preferred chart at the evaluation point. -/
noncomputable def metricDivergence (g : Metric (n := n) (M := M))
    (field : ∀ x : M, TangentSpace (model n) x) (p : M) : ℝ :=
  let chart := extChartAt (model n) p
  let trivialization := trivializationAt (Coordinates n) (TangentSpace (model n)) p
  let weightedField : Coordinates n → Coordinates n := fun y =>
    let x := chart.symm y
    volumeDensity g p y • trivialization.continuousLinearMapAt ℝ x (field x)
  let y := chart p
  (∑ i : Fin n, fderiv ℝ weightedField y (Pi.single i 1) i) / volumeDensity g p y

def SmoothProjectiveSection
    (line : ∀ x : M, Projectivization ℝ (TangentSpace (model n) x)) : Prop :=
  ∀ p : M, ∃ (U : Set M) (lift : ∀ x : M, TangentSpace (model n) x),
    IsOpen U ∧ p ∈ U ∧
    ContMDiffOn (model n) ((model n).prod 𝓘(ℝ, Coordinates n)) ∞
      (fun x => (TotalSpace.mk' (Coordinates n) x (lift x) : TangentBundle (model n) M)) U ∧
    ∀ x ∈ U, ∃ hx : lift x ≠ 0, line x = Projectivization.mk ℝ (lift x) hx

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M],
    ∀ (g : Metric (n := n) (M := M)) (f : M → ℝ),
    ContMDiff (model n) 𝓘(ℝ) ∞ f → f ≠ 0 →
    ∀ (eigenvalue : ℝ) (grad : ∀ x : M, TangentSpace (model n) x),
    IsGradient g f grad →
    (∀ x : M, metricDivergence g grad x = eigenvalue * f x) →
    ∃ line : ∀ x : M, Projectivization ℝ (TangentSpace (model n) x),
      SmoothProjectiveSection line ∧
      ∀ (x : M) (hx : grad x ≠ 0), line x = Projectivization.mk ℝ (grad x) hx := by
  sorry

end

end OMA.S_mo_206271
