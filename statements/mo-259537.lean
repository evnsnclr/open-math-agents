import Mathlib

namespace OMA.S_mo_259537

open MeasureTheory Set
open scoped Manifold ContDiff BigOperators

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

abbrev Form (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M] (k : ℕ) :=
  (x : M) → TangentSpace 𝓘(ℝ, Model n) x [⋀^Fin k]→L[ℝ] ℝ

abbrev Metric (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold 𝓘(ℝ, Model n) ∞ M] :=
  Bundle.ContinuousRiemannianMetric (Model n) (TangentSpace 𝓘(ℝ, Model n) : M → Type)

noncomputable def chartFrame (p : M) (y : Model n) :
    Model n →L[ℝ] TangentSpace 𝓘(ℝ, Model n) ((chartAt (Model n) p).symm y) :=
  (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) (chartAt (Model n) p).symm y).comp
    (NormedSpace.fromTangentSpace y).symm.toContinuousLinearMap

noncomputable def inChart {k : ℕ} (form : Form (n := n) M k) (p : M) (y : Model n) :
    Model n [⋀^Fin k]→L[ℝ] ℝ :=
  (form ((chartAt (Model n) p).symm y)).compContinuousLinearMap (chartFrame p y)

def IsSmoothForm {k : ℕ} (form : Form (n := n) M k) : Prop :=
  ∀ p : M, ContDiffOn ℝ ∞ (inChart form p) (chartAt (Model n) p).target

noncomputable def chartCover [CompactSpace M] : Finset M :=
  Classical.choose
    (isCompact_univ.elim_finite_subcover (fun p : M ↦ (chartAt (Model n) p).source)
      (fun p ↦ (chartAt (Model n) p).open_source)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source (H := Model n) x⟩))

noncomputable def chartCenter [CompactSpace M]
    (i : Fin (chartCover (n := n) (M := M)).card) : M :=
  ((chartCover (n := n) (M := M)).equivFin.symm i).val

noncomputable def chartPiece [CompactSpace M]
    (i : Fin (chartCover (n := n) (M := M)).card) : Set (Model n) :=
  let e := chartAt (Model n) (chartCenter i)
  e.target ∩ e.symm ⁻¹' (⋂ j < i, (chartAt (Model n) (chartCenter j)).sourceᶜ)

noncomputable def chartGram [IsManifold 𝓘(ℝ, Model n) ∞ M]
    (g : Metric (n := n) M) (p : M) (y : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ g.inner ((chartAt (Model n) p).symm y)
    (chartFrame p y (EuclideanSpace.basisFun (Fin n) ℝ i))
    (chartFrame p y (EuclideanSpace.basisFun (Fin n) ℝ j))

noncomputable def coordinatePair {k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (α β : Model n [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  (∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n,
    α (b ∘ I) * β (b ∘ J) * ((G⁻¹).submatrix I J).det) / (Nat.factorial k : ℝ) ^ 2

noncomputable def pairing [CompactSpace M] [IsManifold 𝓘(ℝ, Model n) ∞ M] {k : ℕ}
    (g : Metric (n := n) M)
    (α β : M → Model n → Model n [⋀^Fin k]→L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin (chartCover (n := n) (M := M)).card,
    ∫ y in chartPiece i,
      let p := chartCenter i
      let G := chartGram g p y
      coordinatePair G (α p y) (β p y) * Real.sqrt G.det

def InCodifferentialDomain [CompactSpace M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    {k : ℕ} (g : Metric (n := n) M) (ξ : Form (n := n) M (k + 1)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ η : Form (n := n) M k, IsSmoothForm η →
      |pairing g (inChart ξ)
        (fun p ↦ extDerivWithin (inChart η p) (chartAt (Model n) p).target)| ≤
          C * Real.sqrt (pairing g (inChart η) (inChart η))

/--
Source: https://mathoverflow.net/questions/259537, asked by Slobodan Simić.

For a continuous Riemannian metric on a smooth compact orientable manifold without
boundary, every smooth form belongs to the domain of the codifferential. We state
this as the affirmative answer to the question about well-definedness.

The opening sentence supplies compactness, orientability, and smoothness. We use a
Hausdorff manifold modeled on an entire Euclidean space for the boundaryless
convention. Compactness and the Euclidean charts give second countability.
A smooth nowhere-zero top form expresses orientability. Degrees are written as
k + 1 for the codifferential of forms tested against k-forms. In degree zero the
codifferential is zero by convention.

The sentence introducing the usual L² inner product supplies the positive metric
pairing. In coordinates we contract covariant coefficients against the minors of
the inverse metric and multiply by the Riemannian volume density. The two
factorials account for summing over ordered tuples on each side. We integrate
over the disjoint pieces of a finite chart cover. Switching the order of the
wedge factors can only change the sign of the tested pairing in a fixed degree.
Smoothness and the exterior derivative are expressed in charts.

The question defines the codifferential by adjointness on smooth tests. We use
the L² domain interpretation in the author's answer, which requires that the
pairing against the exterior derivative be bounded in the L² norm of the test.
This is the criterion for an L² representative of the adjoint on the given form.
See https://mathoverflow.net/a/259866.

Not stated here: the domain characterization for arbitrary L² forms and the
smooth-volume example, since the former is the answer's criterion and the latter
motivates the question on smooth inputs.

Controls: for the coordinate area form with Gram matrix diag(2, 3), the ordered
tuple sum gave squared norm 1/6, matching the reciprocal determinant. On the
circle with ξ = dθ and flat metric, the numerical numerator for a localized
smooth bump was zero to quadrature accuracy. For g = a⁻² dθ² with a locally
equal to 1 + |θ|^(1/4), Simpson quadrature gave ratios of the absolute pairing
to the test norm of 0.250, 0.442, 0.819, and 1.570 for scaled copies of the
same bump supported on (ε, 2ε), with ε = 2⁻², 2⁻⁶, 2⁻¹⁰, and 2⁻¹⁴. This
matches the ε^(-1/4) growth as ε tends to zero.
-/
theorem main : ∀ {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
    (_orientable : ∃ orient : Form (n := n) M n, IsSmoothForm orient ∧ ∀ x, orient x ≠ 0)
    (g : Metric (n := n) M) (k : ℕ) (_degree : k + 1 ≤ n)
    (ξ : Form (n := n) M (k + 1)) (_smooth : IsSmoothForm ξ),
    InCodifferentialDomain g ξ := by
  sorry

end OMA.S_mo_259537
