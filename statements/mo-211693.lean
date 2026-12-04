import Mathlib

/-!
# About norm on the half-order Sobolev space of two copies of a manifold

Source: https://mathoverflow.net/questions/211693
Asker: Upin
Credit: @evnsnclr

For a smooth compact manifold without boundary, the question asks whether the square
of the half-order interpolation norm on its two copies is the sum of the squares
of the corresponding norms of the restrictions to the two copies.

The first sentence specifies a smooth compact manifold without boundary. We use
the usual Hausdorff, second-countable manifold convention, with Euclidean charts
and the Borel measurable structure. We give M a smooth Riemannian metric, use its
volume and the same metric on both copies in M × {0,1}, and use counting measure on
the two labels. The ambient L² space on X is the Hilbert product of the L² spaces
on the two copies, with projections for restriction.
The endpoint spaces in the sentence defining the interpolation couple are taken
over the reals. The inhomogeneous H¹ norm is the completion norm from the sum of
the L² squares of a smooth function and its differential. An infinite squared
norm marks elements of L² outside H¹.

The sentence specifying the J method is read as the continuous real J-method with
θ = 1/2, q = 2, the max J-functional and integration against dt/t. Representations
are strongly measurable in H¹ and integrate in the ambient L² space. The
definitions use squared norms throughout.
For the max J-functional, see
https://openresearch-repository.anu.edu.au/server/api/core/bitstreams/5dfada5d-4ab4-4980-9137-96267732831c/content#page=2.

Numerical controls used normalized modes on the circle of radius 1/√3. The
constant and first cosine modes have H¹/L² norm ratios 1 and 2. Integrating in
log t with the scalar minimizing representations gave joint costs of about
1.000000 for two constant modes and 0.500000 for a constant mode paired with
zero, matching the respective sums. Pairing the constant and cosine modes
gave joint cost about 1.453189 for that representation versus a sum of 1.500000
for the individually minimized costs.
-/

namespace OMA.S_mo_211693

open MeasureTheory Set Filter Bundle
open scoped ENNReal ContDiff Manifold Topology

abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

abbrev Metric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Model n) M]
    [IsManifold (𝓘(ℝ, Model n)) (∞ : ℕ∞ω) M] :=
  ContMDiffRiemannianMetric (𝓘(ℝ, Model n)) (∞ : ℕ∞ω) (Model n)
    (TangentSpace (𝓘(ℝ, Model n)) : M → Type _)

variable [MeasurableSpace M]

section Sobolev

variable [IsManifold (𝓘(ℝ, Model n)) (∞ : ℕ∞ω) M]

/-- The coordinate volume density is the square root of the metric Gram determinant. -/
noncomputable def volumeOnChart (g : Metric n M) (x : M) : Measure M :=
  let I := 𝓘(ℝ, Model n)
  let e := extChartAt I x
  let density (y : Model n) :=
    let d := mfderiv I I e.symm y
    let b := EuclideanSpace.basisFun (Fin n) ℝ
    let gram : Matrix (Fin n) (Fin n) ℝ :=
      fun i j => g.inner (e.symm y) (d (b i)) (d (b j))
    ENNReal.ofReal (Real.sqrt gram.det)
  Measure.map e.symm ((volume.withDensity density).restrict e.target)

/-- Glue the chart volumes, each extended by zero outside its chart. -/
noncomputable def riemannianVolume (g : Metric n M) : Measure M :=
  ⨆ x : M, volumeOnChart g x

abbrev SquareIntegrable (g : Metric n M) : Type _ :=
  Lp ℝ 2 (riemannianVolume g)

/-- The differential has the dual norm induced by the metric on tangent vectors. -/
noncomputable def smoothEnergy (g : Metric n M) (f : M → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((f x) ^ 2) +
    (⨆ v : TangentSpace (𝓘(ℝ, Model n)) x,
      let dfv : ℝ := mfderiv (𝓘(ℝ, Model n)) (𝓘(ℝ, ℝ)) f x v
      ENNReal.ofReal (dfv ^ 2 / g.inner x v v))
    ∂riemannianVolume g

noncomputable def hOneEnergy (g : Metric n M) (u : SquareIntegrable g) : ℝ≥0∞ :=
  ⨅ (f : ℕ → M → ℝ)
    (hf : ∀ k, ContMDiff (𝓘(ℝ, Model n)) (𝓘(ℝ, ℝ)) (∞ : ℕ∞ω) (f k) ∧
      MemLp (f k) 2 (riemannianVolume g))
    (_ : Tendsto (fun k => (hf k).2.toLp (f k)) atTop (𝓝 u))
    (_ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      smoothEnergy g (fun x => f i x - f j x) < ENNReal.ofReal ε),
    liminf (fun k => smoothEnergy g (f k)) atTop

end Sobolev

noncomputable def logMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun t => ENNReal.ofReal t⁻¹)

noncomputable def jIntegrand {A : Type*} [Norm A]
    (hOne : A → ℝ≥0∞) (t : ℝ) (v : A) : ℝ≥0∞ :=
  max (ENNReal.ofReal ‖v‖ ^ 2 / ENNReal.ofReal t) (ENNReal.ofReal t * hOne v)

/-- Strong measurability in H¹, expressed using approximation in its squared norm. -/
def aeStronglyMeasurableHOne {A : Type*} [Sub A]
    (hOne : A → ℝ≥0∞) (v : ℝ → A) : Prop :=
  ∃ s : ℕ → SimpleFunc ℝ A,
    (∀ k t, hOne (s k t) < ⊤) ∧
    ∀ᵐ t ∂logMeasure,
      hOne (v t) < ⊤ ∧
      Tendsto (fun k => hOne (s k t - v t)) atTop (𝓝 0)

noncomputable def jEnergy {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (hOne : A → ℝ≥0∞) (u : A) : ℝ≥0∞ :=
  ⨅ (v : ℝ → A) (_ : Integrable v logMeasure)
    (_ : aeStronglyMeasurableHOne hOne v)
    (_ : (∫ t, v t ∂logMeasure) = u),
      ∫⁻ t, jIntegrand hOne t (v t) ∂logMeasure

noncomputable def twoCopyHOneEnergy [IsManifold (𝓘(ℝ, Model n)) (∞ : ℕ∞ω) M]
    (g : Metric n M)
    (u : WithLp 2 (SquareIntegrable g × SquareIntegrable g)) : ℝ≥0∞ :=
  hOneEnergy g u.ofLp.1 + hOneEnergy g u.ofLp.2

theorem main :
    ∀ [T2Space M] [SecondCountableTopology M] [CompactSpace M]
      [BorelSpace M] [IsManifold (𝓘(ℝ, Model n)) (∞ : ℕ∞ω) M]
      (g : Metric n M) (u : WithLp 2 (SquareIntegrable g × SquareIntegrable g)),
    jEnergy (twoCopyHOneEnergy g) u < ⊤ →
    jEnergy (twoCopyHOneEnergy g) u =
      jEnergy (hOneEnergy g) u.ofLp.1 + jEnergy (hOneEnergy g) u.ofLp.2 := by
  sorry

end OMA.S_mo_211693
