import Mathlib

/-!
# Perturb a given smooth function to a Morse function relative to fixed level sets

Source: https://mathoverflow.net/questions/207209
Asker: Francis
Credit: @evnsnclr

Every smooth real-valued function on a smooth manifold embedded in Euclidean space can
be approximated arbitrarily closely by smooth Morse functions with exactly the same
fibers over any prescribed finite set of regular values.

The opening sentence supplies the smooth Euclidean embedding. We use the usual
finite-dimensional, second-countable Hausdorff manifold without boundary. The model
dimension and embedding dimension are independent, and compactness is unrestricted.
The sentence specifying a finite set of regular values gives an arbitrary finset of
real numbers, independent of both dimensions. Regularity means surjectivity of the
differential at each point of the fiber, and includes empty fibers. The question
asks for equality of fibers. A Morse function is smooth and its chart Hessian at each
critical point has zero kernel.

We read the request to deform slightly and the final reference to density as
approximation in the compact-open C∞ topology. A basic test bounds the derivatives
through some finite order of the difference in a chart, uniformly on a compact
subset of the chart target. A neighborhood can impose finitely many such tests.

The Sard sentence provides context for the perturbation. Anton Petrunin gives
the cutoff perturbation in https://mathoverflow.net/a/207213.

Control on the real line: sampled f(x) = x⁴ and g(x) = x⁴ + δ (x² − 1) on the
hundredth-spaced grid in [−2, 2], with δ = 1/10, 1/100, and 1/1000, using exact
rationals. Compared membership in the fibers of 1 and −1, checked the critical
point at zero and its Hessian 2δ, and compared the sampled derivative differences
of orders zero through four with 3δ, 4δ, 2δ, 0, and 0 respectively.
-/

namespace OMA.S_mo_207209

open scoped Manifold ContDiff

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model d) M]

def IsRegularValue (f : M → ℝ) (c : ℝ) : Prop :=
  ∀ x, f x = c → Function.Surjective (mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ) f x)

def IsMorse (f : M → ℝ) : Prop :=
  ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ) ∞ f ∧
    ∀ x, mfderiv 𝓘(ℝ, Model d) 𝓘(ℝ) f x = 0 →
      let e := chartAt (Model d) x
      Function.Injective (fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e x))

structure ChartTest (M : Type*) [TopologicalSpace M] [ChartedSpace (Model d) M] where
  center : M
  compact : Set (Model d)
  isCompact : IsCompact compact
  subset_target : compact ⊆ (chartAt (Model d) center).target
  order : ℕ
  tolerance : ℝ
  tolerance_pos : 0 < tolerance

def ChartTest.passes (test : ChartTest (d := d) M) (f g : M → ℝ) : Prop :=
  let e := chartAt (Model d) test.center
  ∀ k ≤ test.order, ∀ y ∈ test.compact,
    ‖iteratedFDeriv ℝ k (fun z => g (e.symm z) - f (e.symm z)) y‖ < test.tolerance

theorem main :
    ∀ (d n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [ChartedSpace (Model d) M] [IsManifold 𝓘(ℝ, Model d) ∞ M]
      (ι : M → Model n), Manifold.IsSmoothEmbedding 𝓘(ℝ, Model d) 𝓘(ℝ, Model n) ∞ ι →
    ∀ (f : M → ℝ), ContMDiff 𝓘(ℝ, Model d) 𝓘(ℝ) ∞ f →
    ∀ (C : Finset ℝ), (∀ c ∈ C, IsRegularValue (d := d) f c) →
    ∀ (tests : Finset (ChartTest (d := d) M)),
    ∃ g : M → ℝ, IsMorse (d := d) g ∧
      (∀ test ∈ tests, test.passes f g) ∧
      (∀ c ∈ C, f ⁻¹' ({c} : Set ℝ) = g ⁻¹' ({c} : Set ℝ)) := by
  sorry

end OMA.S_mo_207209
