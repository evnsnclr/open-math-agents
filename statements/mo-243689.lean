import Mathlib

/-!
# Convergence from L¹ to weak L¹

Source: https://mathoverflow.net/questions/243689
Asked by user76025. Credit: @evnsnclr.

For a linear operator of strong type (2,2) with the stated weak (1,1) bound
on A and the stated off-diagonal kernel, the images of any sequence in A
converging in L¹ to f converge in weak L¹ to Tf.

The line defining A uses Lebesgue measure on Euclidean space. Compact support
for an L² class means that it has a compactly supported representative.
The question leaves the scalar field implicit. The statement allows real or
complex scalars via RCLike. The two bounds use a common nonnegative constant,
as in the paragraph that introduces T.

In the kernel paragraph, local L² off the diagonal means L² on each compact
subset of that domain, with product Lebesgue measure. The equality outside
the support uses the closed support of a representative and holds almost
everywhere there, since Tf is an L² class. The integral is required to exist
almost everywhere there as well.

The sentence introducing weak L¹ uses its usual quasinorm, the supremum
over positive levels t of t times the measure of the strict superlevel set
of the absolute value. Convergence means this quasinorm of the difference
tends to zero. Level zero contributes zero and can be included in the
supremum.

The final sentence uses Tf for an arbitrary L¹ input, while the paragraph
introducing T defines it on L². In the sense of Willie Wong's comment
(https://mathoverflow.net/questions/243689#comment600808_243689), Tf is the
value of an extension to L¹ that agrees with T on L¹ ∩ L². The convergence
clause applies to every approximating sequence in A.

Controls with the identity operator and zero off-diagonal kernel used
an interval of length 2 and a rectangle of area 6. For the indicators
scaled by 1 + 1/j with j = 1, 2, 8, 32, the largest sampled weak L¹
level value was 1023/1024 of the L¹ error, as expected on the chosen
grid. At the amplitude of the difference the strict superlevel set
was empty. The exact supremum equals the L¹ error in each case.
-/

namespace OMA.S_mo_243689

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable abbrev L1 (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :=
  Lp 𝕜 1 (volume : Measure (Space n))

noncomputable abbrev L2 (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :=
  Lp 𝕜 2 (volume : Measure (Space n))

noncomputable def weakL1Quasinorm {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (u : Space n → 𝕜) :
    ℝ≥0∞ :=
  ⨆ t : ℝ≥0, (t : ℝ≥0∞) * volume {x | (t : ℝ) < ‖u x‖}

def WeakL1 (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :=
  {u : Space n →ₘ[volume] 𝕜 // weakL1Quasinorm u < ∞}

def A (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :=
  {h : L2 n 𝕜 // MemLp (h : Space n → 𝕜) 1 volume ∧
    ∃ u : Space n → 𝕜, HasCompactSupport u ∧ u =ᵐ[volume] h}

noncomputable def A.toL1 {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (h : A n 𝕜) :
    L1 n 𝕜 :=
  h.property.1.toLp (h.val : Space n → 𝕜)

def OffDiagonalKernel {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (T : L2 n 𝕜 →ₗ[𝕜] L2 n 𝕜) (K : Space n × Space n → 𝕜) : Prop :=
  (∀ s : Set (Space n × Space n), IsCompact s →
    s ⊆ {p | p.1 ≠ p.2} → MemLp K 2 (volume.restrict s)) ∧
  ∀ (h : L2 n 𝕜) (u : Space n → 𝕜), HasCompactSupport u →
    u =ᵐ[volume] h →
    ∀ᵐ x ∂volume.restrict (tsupport u)ᶜ,
      Integrable (fun y => K (x, y) * u y) volume ∧
      T h x = ∫ y, K (x, y) * u y

theorem main :
    ∀ {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
      (T : L2 n 𝕜 →ₗ[𝕜] L2 n 𝕜) (C : ℝ≥0),
    (∀ h, ‖T h‖ ≤ (C : ℝ) * ‖h‖) →
    (∀ h : A n 𝕜,
      weakL1Quasinorm (T h.val) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖h.toL1‖) →
    ∀ K : Space n × Space n → 𝕜, OffDiagonalKernel T K →
    ∃ T₁ : L1 n 𝕜 → WeakL1 n 𝕜,
      (∀ (f : L1 n 𝕜) (h : L2 n 𝕜), f =ᵐ[volume] h →
        (T₁ f).val =ᵐ[volume] T h) ∧
      ∀ (f : L1 n 𝕜) (fSeq : ℕ → A n 𝕜),
        Tendsto (fun j => (fSeq j).toL1) atTop (𝓝 f) →
        Tendsto (fun j => weakL1Quasinorm
          (fun x => T (fSeq j).val x - (T₁ f).val x)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_243689

