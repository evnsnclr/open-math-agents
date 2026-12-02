import Mathlib

namespace OMA.S_mo_437597

open MeasureTheory
open scoped FourierTransform SchwartzMap NNReal

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def momentumSquare {d : ℕ} (hbar : ℝ) (ξ : Space d) : ℝ≥0 :=
  ⟨‖(2 * Real.pi * hbar) • ξ‖ ^ 2, sq_nonneg _⟩

noncomputable def multiplierSymbol {d : ℕ} (hbar : ℝ) (G : ℝ≥0 → ℝ)
    (ξ : Space d) : ℂ :=
  (G (momentumSquare hbar ξ) : ℂ)

def RepresentsSymbol {d : ℕ} (g : Space d → ℂ) (T : 𝓢'(Space d, ℂ)) : Prop :=
  LocallyIntegrable g ∧
    ∀ φ : 𝓢(Space d, ℂ), HasCompactSupport (φ : Space d → ℂ) →
      T φ = ∫ ξ, g ξ * φ ξ

/--
Talmsmen asks whether every real-valued function on the nonnegative reals defines
the operator $G(-\hbar^2\Delta)$ by the identity
$\mathcal F(G(-\hbar^2\Delta)\psi)(p)=G(|p|^2)\hat\psi(p)$.
https://mathoverflow.net/questions/437597

The quoted definition gives $G$ on $\mathbb R_+$ and evaluates it at $|p|^2$,
including $p=0$. The quoted Proposition 3.4 supplies the spatial space
$\mathbb R^d$, with $d$ a positive integer. We take $\hbar>0$ as the physical
constant in (3.18). The multiplier identity uses momentum $p$, so in Mathlib's
Fourier coordinates $\xi$ we use $p=2\pi\hbar\xi$. This gives the symbol
$|p|^2$ for $-\hbar^2\Delta$. The common scalar normalization of the two
Fourier transforms cancels from the identity.

Bazin's answer takes Schwartz inputs and requires that the symbol define a
tempered distribution. We use complex-valued inputs as in (3.18) and the
bilinear pairing in the answer. A locally integrable symbol defines a regular
distribution by Lebesgue integration on compactly supported smooth tests.
The symbol represents a tempered distribution when this pairing extends
continuously to the Schwartz space. For a Schwartz input, the product with
its Fourier transform acts by applying the extended symbol distribution to
the product of the Fourier transform and the test function. The operator
in the conclusion is complex-linear in the input, as discussed in the comments.
https://mathoverflow.net/a/437613

In dimension one with $\hbar=0.7$, Simpson quadrature for $e^{-\pi x^2}$ and
$-\hbar^2$ times its second derivative matched the symbols $G(y)=1$ and
$G(y)=y$ at $\xi=0,0.5,1$, with absolute errors below $2\cdot 10^{-16}$.
With $\hbar=1/(2\pi)$, $G(y)=e^{3\pi y}$, and both Fourier input and test
function equal to $e^{-\pi\xi^2}$, the full-space product integrand is $e^{\pi\xi^2}$.
Quadrature on $[-R,R]$ for $R=1,2,3$ gave approximately $9.24$, $4.77\cdot
10^4$, and $2.06\cdot 10^{11}$.
For $G(y)=2\sqrt y\, e^y\cos(e^y-1)$ in the same dimension and momentum
coordinates, the symbol is the distributional derivative of
$\operatorname{sgn}(\xi)\sin(e^{\xi^2}-1)$, a bounded function.
Simpson quadrature for the symbol times the smooth bump
$e^{-1/(1-\xi^2/4)}$ on $|\xi|<2$ (zero elsewhere) and for the negative
primitive times the derivative of that bump gave $0.131565020813$ in both cases.

Not stated here: the Cauchy problem, power-series approximation, and alternative
operator formulas raised in the comments are separate from the existence of the
Fourier multiplier for arbitrary $G$.
-/
theorem main :
    ∀ (d : ℕ), 0 < d → ∀ (hbar : ℝ), 0 < hbar →
      ∀ G : ℝ≥0 → ℝ,
        ∃ T : 𝓢'(Space d, ℂ), RepresentsSymbol (multiplierSymbol (d := d) hbar G) T ∧
          ∃ A : 𝓢(Space d, ℂ) →ₗ[ℂ] 𝓢'(Space d, ℂ),
            ∀ ψ : 𝓢(Space d, ℂ),
              (𝓕 (A ψ) : 𝓢'(Space d, ℂ)) =
                TemperedDistribution.smulLeftCLM ℂ (𝓕 ψ : 𝓢(Space d, ℂ)) T := by
  sorry

end OMA.S_mo_437597

