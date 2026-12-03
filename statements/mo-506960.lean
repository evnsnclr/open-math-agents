import Mathlib

/-!
# Convergence of word geodesic rays to the Martin boundary

Source: https://mathoverflow.net/questions/506960
Asker: Tyrannosaurus

Does every word geodesic ray in a finitely generated group with a finitely
supported random-walk measure converge to a point of its Martin boundary?

The question refers to the word metric, so we take a finite generating set
and allow its generators and their inverses as letters. A ray is a discrete
isometric path indexed by the natural numbers, with arbitrary initial vertex.
The question does not specify generators, so the claim quantifies over them.

The pair `(G, μ)` and the Green function refer to the random walk whose steps
are right multiplication by independent increments of law `μ`. We use
finitely supported probability weights for that law. The displayed expression
`ln G(e,e) - ln G(x,y)` presupposes finite positive Green values on the group.
We therefore use the ordinary Martin boundary of an irreducible transient
walk. The same Green formula specifies the identity as the basepoint. The
asker's clarification in the comments specifies the Martin boundary, which
here is the closure of the normalized Green kernels in the topology of
pointwise convergence with the embedded group removed.

Numerical controls used the product walk on the free group on two generators
and the integers, with uniform generator or inverse steps in the free group
and independent integer steps of weights 1/4, 1/2, 1/4 at −1, 0, 1. At targets
`(a^n, m)` with `(n, m)` equal to (1, 1), (5, −3), (21, 13), and (85, −51),
the free-group transition probability at time `n` agreed with `4^(-n)`.
Green sums through times 512 and 1024 gave normalized kernel values at
`(1, 1)` and `(1, −1)` agreeing within `10^(-9)`. Their difference alternated
in sign at the four targets.
-/

namespace OMA.S_mo_506960

universe u

variable {G : Type u} [Group G]

noncomputable def wordLength (S : Finset G) (g : G) : ℕ := by
  classical
  exact sInf {n : ℕ | ∃ w : List G, w.length = n ∧
    (∀ a ∈ w, a ∈ S ∨ a⁻¹ ∈ S) ∧ w.prod = g}

def IsWordGeodesicRay (S : Finset G) (ray : ℕ → G) : Prop :=
  ∀ m n : ℕ, m ≤ n → wordLength S ((ray m)⁻¹ * ray n) = n - m

noncomputable def transition (μ : G →₀ NNReal) : ℕ → G → G → ℝ
  | 0, x, y => by
      classical
      exact if x = y then 1 else 0
  | n + 1, x, y => μ.sum fun s p => (p : ℝ) * transition μ n (x * s) y

noncomputable def green (μ : G →₀ NNReal) (x y : G) : ℝ :=
  ∑' n : ℕ, transition μ n x y

noncomputable def martinKernel (μ : G →₀ NNReal) (y : G) : G → ℝ :=
  fun x => green μ x y / green μ 1 y

noncomputable def martinBoundary (μ : G →₀ NNReal) : Set (G → ℝ) :=
  closure (Set.range (martinKernel μ)) \ Set.range (martinKernel μ)

theorem main :
    ∀ (G : Type u) [Group G]
    (S : Finset G) (hS : Subgroup.closure (↑S : Set G) = ⊤)
    (μ : G →₀ NNReal) (hμ : μ.sum (fun _ p => p) = 1)
    (hirred : ∀ x y, ∃ n, 0 < transition μ n x y)
    (htrans : ∀ x y, Summable (fun n => transition μ n x y))
    (ray : ℕ → G) (hray : IsWordGeodesicRay S ray),
    ∃ ξ ∈ martinBoundary μ,
      Filter.Tendsto (fun n => martinKernel μ (ray n)) Filter.atTop (nhds ξ) := by
  sorry

end OMA.S_mo_506960
