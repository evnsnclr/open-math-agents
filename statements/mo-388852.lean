import Mathlib

/-!
# Uniform boundedness of Green Function

Source: https://mathoverflow.net/questions/388852, asked by Simon.
Credit: @evnsnclr
-/

namespace OMA.S_mo_388852

open Filter
open scoped BigOperators Topology

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def unitSquare : Set Plane :=
  {x | ∀ i, x i ∈ Set.Ico (0 : ℝ) 1}

def latticeVector (k : ℤ × ℤ) : Plane :=
  WithLp.toLp 2 ![(k.1 : ℝ), (k.2 : ℝ)]

noncomputable def torusDist (x y : Plane) : ℝ :=
  ⨅ k : ℤ × ℤ, ‖x - y + latticeVector k‖

noncomputable def frequency (k : ℤ × ℤ) : Plane :=
  (2 * Real.pi) • latticeVector k

noncomputable def greenPartialSum (x y : Plane) (R : ℝ) : ℂ := by
  classical
  let bound := Int.ceil (R / (2 * Real.pi))
  let indices := Finset.Icc (-bound) bound
  exact -∑ k ∈ (indices.product indices).filter (fun k => k ≠ 0 ∧ ‖frequency k‖ ≤ R),
    Complex.exp (Complex.I * (↑(inner ℝ (frequency k) (x - y)) : ℂ)) /
      (↑(‖frequency k‖ ^ 2) : ℂ)

/--
Simon asks at https://mathoverflow.net/questions/388852 for a uniform bound on the
Green function after subtracting (1 / (2π)) log d(x,y) near the diagonal.

The sentence referring to Lemma 4 on page 7 of https://arxiv.org/pdf/1805.09744
fixes the unit flat torus. As in Section 1 of that paper, points are represented
in [0,1) × [0,1). The distance takes the infimum over integer translates,
which on this square equals the paper's minimum over the nine neighboring
translates including zero. Positive distance excludes the diagonal, as in
Lemma 4 and as required by the logarithm in the displayed formula for F.

The split in the question uses the Euclidean cutoff |p| ≤ |z|⁻¹. Accordingly,
the Fourier series is read as the limit of sums over 0 < |p| ≤ R as R
tends to infinity. The existence of that limit is part of interpreting the
displayed G_x(y). The complex norm measures the absolute value of the
remainder. Opposite frequencies are conjugates, so this agrees with the
real absolute value. The request for a uniform bound when y is in a small
neighborhood of x gives one radius and one bound for both points.

Not stated here: the intermediate low-frequency estimate, which Simon asks
about as a step toward the uniform bound.

Numerical controls used displacements (t,0) and (t−1,0) for
t = 1/8, 1/32, and 1/128. Minimizing over nine translates or over shifts
with both coordinates in [−3,3] gave the same distance t across the seam.
The sum at R = 2π matched −(2 cos(2πt) + 2)/(2π)². At R = 512π the
two representatives gave the same real sum within 10⁻¹³, and subtracting
log(t)/(2π) gave approximately 0.20468, 0.20860, and 0.21079.
-/
theorem main :
    ∃ r > 0, ∃ C : ℝ, ∀ x ∈ unitSquare, ∀ y ∈ unitSquare,
      let d := torusDist x y
      0 < d → d < r →
        ∃ G : ℂ, Tendsto (greenPartialSum x y) atTop (𝓝 G) ∧
          ‖G - (↑((1 / (2 * Real.pi)) * Real.log d) : ℂ)‖ ≤ C := by
  sorry

end OMA.S_mo_388852

