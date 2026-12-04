import Mathlib

/-!
# Asymptotic results in unbalanced left d-regular expander graphs

MathOverflow question by rodms.
https://mathoverflow.net/questions/169123

For every n ≥ 2k ≥ 2 and ε > 0, the claim asks for a bipartite graph
with n left vertices and m < n right vertices, each left vertex having d
neighbors. Every nonempty left subset of size at most k must have strictly
more than (1 - ε)d times its size in neighbors. The degree and right-side
size are bounded above by universal constants times log(n/k)/ε and
k log(n/k)/ε², respectively.

The opening sentence specifies U = [n], V = [m], n > m, and E = U × V.
We use Fin n and Fin m for the two indexed sides. The product is the set
of possible edges, with the graph choosing a subset, as required to vary
the degrees in the existence claim. The sentence defining d-regularity
specifies a neighbor count of d at each left vertex, so edges are simple
and the degree condition applies to the left side.

The sentence defining expansion uses a strict inequality for subsets of
size at most k. We test nonempty subsets, since the empty subset would
require 0 > 0 for every graph. The existence sentence supplies the full
range ε > 0. Its two big-O bounds are read as uniform upper bounds over
the stated range, with independent positive absolute constants. We use
the natural logarithm and real division in n/k.

Controls run with exact rational arithmetic at ε = 1/10. For (n, k) =
(4, 2) and (6, 3), we enumerated all left-regular graphs up to left
relabeling for each m < n and compared each nonempty subset of size at
most k against the strict expansion bound. None of the 42 and 11134
candidates, respectively, passed. The degree-one matching with m = n
passed the same expansion check in both cases.
-/

namespace OMA.S_mo_169123

def neighbors {n m : ℕ} (edges : Finset (Fin n × Fin m))
    (vertices : Finset (Fin n)) : Finset (Fin m) :=
  vertices.biUnion (fun u => Finset.univ.filter (fun v => (u, v) ∈ edges))

def IsExpander {n m : ℕ} (edges : Finset (Fin n × Fin m)) (d k : ℕ) (ε : ℝ) : Prop :=
  (∀ u : Fin n, (neighbors edges {u}).card = d) ∧
    ∀ S : Finset (Fin n), S.Nonempty → S.card ≤ k →
      (1 - ε) * (d : ℝ) * (S.card : ℝ) < ((neighbors edges S).card : ℝ)

theorem main :
    ∃ C_d C_m : ℝ, 0 < C_d ∧ 0 < C_m ∧
      ∀ (n k : ℕ) (ε : ℝ), 2 * k ≤ n → 2 ≤ 2 * k → 0 < ε →
        ∃ (m d : ℕ) (edges : Finset (Fin n × Fin m)),
          m < n ∧ IsExpander edges d k ε ∧
            (d : ℝ) ≤ C_d * (Real.log ((n : ℝ) / (k : ℝ)) / ε) ∧
            (m : ℝ) ≤ C_m * ((k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) / ε ^ 2) := by
  sorry

end OMA.S_mo_169123
