import Mathlib

/-!
# The most pseudorandom subgraph of a dense graph

Asked by alpmu on MathOverflow. https://mathoverflow.net/questions/416647

Credit: @evnsnclr
-/

namespace OMA.S_mo_416647

noncomputable def edgeCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := by
  classical
  exact G.edgeFinset.card

def Jumbled {n : ℕ} (H : SimpleGraph (Fin n)) (A B : Finset (Fin n))
    (p β : ℝ) : Prop := by
  classical
  exact ∀ A' ⊆ A, ∀ B' ⊆ B,
    |((H.interedges A' B').card : ℝ) - p * (A'.card : ℝ) * (B'.card : ℝ)| ≤
      β * Real.sqrt ((A'.card : ℝ) * (B'.card : ℝ))

/--
Does every dense graph family contain balanced bipartite subgraphs of linear
order with jumbledness parameter bounded by a power strictly below one?

The question's parenthetical description of dense graphs as having Ω(n²)
edges gives an eventual lower bound with a fixed positive coefficient.
Graphs are finite simple graphs with their n vertices labeled by Fin n.
The first question's balanced linear sized bipartite graphs have equally
large disjoint parts whose combined size is eventually at least a fixed
positive multiple of n. The subgraph can omit edges of the host graph.
The opening definition of jumbledness counts each edge from A' to B' once
and quantifies over every pair of subsets, including empty subsets.

The opening paragraph's positive p is fixed as n grows, as in its use of
(p, o(n))-jumbledness and the answer's positive density on large cuts.
The first question's O(n^(1-ε)) gives a fixed ε > 0 and a fixed positive
upper-bound coefficient C. Using that bound directly as the jumbledness
parameter is equivalent by monotonicity. The constants can depend on the
host family.

Not stated here: the conditional follow-up about polynomially sized subgraphs
asks for a separate size and jumbledness tradeoff.

The answer cites the upper-bound construction in Holes in Graphs. Its
Theorem 1.5 gives edge-free rectangles in large pairs, and such a rectangle
requires β ≥ p sqrt(|A'| |B'|). https://mathoverflow.net/a/416741

Numeric controls compared ordered-pair and unordered-edge counts on all
5,422 disjoint cuts of simple graphs on up to four vertices. Exhausting
subsets of two-by-two cuts gave minimum β values of 0, 1/2, and 1 for the
complete bipartite graph, a perfect matching, and the empty graph at p
equal to 1, 1/2, and 1/2, respectively. In the paper's word graphs with
(k,t) equal to (2,2), (3,2), and (3,3), enumeration matched the edge count
k^t (k-1)^t and found no edges between equal-symbol coordinate fibers.
-/
theorem main :
    ∀ G : (n : ℕ) → SimpleGraph (Fin n),
      (∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N,
        d * (n : ℝ) ^ 2 ≤ (edgeCount (G n) : ℝ)) →
      ∃ p c C ε : ℝ, 0 < p ∧ 0 < c ∧ 0 < C ∧ 0 < ε ∧
        ∃ N : ℕ, ∀ n ≥ N,
          ∃ (A B : Finset (Fin n)) (H : SimpleGraph (Fin n)),
            H ≤ G n ∧ H.IsBipartiteWith (A : Set (Fin n)) (B : Set (Fin n)) ∧
            A.card = B.card ∧ c * (n : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) ∧
            Jumbled H A B p (C * (n : ℝ) ^ (1 - ε)) := by
  sorry

end OMA.S_mo_416647
