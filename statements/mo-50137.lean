import Mathlib

/-!
# Random walks on graphs: Cover time and blanket time

Source: https://mathoverflow.net/questions/50137
Asked by Probabilist. Formalization credit: @evnsnclr.

Does a uniform bound of the blanket time by a constant times the cover time imply
a uniform bound of the expected time to reach the visit quotas by a constant
times the cover time? The quota at vertex v is its stationary probability
times the cover time.

* The reference to the remark in Winkler and Zuckerman fixes the graph and walk
  conventions. Sections 1–2 of their paper use a finite connected undirected graph
  and a discrete-time walk that moves uniformly to a neighbor. We label the
  vertices by Fin n. The stationary probability is degree divided by twice the
  edge count, as in Section 2, so the graph has at least two vertices.
  https://www.cs.utexas.edu/~diz/pubs/blanket.pdf
* The paper defines C and Bδ by maximizing their respective expectations over
  the starting vertex. The quota-time bound is likewise uniform over starting
  vertices, as in the answer at https://mathoverflow.net/a/50179.
* The question describes visits by time t. We count the positions from time zero
  through time t, including the starting vertex. As in the positive-time blanket
  definition, the blanket search starts at t = 1, where its relative lower
  bound can require visits. The cover and quota searches start at t = 0.
* We use the question's at-least inequality for Bδ and read the quota as reaching
  at least πᵥ C visits, as in the final inequality of the answer at
  https://mathoverflow.net/a/50179. Comparing an integer count with the real
  quota in this direction is equivalent to rounding the quota up.
* The premise states the blanket-time bound explicitly, with one fixed
  0 < δ < 1 and a graph-independent multiplier, as in Section 2 and the
  opening of the answer at https://mathoverflow.net/a/50179. The multiplier may
  depend on δ, as the asker confirms in the comments.
* Expectations are nonnegative extended reals. They are computed by summing
  the probabilities of exceeding t for t = 0, 1, …, using finite walk prefixes.

Controls: For every start on the single edge and the three-vertex path, exact
rational prefix enumeration agreed with a state recursion that absorbs at the
first hit, for cover, half-blanket, and quota tails through times 4 and 9
respectively. The three-vertex path cover tails agreed with the geometric
law for hitting the opposite endpoint, with an extra first step from the center.
Its worst-start cover mean is 5, giving rounded quotas 2, 3, 2. On the single
edge all three hitting times are 1.

Not stated here: the proof of the blanket-time bound itself, which the question
takes as given, and the reverse implication from the paper's equivalence remark,
which the question does not ask.
-/

namespace OMA.S_mo_50137

open scoped BigOperators ENNReal NNReal

noncomputable def transition {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) : ℝ≥0∞ :=
  if G.Adj u v then (G.degree u : ℝ≥0∞)⁻¹ else 0

noncomputable def stationary {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : ℝ≥0∞ :=
  (G.degree v : ℝ≥0∞) / (2 * (G.edgeFinset.card : ℝ≥0∞))

noncomputable def prefixWeight {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (start : Fin n) (path : Fin (t + 1) → Fin n) : ℝ≥0∞ :=
  if path 0 = start then
    ∏ i : Fin t, transition G (path i.castSucc) (path i.succ)
  else 0

def visits {n t : ℕ} (path : Fin (t + 1) → Fin n) (s : ℕ) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin (t + 1) => i.val ≤ s ∧ path i = v).card

noncomputable def expectedTime {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (start : Fin n) (hitBy : (t : ℕ) → (Fin (t + 1) → Fin n) → Prop) : ℝ≥0∞ :=
  haveI := Classical.propDecidable
  ∑' t : ℕ, ∑ path : Fin (t + 1) → Fin n,
    if hitBy t path then 0 else prefixWeight G start path

noncomputable def coverTime {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℝ≥0∞ :=
  ⨆ start, expectedTime G start fun t path => ∀ v, 0 < visits path t v

noncomputable def blanketTime {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (δ : ℝ≥0) : ℝ≥0∞ :=
  ⨆ start, expectedTime G start fun t path =>
    ∃ s : ℕ, 0 < s ∧ s ≤ t ∧
      ∀ v, (δ : ℝ≥0∞) * stationary G v * (s : ℝ≥0∞) ≤ (visits path s v : ℝ≥0∞)

noncomputable def quotaTime {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℝ≥0∞ :=
  ⨆ start, expectedTime G start fun t path =>
    ∀ v, stationary G v * coverTime G ≤ (visits path t v : ℝ≥0∞)

def BlanketTimeBound : Prop :=
  ∃ δ a : ℝ≥0, 0 < δ ∧ δ < 1 ∧ 0 < a ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      2 ≤ n → G.Connected → blanketTime G δ ≤ (a : ℝ≥0∞) * coverTime G

theorem main :
    BlanketTimeBound →
      ∃ b : ℝ≥0, 0 < b ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          2 ≤ n → G.Connected → quotaTime G ≤ (b : ℝ≥0∞) * coverTime G := by
  sorry

end OMA.S_mo_50137

