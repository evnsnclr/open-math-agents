import Mathlib

namespace OMA.S_mo_500004

open Set Metric

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def ballClearance {n : ℕ} (Ω B : Set (E n)) : ℝ :=
  ⨅ x : B, infDist (x : E n) (frontier Ω)

def InnerCorkscrew {n : ℕ} (Ω : Set (E n)) (M r₀ : ℝ) : Prop :=
  ∀ q ∈ frontier Ω, ∀ r : ℝ, 0 < r → r < r₀ →
    ∃ a ∈ Ω, r / M < infDist a (frontier Ω) ∧ dist a q < r

def IsHarnackChain {n m : ℕ} (Ω : Set (E n)) (M : ℝ) (a₁ a₂ : E n)
    (center : Fin (m + 1) → E n) (radius : Fin (m + 1) → ℝ) : Prop :=
  let B := fun j => ball (center j) (radius j)
  a₁ ∈ B 0 ∧ a₂ ∈ B (Fin.last m) ∧
    (∀ j : Fin m, (B j.castSucc ∩ B j.succ).Nonempty) ∧
    ∀ j, 0 < radius j ∧ B j ⊆ Ω ∧
      radius j / M < ballClearance Ω (B j) ∧ ballClearance Ω (B j) < radius j * M

def HarnackCondition {n : ℕ} (Ω : Set (E n)) (M : ℝ) : Prop :=
  ∀ C : ℝ, 0 < C → ∃ N : ℕ,
    ∀ a₁ ∈ Ω, ∀ a₂ ∈ Ω, ∀ ε : ℝ, 0 < ε →
      ε < infDist a₁ (frontier Ω) → ε < infDist a₂ (frontier Ω) →
      dist a₁ a₂ < C * ε →
      ∃ (m : ℕ) (center : Fin (m + 1) → E n) (radius : Fin (m + 1) → ℝ),
        m + 1 ≤ N ∧ IsHarnackChain Ω M a₁ a₂ center radius

def StarCondition {n : ℕ} (Ω : Set (E n)) (M : ℝ) : Prop :=
  ∀ a₁ ∈ Ω, ∀ a₂ ∈ Ω, ∀ ε : ℝ, 0 < ε →
    ε < infDist a₁ (frontier Ω) → ε < infDist a₂ (frontier Ω) →
    ∀ k : ℕ, 0 < k → dist a₁ a₂ < (2 : ℝ) ^ k * ε →
      ∃ (m : ℕ) (center : Fin (m + 1) → E n) (radius : Fin (m + 1) → ℝ),
        ((m : ℝ) + 1) ≤ M * (k : ℝ) ∧ IsHarnackChain Ω M a₁ a₂ center radius ∧
        ∀ j, min (infDist a₁ (ball (center j) (radius j)))
                 (infDist a₂ (ball (center j) (radius j))) / M < radius j

/--
Lavender, https://mathoverflow.net/questions/500004

A bounded Euclidean domain admits constants for the inner corkscrew and Harnack chain
conditions if and only if it admits a constant for condition (*).

The opening sentence invokes Jerison and Kenig's definition of an (M, r₀)-NTA
domain. We use its bounded-domain setting, with a positive r₀, as in the bounded
case of Kenig and Toro's Definition 3.1 citing Jerison and Kenig
(https://emis.de/ft/50692#page=19). The asker's comment specifies a domain in ℝⁿ
and a positive real M. We use positive dimension and the usual nonempty, open,
connected domain convention. The asker's last comment specifies a shared M
for IC and HC. The first question concerns existence of constants, with the two
sides quantified independently.

In IC, r is a positive radius. In both chain conditions, ε and the ball radii
are positive, and the balls are open. Distances to sets are infima, so the
distance from a ball to the boundary is the infimum of the boundary distances
of its points. In HC, a uniform bound N represents the length depending only
on C and the domain for the fixed M. Repeating a ball pads a shorter chain.
In (*), the two endpoints are a₁ and a₂, as specified in the distance and
endpoint clauses. The phrase of length Mk is read as at most Mk balls, with k
a positive integer, in keeping with the post's description of logarithmic
length and its use of a positive real M.

Not stated here: The explicit dependence of the constants and the unchanged-M
question are the separate quantitative part. The opening sentence sets the
exterior corkscrew condition aside.

Controls. Exact rational arithmetic on the unit disk checked IC at q = (1, 0)
and r = 1/2 with M = 2. For endpoints (±3/4, 0), ε = 6/25, and k = 3,
it checked the endpoint depths and separation against the hypotheses, then
the endpoint incidences, consecutive overlaps, boundary clearance and radius
inequalities, and the five-ball length against the bound of six.
-/
theorem main :
    ∀ (n : ℕ), 0 < n → ∀ Ω : Set (E n),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
        ((∃ M r₀ : ℝ, 0 < M ∧ 0 < r₀ ∧ InnerCorkscrew Ω M r₀ ∧ HarnackCondition Ω M) ↔
          (∃ M : ℝ, 0 < M ∧ StarCondition Ω M)) := by
  sorry

end OMA.S_mo_500004
