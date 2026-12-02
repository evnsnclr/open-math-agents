import Mathlib

/-!
# Optimal strategies for two-player zero-sum games of perfect information

Asked by user5810 at https://mathoverflow.net/questions/194732

From the designated initial state, do both players always have optimal strategies
that choose an action deterministically from the current state alone?

The designated initial state witnesses nonemptiness. The finite list at each
state is indexed by a nonempty finite type, since the rules require the indicated
player to choose one of the distributions whenever play reaches a state.
The weights are nonnegative reals summing to one. The disjoint sum separates
the states from the two terminal marks, as required in the description of the
state set. The Boolean terminal marks true and false encode
+1 and -1 for the player making the move, as in the scoring rule.

Perfect information is read as making past states and chosen actions available
at a decision. Histories record these in reverse order alongside the current
state. Choices at histories that cannot arise from the initial state have no
effect on the score.
A randomized strategy gives a conditional action distribution at each history.
The comments by the asker, especially comment 670543, specify that the
comparison includes randomized and history-dependent strategies. Optimality
means the two saddle inequalities for expected score at the designated start,
with player one maximizing and player two minimizing the score of player one.

The two terminal probabilities add the masses for each possible first
termination time. Infinite play contributes zero, as in the draw rule.

Exact-rational controls compared the first-termination recurrence with forward
probability propagation. For a single state owned by player two, marks +1 and
-1 gave player one scores -1 and +1, respectively. A forced self-loop gave 0.
In a two-state game, player one passes to player two, who returns, wins, or
loses with probabilities 1/2, 1/8, and 3/8. The 16-step score matched the
geometric sum (1 - (1/2)^8) / 2. A randomized strategy that picked between
two copies of a self-loop with probabilities 3/4 and 1/4 and then chose
a win or loss according to the recorded action gave 1/2.
-/

namespace OMA.S_mo_194732

open scoped BigOperators

inductive Player where
  | one
  | two
  deriving DecidableEq

abbrev Distribution (A : Type*) [Fintype A] :=
  { μ : A → NNReal // ∑ a, μ a = 1 }

def pointMass {A : Type*} [Fintype A] [DecidableEq A] (a : A) : Distribution A :=
  ⟨fun b => if b = a then 1 else 0, by simp⟩

structure Game (S : Type*) [Fintype S] where
  initial : S
  owner : S → Player
  actionCount : S → ℕ
  actionCount_pos : ∀ s, 0 < actionCount s
  transition : (s : S) → Fin (actionCount s) → Distribution (S ⊕ Bool)

variable {S : Type*} [Fintype S]

abbrev Action (G : Game S) (s : S) := Fin (G.actionCount s)

structure History (G : Game S) where
  past : List (Σ s : S, Action G s)
  current : S

def History.advance {G : Game S} (h : History G) (a : Action G h.current)
    (s : S) : History G :=
  ⟨⟨h.current, a⟩ :: h.past, s⟩

abbrev Strategy (G : Game S) (p : Player) :=
  (h : History G) → G.owner h.current = p → Distribution (Action G h.current)

abbrev Stationary (G : Game S) (p : Player) :=
  (s : S) → G.owner s = p → Action G s

def Stationary.toStrategy {G : Game S} {p : Player} (σ : Stationary G p) :
    Strategy G p :=
  fun h hp => pointMass (σ h.current hp)

def actionDistribution {G : Game S} (σ : Strategy G .one) (τ : Strategy G .two)
    (h : History G) : Distribution (Action G h.current) :=
  match hp : G.owner h.current with
  | .one => σ h hp
  | .two => τ h hp

/-- Probability that play ends with the given winner after exactly n further
state-to-state transitions from this history. -/
noncomputable def terminalMass {G : Game S} (σ : Strategy G .one)
    (τ : Strategy G .two) (winner : Player) : ℕ → History G → NNReal
  | 0, h =>
    ∑ a, (actionDistribution σ τ h).val a *
      (G.transition h.current a).val (.inr (decide (G.owner h.current = winner)))
  | n + 1, h =>
    ∑ a, (actionDistribution σ τ h).val a *
      ∑ s, (G.transition h.current a).val (.inl s) *
        terminalMass σ τ winner n (h.advance a s)

noncomputable def expectedScore {G : Game S} (σ : Strategy G .one)
    (τ : Strategy G .two) : ℝ :=
  (∑' n, (terminalMass σ τ .one n ⟨[], G.initial⟩ : ℝ)) -
    (∑' n, (terminalMass σ τ .two n ⟨[], G.initial⟩ : ℝ))

theorem main :
    ∀ (G : Game S), ∃ (σ : Stationary G .one) (τ : Stationary G .two),
      ∀ (σ' : Strategy G .one) (τ' : Strategy G .two),
        expectedScore σ' τ.toStrategy ≤ expectedScore σ.toStrategy τ.toStrategy ∧
        expectedScore σ.toStrategy τ.toStrategy ≤ expectedScore σ.toStrategy τ' := by
  sorry

end OMA.S_mo_194732
