import Mathlib

/-!
# For a group with one end does the property of connected spheres follow?

Asked by Olga at https://mathoverflow.net/questions/101284

For a finitely generated one-ended group with a fixed finite generating set, is
there a positive uniform thickness such that, for every ball, the part of the
thickened ball lying in the unbounded component of the original ball's
complement is connected by paths entirely within that part?

The opening paragraph defines length by shortest words in the given generators.
We use the usual undirected word metric, allowing each generator and its inverse.
The equation `x = gy` in the path description specifies left multiplication,
so an edge from `u` to `v` uses the letter `v * u⁻¹`. A closed ball of
nonnegative integer radius consists of points reachable by words of at most that
length. The question uses one positive thickness for every radius. We take that
thickness to be a positive integer in the same word-length units,
as in the word-metric conventions of Brieussel and Gournay, Section 2.A
(https://arxiv.org/html/1606.02506#S2.SS1). We allow every center, as in the
question's phrase any ball.

In the compact-set definition of one end, we use finite vertex sets in the
Cayley graph. The closed balls at the identity suffice because they are finite
and exhaust the graph. The question's reference to the unique unbounded
component means that the group is infinite, so the condition at infinity
cannot hold vacuously for a finite graph. A vertex is in that component if
it can reach arbitrarily far from the center outside the removed ball.
The requirement that all steps stay in the fiber, confirmed by Olga's comment
at https://mathoverflow.net/questions/101284#comment260414_101284, applies to
the endpoints and every intermediate vertex.

Controls. Breadth-first search for the standard generating sets of the integer
line and square grid gave disconnected and connected annuli, respectively, for
radii 0 through 4 and thickness 2. For the two-state lamplighter with
switch-walk-switch generators, at radii 1 through 4 with thickness one greater
than the radius, breadth-first search found no annular path between the two
configurations at position R + 1 with lamps lit at R + 1 and at {0, R + 1},
respectively. Both can walk right indefinitely with the lamps fixed and their
word lengths increasing. The check used right Cayley edges, which inversion
identifies with the left Cayley edges used here. Proposition 3.4 of Brieussel
and Gournay gives the general obstruction with their parameters n = R + 1
and r = C - 1 (https://arxiv.org/html/1606.02506#S3.Thmtheorem4).

Not stated here: the request for examples, since the title asks for the
universal implication.
-/

namespace OMA.S_mo_101284

variable {G : Type*} [Group G]

def isLetter (S : Finset G) (g : G) : Prop :=
  g ∈ S ∨ g⁻¹ ∈ S

def wordBall (S : Finset G) (center : G) (radius : ℕ) : Set G :=
  {x | ∃ word : List G, word.length ≤ radius ∧
    (∀ g ∈ word, isLetter S g) ∧ word.prod = x * center⁻¹}

def joinedIn (S : Finset G) (U : Set G) (x y : G) : Prop :=
  x ∈ U ∧ y ∈ U ∧
    Relation.ReflTransGen (fun u v => u ∈ U ∧ v ∈ U ∧ isLetter S (v * u⁻¹)) x y

def oneEnded (S : Finset G) : Prop :=
  Infinite G ∧ ∀ R : ℕ, ∃ T : ℕ, R ≤ T ∧
    ∀ x y : G, x ∉ wordBall S 1 T → y ∉ wordBall S 1 T →
      joinedIn S (wordBall S 1 R)ᶜ x y

def unboundedOutsideComponent (S : Finset G) (center : G) (R : ℕ) : Set G :=
  {x | ∀ T : ℕ, ∃ y : G, y ∉ wordBall S center T ∧
    joinedIn S (wordBall S center R)ᶜ x y}

def connectedSpheres (S : Finset G) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ (center : G) (R : ℕ),
    let fiber := unboundedOutsideComponent S center R ∩ wordBall S center (R + C)
    ∀ x ∈ fiber, ∀ y ∈ fiber, joinedIn S fiber x y

theorem main :
    ∀ (G : Type*) [Group G] (S : Finset G),
      Subgroup.closure (↑S : Set G) = ⊤ → oneEnded S → connectedSpheres S := by
  sorry

end OMA.S_mo_101284
