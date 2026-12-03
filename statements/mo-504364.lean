import Mathlib

namespace OMA.S_mo_504364

open scoped BigOperators

abbrev G := alternatingGroup (Fin 5)

def cycle123 : G :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def swap12swap45 : G :=
  ⟨Equiv.swap 0 1 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩

def H : Subgroup G := Subgroup.closure {cycle123, swap12swap45}

/-- The rows ρ₁, ρ₂, ρ₃, indexed in that order. -/
noncomputable def rho (i : Fin 3) (h : H) : ℂ :=
  let values : Fin 3 → ℂ :=
    match orderOf h with
    | 1 => ![1, 1, 2]
    | 2 => ![1, -1, 0]
    | 3 => ![1, 1, -1]
    | _ => 0
  values i

/-- The rows χ₁, χ₅, χ₆, indexed in that order. -/
noncomputable def chi (i : Fin 3) (g : G) : ℂ :=
  let values : Fin 3 → ℂ :=
    match orderOf g with
    | 1 => ![1, 4, 5]
    | 2 => ![1, 0, 1]
    | 3 => ![1, 1, -1]
    | 5 => ![1, -1, 0]
    | _ => 0
  values i

def characterLattice {K : Type} (rows : Fin 3 → K → ℂ) : Submodule ℤ (K → ℂ) :=
  Submodule.span ℤ (Set.range rows)

def latticeRow {K : Type} (rows : Fin 3 → K → ℂ) (i : Fin 3) :
    characterLattice rows :=
  ⟨rows i, Submodule.subset_span ⟨i, rfl⟩⟩

noncomputable def characterInner {K : Type} [Finite K] (a b : K → ℂ) : ℂ :=
  letI := Fintype.ofFinite K
  (∑ x : K, a x * star (b x)) / (Fintype.card K : ℂ)

noncomputable def centralizerThreePart {K : Type} [Group K] (x : K) : ℕ :=
  3 ^ (Nat.card (Subgroup.centralizer ({x} : Set K))).factorization 3

/--
A character isometry in A₅, asked by semisimpleton.
https://mathoverflow.net/questions/504364

The asker explicitly asks whether the displayed map is a perfect isometry in
https://mathoverflow.net/questions/504364#comment1314673_504364
and confirms the computation in
https://mathoverflow.net/questions/504364#comment1314676_504364.
The map that sends ρ₁, ρ₂, ρ₃ to χ₁, χ₅, χ₆, respectively, is a perfect
isometry between the principal 3-block character lattices of H and A₅.

The sentence specifying H by its two generators is implemented with the
labels 1 through 5 represented by 0 through 4. The paragraph defining the
map by its three row assignments fixes the character lattices and the
images of their generators. The two tables supply the row values. The
principal blocks are specified by these explicit lists of irreducible
characters. In the three A₅ rows used here the entries in 5A and 5B
coincide, so these rows can be evaluated by element order. The usual
inner product mentioned in the post is the normalized complex inner
product with conjugation on the second argument.
For the term perfect isometry in the follow-up, use Broué's separation
and integrality conditions. An element is 3-regular when 3 does not divide
its order. The kernel sums the paired row products, and the row values
are invariant under inverting an element. Each quotient by a centralizer's
3-part must be an algebraic integer. This is the centralizer 3-part
formulation in Definition 2.1 of https://arxiv.org/abs/1910.05928.

Control by exact enumeration of permutations. The two generators gave the
six elements of the normalizer of the order-three subgroup in the
sixty-element alternating group. All conjugacy class sizes agreed with
the tables, including both order-five classes. Central-character values
for the displayed rows agreed modulo 3 with those of the trivial
characters. The two omitted A₅ rows disagreed at the order-three class.
Both row Gram matrices were the identity. For all 360 element pairs the
kernel vanished when exactly one element was 3-regular, and both
centralizer 3-parts divided its value.

Not stated here: the broad generalization and Green correspondence
questions, which ask for context, and the later question about projective
correction terms for arbitrary blocks, which concerns a different map property.
-/
theorem main :
    ∃ I : characterLattice rho ≃ₗ[ℤ] characterLattice chi,
      (∀ i, I (latticeRow rho i) = latticeRow chi i) ∧
      (∀ a b : characterLattice rho,
        characterInner (I a).val (I b).val = characterInner a.val b.val) ∧
      ∀ (h : H) (g : G),
        let μ := ∑ i : Fin 3, rho i h * (I (latticeRow rho i)).val g
        (¬ ((3 ∣ orderOf h) ↔ (3 ∣ orderOf g)) → μ = 0) ∧
        IsIntegral ℤ (μ / (centralizerThreePart h : ℂ)) ∧
        IsIntegral ℤ (μ / (centralizerThreePart g : ℂ)) := by
  sorry

end OMA.S_mo_504364
