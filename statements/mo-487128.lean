import Mathlib

namespace OMA.S_mo_487128

open scoped BigOperators Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A finite geometric simplicial complex in a common real ambient space. -/
structure FiniteComplex (E : Type*) [AddCommGroup E] [Module ℝ E]
    extends Geometry.SimplicialComplex ℝ E where
  finite_faces : faces.Finite

/-- Every fine simplex lies in a coarse simplex, and each coarse simplex is covered
by the fine simplices lying in it. -/
def IsSubdivision (L K : FiniteComplex E) : Prop :=
  (∀ s ∈ L.faces, ∃ t ∈ K.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)) ∧
  (∀ t ∈ K.faces, ∀ x ∈ convexHull ℝ (t : Set E),
    ∃ s ∈ L.faces, convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E) ∧
      x ∈ convexHull ℝ (s : Set E))

def Face (K : FiniteComplex E) (n : ℕ) :=
  {s : Finset E // s ∈ K.faces ∧ s.card = n + 1}

noncomputable instance (K : FiniteComplex E) (n : ℕ) : Fintype (Face K n) := by
  letI : Finite ↥K.faces := K.finite_faces
  letI : Finite (Face K n) :=
    Finite.of_injective (fun s : Face K n => (⟨s.1, s.2.1⟩ : ↥K.faces))
      (fun _ _ h => Subtype.ext (congrArg (fun t : ↥K.faces => t.val) h))
  exact Fintype.ofFinite _

/-- Matrix of the ordinary simplicial boundary from degree n + 1 to degree n. -/
noncomputable def boundary (K : FiniteComplex E) (n : ℕ) :
    Matrix (Face K n) (Face K (n + 1)) ℝ := by
  classical
  letI : LinearOrder E := linearOrderOfSTO WellOrderingRel
  exact fun t s => ∑ i : Fin (n + 2),
    if t.1 = s.1.erase (s.1.orderEmbOfFin s.2.2 i) then (-1 : ℝ) ^ i.val else 0

/-- The degree blocks of an inner product orthogonal across degrees. Two simplices
have intersecting open stars exactly when they have a common containing simplex. -/
structure LocalInnerProduct (K : FiniteComplex E) where
  gram : ∀ n, Matrix (Face K n) (Face K n) ℝ
  positiveDefinite : ∀ n, (gram n).PosDef
  orthogonal : ∀ (n : ℕ) (s t : Face K n),
    (¬ ∃ u ∈ K.faces, s.1 ⊆ u ∧ t.1 ⊆ u) → gram n s t = 0

/-- A real linear chain map, expressed in the oriented simplex bases. -/
structure ChainMap (K L : FiniteComplex E) where
  degree : ∀ n, Matrix (Face L n) (Face K n) ℝ
  commutes : ∀ n, boundary L n * degree (n + 1) = degree n * boundary K n

/--
On simplicial chain contractions compatible with local inner products.
Asked by S.Z. at https://mathoverflow.net/questions/487128.
Credit @evnsnclr.

Part (1) asks whether every local inner product on the real simplicial chains of
a finite complex extends in the following sense. For each subdivision there
should be a local inner product on its chains and mutually adjoint chain maps
P to the original chains and I to the subdivided chains, with P composed with I
equal to the identity.

The opening sentence specifies finite complexes and real simplicial chains.
We use geometric realizations in a common real ambient space and ordinary
unaugmented chains in all nonnegative degrees. An arbitrary total ordering of
the ambient points orients each simplex by its increasing vertex order.
The sentence introducing a subdivision is read in the geometric sense, with
fine simplices lying in coarse simplices and covering each coarse simplex.
Condition (a) makes the inner product a family of positive definite Gram
matrices, one per degree. In condition (b) an open star is the union of the
relative interiors of all simplices containing the given simplex. Those
interiors are disjoint, so two stars intersect precisely if there is a common
containing simplex. The adjointness in part (1) is expressed in every degree
by the equation Iᵀ H = G P. The final note describes an optional specialization
to closed manifolds and degrees zero and one. Here we keep the general part (1).

Numerical controls used a bisected interval with a nondiagonal coarse vertex
Gram matrix, a triangular circle with every edge bisected, and a filled triangle
subdivided by inserting its center. For each pair, the checks used the signed
face-deletion matrices, checked locality and positive definiteness of both
Gram families, and compared both chain-map equations, the retraction equation,
and the adjointness equation entry by entry. Residuals were below 10⁻¹⁴.

Not stated here: part (2) fixes a contraction in advance, and part (3) fixes
both inner products and additionally asks about compatibility conditions.
These are different quantifications from part (1).
-/
theorem main :
    ∀ (K L : FiniteComplex E), IsSubdivision L K → ∀ G : LocalInnerProduct K,
      ∃ H : LocalInnerProduct L, ∃ P : ChainMap L K, ∃ I : ChainMap K L,
        (∀ n, P.degree n * I.degree n = 1) ∧
        (∀ n, Matrix.transpose (I.degree n) * H.gram n = G.gram n * P.degree n) := by
  sorry

end OMA.S_mo_487128
