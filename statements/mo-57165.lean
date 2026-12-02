import Mathlib

/-!
# Hypersurfaces of Euclidean space

Source: https://mathoverflow.net/questions/57165
Asked by marc.
Credit: @evnsnclr

The tangent bundle of a Euclidean hypersurface is isomorphic, as a smooth real
vector bundle over the hypersurface, to the pullback of the tangent bundle of
the unit sphere along its Gauss map.

Hypersurface of Euclidean space means a smooth embedded manifold of dimension
`n` in real Euclidean space of dimension `n + 1`, with the usual boundaryless
manifold convention and `n : ℕ`. A smooth embedding is expressed as a smooth
map that is a topological embedding and has injective derivative.

The reference to the unit sphere under the Gauss map and to the unit normal
translated to the origin specifies the sphere centered at zero and a choice
of global smooth unit normal. Any such choice is allowed. The Gauss map is
represented by that sphere-valued map, with normality expressed by
orthogonality to the image of the derivative of the embedding.

The second paragraph identifies the fibers by ambient parallel translation.
Thus the linear equivalence must give the same ambient vector when the
hypersurface tangent vector and the sphere tangent vector are mapped into
Euclidean space by the embedding and inclusion differentials respectively.
The equivalences keep the hypersurface base point fixed and are smooth on
total spaces in both directions, as required by the smooth vector bundle
interpretation of the first paragraph.

Controls: With exact rational arithmetic, compared the ambient tangent line
of the horizontal line in the plane with the circle tangent at the constant
normal `(0, 1)`. At `(3/5, 4/5)` on the unit circle, compared its tangent line
with the target tangent lines for both choices of normal. In all three cases
the two tangent generators had unit length and determinant zero.

Not stated here: The conditions for equality of the two Levi-Civita
connections are a separate question from the tangent-bundle identification.
-/

namespace OMA.S_mo_57165

open Bundle Function Topology
open scoped Bundle Manifold ContDiff

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : Ambient n) 1

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

abbrev GaussMap (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] :=
  C^∞⟮𝓡 n, M; 𝓡 n, UnitSphere n⟯

abbrev GaussPullback (g : GaussMap n M) :=
  g *ᵖ (TangentSpace (𝓡 n))

theorem main :
    ∀ [IsManifold (𝓡 n) ∞ M],
    ∀ (i : M → Ambient n),
    ContMDiff (𝓡 n) (𝓘(ℝ, Ambient n)) ∞ i →
    IsEmbedding i →
    (∀ x : M, Injective (mvfderiv (𝓡 n) i x)) →
    ∀ (g : GaussMap n M),
    (∀ (x : M) (v : TangentSpace (𝓡 n) x),
      inner ℝ (mvfderiv (𝓡 n) i x v) (g x : Ambient n) = 0) →
    ∃ e : ∀ x : M, TangentSpace (𝓡 n) x ≃ₗ[ℝ] GaussPullback g x,
      (∀ (x : M) (v : TangentSpace (𝓡 n) x),
        mvfderiv (𝓡 n) (Subtype.val : UnitSphere n → Ambient n) (g x) (e x v) =
          mvfderiv (𝓡 n) i x v) ∧
      ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun p : TangentBundle (𝓡 n) M =>
          (⟨p.proj, e p.proj p.snd⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) (GaussPullback g))) ∧
      ContMDiff ((𝓡 n).prod (𝓡 n)) ((𝓡 n).prod (𝓡 n)) ∞
        (fun p : TotalSpace (EuclideanSpace ℝ (Fin n)) (GaussPullback g) =>
          (⟨p.proj, (e p.proj).symm p.snd⟩ : TangentBundle (𝓡 n) M)) := by
  sorry

end OMA.S_mo_57165

