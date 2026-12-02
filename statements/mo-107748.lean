import Mathlib

/-!
# Star-shaped domain in a space form

Source: https://mathoverflow.net/questions/107748
Asked by Kwong.
Credit: @evnsnclr
Answer: https://mathoverflow.net/a/107780

For a smooth star-shaped domain in Euclidean, hyperbolic, or spherical space,
the outward unit normal has nonnegative inner product with the unit radial
vector from the star center at each boundary point where that field is defined.

The first sentence specifies Euclidean space, hyperbolic space and the sphere.
The dimension n ranges over natural numbers, with no lower bound imposed.
The models in ambient dimension n + 1 are a coordinate hyperplane, the upper
unit hyperboloid, and the unit sphere, each with its subspace topology.
The Riemannian inner products are the ambient Euclidean inner product
restricted to tangent spaces in the flat and spherical models and the
ambient Lorentz form restricted to tangent spaces in the hyperbolic model.
The same sentence requires a connected open set containing the center, smooth
boundary, and inclusion of each shortest segment to a point of the set.
Shortest segments have the images of affine chords in Euclidean space and
of radially normalized chords in the other models.
Smooth boundary means locally the negative side of a smooth defining function
whose differential restricted to the tangent space is nonzero on the boundary.
That differential is a positive multiple of the metric covector of the
outward unit normal in the second paragraph.

The parenthetical spherical assumption excludes the antipode from the open
domain. It may lie on the frontier. The radial field in the second paragraph
is the unit tangent at the endpoint of the geodesic directed from the center.
Its usual domain excludes the center and, on the sphere, its antipode.
The inequality is asserted for values of that field on the frontier.
The center is interior by the open-set and center-membership assumptions.

Not stated here: the request for a classical reference or a clean proof.

Controls run in Python. In each dimension-one model on the parameter interval
(-1.2, 1.2) with center at -0.25, five chord samples per endpoint were compared
with the line, hyperbola and circle parametrizations. At both endpoints the
radial vectors matched finite-difference outward tangents, and the inner
products agreed with 1 to within 10^(-8). In a Euclidean unit disk with center
of star-shapedness at (1/2, 0), the inner product at (0, 1) matched 2 / sqrt 5.
On the spherical arc with angles in (-0.4, pi) and center at angle 0, sampled
chords stayed in the arc and the unnormalized radial formula vanished at the
antipodal endpoint.
-/

namespace OMA.S_mo_107748

open scoped RealInnerProductSpace ContDiff

inductive Geometry
  | euclidean
  | hyperbolic
  | spherical

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

noncomputable def lorentz {n : ℕ} (x y : Ambient n) : ℝ :=
  ⟪x, y⟫ - 2 * x 0 * y 0

def model (k : Geometry) (n : ℕ) : Set (Ambient n) :=
  match k with
  | .euclidean => {x | x 0 = 0}
  | .hyperbolic => {x | lorentz x x = -1 ∧ 0 < x 0}
  | .spherical => {x | ⟪x, x⟫ = 1}

abbrev Point (k : Geometry) (n : ℕ) := ↥(model k n)

def tangent {n : ℕ} (k : Geometry) (q v : Ambient n) : Prop :=
  match k with
  | .euclidean => v 0 = 0
  | .hyperbolic => lorentz q v = 0
  | .spherical => ⟪q, v⟫ = 0

noncomputable def metricInner {n : ℕ} (k : Geometry) (u v : Ambient n) : ℝ :=
  match k with
  | .hyperbolic => lorentz u v
  | .euclidean | .spherical => ⟪u, v⟫

noncomputable def segmentPoint {n : ℕ} (k : Geometry) (p q : Ambient n) (t : ℝ) :
    Ambient n :=
  let z := (1 - t) • p + t • q
  match k with
  | .euclidean => z
  | .hyperbolic => (Real.sqrt (-lorentz z z))⁻¹ • z
  | .spherical => (Real.sqrt ⟪z, z⟫)⁻¹ • z

def IsUnitOutwardNormal {n : ℕ} {k : Geometry} (Ω : Set (Point k n)) (q : Point k n)
    (ν : Ambient n) : Prop :=
  tangent k q.val ν ∧ metricInner k ν ν = 1 ∧
    ∃ (U : Set (Ambient n)) (f : Ambient n → ℝ) (a : ℝ),
      IsOpen U ∧ q.val ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ f q.val = 0 ∧
      (∀ x : Point k n, x.val ∈ U → (x ∈ Ω ↔ f x.val < 0)) ∧
      0 < a ∧
      (∀ v : Ambient n, tangent k q.val v →
        (fderiv ℝ f q.val) v = a * metricInner k ν v)

def IsSmoothStarShapedDomain {k : Geometry} {n : ℕ} (Ω : Set (Point k n))
    (p : Point k n) : Prop :=
  IsConnected Ω ∧ IsOpen Ω ∧ p ∈ Ω ∧
    (k = .spherical → ∀ q ∈ Ω, q.val ≠ -p.val) ∧
    (∀ q ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      segmentPoint k p.val q.val t ∈ Subtype.val '' Ω) ∧
    (∀ q ∈ frontier Ω, ∃ ν, IsUnitOutwardNormal Ω q ν)

noncomputable def radialDirection {n : ℕ} (k : Geometry) (p q : Ambient n) : Ambient n :=
  match k with
  | .euclidean => q - p
  | .hyperbolic => (-lorentz p q) • q - p
  | .spherical => ⟪p, q⟫ • q - p

def IsRadialVector {k : Geometry} {n : ℕ} (p q : Point k n) (r : Ambient n) : Prop :=
  p ≠ q ∧ (k = .spherical → q.val ≠ -p.val) ∧
    let v := radialDirection k p.val q.val
    r = (Real.sqrt (metricInner k v v))⁻¹ • v

theorem main :
    ∀ (k : Geometry) (n : ℕ) (Ω : Set (Point k n)) (p : Point k n),
      IsSmoothStarShapedDomain Ω p → ∀ q ∈ frontier Ω, ∀ (r ν : Ambient n),
        IsRadialVector p q r → IsUnitOutwardNormal Ω q ν → 0 ≤ metricInner k r ν := by
  sorry

end OMA.S_mo_107748
