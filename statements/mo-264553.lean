import Mathlib

/-!
# rational effective implies effective?

Source: https://mathoverflow.net/questions/264553, asked by user41650.
Credit: @evnsnclr

On a weak del Pezzo surface, if a line bundle has no nonzero global sections,
then none of its positive tensor powers has a nonzero global section.

The first sentence calls X a weak del Pezzo surface. This means a smooth,
projective, integral surface with nef and big anticanonical bundle. We use an
algebraically closed base field, following the geometric convention in the
section containing Theorem 3.10 of Derenthal–Joyce–Teitler, which Junyan Xu
cites in the comments when discussing the irreducible curves. The second
sentence uses nL for the n-fold tensor power for each integer n ≥ 1, and
h⁰(L) = 0 means the global section space consists only of zero.
https://arxiv.org/pdf/math/0703202

The answer gives the degree-four counterexample with four irreducible (−2)-curves.
In the plane blow-up basis, I checked that the four curve classes listed there
sum to twice the proposed class, pair to zero with one another, and each pair
to −1 with the proposed class.
https://mathoverflow.net/a/266227

I also checked the section counts on the model obtained by blowing up the
four torus-fixed points of P¹ × P¹. Take L to be the pullback of O(1,1) minus
the four exceptional curves. For n from 1 through 6, I enumerated bidegree
(n,n) monomials vanishing to order at least n at each corner and compared the
counts 0, 1, 0, 1, 0, 1 with the even-n indicator. For the anticanonical
powers I used bidegree (2n,2n) and the same vanishing orders, obtaining
5, 13, 25, 41, 61, 85 as predicted by 2n² + 2n + 1. I checked that the two
edge directions at each vertex of the bidegree (3,3) polygon with unit corner
cuts have determinant of absolute value one. At each such vertex I found an
anticanonical monomial attaining both active bounds, as required for it to
generate the anticanonical bundle on that chart.

Not stated here: the comments and answer also discuss genuine del Pezzo surfaces
and generators of the effective monoid. The question asks about weak del Pezzo surfaces.
-/

namespace OMA.S_mo_264553

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {k : Type u} [Field k]

/-- The structure sheaf as a module. -/
noncomputable def structureModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- A line bundle is locally isomorphic to the structure sheaf. -/
def IsLineBundle (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (L.restrict U.ι ≅ structureModule U.toScheme)

/-- Sheafification of the sectionwise tensor product. -/
noncomputable def tensor (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj
    (PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) L.val M.val)

noncomputable def tensorPower (L : X.Modules) : ℕ → X.Modules
  | 0 => structureModule X
  | n + 1 => tensor (tensorPower L n) L

/-- Projective space with its usual polynomial grading. -/
noncomputable def projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

noncomputable def projectiveSpaceToSpec (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) :=
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom ((GradedRing.projZeroRingHom' grading).comp MvPolynomial.C))

def IsProjective (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace k n), IsClosedImmersion i ∧
    i ≫ projectiveSpaceToSpec k n = f

/-- The scalar map from the base field to the regular functions on U. -/
noncomputable def sectionScalar (f : X ⟶ Spec (.of k)) (U : X.Opens) :
    k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ U (by simp)).hom

noncomputable def h0 (f : X ⟶ Spec (.of k)) (L : X.Modules) : ℕ :=
  letI : Module k Γ(L, ⊤) := Module.compHom Γ(L, ⊤) (sectionScalar f ⊤)
  Module.finrank k Γ(L, ⊤)

/-- Bigness on a projective integral surface, expressed by quadratic section growth. -/
def IsBig (f : X ⟶ Spec (.of k)) (L : X.Modules) : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ 0 < n ∧
    n ^ 2 ≤ c * h0 f (tensorPower L n)

/-- On an integral projective curve a line bundle N has nonnegative degree exactly
when there is a fixed line bundle M such that M ⊗ N^n has a nonzero section for every n ≥ 1.
Indeed, a large positive degree for M suffices by Riemann–Roch, whereas a negative
degree for N eventually gives negative degree for the twists. -/
def IsNef (L : X.Modules) : Prop :=
  ∀ (C : Scheme.{u}) (i : C ⟶ X), IsClosedImmersion i → IsIntegral C →
    topologicalKrullDim C = 1 →
      ∃ M : C.Modules, IsLineBundle M ∧
        ∀ n : ℕ, 0 < n →
          ¬ Subsingleton Γ(tensor M (tensorPower ((Scheme.Modules.pullback i).obj L) n), ⊤)

/-- Second exterior power of the Kähler differentials on an open set. -/
noncomputable def twoForms (f : X ⟶ Spec (.of k)) (U : X.Opens) :
    ModuleCat.{u} Γ(X, U) :=
  letI := (sectionScalar f U).toAlgebra
  ModuleCat.of Γ(X, U) (⋀[Γ(X, U)]^2 (KaehlerDifferential k Γ(X, U)))

noncomputable def wedgeOfDifferentials (f : X ⟶ Spec (.of k)) (U : X.Opens)
    (a b : Γ(X, U)) : twoForms f U :=
  letI := (sectionScalar f U).toAlgebra
  exteriorPower.ιMulti Γ(X, U) 2 ![KaehlerDifferential.D k Γ(X, U) a,
    KaehlerDifferential.D k Γ(X, U) b]

/-- The canonical bundle is the sheaf of relative two-forms. The identifications
on affine opens commute with restriction on the generating forms da ∧ db. -/
def IsCanonical (f : X ⟶ Spec (.of k)) (K : X.Modules) : Prop :=
  ∃ e : ∀ (U : X.Opens), IsAffineOpen U → (twoForms f U ≃ₗ[Γ(X, U)] Γ(K, U)),
    ∀ (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
      (h : V ≤ U) (a b : Γ(X, U)),
      let res := X.presheaf.map (homOfLE h).op
      K.presheaf.map (homOfLE h).op (e U hU (wedgeOfDifferentials f U a b)) =
        e V hV (wedgeOfDifferentials f V (res a) (res b))

def IsWeakDelPezzo (f : X ⟶ Spec (.of k)) : Prop :=
  IsProjective f ∧ IsIntegral X ∧ SmoothOfRelativeDimension 2 f ∧
    ∃ (K A : X.Modules), IsCanonical f K ∧ IsLineBundle A ∧
      Nonempty (tensor K A ≅ structureModule X) ∧ IsNef A ∧ IsBig f A

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)),
      IsWeakDelPezzo f →
        ∀ L : X.Modules, IsLineBundle L → Subsingleton Γ(L, ⊤) →
          ∀ n : ℕ, 1 ≤ n → Subsingleton Γ(tensorPower L n, ⊤) := by
  sorry

end OMA.S_mo_264553
