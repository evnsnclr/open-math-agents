import Mathlib

/-!
# Relations between the cohomology of discrete groups and of profinite groups

Source: https://mathoverflow.net/questions/161149
Asked by ozheidi. Credit: @evnsnclr.

The opening sentence specifies an arbitrary discrete group G and its profinite
completion K. We use Mathlib's completion and its canonical homomorphism.
The sentence introducing the two coefficient categories uses the Galois
cohomology convention: a continuous K-module is an abelian group with the
discrete topology and a continuous K-action, and finite refers to the
underlying abelian group. We encode abelian group actions as representations
over the universe lift of ℤ to match Mathlib's group cohomology API.

For a finite continuous K-module A, assume every class in H^q(G,A) for
1 ≤ q ≤ n is killed by some equivariant embedding of A into a continuous
K-module. The statement asks whether restriction from continuous cohomology
of K to ordinary cohomology of G is surjective in every degree 0 ≤ q ≤ n.
The sentence beginning with the choice of A is read with A fixed across
the implication. The displayed short exact sequence specifies the embedding
implicit in the hypothesis. The parenthetical permitting an infinite A′
leaves its cardinality unrestricted. The continuous complex uses the same
inhomogeneous differential as the ordinary complex on locally constant
cochains, which are precisely the continuous cochains into discrete A.

Not stated here: The final question about finding a finite replacement and
the answer's question about injectivity for filtered colimits are proposed
routes to the surjectivity implication.

Control: over the field of two elements for the cyclic group of order two,
row reduction on the inhomogeneous differentials gave cohomology dimension
one in degrees 0, 1 and 2. The completion comparison is the identity in
these degrees. The diagonal embedding into the two-coordinate module with
the swap action took all cocycles in degrees 1 and 2 into the boundary space.
-/

namespace OMA.S_mo_161149

open CategoryTheory

universe u

/-- The integers in the same universe as the group. -/
def CoefficientRing : Type u := ULift.{u} ℤ

instance : CommRing CoefficientRing.{u} := inferInstanceAs (CommRing (ULift.{u} ℤ))

abbrev CoefficientModule (K : Type u) [Group K] := Rep.{u} CoefficientRing.{u} K

/-- Continuity of the action with the discrete topology on the coefficients. -/
def IsContinuousModule {K : Type u} [Group K] [TopologicalSpace K]
    (A : CoefficientModule K) : Prop :=
  let _ : TopologicalSpace A.V := ⊥
  Continuous (fun p : K × A.V => A.ρ p.1 p.2)

section

variable {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The standard inhomogeneous differential restricted to continuous cochains. -/
noncomputable def continuousDifferential (A : CoefficientModule K) (hA : IsContinuousModule A)
    (q : ℕ) :
    ModuleCat.of CoefficientRing.{u} (LocallyConstant (Fin q → K) A) ⟶
      ModuleCat.of CoefficientRing.{u} (LocallyConstant (Fin (q + 1) → K) A) :=
  ModuleCat.ofHom
    { toFun := fun c =>
        ⟨inhomogeneousCochains.d A q c, by
          let _ : TopologicalSpace A.V := ⊥
          let _ : DiscreteTopology A.V := ⟨rfl⟩
          let _ : ContinuousAdd A.V := ⟨continuous_of_discreteTopology⟩
          apply (IsLocallyConstant.iff_continuous _).mpr
          have hc : Continuous (c : (Fin q → K) → A.V) := c.isLocallyConstant.continuous
          have hact : Continuous (fun p : K × A.V => A.ρ p.1 p.2) := hA
          apply Continuous.add
          · have htail : Continuous (fun g : Fin (q + 1) → K =>
                fun i : Fin q => g i.succ) :=
              continuous_pi fun i => continuous_apply i.succ
            have hpair : Continuous (fun g : Fin (q + 1) → K =>
                (g 0, c (fun i => g i.succ))) :=
              (continuous_apply (0 : Fin (q + 1))).prodMk (hc.comp htail)
            simpa only [Function.comp_def] using hact.comp hpair
          · apply continuous_finsetSum
            intro j _
            have hcontract : Continuous (Fin.contractNth j (· * ·) :
                (Fin (q + 1) → K) → Fin q → K) := by
              apply continuous_pi
              intro i
              unfold Fin.contractNth
              split
              · exact continuous_apply _
              · split
                · exact (continuous_apply _).mul (continuous_apply _)
                · exact continuous_apply _
            have hscalar : Continuous (fun x : A.V =>
                (-1 : CoefficientRing.{u}) ^ ((j : ℕ) + 1) • x) :=
              continuous_of_discreteTopology
            simpa only [Function.comp_def] using hscalar.comp (hc.comp hcontract)⟩
      map_add' := by
        intro c e
        ext g
        exact congrArg (fun f : (Fin (q + 1) → K) → A.V => f g)
          (map_add (inhomogeneousCochains.d A q).hom (↑c) (↑e))
      map_smul' := by
        intro r c
        ext g
        exact congrArg (fun f : (Fin (q + 1) → K) → A.V => f g)
          ((inhomogeneousCochains.d A q).hom.map_smul r (↑c)) }

/-- The complex computing continuous cohomology of K with discrete coefficients. -/
noncomputable def continuousCochains (A : CoefficientModule K) (hA : IsContinuousModule A) :
    CochainComplex (ModuleCat CoefficientRing.{u}) ℕ :=
  CochainComplex.of (fun q => ModuleCat.of CoefficientRing.{u} (LocallyConstant (Fin q → K) A))
    (continuousDifferential A hA) (by
      intro q
      ext c g
      exact congrFun (ConcreteCategory.congr_hom
        (groupCohomology.inhomogeneousCochains.d_comp_d q A) (↑c)) g)

/-- The inclusion of continuous inhomogeneous cochains into all cochains. -/
noncomputable def forgetContinuity (A : CoefficientModule K) (hA : IsContinuousModule A) :
    continuousCochains A hA ⟶ groupCohomology.inhomogeneousCochains A where
  f q := ConcreteCategory.ofHom (C := ModuleCat CoefficientRing.{u})
    { toFun := fun c => (c : LocallyConstant (Fin q → K) A).toFun
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  comm' i j hij := by
    subst j
    simp only [continuousCochains, CochainComplex.of.d]
    rfl

/-- Restriction on cohomology along a homomorphism from a discrete group. -/
noncomputable def comparison {G : Type u} [Group G] (η : G →* K)
    (A : CoefficientModule K) (hA : IsContinuousModule A) (q : ℕ) :
    (continuousCochains A hA).homology q ⟶ groupCohomology (Rep.res η A) q :=
  HomologicalComplex.homologyMap
    (forgetContinuity A hA ≫ groupCohomology.cochainsMap η (𝟙 (Rep.res η A))) q

end

theorem main : ∀ (G : GrpCat.{u}) (n : ℕ)
    (A : CoefficientModule (ProfiniteGrp.ProfiniteCompletion.completion G))
    (hA : IsContinuousModule A) [Finite A],
    let η := (ProfiniteGrp.ProfiniteCompletion.eta G).hom
    (∀ q, 1 ≤ q → q ≤ n → ∀ x : groupCohomology (Rep.res η A) q,
      ∃ (B : CoefficientModule (ProfiniteGrp.ProfiniteCompletion.completion G))
        (_ : IsContinuousModule B) (i : A ⟶ B),
        Function.Injective i ∧
          groupCohomology.map (MonoidHom.id G) (Rep.resMap η i) q x = 0) →
    ∀ q, q ≤ n → Function.Surjective (comparison η A hA q) := by
  sorry

end OMA.S_mo_161149
