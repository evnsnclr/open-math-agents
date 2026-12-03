import Mathlib

/-!
# Lifting Galois groups to Witt vectors

Source (TCiur) https://mathoverflow.net/questions/477224
Credit @evnsnclr

For a finite Galois extension L/K, is the induced extension of Cohen–Witt
fraction fields Galois with Galois group identified with Gal(L/K) by the
coefficientwise lift?

The prime residue characteristic p is implicit in the question's construction
using a p-basis. As in Section 7 of https://arxiv.org/pdf/1904.08297, a p-basis
means that its finite monomials with exponents less than p form a vector space
basis over K^p. The question uses the image of the chosen p-basis of K in L
when it says that a Galois extension preserves p-bases. We allow every
choice in K, including the empty basis for a perfect field.

The formula for C_(n+1) uses the image of the n-fold Frobenius on coefficients
and the Teichmüller representatives of the basis. The limit in the question
is represented inside the full Witt ring by requiring membership at every
truncation. The coefficientwise map for K → L supplies the fraction field
algebra structure. The asker confirms the fraction field convention at
https://mathoverflow.net/questions/477224#comment1241260_477224.
The question passes from Aut to Gal in asking for the Galois group of the
lifted extension. The compatibility on integral elements specifies the
induced automorphism uniquely because these elements generate the fraction field.

Numerical controls at length two used the quadratic presentations
(Z/4)[X]/(X²+X+1) and (Z/9)[X]/(X²+1) for the lifts of F₄/F₂ and F₉/F₃.
Enumerating possible images of X over the base in each case gave two
automorphisms, reducing bijectively to the two residue automorphisms and
fixing exactly the base ring.

Not stated here: the reference and descent questions and the variant for
ordinary Witt vectors, which are follow-ups to the central Cohen–Witt claim.
-/

namespace OMA.S_mo_477224

variable {p : ℕ} [Fact p.Prime]
variable {K L : Type*} [Field K] [Field L] [CharP K p] [CharP L p]

/-- The finite monomials in the p-basis candidates, with each exponent below p. -/
noncomputable def pBasisMonomial (B : Set K)
    (e : {e : B →₀ ℕ // ∀ b, e b < p}) : K :=
  e.val.prod fun b k => (b : K) ^ k

/-- The usual monomial basis condition over the image of Frobenius. -/
noncomputable def IsPBasis (p : ℕ) [Fact p.Prime] [CharP K p] (B : Set K) : Prop :=
  let Kp := (frobenius K p).fieldRange
  LinearIndependent Kp (pBasisMonomial (p := p) B) ∧
    Submodule.span Kp (Set.range (pBasisMonomial (p := p) B)) = ⊤

/-- Generators for the length n+1 ring, taken before truncation. -/
noncomputable def cohenWittGenerators (p : ℕ) [Fact p.Prime] [CharP K p]
    (B : Set K) (n : ℕ) : Set (WittVector p K) :=
  Set.range (WittVector.map (iterateFrobenius K p n)) ∪ WittVector.teichmuller p '' B

/-- The length n+1 stage C_(n+1)(K). -/
noncomputable def cohenWittStage (p : ℕ) [Fact p.Prime] [CharP K p]
    (B : Set K) (n : ℕ) : Subring (TruncatedWittVector p (n + 1) K) :=
  (Subring.closure (cohenWittGenerators p B n)).map (WittVector.truncate (p := p) (R := K) (n + 1))

/-- The inverse limit, as a subring of the full Witt ring. -/
noncomputable def cohenWitt (p : ℕ) [Fact p.Prime] [CharP K p]
    (B : Set K) : Subring (WittVector p K) :=
  ⨅ n : ℕ, (cohenWittStage p B n).comap (WittVector.truncate (p := p) (R := K) (n + 1))

/-- Apply a field homomorphism to the Witt coefficients. -/
noncomputable def cohenWittMap (f : K →+* L) {B : Set K} {D : Set L} (h : Set.MapsTo f B D) :
    cohenWitt p B →+* cohenWitt p D := by
  let w : WittVector p K →+* WittVector p L := WittVector.map f
  refine RingHom.codRestrict (w.comp (cohenWitt p B).subtype) (cohenWitt p D) ?_
  intro x
  apply Subring.mem_iInf.mpr
  intro n
  have hx := Subring.mem_iInf.mp x.property n
  change WittVector.truncate (p := p) (R := K) (n + 1) x.val ∈ cohenWittStage p B n at hx
  obtain ⟨y, hy, hyx⟩ := Subring.mem_map.mp hx
  have mapsClosure :
      Subring.closure (cohenWittGenerators p B n) ≤
        (Subring.closure (cohenWittGenerators p D n)).comap w := by
    apply Subring.closure_le.mpr
    intro a ha
    apply Subring.subset_closure
    rcases ha with ⟨b, rfl⟩ | ⟨b, hb, rfl⟩
    · left
      refine ⟨w b, ?_⟩
      ext i
      simp [w, iterateFrobenius_def, map_pow]
    · right
      exact ⟨f b, h hb, (WittVector.map_teichmuller p f b).symm⟩
  refine Subring.mem_map.mpr ⟨w y, mapsClosure hy, ?_⟩
  apply TruncatedWittVector.ext
  intro i
  apply congrArg f
  exact congrArg (TruncatedWittVector.coeff i) hyx

variable [Algebra K L]

/-- The base field of fractions maps to the upper one by localization. -/
noncomputable abbrev cohenWittFractionAlgebra (B : Set K) :
    Algebra (FractionRing (cohenWitt p B))
      (FractionRing (cohenWitt p (algebraMap K L '' B))) := by
  let f := cohenWittMap (p := p) (algebraMap K L) (Set.mapsTo_image _ B)
  have hf : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have hval := congrArg Subtype.val hxy
    change WittVector.map (p := p) (algebraMap K L) x.val =
      WittVector.map (p := p) (algebraMap K L) y.val at hval
    exact WittVector.map_injective (algebraMap K L) (algebraMap K L).injective hval
  exact (IsFractionRing.map hf).toAlgebra

theorem main :
    ∀ [FiniteDimensional K L] [IsGalois K L] (B : Set K), IsPBasis p B →
      let A := cohenWitt p B
      let R := cohenWitt p (algebraMap K L '' B)
      letI := cohenWittFractionAlgebra (p := p) (L := L) B
      IsGalois (FractionRing A) (FractionRing R) ∧
        ∃ e : (L ≃ₐ[K] L) ≃* (FractionRing R ≃ₐ[FractionRing A] FractionRing R),
          ∀ (σ : L ≃ₐ[K] L) (x : R),
            e σ (algebraMap R (FractionRing R) x) =
              algebraMap R (FractionRing R)
                (cohenWittMap (p := p) σ.toRingHom
                  (by
                    rintro _ ⟨b, hb, rfl⟩
                    exact ⟨b, hb, σ.commutes b |>.symm⟩) x) := by
  sorry

end OMA.S_mo_477224
