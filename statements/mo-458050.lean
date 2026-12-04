import Mathlib

/-!
# Generalization of Borel functional calculus

MathOverflow question by oggius. https://mathoverflow.net/questions/458050
Credit: @evnsnclr

For a bounded normal operator on a nonzero complex Hilbert space, the continuous
functional calculus extends to a bounded complex-linear map of operator norm one
from the continuous 2n-fold dual of the continuous functions on the spectrum,
for each natural number n.

The opening sentence specifies a normal operator on a Hilbert space. The stated
codomain B(V) and the use of a sesquilinear form specify bounded complex-linear
operators and a complex Hilbert space. The claim that the map has norm one
presupposes a nonzero space, since every map into B(V) has norm zero when V is zero.
The function space uses the supremum norm, as in the opening assertion that
the continuous functional calculus is an isometry. Each dual is the continuous
complex-linear dual, as in the norm estimate for the coefficient functionals.
The passage from each coefficient functional to its evaluation in the third dual
specifies the canonical evaluation embeddings used to interpret extension.
The claim covers any even number of duals, and the asker explicitly includes n = 0
in comment 1186685.

Not stated here: the separate question about Lax's identification of the bidual,
and the comment questions about multiplication, ranges in von Neumann algebras,
and universally measurable functions. The theorem states the extension claim
in the question body.

Numerical controls used the diagonal operators diag(i, i) and diag(i, 2 - i)
on ℂ², whose spectra have one and two points. For n = 0 through 3, the checks
compared the diagonal entries and matrix coefficients after the canonical
evaluation embeddings with direct evaluation of the original calculus.
The sampled function supremum norms agreed with the resulting operator norms,
and the constant-one function attained norm one.

David Gao confirms the bidual argument.
https://mathoverflow.net/questions/458050#comment1186542_458050
-/

namespace OMA.S_mo_458050

universe u

structure ComplexNormedSpace where
  carrier : Type u
  [normedGroup : NormedAddCommGroup carrier]
  [normedSpace : NormedSpace ℂ carrier]

instance (E : ComplexNormedSpace) : NormedAddCommGroup E.carrier := E.normedGroup

instance (E : ComplexNormedSpace) : NormedSpace ℂ E.carrier := E.normedSpace

noncomputable def iteratedBidual (E : ComplexNormedSpace) : ℕ → ComplexNormedSpace
  | 0 => E
  | n + 1 => ⟨StrongDual ℂ (StrongDual ℂ (iteratedBidual E n).carrier)⟩

noncomputable def iteratedInclusion (E : ComplexNormedSpace) :
    (n : ℕ) → E.carrier →L[ℂ] (iteratedBidual E n).carrier
  | 0 => ContinuousLinearMap.id ℂ E.carrier
  | n + 1 =>
      (NormedSpace.inclusionInDoubleDual ℂ (iteratedBidual E n).carrier).comp
        (iteratedInclusion E n)

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

noncomputable def spectralFunctions (A : V →L[ℂ] V) : ComplexNormedSpace :=
  ⟨C(spectrum ℂ A, ℂ)⟩

theorem main :
    ∀ [Nontrivial V] (A : V →L[ℂ] V) (hA : IsStarNormal A) (n : ℕ),
    ∃ T : (iteratedBidual (spectralFunctions A) n).carrier →L[ℂ] (V →L[ℂ] V),
      ‖T‖ = 1 ∧
        ∀ f : C(spectrum ℂ A, ℂ), T (iteratedInclusion (spectralFunctions A) n f) = cfcHom hA f := by
  sorry

end OMA.S_mo_458050
