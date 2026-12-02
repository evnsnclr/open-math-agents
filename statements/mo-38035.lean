import Mathlib

/-!
# A question about the smash product

Source: https://mathoverflow.net/questions/38035
Asker: user9078
Credit: @evnsnclr

For the field, Hopf algebra, and module algebra in the first sentence, is the
regular A-bimodule A a direct summand of the iterated smash product with H
and its linear dual?

In the first sentence, semisimplicity is ring semisimplicity, and
cosemisimplicity is expressed by semisimplicity of the finite-dimensional
dual with convolution multiplication. The coproduct on the dual is the
transpose of multiplication on H. An H-module algebra is a unital,
associative K-algebra with a left H-action that respects the unit and
multiplication via the counit and coproduct of H.

In the question sentence, the smash products are associated to the left.
The second action is induced by the right H-coaction on A # H that applies
the coproduct to the H factor, as in Lemma 5.1 of Blattner's introduction
to Hopf algebras.
https://indico.ictp.it/event/a02254/contribution/9/material/0/0.pdf#page=15

Both A-actions on the double smash product
are multiplication through a ↦ (a # 1) # ε, where ε is the unit of the dual.
A direct summand is expressed by two K-linear maps preserving both A-actions
whose composite on A is the identity.

Numerical controls used the permutation action on the coordinate algebra
for the trivial group and for S₃ on three letters. For the corresponding
group Hopf algebras, exact integer structure constants were compared on all
1 and 11664 ordered pairs of double-smash basis elements, respectively,
using the two smash multiplications and the skew group multiplication with
the dual delta-function product rule. Both A-actions were compared with
their coordinate formulas on all basis inputs. Projection onto the
identity group component and evaluation of the dual factor at the group
identity preserved both actions and composed with the inclusion to the
identity on each coordinate basis element.

For the function Hopf algebra on S₃ acting by degree projections on the
S₃-graded group algebra, the two smash multiplications agreed with the
group basis formula on all 46656 ordered basis pairs. The left and right
A-actions agreed with their group basis formulas on all 2592 inputs.
The projection that takes each double-smash basis vector to one sixth of
its group algebra factor preserved both actions and split the inclusion.
-/

namespace OMA.S_mo_38035

open TensorProduct
open scoped TensorProduct

universe u v w

variable {K : Type u} [Field K]

/-- The dual vector space with its convolution algebra structure. -/
abbrev HopfDual (K : Type u) (H : Type v) [Field K] [AddCommGroup H] [Module K H] :=
  WithConv (Module.Dual K H)

/-- The linear map interchanging the middle inputs of a smash product multiplication. -/
def smashTwist {D B : Type*} [AddCommGroup D] [Module K D]
    [AddCommGroup B] [Module K B] (coproduct : D →ₗ[K] D ⊗[K] D)
    (action : D →ₗ[K] B →ₗ[K] B) : D ⊗[K] B →ₗ[K] B ⊗[K] D :=
  TensorProduct.map (TensorProduct.lift action) LinearMap.id ∘ₗ
    (TensorProduct.rightComm K D D B).toLinearMap ∘ₗ
    coproduct.rTensor B

/-- Multiply in a twisted tensor product by first interchanging the middle factors. -/
def smashMul {B D : Type*} [AddCommGroup B] [Module K B]
    [AddCommGroup D] [Module K D] (mulB : B ⊗[K] B →ₗ[K] B)
    (mulD : D ⊗[K] D →ₗ[K] D) (twist : D ⊗[K] B →ₗ[K] B ⊗[K] D) :
    (B ⊗[K] D) ⊗[K] (B ⊗[K] D) →ₗ[K] B ⊗[K] D :=
  let middle := (TensorProduct.assoc K B D D).toLinearMap ∘ₗ
    twist.rTensor D ∘ₗ (TensorProduct.assoc K D B D).symm.toLinearMap
  TensorProduct.map mulB mulD ∘ₗ
    (TensorProduct.assoc K B B (D ⊗[K] D)).symm.toLinearMap ∘ₗ
    middle.lTensor B ∘ₗ (TensorProduct.assoc K B D (B ⊗[K] D)).toLinearMap

variable (K) (H : Type v) [Ring H] [HopfAlgebra K H]
variable (A : Type w) [Ring A] [Algebra K A]

/-- A left H-action on A with the Hopf module algebra compatibility laws. -/
structure HopfModuleAlgebra where
  action : H →ₐ[K] Module.End K A
  act_one : ∀ h : H, action h 1 = algebraMap K A (Coalgebra.counit h)
  act_mul : ∀ (h : H) (a b : A),
    action h (a * b) = LinearMap.mul' K A
      (TensorProduct.map (LinearMap.applyₗ (R := K) a ∘ₗ action.toLinearMap)
        (LinearMap.applyₗ (R := K) b ∘ₗ action.toLinearMap) (Coalgebra.comul h))

/-- The coproduct dual to multiplication on H. -/
noncomputable def dualComul [FiniteDimensional K H] :
    HopfDual K H →ₗ[K] HopfDual K H ⊗[K] HopfDual K H :=
  let unwrap := WithConv.linearEquiv K (Module.Dual K H)
  TensorProduct.map unwrap.symm.toLinearMap unwrap.symm.toLinearMap ∘ₗ
    (TensorProduct.dualDistribEquiv K H H).symm.toLinearMap ∘ₗ
    (LinearMap.mul' K H).dualMap ∘ₗ unwrap.toLinearMap

/-- The left dual action induced by the right H-coaction on A # H. -/
def dualAction : HopfDual K H →ₗ[K] (A ⊗[K] H) →ₗ[K] A ⊗[K] H :=
  let coact := (TensorProduct.assoc K A H H).symm.toLinearMap ∘ₗ
    (Coalgebra.comul (R := K) (A := H)).lTensor A
  let contract := LinearMap.lTensorHom (R := K) (A ⊗[K] H) ∘ₗ
    (WithConv.linearEquiv K (Module.Dual K H)).toLinearMap
  (contract.compl₂ coact).compr₂ₛₗ (TensorProduct.rid K (A ⊗[K] H)).toLinearMap

/-- The vector space of the left-associated double smash product. -/
abbrev DoubleSmash := (A ⊗[K] H) ⊗[K] HopfDual K H

/-- The multiplication on (A # H) # H*. -/
noncomputable def doubleSmashMul [FiniteDimensional K H] (ρ : HopfModuleAlgebra K H A) :
    DoubleSmash K H A ⊗[K] DoubleSmash K H A →ₗ[K] DoubleSmash K H A :=
  let firstMul := smashMul (LinearMap.mul' K A) (LinearMap.mul' K H)
    (smashTwist Coalgebra.comul (ρ.action.toLinearMap : H →ₗ[K] A →ₗ[K] A))
  smashMul firstMul (LinearMap.mul' K (HopfDual K H))
    (smashTwist (dualComul K H) (dualAction K H A))

/-- The canonical inclusion used to act by A on both sides. -/
noncomputable def includeA : A →ₗ[K] DoubleSmash K H A :=
  (TensorProduct.mk K (A ⊗[K] H) (HopfDual K H)).flip 1 ∘ₗ
    (TensorProduct.mk K A H).flip 1

theorem main :
    ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (H : Type v) [Ring H] [HopfAlgebra K H] [FiniteDimensional K H]
    [IsSemisimpleRing H] [IsSemisimpleRing (HopfDual K H)]
    (A : Type w) [Ring A] [Algebra K A] [FiniteDimensional K A]
    (ρ : HopfModuleAlgebra K H A),
    let m := doubleSmashMul K H A ρ
    let j := includeA K H A
    ∃ (i : A →ₗ[K] DoubleSmash K H A) (p : DoubleSmash K H A →ₗ[K] A),
      p.comp i = LinearMap.id ∧
      (∀ a b : A, i (a * b) = m (j a ⊗ₜ[K] i b) ∧
        i (b * a) = m (i b ⊗ₜ[K] j a)) ∧
      (∀ (a : A) (x : DoubleSmash K H A), p (m (j a ⊗ₜ[K] x)) = a * p x ∧
        p (m (x ⊗ₜ[K] j a)) = p x * a) := by
  sorry

end OMA.S_mo_38035

