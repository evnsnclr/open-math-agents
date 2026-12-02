import OMAStatements.S_mo_38035

/-
Crux. For every field K and every ring H with a Hopf K-algebra structure
whose convolution dual is semisimple, there is a K-linear λ : H → K such
that λ(1) = 1 and for every h : H,
(id ⊗ λ)(Δ(h)), contracted by H ⊗ K ≃ H, equals λ(h) • 1.
-/

open TensorProduct
open scoped TensorProduct
open OMA.S_mo_38035

namespace OMA

universe u v w
variable {K : Type u} [Field K]
variable {H : Type v} [Ring H] [HopfAlgebra K H]
variable {A : Type w} [Ring A] [Algebra K A]

private def evalUnit : HopfDual K H →ₗ[K] K :=
  LinearMap.applyₗ (R := K) (1 : H) ∘ₗ (WithConv.linearEquiv K (Module.Dual K H)).toLinearMap

private theorem evalUnit_one : evalUnit (1 : HopfDual K H) = 1 := by
  change (1 : HopfDual K H) (1 : H) = 1
  simp

private theorem comul_unit :
    Coalgebra.comul (R := K) (1 : H) = (1 : H) ⊗ₜ[K] (1 : H) :=
  (Bialgebra.comulAlgHom K H).map_one

private def evalUnitHom : HopfDual K H →+* K where
  toFun := evalUnit
  map_zero' := map_zero _
  map_add' := map_add _
  map_one' := evalUnit_one
  map_mul' f g := by
    change (f * g) (1 : H) = f (1 : H) * g (1 : H)
    rw [LinearMap.convMul_apply, comul_unit, TensorProduct.map_tmul]
    rfl

private theorem normalizedConvIntegral [IsSemisimpleRing (HopfDual K H)] :
    ∃ l : HopfDual K H, evalUnit l = 1 ∧
      ∀ g : HopfDual K H, g * l = evalUnit g • l := by
  let ε : HopfDual K H →+* K := evalUnitHom
  -- The complementary idempotent is annihilated on the left by the kernel.
  obtain ⟨e, he, hk⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (RingHom.ker ε)
  have heker : e ∈ RingHom.ker ε := hk ▸ Ideal.mem_span_singleton_self e
  have hezero : evalUnit e = 0 := show ε e = 0 from RingHom.mem_ker.mp heker
  refine ⟨1 - e, by rw [map_sub, evalUnit_one, hezero, sub_zero], ?_⟩
  intro g
  have hgker : g - evalUnit g • (1 : HopfDual K H) ∈ RingHom.ker ε := by
    apply RingHom.mem_ker.mpr
    change evalUnit (g - evalUnit g • (1 : HopfDual K H)) = 0
    rw [map_sub, map_smul, evalUnit_one, smul_eq_mul, mul_one, sub_self]
  rw [hk, Ideal.mem_span_singleton'] at hgker
  obtain ⟨a, ha⟩ := hgker
  have hkill : (g - evalUnit g • (1 : HopfDual K H)) * (1 - e) = 0 := by
    rw [← ha, mul_assoc, mul_sub, mul_one, he.eq, sub_self, mul_zero]
  rw [sub_mul, smul_mul_assoc, one_mul, sub_eq_zero] at hkill
  exact hkill

private theorem normalizedIntegral [IsSemisimpleRing (HopfDual K H)] :
    ∃ l : H →ₗ[K] K, l 1 = 1 ∧
      ∀ h : H, TensorProduct.rid K H (l.lTensor H (Coalgebra.comul h)) = l h • (1 : H) := by
  obtain ⟨l, hl, hmul⟩ := normalizedConvIntegral (K := K) (H := H)
  refine ⟨l.ofConv, hl, ?_⟩
  intro h
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [map_sub, map_smul]
  apply sub_eq_zero.mpr
  have hpair : f ∘ₗ (TensorProduct.rid K H).toLinearMap ∘ₗ l.ofConv.lTensor H =
      LinearMap.mul' K K ∘ₗ TensorProduct.map f l.ofConv := by
    apply TensorProduct.ext'
    intro x y
    simp [mul_comm]
  have he := congrArg (fun g : HopfDual K H => g.ofConv h) (hmul (WithConv.toConv f))
  change (WithConv.toConv f * l).ofConv h = f (1 : H) • l.ofConv h at he
  change (f ∘ₗ (TensorProduct.rid K H).toLinearMap ∘ₗ l.ofConv.lTensor H)
    (Coalgebra.comul h) = l.ofConv h • f 1
  rw [hpair]
  simpa only [LinearMap.comp_apply, LinearMap.convMul_apply, WithConv.ofConv_toConv,
    smul_eq_mul, mul_comm] using he

section PureTensors

variable {B D : Type*} [AddCommGroup B] [AddCommGroup D] [Module K B] [Module K D]

private theorem twist_tmul (Δ : D →ₗ[K] D ⊗[K] D) (act : D →ₗ[K] B →ₗ[K] B)
    (d : D) (b : B) :
    smashTwist Δ act (d ⊗ₜ[K] b) =
      TensorProduct.map (LinearMap.applyₗ (R := K) b ∘ₗ act) LinearMap.id (Δ d) := by
  simp only [smashTwist, LinearMap.comp_apply, LinearMap.rTensor_tmul]
  induction Δ d using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]

private theorem smash_tmul (μ : B ⊗[K] B →ₗ[K] B) (ν : D ⊗[K] D →ₗ[K] D)
    (τ : D ⊗[K] B →ₗ[K] B ⊗[K] D) (a b : B) (h k : D) :
    smashMul μ ν τ ((a ⊗ₜ[K] h) ⊗ₜ[K] (b ⊗ₜ[K] k)) =
      TensorProduct.map (μ ∘ₗ TensorProduct.mk K B B a)
        (ν ∘ₗ (TensorProduct.mk K D D).flip k) (τ (h ⊗ₜ[K] b)) := by
  simp only [smashMul, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul,
    TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  induction τ (h ⊗ₜ[K] b) using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add x y hx hy => simp [hx, hy, tmul_add, add_tmul]

end PureTensors

private noncomputable def dualPair [FiniteDimensional K H] :
    (HopfDual K H ⊗[K] HopfDual K H) ≃ₗ[K] Module.Dual K (H ⊗[K] H) :=
  let e := WithConv.linearEquiv K (Module.Dual K H)
  (TensorProduct.congr e e).trans (TensorProduct.dualDistribEquiv K H H)

private theorem dualPair_tmul [FiniteDimensional K H] (f g : HopfDual K H) (x y : H) :
    dualPair (f ⊗ₜ[K] g) (x ⊗ₜ[K] y) = f.ofConv x * g.ofConv y := rfl

private theorem dualPair_comul [FiniteDimensional K H] (f : HopfDual K H) (x y : H) :
    dualPair (dualComul K H f) (x ⊗ₜ[K] y) = f.ofConv (x * y) := by
  change dualPair (dualPair.symm ((LinearMap.mul' K H).dualMap f.ofConv))
    (x ⊗ₜ[K] y) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem dualComul_unit [FiniteDimensional K H] :
    dualComul K H 1 = (1 : HopfDual K H) ⊗ₜ[K] (1 : HopfDual K H) := by
  apply dualPair.injective
  apply TensorProduct.ext'
  intro x y
  rw [dualPair_comul, dualPair_tmul]
  change Coalgebra.counit (R := K) (x * y) = Coalgebra.counit x * Coalgebra.counit y
  exact (Bialgebra.counitAlgHom K H).map_mul x y

private theorem dualComul_evalUnit [FiniteDimensional K H] (f : HopfDual K H) :
    evalUnit.rTensor (HopfDual K H) (dualComul K H f) = (1 : K) ⊗ₜ[K] f := by
  apply (TensorProduct.lid K (HopfDual K H)).injective
  rw [TensorProduct.lid_tmul, one_smul]
  apply WithConv.ext
  apply LinearMap.ext
  intro h
  have hpair (t : HopfDual K H ⊗[K] HopfDual K H) :
      (TensorProduct.lid K (HopfDual K H) (evalUnit.rTensor (HopfDual K H) t)).ofConv h =
        dualPair t ((1 : H) ⊗ₜ[K] h) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => rw [dualPair_tmul]; rfl
    | add x y hx hy => simp [hx, hy]
  rw [hpair, dualPair_comul, one_mul]

private theorem dualAction_tmul (f : HopfDual K H) (a : A) (h : H) :
    dualAction K H A f (a ⊗ₜ[K] h) =
      a ⊗ₜ[K] TensorProduct.rid K H (f.ofConv.lTensor H (Coalgebra.comul h)) := by
  change TensorProduct.rid K (A ⊗[K] H)
    (f.ofConv.lTensor (A ⊗[K] H) ((TensorProduct.assoc K A H H).symm
      ((Coalgebra.comul (R := K) (A := H)).lTensor A (a ⊗ₜ[K] h)))) = _
  rw [LinearMap.lTensor_tmul]
  induction Coalgebra.comul (R := K) h using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [TensorProduct.tmul_smul]
  | add x y hx hy => simp [tmul_add, hx, hy]

private theorem dualAction_unit (x : A ⊗[K] H) : dualAction K H A 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
    rw [dualAction_tmul]
    change a ⊗ₜ[K] TensorProduct.rid K H
      ((Coalgebra.counit (R := K) (A := H)).lTensor H (Coalgebra.comul h)) = _
    rw [Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]
  | add x y hx hy => simp [hx, hy]

private theorem dualAction_on_unit (f : HopfDual K H) (a : A) :
    dualAction K H A f (a ⊗ₜ[K] (1 : H)) = evalUnit f • (a ⊗ₜ[K] (1 : H)) := by
  rw [dualAction_tmul, comul_unit, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, tmul_smul]
  rfl

private def firstMul (ρ : HopfModuleAlgebra K H A) :
    (A ⊗[K] H) ⊗[K] (A ⊗[K] H) →ₗ[K] A ⊗[K] H :=
  smashMul (LinearMap.mul' K A) (LinearMap.mul' K H)
    (smashTwist Coalgebra.comul ρ.action.toLinearMap)

private theorem firstMul_left (ρ : HopfModuleAlgebra K H A) (a b : A) (h : H) :
    firstMul ρ ((a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (b ⊗ₜ[K] h)) = (a * b) ⊗ₜ[K] h := by
  unfold firstMul
  rw [smash_tmul, twist_tmul, comul_unit]
  simp

private theorem firstMul_right (ρ : HopfModuleAlgebra K H A) (b a : A) (h : H) :
    firstMul ρ ((b ⊗ₜ[K] h) ⊗ₜ[K] (a ⊗ₜ[K] (1 : H))) =
      TensorProduct.map
        (LinearMap.mul K A b ∘ₗ LinearMap.applyₗ (R := K) a ∘ₗ ρ.action.toLinearMap)
        LinearMap.id (Coalgebra.comul h) := by
  unfold firstMul
  have hright : LinearMap.mul' K H ∘ₗ (TensorProduct.mk K H H).flip 1 = LinearMap.id :=
    LinearMap.ext fun x => mul_one x
  rw [smash_tmul, twist_tmul, hright, ← LinearMap.comp_apply, ← TensorProduct.map_comp,
    LinearMap.id_comp]
  rfl

private theorem doubleMul_left [FiniteDimensional K H] (ρ : HopfModuleAlgebra K H A)
    (a : A) (x : A ⊗[K] H) (f : HopfDual K H) :
    doubleSmashMul K H A ρ (includeA K H A a ⊗ₜ[K] (x ⊗ₜ[K] f)) =
      firstMul ρ ((a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] x) ⊗ₜ[K] f := by
  change smashMul (firstMul ρ) (LinearMap.mul' K (HopfDual K H))
    (smashTwist (dualComul K H) (dualAction K H A))
    (((a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : HopfDual K H)) ⊗ₜ[K] (x ⊗ₜ[K] f)) = _
  rw [smash_tmul, twist_tmul, dualComul_unit]
  simp [dualAction_unit]

private theorem dualTwist_on_unit [FiniteDimensional K H] (a : A) (f : HopfDual K H) :
    smashTwist (dualComul K H) (dualAction K H A) (f ⊗ₜ[K] (a ⊗ₜ[K] (1 : H))) =
      (a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] f := by
  let x : A ⊗[K] H := a ⊗ₜ[K] (1 : H)
  have hact : LinearMap.applyₗ (R := K) x ∘ₗ dualAction K H A =
      LinearMap.toSpanSingleton K (A ⊗[K] H) x ∘ₗ evalUnit :=
    LinearMap.ext fun g => dualAction_on_unit g a
  rw [twist_tmul, hact]
  change TensorProduct.map (LinearMap.toSpanSingleton K (A ⊗[K] H) x ∘ₗ evalUnit)
    (LinearMap.id ∘ₗ LinearMap.id) (dualComul K H f) = _
  rw [TensorProduct.map_comp, LinearMap.comp_apply]
  change TensorProduct.map (LinearMap.toSpanSingleton K (A ⊗[K] H) x) LinearMap.id
    (evalUnit.rTensor (HopfDual K H) (dualComul K H f)) = _
  rw [dualComul_evalUnit]
  simp [x]

private theorem doubleMul_right [FiniteDimensional K H] (ρ : HopfModuleAlgebra K H A)
    (a : A) (x : A ⊗[K] H) (f : HopfDual K H) :
    doubleSmashMul K H A ρ ((x ⊗ₜ[K] f) ⊗ₜ[K] includeA K H A a) =
      firstMul ρ (x ⊗ₜ[K] (a ⊗ₜ[K] (1 : H))) ⊗ₜ[K] f := by
  change smashMul (firstMul ρ) (LinearMap.mul' K (HopfDual K H))
    (smashTwist (dualComul K H) (dualAction K H A))
    ((x ⊗ₜ[K] f) ⊗ₜ[K] ((a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : HopfDual K H))) = _
  rw [smash_tmul, dualTwist_on_unit]
  simp

private def applyLast {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (l : N →ₗ[K] K) : M ⊗[K] N →ₗ[K] M :=
  (TensorProduct.rid K M).toLinearMap ∘ₗ l.lTensor M

private theorem applyLast_tmul {M N : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (l : N →ₗ[K] K) (x : M) (y : N) :
    applyLast l (x ⊗ₜ[K] y) = l y • x := rfl

private theorem applyLast_map {M N P : Type*} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    (l : N →ₗ[K] K) (f : M →ₗ[K] P) (t : M ⊗[K] N) :
    applyLast l (TensorProduct.map f LinearMap.id t) = f (applyLast l t) := by
  have h : applyLast l ∘ₗ TensorProduct.map f LinearMap.id = f ∘ₗ applyLast l := by
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
      applyLast_tmul, map_smul]
  exact LinearMap.congr_fun h t

private def retract (l : H →ₗ[K] K) : DoubleSmash K H A →ₗ[K] A :=
  applyLast l ∘ₗ applyLast evalUnit

private theorem retract_tmul (l : H →ₗ[K] K) (x : A ⊗[K] H) (f : HopfDual K H) :
    retract l (x ⊗ₜ[K] f) = evalUnit f • applyLast l x := by
  simp only [retract, LinearMap.comp_apply, applyLast_tmul, map_smul]

private theorem include_mul [FiniteDimensional K H] (ρ : HopfModuleAlgebra K H A) (a b : A) :
    includeA K H A (a * b) =
      doubleSmashMul K H A ρ (includeA K H A a ⊗ₜ[K] includeA K H A b) := by
  change includeA K H A (a * b) = doubleSmashMul K H A ρ
    (includeA K H A a ⊗ₜ[K] ((b ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : HopfDual K H)))
  rw [doubleMul_left, firstMul_left]
  rfl

private theorem retract_left [FiniteDimensional K H] (ρ : HopfModuleAlgebra K H A)
    (l : H →ₗ[K] K) (a : A) (x : DoubleSmash K H A) :
    retract l (doubleSmashMul K H A ρ (includeA K H A a ⊗ₜ[K] x)) = a * retract l x := by
  let L : DoubleSmash K H A →ₗ[K] DoubleSmash K H A :=
    doubleSmashMul K H A ρ ∘ₗ (TensorProduct.mk K _ _) (includeA K H A a)
  have hL : retract l ∘ₗ L = LinearMap.mul K A a ∘ₗ retract l := by
    apply TensorProduct.ext_threefold
    intro b h f
    change retract l (doubleSmashMul K H A ρ
      (includeA K H A a ⊗ₜ[K] ((b ⊗ₜ[K] h) ⊗ₜ[K] f))) =
      a * retract l ((b ⊗ₜ[K] h) ⊗ₜ[K] f)
    rw [doubleMul_left, firstMul_left]
    simp only [retract_tmul, applyLast_tmul, mul_smul_comm]
  exact LinearMap.congr_fun hL x

private theorem retract_right [FiniteDimensional K H] (ρ : HopfModuleAlgebra K H A)
    (l : H →ₗ[K] K) (hl : ∀ h : H, applyLast l (Coalgebra.comul h) = l h • (1 : H))
    (a : A) (x : DoubleSmash K H A) :
    retract l (doubleSmashMul K H A ρ (x ⊗ₜ[K] includeA K H A a)) = retract l x * a := by
  let R : DoubleSmash K H A →ₗ[K] DoubleSmash K H A :=
    doubleSmashMul K H A ρ ∘ₗ (TensorProduct.mk K _ _).flip (includeA K H A a)
  have hR : retract l ∘ₗ R = (LinearMap.mul K A).flip a ∘ₗ retract l := by
    apply TensorProduct.ext_threefold
    intro b h f
    change retract l (doubleSmashMul K H A ρ
      (((b ⊗ₜ[K] h) ⊗ₜ[K] f) ⊗ₜ[K] includeA K H A a)) =
      retract l ((b ⊗ₜ[K] h) ⊗ₜ[K] f) * a
    rw [doubleMul_right, firstMul_right, retract_tmul, applyLast_map, hl]
    simp [retract_tmul, applyLast_tmul]
  exact LinearMap.congr_fun hR x

end OMA

open OMA in
theorem OMA.solution : type_of% @OMA.S_mo_38035.main := by
  intro K _ _ H _ _ _ _ _ A _ _ _ ρ
  dsimp only
  obtain ⟨l, hl, hcontract⟩ := normalizedIntegral (K := K) (H := H)
  refine ⟨includeA K H A, retract l, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro a
    change retract l ((a ⊗ₜ[K] (1 : H)) ⊗ₜ[K] (1 : HopfDual K H)) = a
    simp [retract_tmul, applyLast_tmul, hl, evalUnit_one]
  · intro a b
    exact ⟨include_mul ρ a b, include_mul ρ b a⟩
  · intro a x
    exact ⟨retract_left ρ l a x, retract_right ρ l hcontract a x⟩
