import OMAStatements.S_mo_260875

/-
Crux. For every i : Fin 5, let Sᵢ be the one-dimensional left module
on which the i-th vertex acts by the identity and all other basis paths
act by zero. There exists a right module U and right modules I₀, I₁, C
with I₀ and I₁ injective and short exact sequences
  0 → D(Sᵢ) → I₀ → C → 0,
  0 → C → I₁ → U → 0,
where D is the linear dual over the field of three elements. Either U is
injective, or there exist right modules T, V, C₁, C₂, J₀, J₁, J₂, with
all Jⱼ injective, short exact sequences
  0 → T → J₀ → C₁ → 0,
  0 → C₁ → J₁ → C₂ → 0,
  0 → C₂ → J₂ → V → 0,
and right-linear maps U → V → U whose composite is the identity of U.

The algebra and module certificates come from the counterexample at
https://mathoverflow.net/a/459771. The path basis and linear maps were
computed over the field of three elements.
-/

namespace QF3Counterexample

open CategoryTheory Module LinearMap
open scoped BigOperators

universe u

abbrev F := ULift.{u} (ZMod 3)

-- Indices 0 through 4 are the five vertex idempotents.
-- The next eighteen indices are the surviving nonconstant paths.
-- Index 23 denotes the zero path.
def row (i : Nat) : Nat := match i with
  | 0 => 986201416227518228283469753797566176
  | 1 => 986201416227507602958882729690389559
  | 2 => 986201416227215996828549604433431287
  | 3 => 986120280158827186624086540907831031
  | 4 => 984899380604758426542439428235452151
  | 5 => 986201416227518228283469754400956151
  | 6 => 986201416227518228283469754099556070
  | 7 => 986201416227517896242076427612839671
  | 8 => 986201416227518228283469479523638551
  | 9 => 986201416227515867100228105904315703
  | 10 => 986201413751638149496536422489087735
  | 11 => 986198880926317587357226023887036151
  | 12 => 986201416227480449351602399193314039
  | 13 => 986201416188832602052283183601737463
  | 14 => 986201416227518228283469754401251063
  | 15 => 986201416227518228283469754393157367
  | 16 => 986201416227518228283469754334437104
  | 17 => 986201416227518154496493459557048055
  | 18 => 986201416227518228281217954587696887
  | 19 => 986201416227518228283469720041807479
  | 20 => 986201416227518228247440957382483703
  | 21 => 986201416227518228283469754401480439
  | 22 => 986201416227518228283469754400497399
  | _ => 986201416227518228283469754401545975

def pmul (i j : Fin 24) : Fin 24 :=
  Fin.ofNat 24 (((row i.val) >>> (5 * j.val)) &&& 31)

def startVertex (i : Fin 23) : Fin 5 :=
  (#[0, 1, 2, 3, 4, 0, 1, 1, 2, 3, 3, 3, 4, 4, 1, 2, 3, 3, 3, 4, 4, 3, 4])[i.val]?.getD 0

def endVertex (i : Fin 23) : Fin 5 :=
  (#[0, 1, 2, 3, 4, 3, 0, 4, 1, 1, 3, 4, 2, 3, 3, 4, 0, 4, 3, 1, 3, 3, 4])[i.val]?.getD 0

def vert (i : Fin 5) : Fin 24 := i.castLE (by decide)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
lemma pmul_assoc (i j l : Fin 24) : pmul (pmul i j) l = pmul i (pmul j l) := by
  revert j l
  fin_cases i <;> decide +kernel

lemma pmul_zero_left (i : Fin 24) : pmul 23 i = 23 := by
  revert i
  decide +kernel

lemma pmul_zero_right (i : Fin 24) : pmul i 23 = 23 := by
  revert i
  decide +kernel

set_option maxHeartbeats 500000 in
lemma pmul_vert_left (i : Fin 5) (j : Fin 23) :
    pmul (vert i) j.castSucc = if i = startVertex j then j.castSucc else 23 := by
  revert j
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 500000 in
lemma pmul_vert_right (i : Fin 5) (j : Fin 23) :
    pmul j.castSucc (vert i) = if i = endVertex j then j.castSucc else 23 := by
  revert j
  fin_cases i <;> decide +kernel

def len (i : Fin 24) : Nat :=
  if i.val < 5 then 0 else if i.val < 14 then 1 else if i.val < 21 then 2 else 3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma pmul_increases (i j : Fin 24) :
    5 ≤ j.val → pmul i j ≠ 23 → len i < len (pmul i j) := by
  revert j
  fin_cases i <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
lemma pmul_vertex_result (i j : Fin 24) (v : Fin 5) :
    (pmul i j = vert v) ↔ i = vert v ∧ j = vert v := by
  revert j v
  fin_cases i <;> decide +kernel

noncomputable section

def A : Type u := Fin 23 → F.{u}

instance : AddCommGroup A.{u} := inferInstanceAs (AddCommGroup (Fin 23 → F.{u}))
instance : Module F.{u} A.{u} := inferInstanceAs (Module F.{u} (Fin 23 → F.{u}))
instance : Finite A.{u} := inferInstanceAs (Finite (Fin 23 → F.{u}))

def basis : Basis (Fin 23) F.{u} A.{u} := Pi.basisFun _ _

def atom (i : Fin 24) : A.{u} := Fin.lastCases 0 basis i

@[simp] lemma atom_last : atom 23 = (0 : A.{u}) := rfl

@[simp] lemma atom_cast (i : Fin 23) : atom i.castSucc = (basis i : A.{u}) := by
  simp [atom]

def mult : A.{u} →ₗ[F.{u}] A.{u} →ₗ[F.{u}] A.{u} :=
  basis.constr F.{u} (fun i => basis.constr F.{u} (fun j => atom (pmul i.castSucc j.castSucc)))

lemma mult_atom (i j : Fin 24) : mult (atom i) (atom j) = (atom (pmul i j) : A.{u}) := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [Fin.last, pmul_zero_left]
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Fin.last, pmul_zero_right]
  simp [mult]

def unit : A.{u} := ∑ i : Fin 5, atom (vert i)

lemma onBasis {V : Type*} [AddCommMonoid V] [Module F.{u} V]
    (f g : A.{u} →ₗ[F.{u}] V) (h : ∀ i : Fin 23, f (atom i.castSucc) = g (atom i.castSucc))
    (x : A.{u}) : f x = g x :=
  DFunLike.congr_fun (basis.ext (by simpa only [atom_cast] using h)) x

lemma mult_assoc (a b c : A.{u}) : mult (mult a b) c = mult a (mult b c) := by
  refine onBasis ((mult.flip c).comp (mult.flip b)) (mult.flip (mult b c)) (fun i => ?_) a
  refine onBasis ((mult.flip c).comp (mult (atom i.castSucc)))
    ((mult (atom i.castSucc)).comp (mult.flip c)) (fun j => ?_) b
  refine onBasis (mult (mult (atom i.castSucc) (atom j.castSucc)))
    ((mult (atom i.castSucc)).comp (mult (atom j.castSucc))) (fun l => ?_) c
  simp only [LinearMap.comp_apply, mult_atom, pmul_assoc]

lemma unit_mult (a : A.{u}) : mult unit a = a := by
  refine onBasis (mult unit) LinearMap.id (fun j => ?_) a
  simp only [unit, map_sum, LinearMap.sum_apply, mult_atom, pmul_vert_left, LinearMap.id_apply]
  simp [apply_ite atom]

lemma mult_unit (a : A.{u}) : mult a unit = a := by
  refine onBasis (mult.flip unit) LinearMap.id (fun j => ?_) a
  change mult (atom j.castSucc) unit = atom j.castSucc
  simp only [unit, map_sum, mult_atom, pmul_vert_right]
  simp [apply_ite atom]

instance : Ring A.{u} where
  __ := (inferInstance : AddCommGroup A.{u})
  mul a b := mult a b
  one := unit
  mul_assoc := mult_assoc
  one_mul := unit_mult
  mul_one := mult_unit
  left_distrib a b c := (mult a).map_add b c
  right_distrib a b c := DFunLike.congr_fun (mult.map_add a b) c
  mul_zero a := (mult a).map_zero
  zero_mul a := by change mult 0 a = 0; rw [map_zero]; rfl

instance : Algebra F.{u} A.{u} :=
  Algebra.ofModule (fun r x y => by change mult (r • x) y = r • mult x y; simp)
    (fun r x y => (mult x).map_smul r y)

instance : Module.Finite F.{u} A.{u} := Module.Finite.of_basis basis

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory Module LinearMap
open scoped BigOperators

universe u

noncomputable section

abbrev Space (n : ℕ) := Fin n → F.{u}

def vecBasis (n : ℕ) : Basis (Fin n) F.{u} (Space.{u} n) := Pi.basisFun _ _

def vec (n : ℕ) (i : Fin (n+1)) : Space.{u} n :=
  Fin.lastCases 0 (vecBasis n) i

@[simp] lemma vec_last (n : ℕ) : vec n (Fin.last n) = (0 : Space.{u} n) := by
  simp [vec]

@[simp] lemma vec_cast {n : ℕ} (i : Fin n) : vec n i.castSucc = (vecBasis n i : Space.{u} n) := by
  simp [vec]

lemma onVec {n : ℕ} {V : Type*} [AddCommMonoid V] [Module F.{u} V]
    (f g : Space.{u} n →ₗ[F.{u}] V)
    (h : ∀ i : Fin n, f (vec n i.castSucc) = g (vec n i.castSucc)) (x : Space.{u} n) :
    f x = g x :=
  DFunLike.congr_fun ((vecBasis n).ext (by simpa only [vec_cast] using h)) x

structure RepData (n : ℕ) where
  step : Fin 24 → Fin (n+1) → Fin (n+1)
  grade : Fin n → Fin 5
  step_last : ∀ i, step i (Fin.last n) = Fin.last n
  step_zero : ∀ j, step 23 j = Fin.last n
  step_mul : ∀ i j l, step (pmul i j) l = step i (step j l)
  step_vert : ∀ v j, step (vert v) (Fin.castSucc j) =
    if v = grade j then j.castSucc else Fin.last n

namespace RepData

variable {n m : ℕ} (p : RepData n)

def pathEnd (i : Fin 24) : Module.End F.{u} (Space.{u} n) :=
  (vecBasis n).constr F.{u} (fun j => vec n (p.step i j.castSucc))

lemma pathEnd_vec (i : Fin 24) (j : Fin (n+1)) :
    p.pathEnd i (vec n j) = (vec n (p.step i j) : Space.{u} n) := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [p.step_last]
  · simp [pathEnd]

lemma pathEnd_zero : p.pathEnd 23 = (0 : Module.End F.{u} (Space.{u} n)) := by
  apply (vecBasis n).ext
  intro j
  rw [← vec_cast j, pathEnd_vec, p.step_zero, vec_last, LinearMap.zero_apply]

def action : A.{u} →ₗ[F.{u}] Module.End F.{u} (Space.{u} n) :=
  basis.constr F.{u} (fun i => p.pathEnd i.castSucc)

lemma action_atom (i : Fin 24) : p.action (atom i) = (p.pathEnd i :
    Module.End F.{u} (Space.{u} n)) := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [Fin.last] using p.pathEnd_zero.symm
  · simp [action]

def hom : A.{u} →+* Module.End F.{u} (Space.{u} n) where
  toFun := p.action
  map_zero' := p.action.map_zero
  map_add' := p.action.map_add
  map_one' := by
    change p.action unit = _
    apply (vecBasis n).ext
    intro j
    rw [← vec_cast j]
    simp only [unit, map_sum, LinearMap.sum_apply, action_atom, pathEnd_vec, p.step_vert,
      Module.End.one_apply]
    simp [apply_ite (vec n)]
  map_mul' a b := by
    change p.action (mult a b) = (p.action a).comp (p.action b)
    refine onBasis (p.action.comp (mult.flip b)) ((LinearMap.llcomp F.{u} _ _ _).flip (p.action b) ∘ₗ p.action)
      (fun i => ?_) a
    refine onBasis (p.action.comp (mult (atom i.castSucc)))
      ((LinearMap.llcomp F.{u} _ _ _) (p.action (atom i.castSucc)) ∘ₗ p.action)
      (fun j => ?_) b
    apply (vecBasis n).ext
    intro l
    rw [← vec_cast l]
    simp only [LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.flip_apply, mult_atom,
      action_atom, pathEnd_vec, p.step_mul]

def obj : ModuleCat.{u} A.{u} :=
  letI := Module.compHom (Space.{u} n) p.hom
  ModuleCat.of A.{u} (Space.{u} n)

lemma smul_vec (i : Fin 24) (j : Fin (n+1)) :
    (atom i : A.{u}) • (show p.obj from vec n j) = (show p.obj from vec n (p.step i j)) := by
  change p.action (atom i) (vec n j) = _
  rw [action_atom, pathEnd_vec]

end RepData

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w u v

section Abelian
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

inductive Cosyzygy : ℕ → C → C → Prop
  | zero (X : C) : Cosyzygy 0 X X
  | succ {n : ℕ} {S : ShortComplex C} {Z : C}
      (h : S.ShortExact) (hI : Injective S.X₂) (tail : Cosyzygy n S.X₃ Z) :
      Cosyzygy (n + 1) S.X₁ Z

lemma shiftTarget {S : ShortComplex C} (h : S.ShortExact) (hI : Injective S.X₂)
    (M : C) (n : ℕ) :
    Subsingleton (Ext M S.X₁ (n + 2)) ↔ Subsingleton (Ext M S.X₃ (n + 1)) := by
  letI := hI
  constructor
  · intro hz
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨f, rfl⟩ := Ext.covariant_sequence_exact₃ M h e rfl (by subsingleton)
    rw [Ext.eq_zero_of_injective f, Ext.zero_comp]
  · intro hz
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨f, rfl⟩ := Ext.covariant_sequence_exact₁ M h e
      (by apply Ext.eq_zero_of_injective) (n₀ := n+1) rfl
    rw [Subsingleton.elim f 0, Ext.zero_comp]

lemma Cosyzygy.shift {k : ℕ} {X Y : C} (h : Cosyzygy k X Y) (M : C) (n : ℕ) :
    Subsingleton (Ext M X (n + 1 + k)) ↔ Subsingleton (Ext M Y (n + 1)) := by
  induction h with
  | zero => rfl
  | @succ k S Z h hi ht ih =>
    have he : n + 1 + (k + 1) = (n + k) + 2 := by omega
    have he' : n + k + 1 = n + 1 + k := by omega
    rw [he, shiftTarget h hi, he', ih]

lemma extTargetRetract {U V : C} (r : Retract U V) (M : C) (n : ℕ)
    (h : Subsingleton (Ext M V n)) : Subsingleton (Ext M U n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  have h₀ : e.comp (Ext.mk₀ r.i) (add_zero n) = 0 := Subsingleton.elim _ _
  have h₁ := congrArg (fun f => Ext.comp f (Ext.mk₀ r.r) (add_zero n)) h₀
  simpa only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, r.retract, Ext.comp_mk₀_id, Ext.zero_comp] using h₁

def DeloopsTwice (S : C) : Prop :=
  ∃ U : C, Cosyzygy 2 S U ∧
    (Injective U ∨ ∃ T V : C, Cosyzygy 3 T V ∧ Nonempty (Retract U V))

lemma DeloopsTwice.vanish {S M : C} (h : DeloopsTwice S) (n : ℕ)
    [HasProjectiveDimensionLT M (n + 4)] : Subsingleton (Ext M S (n + 3)) := by
  obtain ⟨U, shift, hU⟩ := h
  apply (shift.shift M n).mpr
  rcases hU with hI | ⟨T, V, shift', ⟨r⟩⟩
  · letI := hI
    exact subsingleton_of_forall_eq 0 Ext.eq_zero_of_injective
  · apply extTargetRetract r
    apply (shift'.shift M n).mp
    exact HasProjectiveDimensionLT.subsingleton M (n + 4) (n + 4) (by rfl) T

lemma extTargetMiddle {S : ShortComplex C} (hS : S.ShortExact) (X : C) (n : ℕ)
    (h₁ : Subsingleton (Ext X S.X₁ n)) (h₃ : Subsingleton (Ext X S.X₃ n)) :
    Subsingleton (Ext X S.X₂ n) := by
  apply subsingleton_of_forall_eq 0
  intro e
  obtain ⟨f, rfl⟩ := Ext.covariant_sequence_exact₂ X hS e (by subsingleton)
  rw [Subsingleton.elim f 0, Ext.zero_comp]

variable (F : C → Prop)
variable (presentation : ∀ X, F X → ∃ S : ShortComplex C,
    S.X₃ = X ∧ F S.X₁ ∧ Projective S.X₂ ∧ S.ShortExact)

include presentation in
lemma finiteTargetsDetect (n : ℕ) (M : C) (hM : F M)
    (hvan : ∀ Y, F Y → Subsingleton (Ext M Y (n + 1))) :
    HasProjectiveDimensionLT M (n + 1) := by
  induction n generalizing M with
  | zero =>
    obtain ⟨S, rfl, hK, hP, hS⟩ := presentation M hM
    letI := hvan S.X₁ hK
    have hzero : (hS.extClass : Ext S.X₃ S.X₁ 1) = 0 := Subsingleton.elim _ _
    obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃))
      (n₁ := 1) rfl (by rw [hzero, Ext.comp_zero])
    obtain ⟨f, rfl⟩ := Ext.homEquiv₀.symm.surjective e
    apply projective_iff_hasProjectiveDimensionLT_one.mp
    apply Retract.projective (Y := S.X₂)
    exact ⟨f, S.g, Ext.homEquiv₀.symm.injective (by simpa using he)⟩
  | succ n ih =>
    obtain ⟨S, rfl, hK, hP, hS⟩ := presentation M hM
    letI := hP
    apply (hS.hasProjectiveDimensionLT_X₃_iff n hP).mpr
    apply ih _ hK
    intro Y hY
    letI := hvan Y hY
    apply subsingleton_of_forall_eq 0
    intro e
    obtain ⟨f, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y e
      (n₁ := n + 1 + 1) (by omega) (by subsingleton)
    rw [Ext.eq_zero_of_projective f, Ext.comp_zero]

variable {ι : Type*} (simple : ι → C) (size : C → ℕ)

include presentation in
lemma boundOfDelooping (hsimple : ∀ i, DeloopsTwice (simple i))
    (composition : ∀ X, F X → IsZero X ∨ ∃ (i : ι) (S : ShortComplex C),
      S.X₁ = simple i ∧ S.X₂ = X ∧ F S.X₃ ∧ size S.X₃ < size X ∧ S.ShortExact)
    (M : C) (hM : F M) (k : ℕ) (hpd : HasProjectiveDimensionLT M (k + 3)) :
    HasProjectiveDimensionLT M 3 := by
  induction k with
  | zero => exact hpd
  | succ k ih =>
    apply ih
    apply finiteTargetsDetect F presentation (k + 2) M hM
    intro Y hY
    letI : HasProjectiveDimensionLT M (k + 4) := hpd
    have allSimple (i : ι) : Subsingleton (Ext M (simple i) (k + 3)) :=
      (hsimple i).vanish k
    generalize hm : size Y = m
    induction m using Nat.strong_induction_on generalizing Y with
    | h m ih =>
      rcases composition Y hY with hzero | ⟨i, S, hs, rfl, hf, hl, he⟩
      · apply subsingleton_of_forall_eq 0
        intro e
        rw [← e.comp_mk₀_id, hzero.eq_of_tgt (𝟙 Y) 0, Ext.mk₀_zero, Ext.comp_zero]
      · exact extTargetMiddle he M (k + 3) (by rw [hs]; exact allSimple i)
          (ih _ (hm ▸ hl) _ hf rfl)

end Abelian

section Finite
variable {R : Type u} [Ring R] [Finite R]

lemma finitePresentation (M : ModuleCat.{u} R) (hM : Finite M) :
    ∃ S : ShortComplex (ModuleCat.{u} R),
      S.X₃ = M ∧ Finite S.X₁ ∧ Projective S.X₂ ∧ S.ShortExact := by
  letI := hM
  refine ⟨M.projectiveShortComplex, rfl, ?_, ?_, M.shortExact_projectiveShortComplex⟩
  · letI : Finite (Shrink.{u} R) := Finite.of_injective _ (equivShrink R).symm.injective
    letI : Finite (M →₀ Shrink.{u} R) :=
      Finite.of_injective (fun f : M →₀ Shrink.{u} R => (f : M → Shrink.{u} R))
        DFunLike.coe_injective
    exact Finite.of_injective Subtype.val Subtype.val_injective
  · rw [← IsProjective.iff_projective]
    infer_instance

lemma finiteCarrier (M : ModuleCat.{u} R) [Module.Finite R M] : Finite M := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let f := Finsupp.linearCombination R (fun i : (↑s : Set M) => (i : M))
  letI : Finite ((↑s : Set M) →₀ R) :=
    Finite.of_injective (fun g : (↑s : Set M) →₀ R => (g : (↑s : Set M) → R))
      DFunLike.coe_injective
  refine Finite.of_surjective f ?_
  rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination, Subtype.range_coe]
  exact hs

end Finite


end QF3Counterexample



namespace QF3Counterexample

open CategoryTheory Module LinearMap

universe u

noncomputable section

def parsedStep (n : ℕ) (rows : Array ℕ) (i : Fin 24) (j : Fin (n + 1)) : Fin (n + 1) :=
  let width := Nat.log2 n + 1
  Fin.ofNat (n + 1) (((rows[i.val]?.getD 0) >>> (width * j.val)) &&& ((1 <<< width) - 1))

def parsedGrade (n : ℕ) (grades : Array ℕ) (j : Fin n) : Fin 5 :=
  Fin.ofNat 5 (grades[j.val]?.getD 0)

def checkedRep {n : ℕ} (rows grades : Array ℕ)
    (hl : ∀ i, parsedStep n rows i (Fin.last n) = Fin.last n)
    (hz : ∀ j, parsedStep n rows 23 j = Fin.last n)
    (hm : ∀ i j l, parsedStep n rows (pmul i j) l = parsedStep n rows i (parsedStep n rows j l))
    (hv : ∀ v j, parsedStep n rows (vert v) (Fin.castSucc j) =
      if v = parsedGrade n grades j then j.castSucc else Fin.last n) : RepData n :=
  ⟨parsedStep n rows, parsedGrade n grades, hl, hz, hm, hv⟩

abbrev Mat (n m : ℕ) := Fin n → Fin m → ZMod 3

def parsedMat {n m : ℕ} (rows : Array ℕ) : Mat n m :=
  fun i j => (((rows[i.val]?.getD 0) >>> (2 * j.val)) &&& 3 : ℕ)

def rawSum : (n : ℕ) → (Fin n → ZMod 3) → ZMod 3
  | 0, _ => 0
  | n + 1, f => rawSum n (fun i => f i.castSucc) + f (Fin.last n)

lemma rawSum_eq : ∀ (n : ℕ) (f : Fin n → ZMod 3), rawSum n f = ∑ i, f i
  | 0, f => by simp [rawSum]
  | n + 1, f => by rw [rawSum, rawSum_eq, Fin.sum_univ_castSucc]

def rawApply {n m : ℕ} (c : Mat n m) (x : Fin n → ZMod 3) (j : Fin m) : ZMod 3 :=
  rawSum n (fun i => x i * c i j)

def rawVec (n : ℕ) (i : Fin (n + 1)) (j : Fin n) : ZMod 3 :=
  if i = j.castSucc then 1 else 0

lemma vec_down {n : ℕ} (i : Fin (n + 1)) (j : Fin n) :
    (vec n i j : F.{u}).down = rawVec n i j := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [rawVec, (Fin.castSucc_ne_last j).symm]
  · simp [rawVec, vecBasis, Pi.basisFun_apply, Pi.single_apply, eq_comm, ← apply_ite]
    split <;> rfl

def lifted {n m : ℕ} (c : Mat n m) : Space.{u} n →ₗ[F.{u}] Space.{u} m :=
  (vecBasis n).constr F.{u} (fun i j => ULift.up (c i j))

lemma lifted_down {n m : ℕ} (c : Mat n m) (x : Space.{u} n) (j : Fin m) :
    (lifted c x j).down = rawApply c (fun i => (x i).down) j := by
  classical
  change (lifted c x j).down = _
  rw [lifted, Basis.constr_apply_fintype]
  simp only [vecBasis, Pi.basisFun_equivFun, LinearEquiv.refl_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ i, x i * ULift.up (c i j)).down =
    ULift.ringEquiv (∑ i, x i * ULift.up (c i j)) by rfl, map_sum]
  rw [rawApply, rawSum_eq]
  rfl

lemma lifted_vec_down {n m : ℕ} (f : Mat n m) (i : Fin n) (j : Fin m) :
    (lifted f (vec n i.castSucc) j : F.{u}).down = f i j := by
  rw [vec_cast, lifted, Basis.constr_basis]

def pathMat {n : ℕ} (p : RepData n) (a : Fin 24) : Mat n n :=
  fun i => rawVec n (p.step a i.castSucc)

lemma pathEnd_eq {n : ℕ} (p : RepData n) (a : Fin 24) :
    p.pathEnd a = (lifted (pathMat p a) : Module.End F.{u} (Space.{u} n)) := by
  apply (vecBasis n).ext
  intro i
  rw [← vec_cast i, p.pathEnd_vec, vec_cast, lifted, Basis.constr_basis]
  funext j
  exact ULift.ext _ _ (vec_down _ _)

def Equivariant {n m : ℕ} (p : RepData n) (q : RepData m) (c : Mat n m) : Prop :=
  ∀ (a : Fin 24) (i : Fin n) (j : Fin m),
    rawApply c (rawVec n (p.step a i.castSucc)) j = rawApply (pathMat q a) (c i) j

instance {n m : ℕ} (p : RepData n) (q : RepData m) (c : Mat n m) :
    Decidable (Equivariant p q c) :=
  inferInstanceAs (Decidable (∀ (a : Fin 24) (i : Fin n) (j : Fin m), _ = _))

set_option maxHeartbeats 1000000 in
def certifiedMap {n m : ℕ} {p : RepData n} {q : RepData m} (c : Mat n m)
    (hc : Equivariant p q c) : p.obj.{u} ⟶ q.obj.{u} :=
  ModuleCat.ofHom (X := p.obj) (Y := q.obj)
    { toFun := lifted c
      map_add' := (lifted c).map_add
      map_smul' := by
        intro a x
        change lifted c (p.action a x) = q.action a (lifted c x)
        refine onBasis (((lifted c).comp ((LinearMap.applyₗ (R := F.{u}) (show Space.{u} n from x)).comp p.action)))
          ((LinearMap.applyₗ (R := F.{u}) (lifted c (show Space.{u} n from x))).comp q.action) (fun i => ?_) a
        change lifted c (p.action (atom i.castSucc) x) = q.action (atom i.castSucc) (lifted c x)
        rw [p.action_atom, q.action_atom]
        refine onVec ((lifted c).comp (p.pathEnd i.castSucc)) ((q.pathEnd i.castSucc).comp (lifted c))
          (fun l => ?_) x
        funext j
        apply ULift.ext
        simp only [LinearMap.comp_apply, p.pathEnd_vec, pathEnd_eq q]
        rw [lifted_down c, lifted_down (pathMat q i.castSucc)]
        simpa only [vec_down, lifted_vec_down] using hc i.castSucc l j }

end
end QF3Counterexample


namespace QF3Counterexample

open CategoryTheory Module LinearMap

universe u

noncomputable section

lemma onMatrix {n m : ℕ} (L R : Space.{u} n →ₗ[F.{u}] Space.{u} m)
    (h : ∀ i : Fin n, ∀ j : Fin m, (L (vec n i.castSucc) j).down = (R (vec n i.castSucc) j).down) :
    L = R := by
  apply (vecBasis n).ext
  intro i
  rw [← vec_cast i]
  funext j
  exact ULift.ext _ _ (h i j)

lemma lifted_leftInverse {n m : ℕ} (f : Mat n m) (F₀ : Mat m n)
    (hf : ∀ (i j : Fin n), rawApply F₀ (f i) j = rawVec n i.castSucc j) :
    Function.LeftInverse (lifted F₀ : Space.{u} m →ₗ[F.{u}] Space.{u} n) (lifted f) := by
  have e : (lifted F₀).comp (lifted f) = (LinearMap.id : Module.End F.{u} (Space.{u} n)) := by
    apply onMatrix
    intro i j
    simpa only [LinearMap.comp_apply, lifted_down F₀, lifted_vec_down, LinearMap.id_apply, vec_down]
      using hf i j
  intro x
  exact DFunLike.congr_fun e x

lemma lifted_comp_zero {n m l : ℕ} (f : Mat n m) (g : Mat m l)
    (h : ∀ (i : Fin n) (j : Fin l), rawApply g (f i) j = 0) :
    (lifted g).comp (lifted f) = (0 : Space.{u} n →ₗ[F.{u}] Space.{u} l) := by
  apply onMatrix
  intro i j
  simp only [LinearMap.comp_apply, lifted_down g, lifted_vec_down, LinearMap.zero_apply,
    Pi.zero_apply]
  exact h i j

lemma lifted_split {n m l : ℕ} (f : Mat n m) (g : Mat m l) (F₀ : Mat m n) (G₀ : Mat l m)
    (h : ∀ (i j : Fin m), rawApply f (F₀ i) j + rawApply G₀ (g i) j = rawVec m i.castSucc j) :
    (lifted f).comp (lifted F₀) + (lifted G₀).comp (lifted g) =
      (LinearMap.id : Module.End F.{u} (Space.{u} m)) := by
  apply onMatrix
  intro i j
  simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
  change (lifted f (lifted F₀ (vec m i.castSucc)) j).down +
    (lifted G₀ (lifted g (vec m i.castSucc)) j).down = _
  rw [lifted_down f, lifted_down G₀, vec_down]
  simpa only [lifted_vec_down] using h i j

structure ExactCertificate {n m l : ℕ} (p : RepData n) (q : RepData m) (r : RepData l)
    (f : Mat n m) (g : Mat m l) (F₀ : Mat m n) (G₀ : Mat l m) : Prop where
  f_linear : Equivariant p q f
  g_linear : Equivariant q r g
  g_f : ∀ (i : Fin n) (j : Fin l), rawApply g (f i) j = 0
  F_f : ∀ (i j : Fin n), rawApply F₀ (f i) j = rawVec n i.castSucc j
  g_G : ∀ (i j : Fin l), rawApply g (G₀ i) j = rawVec l i.castSucc j
  split : ∀ (i j : Fin m), rawApply f (F₀ i) j + rawApply G₀ (g i) j = rawVec m i.castSucc j

def ExactCertificate.complex {n m l : ℕ} {p : RepData n} {q : RepData m} {r : RepData l}
    {f : Mat n m} {g : Mat m l} {F₀ : Mat m n} {G₀ : Mat l m}
    (h : ExactCertificate p q r f g F₀ G₀) : ShortComplex (ModuleCat.{u} A.{u}) :=
  ShortComplex.mk (certifiedMap f h.f_linear) (certifiedMap g h.g_linear) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change lifted g (lifted f x) = 0
    exact DFunLike.congr_fun (lifted_comp_zero f g h.g_f) x)

lemma ExactCertificate.shortExact {n m l : ℕ} {p : RepData n} {q : RepData m} {r : RepData l}
    {f : Mat n m} {g : Mat m l} {F₀ : Mat m n} {G₀ : Mat l m}
    (h : ExactCertificate p q r f g F₀ G₀) : h.complex.{u}.ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (lifted_leftInverse f F₀ h.F_f).injective
    (lifted_leftInverse G₀ g h.g_G).surjective
  change Function.Exact (lifted f : Space.{u} n →ₗ[F.{u}] Space.{u} m)
    (lifted g : Space.{u} m →ₗ[F.{u}] Space.{u} l)
  intro x
  constructor
  · intro hx
    refine ⟨lifted F₀ x, ?_⟩
    have e := DFunLike.congr_fun (lifted_split f g F₀ G₀ h.split) x
    simpa only [LinearMap.add_apply, LinearMap.comp_apply, hx, map_zero, add_zero,
      LinearMap.id_apply] using e
  · rintro ⟨y, rfl⟩
    exact DFunLike.congr_fun (lifted_comp_zero f g h.g_f) y

def matrixRetract {n m : ℕ} {p : RepData n} {q : RepData m}
    (f : Mat n m) (g : Mat m n) (hf : Equivariant p q f) (hg : Equivariant q p g)
    (hr : ∀ (i j : Fin n), rawApply g (f i) j = rawVec n i.castSucc j) :
    Retract p.obj.{u} q.obj.{u} :=
  ⟨certifiedMap f hf, certifiedMap g hg, by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact lifted_leftInverse f g hr x⟩

end
end QF3Counterexample

namespace QF3Counterexample
open CategoryTheory
noncomputable section
def simple1 : RepData 1 := checkedRep (#[2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (#[0])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj1 : RepData 3 := checkedRep (#[252, 247, 255, 239, 255, 255, 253, 255, 255, 251, 255, 255, 255, 255, 255, 255, 254, 255, 255, 255, 255, 255, 255, 255]) (#[0, 1, 3])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple1Omega1 : RepData 2 := checkedRep (#[42, 40, 42, 38, 42, 42, 42, 42, 42, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]) (#[1, 3])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj2 : RepData 4 := checkedRep (#[18724, 18720, 18700, 18596, 18212, 18724, 18724, 18724, 18721, 18722, 18724, 18724, 18716, 18660, 18724, 18724, 18724, 18724, 18724, 18723, 18724, 18724, 18724, 18724]) (#[1, 2, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple1Omega2 : RepData 2 := checkedRep (#[42, 42, 40, 42, 38, 42, 42, 42, 42, 42, 42, 42, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]) (#[2, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple2 : RepData 1 := checkedRep (#[3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (#[1])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple2Omega1 : RepData 3 := checkedRep (#[255, 255, 252, 247, 239, 255, 255, 255, 255, 255, 255, 255, 254, 251, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]) (#[2, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj34 : RepData 10 := checkedRep (#[11728124000938, 11728056920746, 11728124029600, 11658598851242, 11719528851994, 11728124027818, 11728124013226, 11728119835306, 11728124029610, 11728107252394, 11727855592618, 11723825916586, 11728124029601, 11728123897258, 11728124028586, 11728124029610, 11728124025514, 11728122981034, 11728123963306, 11728124029610, 11728124029098, 11728124029354, 11728124029610, 11728124029610]) (#[2, 4, 3, 0, 3, 4, 1, 3, 4, 3])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple2Omega2 : RepData 7 := checkedRep (#[16777208, 16777167, 16777215, 16762559, 16449535, 16777215, 16777209, 16580607, 16777215, 16777191, 16775679, 15859711, 16777215, 16777151, 16777215, 16777215, 16777212, 16678911, 16777023, 16777215, 16777215, 16777215, 16777215, 16777215]) (#[0, 1, 3, 3, 3, 4, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj145 : RepData 17 := checkedRep (#[678870344124240795898791456, 678870338359632929280803889, 678866802349378643678512689, 678794638678671096556915249, 677661418088171897836062257, 678870344124240795911996977, 678870344124240795901937185, 678870343944096800080184881, 678870340665476282091882033, 678870341818397546180559953, 678870270337256804492428849, 678870343979879307568268849, 678869163532620078501119537, 678832565192377838481917489, 678870344124240795912095281, 678870344016154404855531057, 678870344124240795905082914, 678870344052183194358302257, 678870344124240795677247025, 678870342971319291305575985, 678870307230752648493057585, 678870344124240795912193585, 678870344088211998893458993, 678870344124240795912422961]) (#[0, 1, 3, 3, 0, 3, 4, 1, 3, 4, 3, 4, 1, 3, 2, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple2Omega3 : RepData 10 := checkedRep (#[11728124029600, 11728124027418, 11728124000938, 11727245978282, 11650814618282, 11728124029610, 11728124029601, 11728124029610, 11728124027818, 11728124028778, 11728119835306, 11710944160426, 11728124025514, 11727855463082, 11728124029610, 11728124029610, 11728124029606, 11728124029610, 11728123767466, 11728124029354, 11728124029610, 11728124029610, 11728124029610, 11728124029610]) (#[0, 1, 1, 2, 3, 3, 3, 3, 4, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple3 : RepData 1 := checkedRep (#[3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (#[2])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj3 : RepData 2 := checkedRep (#[42, 42, 40, 42, 38, 42, 42, 42, 42, 42, 42, 42, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]) (#[2, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple3Omega1 : RepData 1 := checkedRep (#[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (#[4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj5 : RepData 6 := checkedRep (#[1797558, 1797518, 1796022, 1789110, 1764784, 1797558, 1797558, 1797553, 1797534, 1797542, 1797430, 1797554, 1797046, 1793462, 1797558, 1797555, 1797558, 1797556, 1797558, 1797550, 1797494, 1797558, 1797557, 1797558]) (#[4, 1, 3, 2, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple3Omega2 : RepData 5 := checkedRep (#[187245, 187240, 187213, 186029, 183149, 187245, 187245, 187245, 187241, 187243, 187117, 187245, 187237, 186733, 187245, 187245, 187245, 187245, 187245, 187244, 187181, 187245, 187245, 187245]) (#[1, 2, 3, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj24 : RepData 12 := checkedRep (#[3602879694556364, 3602862522027200, 3602879701896220, 3585081256231628, 3600679336426700, 3602879701437644, 3602879697702092, 3602878628154572, 3602879701896385, 3602875406929090, 3602810982026444, 3601779384962252, 3602879701896252, 3602879668011980, 3602879701634252, 3602879701896396, 3602879700847820, 3602879433460940, 3602879684922572, 3602879701896387, 3602879701765324, 3602879701830860, 3602879701896396, 3602879701896396]) (#[1, 2, 3, 4, 3, 0, 3, 4, 1, 3, 4, 3])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple3Omega3 : RepData 7 := checkedRep (#[16777208, 16777167, 16777215, 16762559, 16449535, 16777215, 16777209, 16580607, 16777215, 16777191, 16775679, 15859711, 16777215, 16777151, 16777215, 16777215, 16777212, 16678911, 16777023, 16777215, 16777215, 16777215, 16777215, 16777215]) (#[0, 1, 3, 3, 3, 4, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple4 : RepData 1 := checkedRep (#[3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (#[3])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj4 : RepData 8 := checkedRep (#[36650387480, 36650125448, 36650387592, 36378804864, 36616812680, 36650387585, 36650387528, 36650371208, 36650387592, 36650322056, 36649339010, 36633598088, 36650387592, 36650387075, 36650387588, 36650387592, 36650387576, 36650383496, 36650387333, 36650387592, 36650387590, 36650387591, 36650387592, 36650387592]) (#[3, 0, 3, 4, 1, 3, 4, 3])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple4Omega1 : RepData 7 := checkedRep (#[16777208, 16777167, 16777215, 16762559, 16449535, 16777215, 16777209, 16580607, 16777215, 16777191, 16775679, 15859711, 16777215, 16777151, 16777215, 16777215, 16777212, 16678911, 16777023, 16777215, 16777215, 16777215, 16777215, 16777215]) (#[0, 1, 3, 3, 3, 4, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple4Omega2 : RepData 10 := checkedRep (#[11728124029600, 11728124027418, 11728124000938, 11727245978282, 11650814618282, 11728124029610, 11728124029601, 11728124029610, 11728124027818, 11728124028778, 11728119835306, 11710944160426, 11728124025514, 11727855463082, 11728124029610, 11728124029610, 11728124029606, 11728124029610, 11728123767466, 11728124029354, 11728124029610, 11728124029610, 11728124029610, 11728124029610]) (#[0, 1, 1, 2, 3, 3, 3, 3, 4, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple5 : RepData 1 := checkedRep (#[3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3]) (#[4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple5Omega1 : RepData 5 := checkedRep (#[187245, 187240, 187213, 186029, 183149, 187245, 187245, 187245, 187241, 187243, 187117, 187245, 187237, 186733, 187245, 187245, 187245, 187245, 187245, 187244, 187181, 187245, 187245, 187245]) (#[1, 2, 3, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def simple5Omega2 : RepData 7 := checkedRep (#[16777208, 16777167, 16777215, 16762559, 16449535, 16777215, 16777209, 16580607, 16777215, 16777191, 16775679, 15859711, 16777215, 16777151, 16777215, 16777215, 16777212, 16678911, 16777023, 16777215, 16777215, 16777215, 16777215, 16777215]) (#[0, 1, 3, 3, 3, 4, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def aux : RepData 6 := checkedRep (#[1797518, 1789366, 1797558, 1797296, 1763254, 1797553, 1797542, 1796534, 1797558, 1797558, 1797554, 1797558, 1797558, 1797491, 1797556, 1797558, 1797558, 1797558, 1797558, 1797558, 1797557, 1797558, 1797558, 1797558]) (#[3, 0, 3, 4, 1, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def auxOmega1 : RepData 2 := checkedRep (#[42, 42, 42, 36, 42, 42, 42, 42, 42, 42, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42]) (#[3, 3])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def auxOmega2 : RepData 6 := checkedRep (#[1797552, 1797518, 1797558, 1795766, 1756598, 1797558, 1797553, 1777078, 1797558, 1797534, 1797366, 1682870, 1797558, 1797558, 1797558, 1797558, 1797555, 1785270, 1797558, 1797558, 1797558, 1797558, 1797558, 1797558]) (#[0, 1, 3, 3, 4, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj155 : RepData 15 := checkedRep (#[18446744073709551600, 18446738576150691615, 18445899648628424703, 18437666503552660223, 18374686037289943039, 18446744073709551615, 18446744073709551601, 18446743730112122879, 18446740775174078463, 18446741874685771567, 18446708889329074175, 18446743798831603711, 18446462598615400447, 18442240472203132927, 18446744073709551615, 18446743867551084543, 18446744073709551602, 18446743936270565375, 18446744073709551615, 18446742974197465087, 18446726481516167167, 18446744073709551615, 18446744004990046207, 18446744073709551615]) (#[0, 1, 3, 4, 1, 3, 2, 3, 4, 4, 1, 3, 2, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def auxOmega3 : RepData 9 := checkedRep (#[659706976665, 659706976528, 659706950297, 659652123033, 654875138457, 659706976665, 659706976665, 659706976665, 659706976562, 659706976612, 659703830937, 659706976665, 659706972057, 659690068377, 659706976665, 659706976665, 659706976665, 659706976665, 659706976665, 659706976647, 659705928089, 659706976665, 659706976665, 659706976665]) (#[1, 1, 2, 2, 3, 3, 3, 4, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def witness : RepData 3 := checkedRep (#[255, 252, 247, 255, 239, 255, 255, 207, 253, 255, 255, 255, 255, 255, 255, 223, 255, 255, 255, 255, 255, 255, 255, 255]) (#[1, 2, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def witnessOmega1 : RepData 3 := checkedRep (#[255, 255, 255, 244, 239, 255, 255, 255, 255, 255, 253, 255, 255, 251, 255, 255, 255, 255, 255, 255, 254, 255, 255, 255]) (#[3, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def witnessOmega2 : RepData 5 := checkedRep (#[187240, 187213, 187245, 186029, 183149, 187245, 187241, 170861, 187245, 187229, 187117, 174957, 187245, 187245, 187245, 187245, 187243, 179053, 187245, 187245, 187245, 187245, 187245, 187245]) (#[0, 1, 3, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def proj15 : RepData 9 := checkedRep (#[659706976656, 659706648857, 659656645017, 659165909657, 655411984793, 659706976665, 659706976657, 659706956185, 659706780057, 659706845481, 659704879513, 659706960281, 659690199449, 659438541209, 659706976665, 659706964377, 659706976658, 659706968473, 659706976665, 659706911129, 659705928089, 659706976665, 659706972569, 659706976665]) (#[0, 1, 3, 4, 1, 3, 2, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def witnessOmega3 : RepData 4 := checkedRep (#[18724, 18720, 18700, 18596, 18212, 18724, 18724, 18724, 18721, 18722, 18724, 18724, 18716, 18660, 18724, 18724, 18724, 18724, 18724, 18723, 18724, 18724, 18724, 18724]) (#[1, 2, 3, 4])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
def witnessOmega4 : RepData 0 := checkedRep (#[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (#[])
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end
end QF3Counterexample


namespace QF3Counterexample

open CategoryTheory Module LinearMap MulOpposite

universe u

noncomputable section

variable {K R T : Type u} [Field K] [Ring R] [Ring T] [Algebra K R] [Algebra K T]

abbrev restricted (K : Type u) [Field K] {R : Type u} [Ring R] [Algebra K R]
    (M : ModuleCat.{u} R) :=
  (ModuleCat.restrictScalars (algebraMap K R)).obj M

def rho (M : ModuleCat.{u} R) (r : R) : Module.End K (restricted K M) where
  toFun x := r • (show M from x)
  map_add' := smul_add r
  map_smul' c x := by
    change r • (algebraMap K R c • (show M from x)) = algebraMap K R c • (r • (show M from x))
    rw [← mul_smul, ← mul_smul, Algebra.commutes]

def dualAction (e : T ≃ₐ[K] Rᵐᵒᵖ) (M : ModuleCat.{u} R) :
    T →+* Module.End K (Module.Dual K (restricted K M)) where
  toFun t := (rho M (e t).unop).dualMap
  map_zero' := by
    ext f x
    change f ((e 0).unop • (show M from x)) = 0
    rw [map_zero, MulOpposite.unop_zero, zero_smul R]
    exact f.map_zero
  map_one' := by
    ext f x
    change f ((e 1).unop • (show M from x)) = f x
    rw [map_one, unop_one, one_smul R]
  map_add' t₁ t₂ := by
    ext f x
    change f ((e (t₁ + t₂)).unop • (show M from x)) =
      f ((e t₁).unop • (show M from x)) + f ((e t₂).unop • (show M from x))
    rw [map_add, MulOpposite.unop_add, add_smul]
    exact f.map_add _ _
  map_mul' t₁ t₂ := by
    ext f x
    change f ((e (t₁ * t₂)).unop • (show M from x)) =
      f ((e t₂).unop • ((e t₁).unop • (show M from x)))
    rw [map_mul, unop_mul, mul_smul]

def dual (e : T ≃ₐ[K] Rᵐᵒᵖ) (M : ModuleCat.{u} R) : ModuleCat.{u} T :=
  letI := Module.compHom (Module.Dual K (restricted K M)) (dualAction (K := K) e M)
  ModuleCat.of T (Module.Dual K (restricted K M))

def asLinear {e : T ≃ₐ[K] Rᵐᵒᵖ} {M : ModuleCat.{u} R} (f : dual e M) :
    Module.Dual K (restricted K M) := f

instance {e : T ≃ₐ[K] Rᵐᵒᵖ} {M : ModuleCat.{u} R} :
    CoeFun (dual e M) (fun _ => M → K) where
  coe f x := asLinear f (show restricted K M from x)

def flipOpp (e : T ≃ₐ[K] Rᵐᵒᵖ) : R ≃ₐ[K] Tᵐᵒᵖ where
  toFun r := op (e.symm (op r))
  invFun t := (e t.unop).unop
  left_inv r := by simp
  right_inv t := by simp
  map_mul' r s := by
    change op (e.symm (op (r*s))) = _
    rw [← unop_inj]
    simp [op_mul]
  map_add' r s := by
    change op (e.symm (op (r+s))) = _
    rw [← unop_inj]
    simp
  commutes' c := by
    apply unop_injective
    change e.symm (algebraMap K Rᵐᵒᵖ c) = algebraMap K T c
    exact e.symm.commutes c

lemma dual_smul (e : T ≃ₐ[K] Rᵐᵒᵖ) (M : ModuleCat.{u} R) (t : T)
    (f : dual (K := K) e M) (x : M) :
    (show Module.Dual K (restricted K M) from t • f) x = f ((e t).unop • x) := rfl

abbrev restrictedMap {X Y : ModuleCat.{u} R} (f : X ⟶ Y) :
    restricted K X →ₗ[K] restricted K Y :=
  ((ModuleCat.restrictScalars (algebraMap K R)).map f).hom

def dualMap (e : T ≃ₐ[K] Rᵐᵒᵖ) {X Y : ModuleCat.{u} R} (f : X ⟶ Y) :
    dual (K := K) e Y ⟶ dual (K := K) e X :=
  ModuleCat.ofHom (X := dual (K := K) e Y) (Y := dual (K := K) e X)
    { toFun := (restrictedMap (K := K) f).dualMap
      map_add' := (restrictedMap (K := K) f).dualMap.map_add
      map_smul' := by
        intro t g
        apply LinearMap.ext
        intro x
        change g ((e t).unop • f x) = g (f ((e t).unop • (show X from x)))
        rw [map_smul] }

lemma dualMap_eval (e : T ≃ₐ[K] Rᵐᵒᵖ) {X Y : ModuleCat.{u} R} (f : X ⟶ Y)
    (g : dual (K := K) e Y) (x : X) :
    (show Module.Dual K (restricted K X) from dualMap (K := K) e f g) x = g (f x) := rfl

def transpose (e : T ≃ₐ[K] Rᵐᵒᵖ) {X : ModuleCat.{u} T} {P : ModuleCat.{u} R}
    (f : X ⟶ dual (K := K) e P) : P ⟶ dual (K := K) (flipOpp e) X :=
  ModuleCat.ofHom (X := P) (Y := dual (K := K) (flipOpp e) X)
    { toFun := fun p =>
        { toFun := fun x => f x p
          map_add' := by intro x y; change f ((show X from x) + (show X from y)) p = _
                         rw [map_add]
                         rfl
          map_smul' := by
            intro c x
            change f (algebraMap K T c • (show X from x)) p = c * f x p
            rw [map_smul]
            change f (show X from x) ((e (algebraMap K T c)).unop • p) = _
            rw [e.commutes]
            exact (asLinear (f (show X from x))).map_smul c (show restricted K P from p) }
      map_add' := by intro p q; apply LinearMap.ext; intro x; exact (asLinear (f x)).map_add p q
      map_smul' := by
        intro a p
        apply LinearMap.ext
        intro x
        change f x (a • p) = f (e.symm (op a) • (show X from x)) p
        rw [map_smul]
        change f (show X from x) (a • p) =
          f (show X from x) ((e (e.symm (op a))).unop • p)
        rw [e.apply_symm_apply, unop_op] }

end
end QF3Counterexample


namespace QF3Counterexample

open CategoryTheory Module LinearMap MulOpposite

universe u

noncomputable section

variable {K R T : Type u} [Field K] [Ring R] [Ring T] [Algebra K R] [Algebra K T]

lemma flipOpp_flipOpp (e : T ≃ₐ[K] Rᵐᵒᵖ) : flipOpp (flipOpp e) = e := by
  apply AlgEquiv.ext
  intro t
  change op (e t).unop = e t
  exact op_unop _

lemma transpose_eval (e : T ≃ₐ[K] Rᵐᵒᵖ) {X : ModuleCat.{u} T} {P : ModuleCat.{u} R}
    (f : X ⟶ dual e P) (p : P) (x : X) :
    transpose e f p x = f x p := rfl

lemma dualInjective (e : T ≃ₐ[K] Rᵐᵒᵖ) (P : ModuleCat.{u} R) [Projective P] :
    Injective (dual e P) := by
  constructor
  intro X Y g f hf
  haveI : Epi (dualMap (flipOpp e) f) := by
    apply (ModuleCat.epi_iff_surjective _).mpr
    exact LinearMap.dualMap_surjective_of_injective ((ModuleCat.mono_iff_injective f).mp hf)
  obtain ⟨h, hh⟩ := Projective.factors (transpose e g) (dualMap (flipOpp e) f)
  let g' := transpose (flipOpp e) h
  have eh : flipOpp (flipOpp e) = e := flipOpp_flipOpp e
  let k : Y ⟶ dual e P := by simpa only [eh] using g'
  refine ⟨k, ?_⟩
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change k (f x) = g x
  apply LinearMap.ext
  intro p
  have hk (y : Y) : k y p = h p y := by
    have h' := transpose_eval (flipOpp e) h (show Y from y) p
    exact h'
  exact (hk (f x)).trans (congrArg (fun a : P ⟶ dual (flipOpp e) X => a p x) hh)

def dualComplex (e : T ≃ₐ[K] Rᵐᵒᵖ) (S : ShortComplex (ModuleCat.{u} R)) :
    ShortComplex (ModuleCat.{u} T) :=
  ShortComplex.mk (dualMap e S.g) (dualMap e S.f) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro g
    apply LinearMap.ext
    intro x
    change g (S.g (S.f x)) = 0
    have hz : S.g (S.f x) = 0 :=
      congrArg (fun a : S.X₁ ⟶ S.X₃ => a x) S.zero
    rw [hz]
    exact (asLinear g).map_zero)

lemma dualShortExact (e : T ≃ₐ[K] Rᵐᵒᵖ) {S : ShortComplex (ModuleCat.{u} R)} (h : S.ShortExact) :
    (dualComplex e S).ShortExact := by
  have hf : Function.Injective S.f := (ModuleCat.mono_iff_injective _).mp h.mono_f
  have hg : Function.Surjective S.g := (ModuleCat.epi_iff_surjective _).mp h.epi_g
  have hx := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp h.exact
  refine ModuleCat.shortComplex_shortExact _ ?_
    (LinearMap.dualMap_injective_of_surjective hg) (LinearMap.dualMap_surjective_of_injective hf)
  change Function.Exact (restrictedMap (K := K) S.g).dualMap (restrictedMap (K := K) S.f).dualMap
  rw [LinearMap.exact_iff, LinearMap.ker_dualMap_eq_dualAnnihilator_range,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker]
  congr 1
  have hx' : Function.Exact (restrictedMap (K := K) S.f) (restrictedMap (K := K) S.g) := hx
  exact (LinearMap.exact_iff.mp hx').symm

def dualRetract (e : T ≃ₐ[K] Rᵐᵒᵖ) {X Y : ModuleCat.{u} R} (r : Retract X Y) :
    Retract (dual e X) (dual e Y) :=
  ⟨dualMap e r.r, dualMap e r.i, by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro f
    apply LinearMap.ext
    intro x
    change f (r.r (r.i x)) = f x
    exact congrArg (fun a : X ⟶ X => f (a x)) r.retract⟩

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory CategoryTheory.Preadditive Module LinearMap

universe u

noncomputable section

def regular : RepData 23 :=
  ⟨pmul, startVertex, pmul_zero_right, pmul_zero_left, pmul_assoc, pmul_vert_left⟩

def regularIso : regular.obj.{u} ≅ ModuleCat.of A.{u} A.{u} := by
  let e : regular.obj.{u} ≃ₗ[A.{u}] A.{u} :=
    { toFun := fun x => x
      invFun := fun x => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.toModuleIso

instance : Projective regular.obj.{u} :=
  Projective.of_iso regularIso.symm inferInstance

lemma projectiveOfSum {n t : ℕ} {p : RepData n}
    (i : Fin t → (p.obj.{u} ⟶ regular.obj.{u}))
    (r : Fin t → (regular.obj.{u} ⟶ p.obj.{u}))
    (h : ∑ k, i k ≫ r k = 𝟙 p.obj.{u}) : Projective p.obj.{u} := by
  constructor
  intro X Y g f hf
  letI := hf
  refine ⟨∑ k, i k ≫ Projective.factorThru (r k ≫ g) f, ?_⟩
  calc
    (∑ k, i k ≫ Projective.factorThru (r k ≫ g) f) ≫ f =
        ∑ k, (i k ≫ r k) ≫ g := by
      rw [sum_comp]
      simp only [Category.assoc, Projective.factorThru_comp]
    _ = (∑ k, i k ≫ r k) ≫ g := (sum_comp _ _ _).symm
    _ = g := by simp [h]

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory CategoryTheory.Preadditive Module LinearMap

universe u

noncomputable section

lemma injectiveOfSum {n m t : ℕ} {p : RepData n} {q : RepData m} [Injective q.obj.{u}]
    (i : Fin t → (p.obj.{u} ⟶ q.obj.{u}))
    (r : Fin t → (q.obj.{u} ⟶ p.obj.{u}))
    (h : ∑ k, i k ≫ r k = 𝟙 p.obj.{u}) : Injective p.obj.{u} := by
  constructor
  intro X Y g f hf
  letI := hf
  refine ⟨∑ k, Injective.factorThru (g ≫ i k) f ≫ r k, ?_⟩
  calc
    f ≫ (∑ k, Injective.factorThru (g ≫ i k) f ≫ r k) =
        ∑ k, g ≫ (i k ≫ r k) := by
      rw [comp_sum]
      simp only [← Category.assoc, Injective.comp_factorThru]
    _ = g ≫ (∑ k, i k ≫ r k) := (comp_sum _ _ _).symm
    _ = g := by simp [h]

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory MulOpposite

universe u

noncomputable section

lemma maximalPathVector (M : ModuleCat.{u} (A.{u})ᵐᵒᵖ) (m : M) (hm : m ≠ 0) :
    ∃ (v : Fin 5) (x : M), x ≠ 0 ∧
      (∀ w : Fin 5, op (atom (vert w)) • x = if w = v then x else 0) ∧
      (∀ a : Fin 24, 5 ≤ a.val → op (atom a) • x = 0) := by
  classical
  let T : Finset (Fin 24) := Finset.univ.filter (fun i => op (atom i) • m ≠ 0)
  have hT : T.Nonempty := by
    by_contra ht
    have hz (v : Fin 5) : op (atom (vert v)) • m = 0 := by
      by_contra hv
      exact ht ⟨vert v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    apply hm
    calc
      m = (1 : (A.{u})ᵐᵒᵖ) • m := (one_smul _ _).symm
      _ = op (∑ v : Fin 5, atom (vert v)) • m := rfl
      _ = 0 := by rw [Finset.op_sum, Finset.sum_smul]; simp [hz]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image T len hT
  have hi' := (Finset.mem_filter.mp hi).2
  have hin : i ≠ 23 := by
    rintro rfl
    exact hi' (by simp)
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hin
  refine ⟨endVertex j, op (atom j.castSucc) • m, hi', ?_, ?_⟩
  · intro w
    rw [← mul_smul, ← op_mul]
    change op (mult (atom j.castSucc) (atom (vert w))) • m = _
    rw [mult_atom, pmul_vert_right]
    split <;> simp
  · intro a ha
    rw [← mul_smul, ← op_mul]
    change op (mult (atom j.castSucc) (atom a)) • m = _
    rw [mult_atom]
    by_contra hn
    have hp : pmul j.castSucc a ≠ 23 := by
      intro h
      apply hn
      simp [h]
    have hmem : pmul j.castSucc a ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩
    exact (not_lt_of_ge (hmax _ hmem)) (pmul_increases _ _ ha hp)

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory CategoryTheory.Preadditive Module LinearMap

universe u

noncomputable section

def parseSparse (n m : ℕ) (targets : Array ℕ) : Fin (n + 1) → Fin (m + 1) :=
  Fin.lastCases (Fin.last m) (fun i => Fin.ofNat (m + 1) (targets[i.val]?.getD m))

lemma parseSparse_last (n m : ℕ) (targets : Array ℕ) :
    parseSparse n m targets (Fin.last n) = Fin.last m := by
  simp [parseSparse]

def sparseLift {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) :
    Space.{u} n →ₗ[F.{u}] Space.{u} m :=
  (vecBasis n).constr F.{u} (fun i => vec m (f i.castSucc))

lemma sparseLift_vec {n m : ℕ} (f : Fin (n + 1) → Fin (m + 1))
    (hf : f (Fin.last n) = Fin.last m) (j : Fin (n + 1)) :
    sparseLift f (vec n j) = vec m (f j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · rw [hf, vec_last, vec_last, map_zero]
  · rw [vec_cast, sparseLift, Basis.constr_basis]

def SparseEquivariant {n m : ℕ} (p : RepData n) (q : RepData m)
    (f : Fin (n + 1) → Fin (m + 1)) : Prop :=
  ∀ (a : Fin 24) (i : Fin n), f (p.step a i.castSucc) = q.step a (f i.castSucc)

def sparseMap {n m : ℕ} {p : RepData n} {q : RepData m}
    (f : Fin (n + 1) → Fin (m + 1)) (hf : f (Fin.last n) = Fin.last m)
    (he : SparseEquivariant p q f) : p.obj.{u} ⟶ q.obj.{u} :=
  ModuleCat.ofHom (X := p.obj) (Y := q.obj)
    { toFun := sparseLift f
      map_add' := (sparseLift f).map_add
      map_smul' := by
        intro a x
        change sparseLift f (p.action a x) = q.action a (sparseLift f x)
        refine onBasis ((sparseLift f).comp
          ((LinearMap.applyₗ (show Space.{u} n from x)).comp p.action))
          ((LinearMap.applyₗ (sparseLift f (show Space.{u} n from x))).comp q.action)
          (fun i => ?_) a
        change sparseLift f (p.action (atom i.castSucc) x) =
          q.action (atom i.castSucc) (sparseLift f x)
        rw [p.action_atom, q.action_atom]
        refine onVec ((sparseLift f).comp (p.pathEnd i.castSucc))
          ((q.pathEnd i.castSucc).comp (sparseLift f)) (fun j => ?_) x
        simp only [LinearMap.comp_apply, RepData.pathEnd_vec, sparseLift_vec f hf]
        exact congrArg (vec m) (he i.castSucc j) }

lemma sparseLift_leftInverse {n m : ℕ}
    (f : Fin (n + 1) → Fin (m + 1)) (g : Fin (m + 1) → Fin (n + 1))
    (hg : g (Fin.last m) = Fin.last n)
    (h : ∀ j : Fin n, g (f j.castSucc) = j.castSucc) :
    Function.LeftInverse (sparseLift g : Space.{u} m →ₗ[F.{u}] Space.{u} n) (sparseLift f) := by
  have hm : (sparseLift g).comp (sparseLift f) =
      (LinearMap.id : Module.End F.{u} (Space.{u} n)) := by
    apply (vecBasis n).ext
    intro j
    have hv : sparseLift f (vec n j.castSucc) = vec m (f j.castSucc) := by
      rw [vec_cast, sparseLift, Basis.constr_basis]
    rw [← vec_cast, LinearMap.comp_apply, hv, sparseLift_vec g hg, h, LinearMap.id_apply]
  intro x
  exact DFunLike.congr_fun hm x

lemma sparseCompositeSum {n m t : ℕ} {p : RepData n} {q : RepData m}
    (f : Fin t → Fin (n + 1) → Fin (m + 1)) (g : Fin t → Fin (m + 1) → Fin (n + 1))
    (hf : ∀ k, f k (Fin.last n) = Fin.last m) (hg : ∀ k, g k (Fin.last m) = Fin.last n)
    (h₁ : ∀ k, SparseEquivariant p q (f k)) (h₂ : ∀ k, SparseEquivariant q p (g k))
    (k₀ : Fin n → Fin t)
    (h : ∀ j : Fin n, ∀ k : Fin t,
      g k (f k j.castSucc) = if k = k₀ j then j.castSucc else Fin.last n) :
    (∑ k, sparseMap (f k) (hf k) (h₁ k) ≫ sparseMap (g k) (hg k) (h₂ k)) = 𝟙 p.obj.{u} := by
  have hm : (∑ k, (sparseLift (g k)).comp (sparseLift (f k))) =
      (LinearMap.id : Module.End F.{u} (Space.{u} n)) := by
    apply (vecBasis n).ext
    intro j
    rw [← vec_cast, LinearMap.sum_apply, Finset.sum_eq_single (k₀ j)]
    · simp only [LinearMap.comp_apply, sparseLift_vec, hf, hg, h, ite_true, LinearMap.id_apply]
    · intro k _ hk
      simp only [LinearMap.comp_apply, sparseLift_vec, hf, hg, h, if_neg hk, vec_last]
    · simp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rw [ModuleCat.hom_sum, LinearMap.sum_apply]
  have hx := DFunLike.congr_fun hm (show Space.{u} n from x)
  rw [LinearMap.sum_apply] at hx
  exact hx

lemma sparseProjective {n t : ℕ} {p : RepData n}
    (f : Fin t → Fin (n + 1) → Fin 24) (g : Fin t → Fin 24 → Fin (n + 1))
    (hf : ∀ k, f k (Fin.last n) = Fin.last 23) (hg : ∀ k, g k (Fin.last 23) = Fin.last n)
    (h₁ : ∀ k, SparseEquivariant p regular (f k)) (h₂ : ∀ k, SparseEquivariant regular p (g k))
    (k₀ : Fin n → Fin t)
    (h : ∀ (j : Fin n) (k : Fin t),
      g k (f k j.castSucc) = if k = k₀ j then j.castSucc else Fin.last n) :
    Projective p.obj.{u} :=
  projectiveOfSum _ _ (sparseCompositeSum f g hf hg h₁ h₂ k₀ h)

lemma sparseInjective {n m t : ℕ} {p : RepData n} {q : RepData m} [Injective q.obj.{u}]
    (f : Fin t → Fin (n + 1) → Fin (m + 1)) (g : Fin t → Fin (m + 1) → Fin (n + 1))
    (hf : ∀ k, f k (Fin.last n) = Fin.last m) (hg : ∀ k, g k (Fin.last m) = Fin.last n)
    (h₁ : ∀ k, SparseEquivariant p q (f k)) (h₂ : ∀ k, SparseEquivariant q p (g k))
    (k₀ : Fin n → Fin t)
    (h : ∀ (j : Fin n) (k : Fin t),
      g k (f k j.castSucc) = if k = k₀ j then j.castSucc else Fin.last n) :
    Injective p.obj.{u} :=
  injectiveOfSum _ _ (sparseCompositeSum f g hf hg h₁ h₂ k₀ h)

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory OMA.S_mo_260875

universe u

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj1.obj.{u} :=
  sparseProjective
    ![parseSparse 3 23 #[0, 6, 16]]
    ![parseSparse 23 3 #[0, 3, 3, 3, 3, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 3, 3, 3, 3, 3]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj2.obj.{u} :=
  sparseProjective
    ![parseSparse 4 23 #[1, 8, 9, 19]]
    ![parseSparse 23 4 #[4, 0, 4, 4, 4, 4, 4, 4, 1, 2, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0, 0] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj34.obj.{u} :=
  sparseProjective
    ![parseSparse 10 23 #[2, 12, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 10 23 #[23, 23, 3, 5, 10, 13, 14, 18, 20, 21]]
    ![parseSparse 23 10 #[10, 10, 0, 10, 10, 10, 10, 10, 10, 10, 10, 10, 1, 10, 10, 10, 10, 10, 10, 10, 10, 10, 10], parseSparse 23 10 #[10, 10, 10, 2, 10, 3, 10, 10, 10, 10, 4, 10, 10, 5, 6, 10, 10, 10, 7, 10, 8, 9, 10]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 1, 1, 1, 1, 1, 1, 1, 1] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj145.obj.{u} :=
  sparseProjective
    ![parseSparse 17 23 #[0, 6, 16, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 17 23 #[23, 23, 23, 3, 5, 10, 13, 14, 18, 20, 21, 23, 23, 23, 23, 23, 23], parseSparse 17 23 #[23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 4, 7, 11, 15, 17, 22]]
    ![parseSparse 23 17 #[0, 17, 17, 17, 17, 17, 1, 17, 17, 17, 17, 17, 17, 17, 17, 17, 2, 17, 17, 17, 17, 17, 17], parseSparse 23 17 #[17, 17, 17, 3, 17, 4, 17, 17, 17, 17, 5, 17, 17, 6, 7, 17, 17, 17, 8, 17, 9, 10, 17], parseSparse 23 17 #[17, 17, 17, 17, 11, 17, 17, 12, 17, 17, 17, 13, 17, 17, 17, 14, 17, 15, 17, 17, 17, 17, 16]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj3.obj.{u} :=
  sparseProjective
    ![parseSparse 2 23 #[2, 12]]
    ![parseSparse 23 2 #[2, 2, 0, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj5.obj.{u} :=
  sparseProjective
    ![parseSparse 6 23 #[4, 7, 11, 15, 17, 22]]
    ![parseSparse 23 6 #[6, 6, 6, 6, 0, 6, 6, 1, 6, 6, 6, 2, 6, 6, 6, 3, 6, 4, 6, 6, 6, 6, 5]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0, 0, 0, 0] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj24.obj.{u} :=
  sparseProjective
    ![parseSparse 12 23 #[1, 8, 9, 19, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 12 23 #[23, 23, 23, 23, 3, 5, 10, 13, 14, 18, 20, 21]]
    ![parseSparse 23 12 #[12, 0, 12, 12, 12, 12, 12, 12, 1, 2, 12, 12, 12, 12, 12, 12, 12, 12, 12, 3, 12, 12, 12], parseSparse 23 12 #[12, 12, 12, 4, 12, 5, 12, 12, 12, 12, 6, 12, 12, 7, 8, 12, 12, 12, 9, 12, 10, 11, 12]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj4.obj.{u} :=
  sparseProjective
    ![parseSparse 8 23 #[3, 5, 10, 13, 14, 18, 20, 21]]
    ![parseSparse 23 8 #[8, 8, 8, 0, 8, 1, 8, 8, 8, 8, 2, 8, 8, 3, 4, 8, 8, 8, 5, 8, 6, 7, 8]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0, 0, 0, 0, 0, 0] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj155.obj.{u} :=
  sparseProjective
    ![parseSparse 15 23 #[0, 6, 16, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 15 23 #[23, 23, 23, 4, 7, 11, 15, 17, 22, 23, 23, 23, 23, 23, 23], parseSparse 15 23 #[23, 23, 23, 23, 23, 23, 23, 23, 23, 4, 7, 11, 15, 17, 22]]
    ![parseSparse 23 15 #[0, 15, 15, 15, 15, 15, 1, 15, 15, 15, 15, 15, 15, 15, 15, 15, 2, 15, 15, 15, 15, 15, 15], parseSparse 23 15 #[15, 15, 15, 15, 3, 15, 15, 4, 15, 15, 15, 5, 15, 15, 15, 6, 15, 7, 15, 15, 15, 15, 8], parseSparse 23 15 #[15, 15, 15, 15, 9, 15, 15, 10, 15, 15, 15, 11, 15, 15, 15, 12, 15, 13, 15, 15, 15, 15, 14]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective proj15.obj.{u} :=
  sparseProjective
    ![parseSparse 9 23 #[0, 6, 16, 23, 23, 23, 23, 23, 23], parseSparse 9 23 #[23, 23, 23, 4, 7, 11, 15, 17, 22]]
    ![parseSparse 23 9 #[0, 9, 9, 9, 9, 9, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2, 9, 9, 9, 9, 9, 9], parseSparse 23 9 #[9, 9, 9, 9, 3, 9, 9, 4, 9, 9, 9, 5, 9, 9, 9, 6, 9, 7, 9, 9, 9, 9, 8]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0, 1, 1, 1, 1, 1, 1] (by intro j; fin_cases j <;> decide +kernel)
end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory

def natSum : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => natSum n (fun i => f i.castSucc) + f (Fin.last n)

lemma natSum_eq : ∀ (n : ℕ) (f : Fin n → ℕ), natSum n f = ∑ i, f i
  | 0, f => by simp [natSum]
  | n + 1, f => by rw [natSum, natSum_eq, Fin.sum_univ_castSucc]

def rawPick {n m : ℕ} (c : Mat n m) (i : Fin (n + 1)) (j : Fin m) : ZMod 3 :=
  Fin.lastCases 0 (fun i => c i j) i

lemma rawApply_rawVec {n m : ℕ} (c : Mat n m) (i : Fin (n + 1)) (j : Fin m) :
    rawApply c (rawVec n i) j = rawPick c i j := by
  rw [rawApply, rawSum_eq]
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simp [rawPick, rawVec, fun k : Fin n => (Fin.castSucc_ne_last k).symm]
  · simp [rawPick, rawVec, ite_mul]

def FastEquivariant {n m : ℕ} (p : RepData n) (q : RepData m) (c : Mat n m) : Prop :=
  ∀ (a : Fin 24) (i : Fin n) (j : Fin m),
    (rawPick c (p.step a i.castSucc) j).val =
      natSum m (fun l => if q.step a l.castSucc = j.castSucc then (c i l).val else 0) % 3

lemma checkEquivariance {n m : ℕ} {p : RepData n} {q : RepData m} {c : Mat n m}
    (h : FastEquivariant p q c) : Equivariant p q c := by
  intro a i j
  rw [rawApply_rawVec, rawApply, rawSum_eq]
  have hh := congrArg (fun k : ℕ => (k : ZMod 3)) (h a i j)
  rw [ZMod.natCast_zmod_val, ZMod.natCast_mod, natSum_eq, Nat.cast_sum] at hh
  refine hh.trans (Finset.sum_congr rfl (fun k _ => ?_))
  simp only [pathMat, rawVec, mul_ite, mul_one, mul_zero, apply_ite (fun n : ℕ => (n : ZMod 3)),
    ZMod.natCast_zmod_val, Nat.cast_zero]

def rawNatApply {n m : ℕ} (f : Mat n m) (x : Fin n → ZMod 3) (j : Fin m) : ℕ :=
  natSum n (fun i => (x i).val * (f i j).val)

lemma rawNatApply_cast {n m : ℕ} (f : Mat n m) (x : Fin n → ZMod 3) (j : Fin m) :
    (rawNatApply f x j : ZMod 3) = rawApply f x j := by
  simp [rawNatApply, rawApply, natSum_eq, rawSum_eq, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]

lemma checkComp {n m l : ℕ} {f : Mat n m} {g : Mat m l} {t : Mat n l}
    (h : ∀ (i : Fin n) (j : Fin l), rawNatApply g (f i) j % 3 = (t i j).val) :
    ∀ (i : Fin n) (j : Fin l), rawApply g (f i) j = t i j := by
  intro i j
  have hh := congrArg (fun k : ℕ => (k : ZMod 3)) (h i j)
  simpa only [ZMod.natCast_mod, rawNatApply_cast, ZMod.natCast_zmod_val] using hh

lemma checkSplit {n m l : ℕ} {f : Mat n m} {g : Mat m l} {r : Mat m n} {s : Mat l m}
    (h : ∀ (i j : Fin m),
      (rawNatApply f (r i) j + rawNatApply s (g i) j) % 3 = (rawVec m i.castSucc j).val) :
    ∀ (i j : Fin m), rawApply f (r i) j + rawApply s (g i) j = rawVec m i.castSucc j := by
  intro i j
  have hh := congrArg (fun k : ℕ => (k : ZMod 3)) (h i j)
  simpa only [ZMod.natCast_mod, Nat.cast_add, rawNatApply_cast, ZMod.natCast_zmod_val] using hh

end QF3Counterexample

namespace QF3Counterexample
open CategoryTheory
universe u
noncomputable section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple1Omega1 : ExactCertificate simple1Omega1 proj1 simple1 (parsedMat #[4, 16]) (parsedMat #[1, 0, 0]) (parsedMat #[0, 1, 4]) (parsedMat #[1]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple1Omega2 : ExactCertificate simple1Omega2 proj2 simple1Omega1 (parsedMat #[4, 64]) (parsedMat #[1, 0, 4, 0]) (parsedMat #[0, 1, 0, 4]) (parsedMat #[1, 16]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple2Omega1 : ExactCertificate simple2Omega1 proj2 simple2 (parsedMat #[4, 16, 64]) (parsedMat #[1, 0, 0, 0]) (parsedMat #[0, 1, 4, 16]) (parsedMat #[1]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple2Omega2 : ExactCertificate simple2Omega2 proj34 simple2Omega1 (parsedMat #[64, 4096, 256, 16384, 262144, 1032, 65536]) (parsedMat #[1, 16, 4, 0, 0, 16, 0, 0, 0, 0]) (parsedMat #[0, 0, 0, 1, 16, 1024, 4, 64, 4096, 256]) (parsedMat #[1, 16, 4]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple2Omega3 : ExactCertificate simple2Omega3 proj145 simple2Omega2 (parsedMat #[256, 16384, 16777224, 268435456, 1024, 65568, 1048576, 1073741856, 262144, 4294967296]) (parsedMat #[1, 4, 256, 16, 0, 0, 4096, 0, 256, 0, 0, 1024, 4, 64, 0, 256, 0]) (parsedMat #[0, 0, 0, 0, 1, 256, 0, 4, 1024, 65536, 4096, 0, 16, 0, 64, 16384, 262144]) (parsedMat #[1, 4, 64, 67108864, 16, 4194304, 4096]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple3Omega1 : ExactCertificate simple3Omega1 proj3 simple3 (parsedMat #[4]) (parsedMat #[1, 0]) (parsedMat #[0, 1]) (parsedMat #[1]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple3Omega2 : ExactCertificate simple3Omega2 proj5 simple3Omega1 (parsedMat #[4, 64, 16, 256, 1024]) (parsedMat #[1, 0, 0, 0, 0, 0]) (parsedMat #[0, 1, 16, 4, 64, 256]) (parsedMat #[1]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple3Omega3 : ExactCertificate simple3Omega3 proj24 simple3Omega2 (parsedMat #[1024, 65536, 4128, 262144, 4194304, 16384, 1048704]) (parsedMat #[1, 4, 64, 256, 16, 0, 64, 0, 0, 0, 256, 0]) (parsedMat #[0, 0, 0, 0, 0, 1, 16, 1024, 4, 64, 4096, 256]) (parsedMat #[1, 4, 256, 16, 64]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple4Omega1 : ExactCertificate simple4Omega1 proj4 simple4 (parsedMat #[4, 256, 16, 1024, 16384, 64, 4096]) (parsedMat #[1, 0, 0, 0, 0, 0, 0, 0]) (parsedMat #[0, 1, 16, 1024, 4, 64, 4096, 256]) (parsedMat #[1]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple4Omega2 : ExactCertificate simple4Omega2 proj145 simple4Omega1 (parsedMat #[256, 16384, 16777224, 268435456, 1024, 65568, 1048576, 1073741856, 262144, 4294967296]) (parsedMat #[1, 4, 256, 16, 0, 0, 4096, 0, 256, 0, 0, 1024, 4, 64, 0, 256, 0]) (parsedMat #[0, 0, 0, 0, 1, 256, 0, 4, 1024, 65536, 4096, 0, 16, 0, 64, 16384, 262144]) (parsedMat #[1, 4, 64, 67108864, 16, 4194304, 4096]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple5Omega1 : ExactCertificate simple5Omega1 proj5 simple5 (parsedMat #[4, 64, 16, 256, 1024]) (parsedMat #[1, 0, 0, 0, 0, 0]) (parsedMat #[0, 1, 16, 4, 64, 256]) (parsedMat #[1]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactSimple5Omega2 : ExactCertificate simple5Omega2 proj24 simple5Omega1 (parsedMat #[1024, 65536, 4128, 262144, 4194304, 16384, 1048704]) (parsedMat #[1, 4, 64, 256, 16, 0, 64, 0, 0, 0, 256, 0]) (parsedMat #[0, 0, 0, 0, 0, 1, 16, 1024, 4, 64, 4096, 256]) (parsedMat #[1, 4, 256, 16, 64]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactAuxOmega1 : ExactCertificate auxOmega1 proj4 aux (parsedMat #[1024, 16384]) (parsedMat #[1, 4, 16, 64, 256, 0, 1024, 0]) (parsedMat #[0, 0, 0, 0, 0, 1, 0, 4]) (parsedMat #[1, 4, 16, 64, 256, 4096]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactAuxOmega2 : ExactCertificate auxOmega2 proj4 auxOmega1 (parsedMat #[4, 256, 1024, 16384, 64, 4096]) (parsedMat #[1, 0, 4, 0, 0, 0, 0, 0]) (parsedMat #[0, 1, 0, 256, 4, 16, 1024, 64]) (parsedMat #[1, 16]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactAuxOmega3 : ExactCertificate auxOmega3 proj155 auxOmega2 (parsedMat #[264, 1048576, 4096, 16777216, 16416, 4194336, 67108864, 65536, 268435456]) (parsedMat #[1, 4, 64, 256, 4, 16, 0, 64, 0, 1024, 0, 64, 0, 0, 0]) (parsedMat #[0, 0, 0, 0, 1, 0, 16, 256, 16384, 0, 4, 1024, 64, 4096, 65536]) (parsedMat #[1, 4, 1024, 16, 64, 262144]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactWitnessOmega1 : ExactCertificate witnessOmega1 proj5 witness (parsedMat #[16, 256, 1024]) (parsedMat #[16, 1, 0, 4, 0, 0]) (parsedMat #[0, 0, 1, 0, 4, 16]) (parsedMat #[4, 64, 1]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactWitnessOmega2 : ExactCertificate witnessOmega2 proj4 witnessOmega1 (parsedMat #[4, 256, 1024, 16384, 64]) (parsedMat #[1, 0, 4, 0, 0, 0, 16, 0]) (parsedMat #[0, 1, 0, 256, 4, 16, 0, 64]) (parsedMat #[1, 16, 4096]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def exactWitnessOmega3 : ExactCertificate witnessOmega3 proj15 witnessOmega2 (parsedMat #[264, 4096, 16416, 65536]) (parsedMat #[1, 4, 64, 256, 4, 16, 0, 64, 0]) (parsedMat #[0, 0, 0, 0, 1, 0, 4, 16, 64]) (parsedMat #[1, 4, 1024, 16, 64]) := by
  constructor
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · apply checkEquivariance
    intro a; fin_cases a <;> decide +kernel
  · exact checkComp (t := fun _ _ => 0) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel)
  · exact checkSplit (by intro i; fin_cases i <;> decide +kernel)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def retractSimple1Omega2 : Retract simple1Omega2.obj.{u} proj3.obj.{u} :=
  matrixRetract (parsedMat #[1, 4]) (parsedMat #[1, 4]) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def retractSimple2Omega2 : Retract simple2Omega2.obj.{u} simple3Omega3.obj.{u} :=
  matrixRetract (parsedMat #[1, 4, 16, 64, 256, 1024, 4096]) (parsedMat #[1, 4, 16, 64, 256, 1024, 4096]) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def retractSimple3Omega2 : Retract simple3Omega2.obj.{u} auxOmega3.obj.{u} :=
  matrixRetract (parsedMat #[4, 64, 1024, 4096, 65536]) (parsedMat #[0, 1, 0, 4, 0, 16, 64, 0, 256]) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def retractSimple4Omega2 : Retract simple4Omega2.obj.{u} simple2Omega3.obj.{u} :=
  matrixRetract (parsedMat #[1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144]) (parsedMat #[1, 4, 16, 64, 256, 1024, 4096, 16384, 65536, 262144]) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def retractSimple5Omega2 : Retract simple5Omega2.obj.{u} simple3Omega3.obj.{u} :=
  matrixRetract (parsedMat #[1, 4, 16, 64, 256, 1024, 4096]) (parsedMat #[1, 4, 16, 64, 256, 1024, 4096]) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def retractWitnessOmega3 : Retract witnessOmega3.obj.{u} proj2.obj.{u} :=
  matrixRetract (parsedMat #[1, 4, 16, 64]) (parsedMat #[1, 4, 16, 64]) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (by apply checkEquivariance; intro a; fin_cases a <;> decide +kernel) (checkComp (t := fun i j => rawVec _ i.castSucc j) (by decide +kernel))
end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory Module LinearMap MulOpposite

universe u

noncomputable section

def repRestrictedIso {n : ℕ} (p : RepData n) :
    Space.{u} n ≃ₗ[F.{u}] restricted F.{u} p.obj.{u} where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c x := by
    change c • x = p.action (algebraMap F.{u} A.{u} c) x
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
    change c • x = c • p.hom 1 x
    rw [map_one]
    rfl

abbrev oppRegular : ModuleCat.{u} (A.{u})ᵐᵒᵖ := ModuleCat.of (A.{u})ᵐᵒᵖ (A.{u})ᵐᵒᵖ

def oppOpLinear : A.{u} ≃ₗ[F.{u}] restricted F.{u} oppRegular.{u} :=
  { toFun := op
    invFun := unop
    left_inv := unop_op
    right_inv := op_unop
    map_add' := op_add
    map_smul' := by
      intro c x
      change op (c • x) = op (algebraMap F.{u} A.{u} c) * op x
      rw [← op_mul, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one] }

def opActionLinear {M : ModuleCat.{u} (A.{u})ᵐᵒᵖ} (x : M) :
    A.{u} →ₗ[F.{u}] restricted F.{u} M where
  toFun a := op a • x
  map_add' a b := by
    change (op a + op b) • x = (op a • x : M) + op b • x
    exact add_smul _ _ _
  map_smul' c a := by
    change op (c • a) • x = algebraMap F.{u} (A.{u})ᵐᵒᵖ c • (op a • x)
    rw [← mul_smul]
    change op (c • a) • x = (op (algebraMap F.{u} A.{u} c) * op a) • x
    rw [← op_mul, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, mul_one]

end
end QF3Counterexample

namespace QF3Counterexample
open CategoryTheory
universe u
noncomputable section
set_option maxRecDepth 8000 in
def coregular : RepData 23 := checkedRep (#[986201416219055747546167331924991712, 986201257771193199754285493429984311, 986201416227518215601333203726207735, 986116477447591746212563470504812279, 984903341780468532123078557478674167, 985917462493047034839982296119631607, 986201416210593266808864922333339383, 981009118826817949489640274464071415, 986200980472624399829589900165635831, 986201020086705656961078099240017655, 985985915625479429262697316719779575, 982307193080703965881810205097582327, 986201416227518206377961166871453431, 985958012456974346371612809052806903, 985633508758590008495943448316862199, 971922599865754094735888789100289783, 986201416203339711891177170907422455, 973220673307468634658780841766543095, 985674048819022499144841627885625079, 986200663559974342772262615734017783, 985690553035626251834666583009779447, 985390119843372161466511864350105335, 961538006149477797047949896837750519, 986201416227518228283469754401545975]) (#[0, 1, 2, 3, 4, 3, 0, 4, 1, 1, 3, 4, 2, 3, 3, 4, 0, 4, 3, 1, 3, 3, 4])
  (by decide +kernel) (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)
set_option maxRecDepth 8000 in
def envelope : RepData 34 := checkedRep (#[888050078554301673543950516414845874718454369930013392052559970, 888050078434575459190796603287986251336124791328204749995124898, 888049784315157827293290817529822954668280154399819528950917282, 888037518220807801827728664856120726995130713044244590244669568, 887648344040991328705474258583097852614617274162420877229959330, 888050078554301673543951605052574422564554278147995761654769793, 888050078554301673543950771626621065422301967460968965878718754, 888050078552430951444683575159967240949205378482342501622622370, 888050078482465945065863082096990829825809214649563309943695522, 888050078506411187735787379119125641372222807038462251141572770, 888050075489310581821440040723387928990249744074183995843815554, 888050078552804456457222403180727711160195742273677137878067362, 888049980474587058127064687398252571112657631007591731754051746, 888043801452566286863144215773773548039671039052526548991633539, 888050078554301673543951609040258409919301896859416942495803524, 888050078553179240286481488891357937488106697596738729121818786, 888050078554301673543951026838396256126149564991924539704877538, 888050078553553384703199056032328793918519409977815275078035618, 888050078554301673543913498744391260596309871807191644736354437, 888050078530356430717922108920689176900136455244438254329145506, 888050077021806132678062753340366185916386720871876440969848966, 888050078554301673543951613027942397274049515570838123336837255, 888050078553927529124794911185478224161143060731033650127841442, 888050078554301673543951622332538367768460625897487545299249314]) (#[3, 0, 3, 4, 1, 3, 4, 3, 4, 1, 3, 2, 3, 4, 4, 1, 3, 2, 3, 4, 3, 0, 3, 4, 1, 3, 4, 3, 4, 1, 3, 2, 3, 4])
  (by decide +kernel) (by decide +kernel) (by intro i; fin_cases i <;> decide +kernel) (by decide +kernel)
end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory Module LinearMap MulOpposite

universe u

noncomputable section

def oppBasis : Basis (Fin 23) F.{u} (restricted F.{u} oppRegular.{u}) :=
  basis.map oppOpLinear

abbrev leftDualEquiv : A.{u} ≃ₐ[F.{u}] ((A.{u})ᵐᵒᵖ)ᵐᵒᵖ :=
  flipOpp (AlgEquiv.refl : (A.{u})ᵐᵒᵖ ≃ₐ[F.{u}] (A.{u})ᵐᵒᵖ)

def coregularLinear : Space.{u} 23 ≃ₗ[F.{u}]
    Module.Dual F.{u} (restricted F.{u} oppRegular.{u}) :=
  oppBasis.dualBasis.equivFun.symm

lemma coregularLinear_eval (x : Space.{u} 23) (j : Fin 23) :
    coregularLinear x (oppOpLinear (atom j.castSucc)) = x j := by
  rw [show oppOpLinear (atom j.castSucc) = oppBasis j by simp [oppBasis]]
  rw [← Basis.dualBasis_repr]
  exact congrFun (oppBasis.dualBasis.equivFun.apply_symm_apply x) j

lemma coregular_vec_atom (i : Fin 23) (j : Fin 24) :
    (coregularLinear (vec 23 i.castSucc) (oppOpLinear (atom j))).down = rawVec 23 j i := by
  refine Fin.lastCases ?_ (fun j => ?_) j
  · change (coregularLinear (vec 23 i.castSucc) (oppOpLinear (atom 23))).down = rawVec 23 23 i
    rw [atom_last, map_zero, map_zero]
    have hi : (23 : Fin 24) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simp [rawVec, hi]
  · rw [coregularLinear_eval, vec_down]
    simp only [rawVec, eq_comm]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
lemma coregular_transpose (a : Fin 24) (i j : Fin 23) :
    rawVec 23 (coregular.step a i.castSucc) j = rawVec 23 (pmul j.castSucc a) i := by
  revert i j
  fin_cases a <;> decide +kernel

lemma coregular_action (a b : A.{u}) (x : Space.{u} 23) :
    coregularLinear (coregular.action a x) (oppOpLinear b) =
      coregularLinear x (oppOpLinear (mult b a)) := by
  refine onBasis (((LinearMap.applyₗ (oppOpLinear b)).comp coregularLinear.toLinearMap).comp
    ((LinearMap.applyₗ x).comp coregular.action))
    (((coregularLinear x).comp oppOpLinear.toLinearMap).comp (mult b)) (fun i => ?_) a
  change coregularLinear (coregular.action (atom i.castSucc) x) (oppOpLinear b) =
    coregularLinear x (oppOpLinear (mult b (atom i.castSucc)))
  refine onBasis ((coregularLinear (coregular.action (atom i.castSucc) x)).comp oppOpLinear.toLinearMap)
    (((coregularLinear x).comp oppOpLinear.toLinearMap).comp (mult.flip (atom i.castSucc))) (fun j => ?_) b
  change coregularLinear (coregular.action (atom i.castSucc) x) (oppOpLinear (atom j.castSucc)) =
    coregularLinear x (oppOpLinear (mult (atom j.castSucc) (atom i.castSucc)))
  refine onVec (((LinearMap.applyₗ (oppOpLinear (atom j.castSucc))).comp
    coregularLinear.toLinearMap).comp (coregular.action (atom i.castSucc)))
    ((LinearMap.applyₗ (oppOpLinear (mult (atom j.castSucc) (atom i.castSucc)))).comp
      coregularLinear.toLinearMap) (fun k => ?_) x
  change coregularLinear (coregular.action (atom i.castSucc) (vec 23 k.castSucc))
    (oppOpLinear (atom j.castSucc)) =
    coregularLinear (vec 23 k.castSucc) (oppOpLinear (mult (atom j.castSucc) (atom i.castSucc)))
  rw [RepData.action_atom, RepData.pathEnd_vec, coregularLinear_eval, mult_atom]
  apply ULift.ext
  rw [vec_down, coregular_vec_atom, coregular_transpose]

def coregularIso : coregular.obj.{u} ≅ dual leftDualEquiv oppRegular.{u} := by
  let e : coregular.obj.{u} ≃ₗ[A.{u}] dual leftDualEquiv oppRegular.{u} :=
    { toFun := coregularLinear
      invFun := coregularLinear.symm
      left_inv := coregularLinear.left_inv
      right_inv := coregularLinear.right_inv
      map_add' := coregularLinear.map_add
      map_smul' := by
        intro a x
        apply LinearMap.ext
        intro y
        obtain ⟨b, rfl⟩ := oppOpLinear.surjective y
        change coregularLinear (coregular.action a x) (oppOpLinear b) =
          coregularLinear x (oppOpLinear (mult b a))
        exact coregular_action a b x }
  exact e.toModuleIso

instance : Injective coregular.obj.{u} :=
  Injective.of_iso coregularIso.symm (dualInjective leftDualEquiv oppRegular)

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory OMA.S_mo_260875

universe u

noncomputable section

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Projective envelope.obj.{u} :=
  sparseProjective
    ![parseSparse 34 23 #[3, 5, 10, 13, 14, 18, 20, 21, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 34 23 #[23, 23, 23, 23, 23, 23, 23, 23, 4, 7, 11, 15, 17, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 34 23 #[23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 4, 7, 11, 15, 17, 22, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 34 23 #[23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 3, 5, 10, 13, 14, 18, 20, 21, 23, 23, 23, 23, 23, 23], parseSparse 34 23 #[23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 4, 7, 11, 15, 17, 22]]
    ![parseSparse 23 34 #[34, 34, 34, 0, 34, 1, 34, 34, 34, 34, 2, 34, 34, 3, 4, 34, 34, 34, 5, 34, 6, 7, 34], parseSparse 23 34 #[34, 34, 34, 34, 8, 34, 34, 9, 34, 34, 34, 10, 34, 34, 34, 11, 34, 12, 34, 34, 34, 34, 13], parseSparse 23 34 #[34, 34, 34, 34, 14, 34, 34, 15, 34, 34, 34, 16, 34, 34, 34, 17, 34, 18, 34, 34, 34, 34, 19], parseSparse 23 34 #[34, 34, 34, 20, 34, 21, 34, 34, 34, 34, 22, 34, 34, 23, 24, 34, 34, 34, 25, 34, 26, 27, 34], parseSparse 23 34 #[34, 34, 34, 34, 28, 34, 34, 29, 34, 34, 34, 30, 34, 34, 34, 31, 34, 32, 34, 34, 34, 34, 33]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
instance : Injective envelope.obj.{u} :=
  sparseInjective (q := coregular)
    ![parseSparse 34 23 #[21, 16, 18, 17, 9, 10, 11, 3, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 34 23 #[23, 23, 23, 23, 23, 23, 23, 23, 22, 19, 20, 12, 13, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 34 23 #[23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 22, 19, 20, 12, 13, 4, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23], parseSparse 34 23 #[23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 21, 16, 18, 17, 9, 10, 11, 3, 23, 23, 23, 23, 23, 23], parseSparse 34 23 #[23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 23, 22, 19, 20, 12, 13, 4]]
    ![parseSparse 23 34 #[34, 34, 34, 7, 34, 34, 34, 34, 34, 4, 5, 6, 34, 34, 34, 34, 1, 3, 2, 34, 34, 0, 34], parseSparse 23 34 #[34, 34, 34, 34, 13, 34, 34, 34, 34, 34, 34, 34, 11, 12, 34, 34, 34, 34, 34, 9, 10, 34, 8], parseSparse 23 34 #[34, 34, 34, 34, 19, 34, 34, 34, 34, 34, 34, 34, 17, 18, 34, 34, 34, 34, 34, 15, 16, 34, 14], parseSparse 23 34 #[34, 34, 34, 27, 34, 34, 34, 34, 34, 24, 25, 26, 34, 34, 34, 34, 21, 23, 22, 34, 34, 20, 34], parseSparse 23 34 #[34, 34, 34, 34, 33, 34, 34, 34, 34, 34, 34, 34, 31, 32, 34, 34, 34, 34, 34, 29, 30, 34, 28]]
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k; fin_cases k <;> apply parseSparse_last)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    (by intro k a; revert k; fin_cases a <;> decide +kernel)
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4] (by intro j; fin_cases j <;> decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def regularEnvelopeTargets : Fin 24 → Fin 35 :=
  parseSparse 23 34 #[1, 9, 17, 20, 28, 21, 4, 29, 11, 12, 22, 30, 19, 23, 24, 31, 7, 32, 25, 13, 26, 27, 33]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def envelopeRecoveryTargets : Fin 35 → Fin 24 :=
  parseSparse 34 23 #[23, 0, 23, 23, 6, 23, 23, 16, 23, 1, 23, 8, 9, 19, 23, 23, 23, 2, 23, 12, 3, 5, 10, 13, 14, 18, 20, 21, 4, 7, 11, 15, 17, 22]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma envelope_qf3 : IsQF3 A.{u} := by
  let h : SparseEquivariant regular envelope regularEnvelopeTargets := by
    intro a
    fin_cases a <;> decide +kernel
  let f := sparseMap regularEnvelopeTargets (parseSparse_last _ _ _) h
  have hf : Mono f := (ModuleCat.mono_iff_injective f).mpr
    (sparseLift_leftInverse regularEnvelopeTargets envelopeRecoveryTargets
      (parseSparse_last _ _ _) (by intro j; fin_cases j <;> decide +kernel)).injective
  letI := hf
  exact ⟨envelope.obj, regularIso.inv ≫ f, inferInstance, inferInstance, inferInstance⟩
end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory Module LinearMap

universe u

noncomputable section

abbrev rightDualEquiv : (A.{u})ᵐᵒᵖ ≃ₐ[F.{u}] (A.{u})ᵐᵒᵖ := AlgEquiv.refl

abbrev rightDual (X : ModuleCat.{u} A.{u}) : ModuleCat.{u} (A.{u})ᵐᵒᵖ :=
  dual rightDualEquiv X

lemma rightDualStep {k n m l : ℕ} {p : RepData n} {q : RepData m} {r : RepData l}
    {f : Mat n m} {g : Mat m l} {F₀ : Mat m n} {G₀ : Mat l m}
    (h : ExactCertificate p q r f g F₀ G₀) [Projective q.obj.{u}]
    {Z : ModuleCat.{u} (A.{u})ᵐᵒᵖ}
    (hZ : Cosyzygy k (rightDual p.obj.{u}) Z) :
    Cosyzygy (k + 1) (rightDual r.obj.{u}) Z :=
  Cosyzygy.succ (dualShortExact rightDualEquiv h.shortExact)
    (dualInjective rightDualEquiv q.obj) hZ

def simpleRep (i : Fin 5) : RepData 1 :=
  ![simple1, simple2, simple3, simple4, simple5] i

abbrev simples (i : Fin 5) : ModuleCat.{u} (A.{u})ᵐᵒᵖ :=
  rightDual (simpleRep i).obj.{u}

lemma simpleDelooping (i : Fin 5) : DeloopsTwice (simples.{u} i) := by
  have s23 : Cosyzygy 3 (rightDual simple2.obj.{u}) (rightDual simple2Omega3.obj) :=
    rightDualStep exactSimple2Omega1 (rightDualStep exactSimple2Omega2
      (rightDualStep exactSimple2Omega3 (.zero _)))
  have s33 : Cosyzygy 3 (rightDual simple3.obj.{u}) (rightDual simple3Omega3.obj) :=
    rightDualStep exactSimple3Omega1 (rightDualStep exactSimple3Omega2
      (rightDualStep exactSimple3Omega3 (.zero _)))
  have sa3 : Cosyzygy 3 (rightDual aux.obj.{u}) (rightDual auxOmega3.obj) :=
    rightDualStep exactAuxOmega1 (rightDualStep exactAuxOmega2
      (rightDualStep exactAuxOmega3 (.zero _)))
  fin_cases i
  · refine ⟨_, rightDualStep exactSimple1Omega1
      (rightDualStep exactSimple1Omega2 (.zero _)), Or.inl ?_⟩
    letI : Injective (rightDual proj3.obj.{u}) := dualInjective rightDualEquiv _
    exact (dualRetract rightDualEquiv retractSimple1Omega2).injective
  · exact ⟨_, rightDualStep exactSimple2Omega1
      (rightDualStep exactSimple2Omega2 (.zero _)), Or.inr
      ⟨_, _, s33, ⟨dualRetract rightDualEquiv retractSimple2Omega2⟩⟩⟩
  · exact ⟨_, rightDualStep exactSimple3Omega1
      (rightDualStep exactSimple3Omega2 (.zero _)), Or.inr
      ⟨_, _, sa3, ⟨dualRetract rightDualEquiv retractSimple3Omega2⟩⟩⟩
  · exact ⟨_, rightDualStep exactSimple4Omega1
      (rightDualStep exactSimple4Omega2 (.zero _)), Or.inr
      ⟨_, _, s23, ⟨dualRetract rightDualEquiv retractSimple4Omega2⟩⟩⟩
  · exact ⟨_, rightDualStep exactSimple5Omega1
      (rightDualStep exactSimple5Omega2 (.zero _)), Or.inr
      ⟨_, _, s33, ⟨dualRetract rightDualEquiv retractSimple5Omega2⟩⟩⟩

lemma witnessOmega2_not_projective : ¬ Projective witnessOmega2.obj.{u} := by
  intro hp
  let S := exactWitnessOmega3.complex.{u}
  letI : Projective S.X₃ := hp
  let s := exactWitnessOmega3.shortExact.splittingOfProjective
  let x : S.X₁ := vec 4 (1 : Fin 4).castSucc
  let y : S.X₂ := vec 9 (3 : Fin 9).castSucc
  have hi : S.f x = (atom 15 : A.{u}) • y := by
    change lifted (parsedMat #[264, 4096, 16416, 65536]) (vec 4 (1 : Fin 4).castSucc) =
      proj15.action (atom 15) (vec 9 (3 : Fin 9).castSucc)
    rw [proj15.action_atom, proj15.pathEnd_vec]
    change _ = vec 9 (6 : Fin 9).castSucc
    funext j
    apply ULift.ext
    rw [lifted_vec_down, vec_down]
    revert j
    decide +kernel
  have hz : witnessOmega3.pathEnd 15 = (0 : Module.End F.{u} (Space.{u} 4)) := by
    apply (vecBasis 4).ext
    intro j
    rw [← vec_cast j, witnessOmega3.pathEnd_vec]
    have he : witnessOmega3.step 15 j.castSucc = Fin.last 4 := by
      revert j
      decide +kernel
    rw [he, vec_last, LinearMap.zero_apply]
  have h := congrArg (fun f : S.X₁ ⟶ S.X₁ => f x) s.f_r
  change s.r (S.f x) = x at h
  rw [hi, map_smul] at h
  change witnessOmega3.action (atom 15) (s.r y) = x at h
  rw [witnessOmega3.action_atom, hz] at h
  change (0 : Space.{u} 4) = (show Space.{u} 4 from x) at h
  have e := congrFun (show (0 : Space.{u} 4) = x from h) 1
  change (0 : F.{u}) = vec 4 (1 : Fin 4).castSucc 1 at e
  rw [vec_cast, vecBasis, Pi.basisFun_apply, Pi.single_eq_same] at e
  exact zero_ne_one e

lemma witness_dimension : projectiveDimension witness.obj.{u} = (3 : WithBot ℕ∞) := by
  apply le_antisymm
  · apply (projectiveDimension_le_iff _ 3).mpr
    apply (exactWitnessOmega1.shortExact.hasProjectiveDimensionLT_X₃_iff 2 (show Projective proj5.obj.{u} from inferInstance)).mpr
    apply (exactWitnessOmega2.shortExact.hasProjectiveDimensionLT_X₃_iff 1 (show Projective proj4.obj.{u} from inferInstance)).mpr
    apply (exactWitnessOmega3.shortExact.hasProjectiveDimensionLT_X₃_iff 0 (show Projective proj15.obj.{u} from inferInstance)).mpr
    exact projective_iff_hasProjectiveDimensionLT_one.mp retractWitnessOmega3.projective
  · apply (projectiveDimension_ge_iff _ 3).mpr
    intro h
    apply witnessOmega2_not_projective
    apply projective_iff_hasProjectiveDimensionLT_one.mpr
    exact (exactWitnessOmega2.shortExact.hasProjectiveDimensionLT_X₃_iff 0 (show Projective proj4.obj.{u} from inferInstance)).mp
      ((exactWitnessOmega1.shortExact.hasProjectiveDimensionLT_X₃_iff 1 (show Projective proj5.obj.{u} from inferInstance)).mp h)

lemma witness_finite : Module.Finite A.{u} witness.obj.{u} := by
  letI : Finite witness.obj.{u} := inferInstanceAs (Finite (Space.{u} 3))
  exact ⟨⟨Set.finite_univ.toFinset, by simp⟩⟩

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory CategoryTheory.Limits Module LinearMap MulOpposite

universe u

noncomputable section

lemma simpleAction (v : Fin 5) (a : Fin 24) :
    (simpleRep v).action (atom a) (vec 1 (0 : Fin 1).castSucc) =
      if a = vert v then vec 1 (0 : Fin 1).castSucc else 0 := by
  rw [RepData.action_atom, RepData.pathEnd_vec]
  have h : (simpleRep v).step a (0 : Fin 1).castSucc =
      if a = vert v then (0 : Fin 1).castSucc else Fin.last 1 := by
    revert a
    fin_cases v <;> decide +kernel
  rw [h]
  split
  · rfl
  · exact vec_last _

lemma simpleEmbedding (M : ModuleCat.{u} (A.{u})ᵐᵒᵖ) (m : M) (hm : m ≠ 0) :
    ∃ (v : Fin 5) (f : simples.{u} v ⟶ M), Function.Injective f := by
  obtain ⟨v, x, hx, hv, hp⟩ := maximalPathVector M m hm
  have hpath (a : Fin 24) : op (atom a) • x = if a = vert v then x else 0 := by
    by_cases h : a.val < 5
    · let w : Fin 5 := ⟨a.val, h⟩
      have hw : vert w = a := Fin.ext rfl
      rw [← hw, hv]
      have he : (vert w = vert v) ↔ w = v :=
        ⟨fun e => Fin.ext (congrArg (fun t : Fin 24 => t.val) e), congrArg vert⟩
      simp only [he]
    · rw [hp a (by omega), if_neg]
      intro e
      exact h (e ▸ (show (vert v).val < 5 from v.isLt))
  let e : (simpleRep v).obj.{u} := vec 1 (0 : Fin 1).castSucc
  let f : simples.{u} v ⟶ M := ModuleCat.ofHom (X := simples v) (Y := M)
    { toFun := fun g => g e • (show restricted F.{u} M from x)
      map_add' := by
        intro g h
        change (g e + h e) • (show restricted F.{u} M from x) =
          g e • (show restricted F.{u} M from x) + h e • (show restricted F.{u} M from x)
        rw [add_smul]
      map_smul' := by
        intro a g
        let p := simpleRep v
        let L : A.{u} →ₗ[F.{u}] restricted F.{u} M :=
          (((asLinear g).comp (repRestrictedIso p).toLinearMap).comp
            ((LinearMap.applyₗ (vec 1 (0 : Fin 1).castSucc)).comp p.action)).smulRight x
        let R : A.{u} →ₗ[F.{u}] restricted F.{u} M :=
          opActionLinear (g e • (show restricted F.{u} M from x))
        change L a.unop = R a.unop
        refine onBasis L R (fun j => ?_) a.unop
        change g (p.action (atom j.castSucc) e) • (show restricted F.{u} M from x) =
          op (atom j.castSucc) • (g e • (show restricted F.{u} M from x))
        change _ = rho M (op (atom j.castSucc)) (g e • (show restricted F.{u} M from x))
        rw [map_smul]
        change g ((simpleRep v).action (atom j.castSucc) e) •
          (show restricted F.{u} M from x) =
          g e • (show restricted F.{u} M from op (atom j.castSucc) • x)
        rw [show e = vec 1 (0 : Fin 1).castSucc from rfl, simpleAction, hpath]
        split
        · rfl
        · change (asLinear g) 0 • (show restricted F.{u} M from x) =
            g (vec 1 (0 : Fin 1).castSucc) • (0 : restricted F.{u} M)
          rw [map_zero, zero_smul, smul_zero] }
  refine ⟨v, f, ?_⟩
  intro g h he
  change g e • (show restricted F.{u} M from x) =
    h e • (show restricted F.{u} M from x) at he
  have he' : g e = h e := by
    letI : Module F.{u} M := inferInstanceAs (Module F.{u} (restricted F.{u} M))
    exact smul_left_injective F.{u} hx he
  change asLinear g = asLinear h
  let E := repRestrictedIso (simpleRep v)
  have heq : (asLinear g).comp E.toLinearMap = (asLinear h).comp E.toLinearMap := by
    apply (vecBasis 1).ext
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    rw [← vec_cast]
    exact he'
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := E.surjective y
  exact DFunLike.congr_fun heq z

lemma simpleComposition (M : ModuleCat.{u} (A.{u})ᵐᵒᵖ) (hM : Finite M) :
    IsZero M ∨ ∃ (v : Fin 5) (S : ShortComplex (ModuleCat.{u} (A.{u})ᵐᵒᵖ)),
      S.X₁ = simples.{u} v ∧ S.X₂ = M ∧ Finite S.X₃ ∧
        Nat.card S.X₃ < Nat.card M ∧ S.ShortExact := by
  classical
  by_cases h : ∀ m : M, m = 0
  · left
    exact ModuleCat.isZero_iff_subsingleton.mpr (subsingleton_of_forall_eq 0 h)
  right
  push Not at h
  obtain ⟨m, hm⟩ := h
  obtain ⟨v, f, hf⟩ := simpleEmbedding M m hm
  let q := f.hom.range.mkQ
  let S := ModuleCat.shortComplexOfCompEqZero f.hom q
    f.hom.exact_map_mkQ_range.linearMap_comp_eq_zero
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  letI : Finite S.X₃ := Finite.of_surjective q hq
  refine ⟨v, S, rfl, rfl, inferInstance, ?_,
    ModuleCat.shortComplex_shortExact S f.hom.exact_map_mkQ_range hf hq⟩
  have hni : ¬ Function.Injective q := by
    intro hi
    have hker : LinearMap.ker q = ⊥ := LinearMap.ker_eq_bot.mpr hi
    have hrange : LinearMap.range f.hom = ⊥ := (Submodule.ker_mkQ _).symm.trans hker
    have hzero : f.hom = 0 := LinearMap.range_eq_bot.mp hrange
    let g : simples.{u} v :=
      (show Space.{u} 1 →ₗ[F.{u}] F.{u} from LinearMap.proj (0 : Fin 1)).comp
      (repRestrictedIso (simpleRep v)).symm.toLinearMap
    have hg : g = 0 := hf (by change f.hom g = f.hom 0; rw [hzero, LinearMap.zero_apply, LinearMap.zero_apply])
    have hh := congrArg (fun t : simples.{u} v => t (vec 1 (0 : Fin 1).castSucc)) hg
    change vec 1 (0 : Fin 1).castSucc 0 = (0 : F.{u}) at hh
    rw [vec_cast, vecBasis, Pi.basisFun_apply, Pi.single_eq_same] at hh
    exact one_ne_zero hh
  letI : Fintype M := Fintype.ofFinite M
  letI : Fintype S.X₃ := Fintype.ofFinite S.X₃
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective q hq hni

lemma opposite_bound (M : ModuleCat.{u} (A.{u})ᵐᵒᵖ) (hM : Module.Finite (A.{u})ᵐᵒᵖ M)
    (hd : projectiveDimension M ≠ ⊤) : HasProjectiveDimensionLT M 3 := by
  letI := hM
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff M).mp hd
  letI : Finite (A.{u})ᵐᵒᵖ := Finite.of_injective unop unop_injective
  apply boundOfDelooping (fun X : ModuleCat.{u} (A.{u})ᵐᵒᵖ => Finite X) finitePresentation
    simples (fun X => Nat.card X) simpleDelooping simpleComposition M (finiteCarrier M) n
  letI : HasProjectiveDimensionLT M (n + 1) := hn
  exact hasProjectiveDimensionLT_of_ge M (n + 1) (n + 3) (by omega)

end
end QF3Counterexample

namespace QF3Counterexample

open CategoryTheory OMA.S_mo_260875

universe u v

-- The finite certificates give a regular embedding, a length-three
-- projective dimension witness, and the bound from the five simples.
lemma certificates :
    IsQF3 A.{u} ∧
    (∃ M : ModuleCat.{u} A.{u}, Module.Finite A.{u} M ∧ projectiveDimension M = 3) ∧
    (∀ M : ModuleCat.{u} (A.{u})ᵐᵒᵖ, Module.Finite (A.{u})ᵐᵒᵖ M →
      projectiveDimension M ≠ ⊤ → HasProjectiveDimensionLT M 3) := by
  exact ⟨envelope_qf3, ⟨witness.obj, witness_finite, witness_dimension⟩, opposite_bound⟩

lemma separates :
    IsQF3 A.{u} ∧ finitisticDimension A.{u} ≠ finitisticDimension (A.{u})ᵐᵒᵖ := by
  obtain ⟨hqf, ⟨M, hfin, hdim⟩, hbound⟩ := certificates.{u}
  refine ⟨hqf, ?_⟩
  have hleft : (3 : WithBot ℕ∞) ≤ finitisticDimension A.{u} :=
    le_sSup (⟨M, hfin, by rw [hdim]; decide, hdim⟩ : _)
  have hright : finitisticDimension (A.{u})ᵐᵒᵖ ≤ (2 : WithBot ℕ∞) := by
    apply sSup_le
    rintro d ⟨N, hN, hNtop, rfl⟩
    exact (projectiveDimension_le_iff N 2).mpr (hbound N hN hNtop)
  intro h
  exact (by decide : ¬ (3 : WithBot ℕ∞) ≤ 2) (hleft.trans (h ▸ hright))

end QF3Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260875.main) := by
  intro h
  letI : Algebra (ULift (ZMod 3)) QF3Counterexample.A :=
    Algebra.compHom _ (ULift.ringEquiv.symm.toRingHom.comp ULift.ringEquiv.toRingHom)
  letI : Module.Finite (ULift (ZMod 3)) QF3Counterexample.A :=
    ⟨⟨Set.finite_univ.toFinset, by simp⟩⟩
  exact QF3Counterexample.separates.2 (h (ULift (ZMod 3)) QF3Counterexample.A
    QF3Counterexample.separates.1)
