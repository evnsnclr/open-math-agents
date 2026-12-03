import OMAStatements.S_mo_253150

-- Crux: For every field k, every natural n, and every polynomial p in the
-- entries of an n by n matrix over k, there exist a natural m and a polynomial
-- q in the same variables such that for every invertible n by n matrix A over k,
-- q(A) = det(A)^m * p(A⁻¹).

open MvPolynomial
open OMA.S_mo_253150 (zariskiTopology)
open scoped Topology Pointwise commutatorElement

private abbrev ZGL (n : ℕ) (k : Type*) [Field k] :=
  Matrix.GeneralLinearGroup (Fin n) k

private abbrev CoordinatePolynomial (n : ℕ) (k : Type*) [Field k] :=
  MvPolynomial (Fin n × Fin n) k

private noncomputable def variableMatrix (n : ℕ) (k : Type*) [Field k] :
    Matrix (Fin n) (Fin n) (CoordinatePolynomial n k) :=
  Matrix.of fun i j => X (i, j)

private noncomputable def evalAt {n : ℕ} {k : Type*} [Field k] (A : ZGL n k) :
    CoordinatePolynomial n k →+* k :=
  MvPolynomial.eval (fun ij => A ij.1 ij.2)

private theorem eval_variableMatrix {n : ℕ} {k : Type*} [Field k] (A : ZGL n k) :
    (evalAt A).mapMatrix (variableMatrix n k) = A.val := by
  ext i j
  simp [variableMatrix, evalAt]

private theorem eval_adjugate {n : ℕ} {k : Type*} [Field k] (A : ZGL n k) :
    (evalAt A).mapMatrix (variableMatrix n k).adjugate = A.val.det • (A⁻¹).val := by
  rw [RingHom.map_adjugate, eval_variableMatrix]
  change A.val.adjugate = A.val.det • ((↑A⁻¹ : Matrix (Fin n) (Fin n) k))
  rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Ring.inverse_eq_inv, smul_smul,
    mul_inv_cancel₀ A.det_ne_zero, one_smul]

private def HasPolynomialNumerators {n : ℕ} {k : Type*} [Field k] (f : ZGL n k → ZGL n k) :
    Prop :=
  ∃ (d : ℕ) (B : Matrix (Fin n) (Fin n) (CoordinatePolynomial n k)),
    ∀ A, (evalAt A).mapMatrix B = A.val.det ^ d • (f A).val

private theorem clearDenominators {n : ℕ} {k : Type*} [Field k]
    {f : ZGL n k → ZGL n k} (hf : HasPolynomialNumerators f) (p : CoordinatePolynomial n k) :
    ∃ (m : ℕ) (q : CoordinatePolynomial n k),
      ∀ A, evalAt A q = A.val.det ^ m * evalAt (f A) p := by
  obtain ⟨d, B, hB⟩ := hf
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨0, C c, fun A => by simp [evalAt]⟩
  | add p r hp hr =>
    obtain ⟨i, q, hq⟩ := hp
    obtain ⟨j, s, hs⟩ := hr
    refine ⟨i + j, (variableMatrix n k).det ^ j * q + (variableMatrix n k).det ^ i * s,
      fun A => ?_⟩
    simp only [map_add, map_mul, map_pow, RingHom.map_det, eval_variableMatrix, hq A, hs A,
      pow_add]
    ring
  | mul_X p ij hp =>
    obtain ⟨m, q, hq⟩ := hp
    refine ⟨m + d, q * B ij.1 ij.2, fun A => ?_⟩
    have hEntry : evalAt A (B ij.1 ij.2) =
        A.val.det ^ d * evalAt (f A) (X ij) := by
      simpa [evalAt, RingHom.mapMatrix_apply, Matrix.smul_apply, smul_eq_mul] using
        congrArg (fun M : Matrix (Fin n) (Fin n) k => M ij.1 ij.2) (hB A)
    simp only [map_mul, hq A, hEntry, pow_add]
    ring

private theorem HasPolynomialNumerators.id {n : ℕ} {k : Type*} [Field k] :
    HasPolynomialNumerators (id : ZGL n k → ZGL n k) :=
  ⟨0, variableMatrix n k, fun A => by
    simpa only [pow_zero, one_smul, id_eq] using eval_variableMatrix A⟩

private theorem HasPolynomialNumerators.const {n : ℕ} {k : Type*} [Field k] (a : ZGL n k) :
    HasPolynomialNumerators (fun _ : ZGL n k => a) :=
  ⟨0, a.val.map C, fun A => by
    ext i j
    simp [evalAt, RingHom.mapMatrix_apply]⟩

private theorem HasPolynomialNumerators.inv {n : ℕ} {k : Type*} [Field k] :
    HasPolynomialNumerators (fun A : ZGL n k => A⁻¹) :=
  ⟨1, (variableMatrix n k).adjugate, fun A => by simpa using eval_adjugate A⟩

private theorem HasPolynomialNumerators.mul {n : ℕ} {k : Type*} [Field k]
    {f g : ZGL n k → ZGL n k} (hf : HasPolynomialNumerators f)
    (hg : HasPolynomialNumerators g) : HasPolynomialNumerators (fun A => f A * g A) := by
  obtain ⟨d, B, hB⟩ := hf
  obtain ⟨e, D, hD⟩ := hg
  refine ⟨d + e, B * D, fun A => ?_⟩
  rw [map_mul, hB A, hD A, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_add]
  rfl

private theorem HasPolynomialNumerators.continuous {n : ℕ} {k : Type*} [Field k]
    {f : ZGL n k → ZGL n k} (hf : HasPolynomialNumerators f) :
    Continuous[zariskiTopology n k, zariskiTopology n k] f := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨p, rfl⟩
  obtain ⟨m, q, hq⟩ := clearDenominators hf p
  have hpre : f ⁻¹' {A | evalAt A p ≠ 0} = {A | evalAt A q ≠ 0} := by
    ext A
    change (evalAt (f A) p ≠ 0) ↔ evalAt A q ≠ 0
    rw [hq A]
    simp [A.det_ne_zero]
  change IsOpen[zariskiTopology n k] (f ⁻¹' {A | evalAt A p ≠ 0})
  rw [hpre]
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, rfl⟩

private theorem zariskiT1 (n : ℕ) (k : Type*) [Field k] :
    @T1Space (ZGL n k) (zariskiTopology n k) := by
  letI := zariskiTopology n k
  constructor
  intro a
  have h : ({a} : Set (ZGL n k)) =
      ⋂ ij : Fin n × Fin n, {b | b ij.1 ij.2 = a ij.1 ij.2} := by
    ext b
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact (Matrix.GeneralLinearGroup.ext_iff b a).trans
      ⟨fun h ij => h _ _, fun h i j => h (i, j)⟩
  rw [h]
  apply isClosed_iInter
  intro ij
  apply isOpen_compl_iff.mp
  have hOpen : IsOpen[zariskiTopology n k]
      {b : ZGL n k | evalAt b (X ij - C (a ij.1 ij.2)) ≠ 0} :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨_, rfl⟩
  change IsOpen[zariskiTopology n k] {b : ZGL n k | b ij.1 ij.2 ≠ a ij.1 ij.2}
  simpa only [evalAt, map_sub, eval_X, eval_C, sub_ne_zero] using hOpen

section
variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
  [ContinuousInv Γ]

private def subgroupClosure (S : Subgroup Γ) : Subgroup Γ :=
  { S.toSubmonoid.topologicalClosure with
    carrier := closure (S : Set Γ)
    inv_mem' := fun {g} hg => by
      simpa only [← Set.mem_inv, inv_closure, inv_coe_set] using hg }

private theorem commutator_closure_le (S : Subgroup Γ)
    (hcomm : ∀ b : Γ, Continuous (fun a : Γ => ⁅a, b⁆)) :
    ⁅subgroupClosure S, subgroupClosure S⁆ ≤ subgroupClosure ⁅S, S⁆ := by
  have hleft (a : Γ) : Continuous (fun b : Γ => ⁅a, b⁆) := by
    have h : Continuous (fun b : Γ => (⁅b, a⁆)⁻¹) := (hcomm a).inv
    simpa only [commutatorElement_inv] using h
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  change ⁅a, b⁆ ∈ closure (↑⁅S, S⁆ : Set Γ)
  have hstep (f : Γ → Γ) (hf : Continuous f)
      (hs : ∀ x ∈ S, f x ∈ closure (↑⁅S, S⁆ : Set Γ))
      {x : Γ} (hx : x ∈ closure (S : Set Γ)) :
      f x ∈ closure (↑⁅S, S⁆ : Set Γ) :=
    closure_minimal (fun x hx => hs x hx) (isClosed_closure.preimage hf) hx
  apply hstep _ (hleft a) _ hb
  intro y hy
  apply hstep _ (hcomm y) _ ha
  intro x hx
  exact subset_closure (Subgroup.commutator_mem_commutator hx hy)

private theorem solvable_subgroupClosure [T1Space Γ] (H : Subgroup Γ)
    (hcomm : ∀ b : Γ, Continuous (fun a : Γ => ⁅a, b⁆))
    (hH : Group.IsSolvable H) : Group.IsSolvable (subgroupClosure H) := by
  let K := subgroupClosure H
  have hSeries (i : ℕ) :
      (derivedSeries K i).map K.subtype ≤
        subgroupClosure ((derivedSeries H i).map H.subtype) := by
    induction i with
    | zero =>
      simp only [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
      exact le_rfl
    | succ i ih =>
      simp only [derivedSeries_succ, Subgroup.map_commutator]
      exact (Subgroup.commutator_mono ih ih).trans (commutator_closure_le _ hcomm)
  obtain ⟨m, hm⟩ := hH.solvable
  refine ⟨m, (Subgroup.map_eq_bot_iff_of_injective (derivedSeries K m)
    K.subtype_injective).mp ?_⟩
  have hBot : subgroupClosure (⊥ : Subgroup Γ) = ⊥ := by
    apply SetLike.coe_injective
    change closure ((⊥ : Subgroup Γ) : Set Γ) = _
    simp
  exact le_bot_iff.mp (by simpa only [hm, Subgroup.map_bot, hBot] using hSeries m)

end

theorem OMA.solution : type_of% @OMA.S_mo_253150.main := by
  intro k _ _ n
  letI := zariskiTopology n k
  intro G _ H hConnected hSolvable
  letI : T1Space (ZGL n k) := zariskiT1 n k
  letI : SeparatelyContinuousMul (ZGL n k) :=
    ⟨fun {a} => ((HasPolynomialNumerators.const a).mul HasPolynomialNumerators.id).continuous,
      fun {a} => (HasPolynomialNumerators.id.mul (HasPolynomialNumerators.const a)).continuous⟩
  letI : ContinuousInv (ZGL n k) := ⟨HasPolynomialNumerators.inv.continuous⟩
  letI : SeparatelyContinuousMul G :=
    Topology.IsInducing.separatelyContinuousMul G.subtype ⟨rfl⟩
  letI : ContinuousInv G :=
    Topology.IsInducing.subtypeVal.continuousInv (map_inv G.subtype)
  have hcomm (b : G) : Continuous (fun a : G => ⁅a, b⁆) := by
    apply continuous_induced_rng.mpr
    change Continuous (fun a : G => ⁅a.val, b.val⁆)
    have hambient : Continuous (fun a : ZGL n k => ⁅a, b.val⁆) := by
      rw [show (fun a : ZGL n k => ⁅a, b.val⁆) =
          (fun a : ZGL n k => a * b.val * a⁻¹ * b.val⁻¹) from rfl]
      exact (((HasPolynomialNumerators.id.mul (HasPolynomialNumerators.const b.val)).mul
        HasPolynomialNumerators.inv).mul (HasPolynomialNumerators.const b.val⁻¹)).continuous
    exact hambient.comp continuous_subtype_val
  exact ⟨subgroupClosure H, rfl, subset_closure, hConnected.closure,
    solvable_subgroupClosure H hcomm hSolvable⟩
