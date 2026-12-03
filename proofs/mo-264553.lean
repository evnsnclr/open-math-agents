import OMAStatements.S_mo_264553

/-
Crux. For every universe-u field k, the octagon Proj toricSurface k with
structure morphism Model.surfaceMap k has modules K and A such that
IsCanonical (Model.surfaceMap k) K, IsLineBundle A,
Nonempty (tensor K A ≅ structureModule (toricSurface k)), IsNef A, and
IsBig (Model.surfaceMap k) A. Here the local generators on each of the eight
vertex charts i have character exponents -anticanonicalExponent i for K
and anticanonicalExponent i for A.
-/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace OMA.Mo264553

abbrev Lattice := ℤ × ℤ

def InOctagon (d : ℕ) (p : Lattice) : Prop :=
  |p.1| ≤ 2 * (d : ℤ) ∧ |p.2| ≤ 2 * (d : ℤ) ∧ |p.1| + |p.2| ≤ 3 * (d : ℤ)

private theorem inOctagon_zero (p : Lattice) : InOctagon 0 p ↔ p = 0 := by
  rcases p with ⟨x, y⟩
  simp [InOctagon, abs_nonpos_iff]
  rintro rfl rfl
  simp

private theorem inOctagon_add {a b : ℕ} {p q : Lattice}
    (hp : InOctagon a p) (hq : InOctagon b q) : InOctagon (a + b) (p + q) := by
  rcases hp with ⟨hp₁, hp₂, hp₃⟩
  rcases hq with ⟨hq₁, hq₂, hq₃⟩
  have h₁ := abs_add_le p.1 q.1
  have h₂ := abs_add_le p.2 q.2
  simp only [InOctagon, Prod.fst_add, Prod.snd_add, Nat.cast_add]
  omega

def OctagonMonoid : AddSubmonoid (ℕ × Lattice) where
  carrier := {p | InOctagon p.1 p.2}
  zero_mem' := (inOctagon_zero 0).2 rfl
  add_mem' := inOctagon_add

abbrev Exponent := OctagonMonoid

def degree : Exponent →+ ℕ :=
  (AddMonoidHom.fst ℕ Lattice).comp OctagonMonoid.subtype

abbrev OctagonRing (k : Type u) [CommRing k] := AddMonoidAlgebra k Exponent

abbrev octagonGrading (k : Type u) [CommRing k] :=
  AddMonoidAlgebra.gradeBy k degree

noncomputable def toricSurface (k : Type u) [Field k] : Scheme.{u} :=
  Proj (octagonGrading k)

private theorem decompose_nonnegative {d : ℕ} {x y : ℤ}
    (hxy : y ≤ x) (hy : 0 ≤ y) (h : InOctagon (d + 1) (x, y)) :
    ∃ a b : Lattice, InOctagon 1 a ∧ InOctagon d b ∧ a + b = (x, y) := by
  have hx : 0 ≤ x := hy.trans hxy
  have hh : x ≤ 2 * ((d : ℤ) + 1) ∧ y ≤ 2 * ((d : ℤ) + 1) ∧
      x + y ≤ 3 * ((d : ℤ) + 1) := by
    simpa [InOctagon, abs_of_nonneg hx, abs_of_nonneg hy] using h
  refine ⟨(min x 2, min y 1), (x - min x 2, y - min y 1), ?_, ?_, ?_⟩
  · have h₁ : 0 ≤ min x 2 := le_min hx (by decide)
    have h₂ : 0 ≤ min y 1 := le_min hy (by decide)
    simp only [InOctagon, Nat.cast_one, abs_of_nonneg h₁, abs_of_nonneg h₂]
    omega
  · have h₁ : 0 ≤ x - min x 2 := sub_nonneg.mpr (min_le_left ..)
    have h₂ : 0 ≤ y - min y 1 := sub_nonneg.mpr (min_le_left ..)
    simp only [InOctagon, abs_of_nonneg h₁, abs_of_nonneg h₂]
    omega
  · ext <;> simp

private theorem inOctagon_swap (d : ℕ) (p : Lattice) :
    InOctagon d p.swap ↔ InOctagon d p := by
  rcases p with ⟨x,y⟩
  simp only [InOctagon, Prod.swap_prod_mk]
  omega

private theorem decompose_first_quadrant {d : ℕ} {x y : ℤ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : InOctagon (d + 1) (x, y)) :
    ∃ a b : Lattice, InOctagon 1 a ∧ InOctagon d b ∧ a + b = (x, y) := by
  rcases le_total y x with hxy | hyx
  · exact decompose_nonnegative hxy hy h
  · obtain ⟨a,b,ha,hb,hab⟩ :=
      decompose_nonnegative hyx hx ((inOctagon_swap _ (x,y)).2 h)
    exact ⟨a.swap, b.swap, (inOctagon_swap _ _).2 ha, (inOctagon_swap _ _).2 hb,
      congrArg Prod.swap hab⟩

private theorem decompose_octagon {d : ℕ} {p : Lattice} (h : InOctagon (d + 1) p) :
    ∃ a b : Lattice, InOctagon 1 a ∧ InOctagon d b ∧ a + b = p := by
  rcases p with ⟨x,y⟩
  have h' : InOctagon (d + 1) (|x|, |y|) := by simpa [InOctagon] using h
  obtain ⟨⟨a₁,a₂⟩, ⟨b₁,b₂⟩, ha, hb, hab⟩ :=
    decompose_first_quadrant (abs_nonneg x) (abs_nonneg y) h'
  have hx : a₁ + b₁ = |x| := congrArg Prod.fst hab
  have hy : a₂ + b₂ = |y| := congrArg Prod.snd hab
  refine ⟨(if 0 ≤ x then a₁ else -a₁, if 0 ≤ y then a₂ else -a₂),
    (if 0 ≤ x then b₁ else -b₁, if 0 ≤ y then b₂ else -b₂), ?_, ?_, ?_⟩
  · simpa [InOctagon, apply_ite abs] using ha
  · simpa [InOctagon, apply_ite abs] using hb
  · ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> split
    · simpa [abs_of_nonneg ‹0 ≤ x›] using hx
    · simp only [abs_of_nonpos (le_of_not_ge ‹¬ 0 ≤ x›)] at hx
      omega
    · simpa [abs_of_nonneg ‹0 ≤ y›] using hy
    · simp only [abs_of_nonpos (le_of_not_ge ‹¬ 0 ≤ y›)] at hy
      omega

private def exponent (n : ℕ) (p : Lattice) (h : InOctagon n p) : Exponent :=
  ⟨(n,p), h⟩

private def degreeOnePoint (i j : Fin 5) : Lattice :=
  ((i.val : ℤ) - 2, (j.val : ℤ) - 2)

private instance (d : ℕ) (p : Lattice) : Decidable (InOctagon d p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def generator (i j : Fin 5) : Exponent :=
  if h : InOctagon 1 (degreeOnePoint i j) then exponent 1 _ h
  else exponent 1 0 (by decide)

private theorem generator_eq {p : Lattice} (hp : InOctagon 1 p) :
    ∃ i j, generator i j = exponent 1 p hp := by
  have hx : |p.1| ≤ 2 := hp.1
  have hy : |p.2| ≤ 2 := hp.2.1
  rw [abs_le] at hx hy
  let i : Fin 5 := ⟨(p.1 + 2).toNat, by omega⟩
  let j : Fin 5 := ⟨(p.2 + 2).toNat, by omega⟩
  have h : degreeOnePoint i j = p := by
    apply Prod.ext <;> simp only [degreeOnePoint, i, j] <;> omega
  use i, j
  simp [generator, h, hp]

private def projGenerator (i : Fin 25) : Exponent :=
  generator ⟨i.val / 5, by omega⟩ ⟨i.val % 5, by omega⟩

private theorem projGenerator_eq {p : Lattice} (hp : InOctagon 1 p) :
    ∃ i, projGenerator i = exponent 1 p hp := by
  obtain ⟨i, j, hij⟩ := generator_eq hp
  let a : Fin 25 := ⟨5 * i.val + j.val, by omega⟩
  have h₁ : a.val / 5 = i.val := by dsimp [a]; omega
  have h₂ : a.val % 5 = j.val := by dsimp [a]; omega
  refine ⟨a, ?_⟩
  simpa [projGenerator, h₁, h₂] using hij

private theorem degree_projGenerator (i : Fin 25) : degree (projGenerator i) = 1 := by
  unfold projGenerator generator
  split <;> rfl

private noncomputable def monomialMap (k : Type u) [Field k] :
    MvPolynomial (Fin 25) k →ₐ[k] OctagonRing k :=
  MvPolynomial.aeval fun i => AddMonoidAlgebra.single (projGenerator i) 1

private theorem monomialMap_single_surjective (k : Type u) [Field k]
    (d : ℕ) (p : Lattice) (hp : InOctagon d p) (r : k) :
    ∃ f, monomialMap k f = AddMonoidAlgebra.single (exponent d p hp) r := by
  induction d generalizing p with
  | zero =>
    have he := (inOctagon_zero p).1 hp
    subst p
    exact ⟨MvPolynomial.C r, (monomialMap k).commutes r⟩
  | succ d ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := decompose_octagon hp
    obtain ⟨i, hi⟩ := projGenerator_eq ha
    obtain ⟨f, hf⟩ := ih b hb
    refine ⟨MvPolynomial.X i * f, ?_⟩
    rw [map_mul, hf]
    change MvPolynomial.aeval (fun i => AddMonoidAlgebra.single (projGenerator i) (1 : k))
      (MvPolynomial.X i) * _ = _
    rw [MvPolynomial.aeval_X, hi, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    exact Subtype.ext (Prod.ext (Nat.add_comm 1 d) hab)

private theorem monomialMap_surjective (k : Type u) [Field k] :
    Function.Surjective (monomialMap k) := by
  intro f
  induction f using AddMonoidAlgebra.induction with
  | zero => exact ⟨0, map_zero _⟩
  | single_add m r f _ _ ih =>
    obtain ⟨a, ha⟩ := monomialMap_single_surjective k m.val.1 m.val.2 m.property r
    obtain ⟨b, hb⟩ := ih
    exact ⟨a + b, by rw [map_add, ha, hb]; rfl⟩

private theorem octagonGrading_one_pow_le (k : Type u) [Field k] (n : ℕ) :
    (octagonGrading k 1) ^ n ≤ octagonGrading k n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact SetLike.GradedOne.one_mem
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    exact SetLike.mul_mem_graded (ih hx) hy

open scoped Graded in
private noncomputable def gradedMonomialMap (k : Type u) [Field k] :
    MvPolynomial.homogeneousSubmodule (Fin 25) k →+*ᵍ octagonGrading k where
  __ := (monomialMap k).toRingHom
  map_mem {n f} hf := by
    have hOne : (MvPolynomial.homogeneousSubmodule (Fin 25) k 1).map
        (monomialMap k).toLinearMap ≤ octagonGrading k 1 := by
      rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      change MvPolynomial.aeval (fun j => AddMonoidAlgebra.single (projGenerator j) (1 : k))
        (MvPolynomial.X i) ∈ _
      rw [MvPolynomial.aeval_X, ← degree_projGenerator i]
      exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
    rw [← MvPolynomial.homogeneousSubmodule_one_pow] at hf
    have hm := Submodule.mem_map_of_mem (f := (monomialMap k).toLinearMap) hf
    rw [Submodule.map_pow] at hm
    exact octagonGrading_one_pow_le k n (pow_le_pow_left' hOne n hm)


abbrev Chart := Bool × Bool × Bool

private def signEquiv (b : Bool) : ℤ ≃+ ℤ :=
  if b then AddEquiv.neg ℤ else AddEquiv.refl ℤ

@[simp] private theorem signEquiv_true (a : ℤ) : signEquiv true a = -a := rfl
@[simp] private theorem signEquiv_false (a : ℤ) : signEquiv false a = a := rfl
@[simp] private theorem signEquiv_true_symm (a : ℤ) : (signEquiv true).symm a = -a := rfl
@[simp] private theorem signEquiv_false_symm (a : ℤ) : (signEquiv false).symm a = a := rfl

private def symmetry (i : Chart) : Lattice ≃+ Lattice :=
  (if i.2.2 then AddEquiv.prodComm else AddEquiv.refl Lattice).trans
    ((signEquiv i.1).prodCongr (signEquiv i.2.1))

private theorem inOctagon_symmetry (i : Chart) (n : ℕ) (p : Lattice) :
    InOctagon n (symmetry i p) ↔ InOctagon n p := by
  rcases i with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [symmetry, AddEquiv.prodCongr, InOctagon,
      and_assoc, and_left_comm, add_comm]

def vertex (i : Chart) : Lattice := symmetry i (2, 1)

private theorem vertex_inOctagon (i : Chart) : InOctagon 1 (vertex i) := by
  rw [vertex, inOctagon_symmetry]
  norm_num [InOctagon]

def InTangentCone (i : Chart) (p : Lattice) : Prop :=
  let q := (symmetry i).symm p
  q.1 ≤ 0 ∧ q.1 + q.2 ≤ 0

private theorem inOctagon_base_vertex (p : Lattice) :
    (∃ n : ℕ, InOctagon n (p + n • ((2,1) : Lattice))) ↔
      (p.1 ≤ 0 ∧ p.1 + p.2 ≤ 0) := by
  rcases p with ⟨x,y⟩
  constructor
  · rintro ⟨n, hn⟩
    simp only [InOctagon, Prod.fst_add, Prod.snd_add, Prod.smul_mk,
      Int.nsmul_eq_mul] at hn
    have h₁ := le_abs_self (x + (n : ℤ) * 2)
    have h₂ := le_abs_self (y + (n : ℤ) * 1)
    simp only [mul_one] at hn h₂
    exact ⟨by omega, by omega⟩
  · rintro ⟨hx, hxy⟩
    refine ⟨(|x| + |y|).toNat, ?_⟩
    simp only [InOctagon, Prod.fst_add, Prod.snd_add, Prod.smul_mk,
      Int.nsmul_eq_mul, mul_one]
    have h₀ : 0 ≤ |x| + |y| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [Int.toNat_of_nonneg h₀]
    have h₁ := abs_nonneg x
    have h₂ := abs_nonneg y
    have h₃ := le_abs_self x
    have h₄ := neg_le_abs x
    have h₅ := le_abs_self y
    have h₆ := neg_le_abs y
    dsimp at hx hxy
    rw [abs_of_nonneg (by omega : 0 ≤ x + (|x| + |y|) * 2),
      abs_of_nonneg (by omega : 0 ≤ y + (|x| + |y|))]
    omega

private theorem inOctagon_vertex (i : Chart) (p : Lattice) :
    (∃ n : ℕ, InOctagon n (p + n • vertex i)) ↔ InTangentCone i p := by
  rw [InTangentCone, ← inOctagon_base_vertex]
  apply exists_congr
  intro n
  rw [← inOctagon_symmetry i n ((symmetry i).symm p + n • (2, 1))]
  simp only [vertex, map_add, map_nsmul, AddEquiv.apply_symm_apply]

def lineExponent (i : Chart) : Lattice :=
  let q := symmetry i (1, -1)
  ((1 + q.1) / 2, (1 + q.2) / 2)

def anticanonicalExponent (i : Chart) : Lattice := symmetry i (1, 0)

private theorem line_transition_in_tangent (i j : Chart) :
    InTangentCone i (lineExponent j - lineExponent i + (vertex j - vertex i)) ∧
    InTangentCone i (lineExponent i - lineExponent j + (vertex j - vertex i)) := by
  rcases i with ⟨a,b,c⟩
  rcases j with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    unfold InTangentCone <;> decide

private theorem anticanonical_transition_in_tangent (i j : Chart) :
    InTangentCone i (anticanonicalExponent j - anticanonicalExponent i + (vertex j - vertex i)) ∧
    InTangentCone i (anticanonicalExponent i - anticanonicalExponent j + (vertex j - vertex i)) := by
  rcases i with ⟨a,b,c⟩
  rcases j with ⟨d,e,f⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    unfold InTangentCone <;> decide

def InLinePolytope (n : ℕ) (p : Lattice) : Prop :=
  ∀ i : Chart, InTangentCone i (p - n • lineExponent i)

def InAnticanonicalPolytope (n : ℕ) (p : Lattice) : Prop :=
  ∀ i : Chart, InTangentCone i (p - n • anticanonicalExponent i)

theorem inLinePolytope_iff (n : ℕ) (p : Lattice) :
    InLinePolytope n p ↔ 2 * p.1 = n ∧ 2 * p.2 = n := by
  constructor
  · intro h
    have h₀ := h (false,false,false)
    have h₁ := h (true,true,false)
    have h₂ := h (false,true,false)
    have h₃ := h (true,false,false)
    simp [InTangentCone, lineExponent, symmetry, AddEquiv.prodCongr,
      Prod.smul_mk, Int.nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul] at h₀ h₁ h₂ h₃
    omega
  · intro h i
    rcases i with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;>
      simp [InTangentCone, lineExponent, symmetry, AddEquiv.prodCongr,
      Prod.smul_mk, Int.nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul] <;> omega

theorem inAnticanonicalPolytope_iff (n : ℕ) (p : Lattice) :
    InAnticanonicalPolytope n p ↔ |p.1| + |p.2| ≤ n := by
  constructor
  · intro h
    have h₀ := h (false,false,false)
    have h₁ := h (true,true,false)
    have h₂ := h (false,true,false)
    have h₃ := h (true,false,false)
    simp [InTangentCone, anticanonicalExponent, symmetry, AddEquiv.prodCongr,
      Prod.smul_mk, Int.nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul]
      at h₀ h₁ h₂ h₃
    rcases le_total 0 p.1 with hx | hx <;> rcases le_total 0 p.2 with hy | hy
    · rw [abs_of_nonneg hx, abs_of_nonneg hy]; omega
    · rw [abs_of_nonneg hx, abs_of_nonpos hy]; omega
    · rw [abs_of_nonpos hx, abs_of_nonneg hy]; omega
    · rw [abs_of_nonpos hx, abs_of_nonpos hy]; omega
  · intro h i
    have h₀ := abs_nonneg p.1
    have h₁ := abs_nonneg p.2
    have h₂ := le_abs_self p.1
    have h₃ := le_abs_self p.2
    have h₄ := neg_le_abs p.1
    have h₅ := neg_le_abs p.2
    rcases i with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;>
      simp [InTangentCone, anticanonicalExponent, symmetry, AddEquiv.prodCongr,
      Prod.smul_mk, Int.nsmul_eq_mul, Prod.fst_mul, Prod.snd_mul] <;> omega


private theorem exists_vertex_residual {p : Lattice} (hp : InOctagon 1 p) :
    ∃ i : Chart, InOctagon 1 (p + p - vertex i) := by
  rcases p with ⟨x,y⟩
  simp only [InOctagon, Nat.cast_one, mul_one] at hp
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy] at hp
    rcases le_total x y with h | h
    · use (false,false,true)
      simp [vertex, symmetry, AddEquiv.prodCongr, InOctagon, abs_eq_max_neg, max_def]
      split_ifs <;> omega
    · use (false,false,false)
      simp [vertex, symmetry, AddEquiv.prodCongr, InOctagon, abs_eq_max_neg, max_def]
      split_ifs <;> omega
  · rw [abs_of_nonneg hx, abs_of_nonpos hy] at hp
    rcases le_total x (-y) with h | h
    · use (false,true,true)
      simp [vertex, symmetry, AddEquiv.prodCongr, InOctagon, abs_eq_max_neg, max_def]
      split_ifs <;> omega
    · use (false,true,false)
      simp [vertex, symmetry, AddEquiv.prodCongr, InOctagon, abs_eq_max_neg, max_def]
      split_ifs <;> omega
  · rw [abs_of_nonpos hx, abs_of_nonneg hy] at hp
    rcases le_total (-x) y with h | h
    · use (true,false,true)
      simp [vertex, symmetry, AddEquiv.prodCongr, InOctagon, abs_eq_max_neg, max_def]
      split_ifs <;> omega
    · use (true,false,false)
      simp [vertex, symmetry, AddEquiv.prodCongr, InOctagon, abs_eq_max_neg, max_def]
      split_ifs <;> omega
  · rw [abs_of_nonpos hx, abs_of_nonpos hy] at hp
    rcases le_total (-x) (-y) with h | h
    · use (true,true,true)
      simp [vertex, symmetry, AddEquiv.prodCongr, InOctagon, abs_eq_max_neg, max_def]
      split_ifs <;> omega
    · use (true,true,false)
      simp [vertex, symmetry, AddEquiv.prodCongr, InOctagon, abs_eq_max_neg, max_def]
      split_ifs <;> omega

noncomputable def vertexMonomial (k : Type u) [Field k] (i : Chart) : OctagonRing k :=
  AddMonoidAlgebra.single (exponent 1 (vertex i) (vertex_inOctagon i)) 1

private theorem vertexMonomial_mem (k : Type u) [Field k] (i : Chart) :
    vertexMonomial k i ∈ octagonGrading k 1 :=
  AddMonoidAlgebra.single_mem_gradeBy _ _ _

noncomputable def vertexOpen (k : Type u) [Field k] (i : Chart) : (toricSurface k).Opens :=
  Proj.basicOpen (octagonGrading k) (vertexMonomial k i)

theorem iSup_vertexOpen (k : Type u) [Field k] :
    ⨆ i, vertexOpen k i = ⊤ := by
  classical
  refine top_unique fun x hx ↦ TopologicalSpace.Opens.mem_iSup.mpr ?_
  by_contra! h
  have hvertex (i : Chart) : vertexMonomial k i ∈ x.asHomogeneousIdeal.toIdeal :=
    not_not.mp (h i)
  have hone {p : Lattice} (hp : InOctagon 1 p) :
      AddMonoidAlgebra.single (exponent 1 p hp) (1 : k) ∈ x.asHomogeneousIdeal.toIdeal := by
    obtain ⟨i, hi⟩ := exists_vertex_residual hp
    apply x.isPrime.mem_of_pow_mem 2
    have he : exponent 1 p hp + exponent 1 p hp =
        exponent 1 (vertex i) (vertex_inOctagon i) + exponent 1 (p + p - vertex i) hi := by
      apply Subtype.ext
      change (1 + 1, p + p) = (1 + 1, vertex i + (p + p - vertex i))
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    rw [pow_two, AddMonoidAlgebra.single_mul_single, he, one_mul,
      ← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single]
    exact Ideal.mul_mem_right _ _ (hvertex i)
  have hall (n : ℕ) (hn : 0 < n) (p : Lattice) (hp : InOctagon n p) :
      AddMonoidAlgebra.single (exponent n p hp) (1 : k) ∈ x.asHomogeneousIdeal.toIdeal := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    obtain ⟨q,r,hq,hr,hqr⟩ := decompose_octagon hp
    have he : exponent (d + 1) p hp = exponent 1 q hq + exponent d r hr :=
      Subtype.ext (Prod.ext (Nat.add_comm d 1) hqr.symm)
    rw [he, ← one_mul (1 : k), ← AddMonoidAlgebra.single_mul_single]
    exact Ideal.mul_mem_right _ _ (hone hq)
  apply x.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn a ha
  have hag := (AddMonoidAlgebra.mem_gradeBy_iff (R := k) degree n a).mp ha
  rw [← AddMonoidAlgebra.sum_coeff_single a]
  refine Ideal.sum_mem _ fun q hq ↦ ?_
  have hd : degree q = n := hag hq
  have hqp : InOctagon n q.1.2 := hd ▸ q.prop
  have hqe : q = exponent n q.1.2 hqp := Subtype.ext (Prod.ext hd rfl)
  rw [show AddMonoidAlgebra.single q (a.coeff q) =
    AddMonoidAlgebra.single 0 (a.coeff q) * AddMonoidAlgebra.single q 1 by
    simp [AddMonoidAlgebra.single_mul_single]]
  exact Ideal.mul_mem_left _ _ (hqe.symm ▸ hall n hn _ hqp)

section ChartRings

open HomogeneousLocalization

def TangentMonoid (i : Chart) : AddSubmonoid Lattice where
  carrier := {p | InTangentCone i p}
  zero_mem' := by simp [InTangentCone]
  add_mem' := by
    intro a b ha hb
    change InTangentCone i a at ha
    change InTangentCone i b at hb
    change InTangentCone i (a + b)
    simp only [InTangentCone, map_add, Prod.fst_add, Prod.snd_add] at *
    omega

def tangentEquiv (i : Chart) : TangentMonoid i ≃+ (ℕ × ℕ) where
  toFun p :=
    let q := (symmetry i).symm p.1
    ((-q.1).toNat, (-q.1 - q.2).toNat)
  invFun b :=
    ⟨symmetry i (- (b.1 : ℤ), (b.1 : ℤ) - b.2), by
      change InTangentCone i _
      simp only [InTangentCone, AddEquiv.symm_apply_apply, Prod.fst, Prod.snd]
      omega⟩
  left_inv p := by
    have h := p.prop
    change InTangentCone i p.1 at h
    dsimp only [InTangentCone] at h
    apply Subtype.ext
    apply (symmetry i).symm.injective
    rw [AddEquiv.symm_apply_apply]
    apply Prod.ext
    · simp [Int.toNat_of_nonneg (by omega : 0 ≤ -((symmetry i).symm p.1).1)]
    · simp only [Int.toNat_of_nonneg (by omega : 0 ≤ -((symmetry i).symm p.1).1),
        Int.toNat_of_nonneg (by omega : 0 ≤ -((symmetry i).symm p.1).1 - ((symmetry i).symm p.1).2),
        Prod.snd]
      omega
  right_inv b := by
    dsimp only
    simp only [AddEquiv.symm_apply_apply, neg_neg, Prod.fst, Prod.snd]
    apply Prod.ext <;> simp <;> omega
  map_add' p q := by
    have hp := p.prop
    have hq := q.prop
    change InTangentCone i p.1 at hp
    change InTangentCone i q.1 at hq
    dsimp only [InTangentCone] at hp hq
    change ((-((symmetry i).symm (p.1 + q.1)).1).toNat,
        (-((symmetry i).symm (p.1 + q.1)).1 - ((symmetry i).symm (p.1 + q.1)).2).toNat) = _
    simp only [map_add, Prod.fst_add, Prod.snd_add]
    apply Prod.ext <;> change _ = _ + _ <;> omega

private def gradedGroupEmbedding : Exponent →+ (ℤ × Lattice) where
  toFun p := ((degree p : ℤ), p.1.2)
  map_zero' := rfl
  map_add' p q := by
    apply Prod.ext
    · change ((p.1.1 + q.1.1 : ℕ) : ℤ) = (p.1.1 : ℤ) + q.1.1
      exact Int.natCast_add _ _
    · rfl

private theorem gradedGroupEmbedding_injective : Function.Injective gradedGroupEmbedding := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · exact Int.ofNat_inj.mp (congrArg Prod.fst h)
  · exact congrArg (fun a : ℤ × Lattice ↦ a.2) h

abbrev GradedLaurent (k : Type u) [Field k] := AddMonoidAlgebra k (ℤ × Lattice)

private noncomputable def intoGradedLaurent (k : Type u) [Field k] :
    OctagonRing k →+* GradedLaurent k :=
  (AddMonoidAlgebra.mapDomainAlgHom k k gradedGroupEmbedding).toRingHom

private theorem intoGradedLaurent_single (k : Type u) [Field k] (p : Exponent) (r : k) :
    intoGradedLaurent k (.single p r) = .single (gradedGroupEmbedding p) r :=
  AddMonoidAlgebra.mapDomain_single

private theorem intoGradedLaurent_injective (k : Type u) [Field k] :
    Function.Injective (intoGradedLaurent k) :=
  AddMonoidAlgebra.mapDomain_injective gradedGroupEmbedding_injective

private theorem vertexMonomial_isUnit (k : Type u) [Field k] (i : Chart) :
    IsUnit (intoGradedLaurent k (vertexMonomial k i)) := by
  rw [vertexMonomial, intoGradedLaurent_single]
  let p : ℤ × Lattice := (1, vertex i)
  change IsUnit (AddMonoidAlgebra.single p (1 : k))
  refine IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-p) 1) ?_
  simp [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]

abbrev VertexRing (k : Type u) [Field k] (i : Chart) :=
  HomogeneousLocalization.Away (octagonGrading k) (vertexMonomial k i)

noncomputable def chartRingMap (k : Type u) [Field k] (i : Chart) :
    VertexRing k i →+* GradedLaurent k :=
  (IsLocalization.Away.lift (S := Localization (Submonoid.powers (vertexMonomial k i)))
    (vertexMonomial k i) (vertexMonomial_isUnit k i)).comp (algebraMap _ _)

theorem chartRingMap_injective (k : Type u) [Field k] (i : Chart) :
    Function.Injective (chartRingMap k i) := by
  let f := vertexMonomial k i
  let F := IsLocalization.Away.lift (S := Localization (Submonoid.powers f)) f
    (vertexMonomial_isUnit k i)
  have hF : Function.Injective F := by
    change Function.Injective (IsLocalization.lift _)
    refine (IsLocalization.lift_injective_iff _).mpr fun a b ↦ ⟨?_, ?_⟩
    · intro h
      have he := congrArg F h
      simpa only [F, IsLocalization.Away.lift_eq] using he
    · intro h
      exact congrArg _ (intoGradedLaurent_injective k h)
  exact hF.comp (HomogeneousLocalization.val_injective _)

private def tangentGroupEmbedding (i : Chart) : TangentMonoid i →+ ℤ × Lattice where
  toFun p := (0, p.1)
  map_zero' := rfl
  map_add' _ _ := rfl

private noncomputable def tangentIntoGradedLaurent (k : Type u) [Field k] (i : Chart) :
    AddMonoidAlgebra k (TangentMonoid i) →+* GradedLaurent k :=
  (AddMonoidAlgebra.mapDomainAlgHom k k (tangentGroupEmbedding i)).toRingHom

private theorem tangentIntoGradedLaurent_single (k : Type u) [Field k] (i : Chart)
    (p : TangentMonoid i) (r : k) :
    tangentIntoGradedLaurent k i (.single p r) = .single (0, p.1) r :=
  AddMonoidAlgebra.mapDomain_single

private theorem tangentIntoGradedLaurent_injective (k : Type u) [Field k] (i : Chart) :
    Function.Injective (tangentIntoGradedLaurent k i) :=
  AddMonoidAlgebra.mapDomain_injective fun p q h ↦ Subtype.ext (congrArg Prod.snd h)

private theorem vertexMonomial_pow_image (k : Type u) [Field k] (i : Chart) (n : ℕ) :
    intoGradedLaurent k ((vertexMonomial k i)^n) =
      AddMonoidAlgebra.single ((n : ℤ), n • vertex i) 1 := by
  rw [map_pow, vertexMonomial, intoGradedLaurent_single, AddMonoidAlgebra.single_pow]
  congr 1
  · apply Prod.ext
    · simp [gradedGroupEmbedding, Prod.smul_mk, Int.nsmul_eq_mul, degree, exponent]
    · rfl
  · exact one_pow n

private theorem chartRingMap_mk_iff {k : Type u} [Field k] (i : Chart)
    (n : ℕ) (a : OctagonRing k)
    (ha : a ∈ octagonGrading k (n • (1 : ℕ))) (b : GradedLaurent k) :
    chartRingMap k i (Away.mk _ (vertexMonomial_mem k i) n a ha) = b ↔
      intoGradedLaurent k a = intoGradedLaurent k ((vertexMonomial k i)^n) * b := by
  let f := vertexMonomial k i
  let F := IsLocalization.Away.lift (S := Localization (Submonoid.powers f)) f
    (vertexMonomial_isUnit k i)
  change F (Localization.mk a ⟨f^n, n, rfl⟩) = b ↔ _
  rw [Localization.mk_eq_mk']
  exact IsLocalization.lift_mk'_spec _ a b _

private theorem chartRingMap_range {k : Type u} [Field k] (i : Chart) :
    (chartRingMap k i).range = (tangentIntoGradedLaurent k i).range := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨n,a,ha,rfl⟩ := Away.mk_surjective _ (vertexMonomial_mem k i) x
    have hgrade : a ∈ octagonGrading k n := by simpa using ha
    have hd (q : Exponent) (hq : q ∈ a.coeff.support) : degree q = n :=
      (AddMonoidAlgebra.mem_gradeBy_iff (R := k) degree n a).mp hgrade hq
    let t (q : Exponent) (hq : q ∈ a.coeff.support) : TangentMonoid i :=
      ⟨q.1.2 - n • vertex i, (inOctagon_vertex i _).mp ⟨n, by
        rw [sub_add_cancel]
        exact hd q hq ▸ q.prop⟩⟩
    let c := ∑ q ∈ a.coeff.support.attach,
      AddMonoidAlgebra.single (t q.1 q.2) (a.coeff q.1)
    refine ⟨c, ?_⟩
    symm
    apply (chartRingMap_mk_iff i n a ha _).2
    rw [vertexMonomial_pow_image]
    have ha_sum : a = ∑ q ∈ a.coeff.support.attach, AddMonoidAlgebra.single q.1 (a.coeff q.1) :=
      (AddMonoidAlgebra.sum_coeff_single a).symm.trans
        (Finset.sum_attach a.coeff.support (fun q ↦ AddMonoidAlgebra.single q (a.coeff q))).symm
    conv_lhs => rw [congrArg (intoGradedLaurent k) ha_sum]
    simp only [c, map_sum, Finset.mul_sum, intoGradedLaurent_single,
      tangentIntoGradedLaurent_single, AddMonoidAlgebra.single_mul_single, one_mul]
    apply Finset.sum_congr rfl
    intro q _
    congr 1
    apply Prod.ext
    · change (degree q.1 : ℤ) = (n : ℤ) + 0
      simp [hd q.1 q.2]
    · change q.1.1.2 = n • vertex i + (q.1.1.2 - n • vertex i)
      abel
  · intro y hy
    obtain ⟨z, rfl⟩ := hy
    induction z using AddMonoidAlgebra.induction with
    | zero => simpa only [map_zero] using (chartRingMap k i).range.zero_mem
    | single_add p r z _ _ ih =>
      rw [map_add]
      apply (chartRingMap k i).range.add_mem _ ih
      obtain ⟨n, hn⟩ := (inOctagon_vertex i p.1).mpr p.prop
      let q := exponent n (p.1 + n • vertex i) hn
      have hq : AddMonoidAlgebra.single q r ∈ octagonGrading k (n • (1 : ℕ)) := by
        have hdeg : degree q = n := rfl
        rw [nsmul_eq_mul, mul_one, ← hdeg]
        exact AddMonoidAlgebra.single_mem_gradeBy degree q r
      refine ⟨Away.mk _ (vertexMonomial_mem k i) n (.single q r) hq, ?_⟩
      apply (chartRingMap_mk_iff i n _ hq _).2
      rw [vertexMonomial_pow_image, intoGradedLaurent_single,
        tangentIntoGradedLaurent_single, AddMonoidAlgebra.single_mul_single, one_mul]
      change AddMonoidAlgebra.single ((n : ℤ), p.1 + n • vertex i) r =
        AddMonoidAlgebra.single ((n : ℤ) + 0, n • vertex i + p.1) r
      rw [add_zero, add_comm (n • vertex i)]

noncomputable def vertexRingEquiv (k : Type u) [Field k] (i : Chart) :
    VertexRing k i ≃+* AddMonoidAlgebra k (TangentMonoid i) := by
  let f := chartRingMap k i
  let g := tangentIntoGradedLaurent k i
  let e₁ := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ chartRingMap_injective k i (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let e₂ := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h ↦ tangentIntoGradedLaurent_injective k i (congrArg Subtype.val h),
      g.rangeRestrict_surjective⟩
  exact e₁.trans ((RingEquiv.subringCongr (chartRingMap_range i)).trans e₂.symm)

private noncomputable def tangentPolynomialMonomials (i : Chart) :
    TangentMonoid i ≃+ (Fin 2 →₀ ℕ) :=
  (tangentEquiv i).trans
    (({ toEquiv := finTwoArrowEquiv ℕ, map_add' := fun _ _ ↦ rfl } :
      (Fin 2 → ℕ) ≃+ ℕ × ℕ).symm.trans Finsupp.addEquivFunOnFinite.symm)

noncomputable def vertexRingPolynomial (k : Type u) [Field k] (i : Chart) :
    VertexRing k i ≃+* MvPolynomial (Fin 2) k :=
  (vertexRingEquiv k i).trans (AddMonoidAlgebra.domCongr k k (tangentPolynomialMonomials i)).toRingEquiv

end ChartRings

section ProjectiveMap

open HomogeneousIdeal HomogeneousLocalization Graded
open scoped Graded

variable {R S σ τ : Type u} [CommRing R] [CommRing S]
  [SetLike σ R] [AddSubgroupClass σ R] [SetLike τ S] [AddSubgroupClass τ S]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

private theorem homogeneousPreimage
    (g : 𝒜 →+*ᵍ ℬ) (hg : Function.Surjective g) {n : ℕ} {b : S} (hb : b ∈ ℬ n) :
    ∃ a : R, a ∈ 𝒜 n ∧ g a = b := by
  obtain ⟨a, rfl⟩ := hg b
  refine ⟨(DirectSum.decompose 𝒜 a n : R), (DirectSum.decompose 𝒜 a n).prop, ?_⟩
  rw [GradedRingHom.map_directSumDecompose, DirectSum.decompose_of_mem_same _ hb]

private theorem irrelevant_le_map_of_surjective
    (g : 𝒜 →+*ᵍ ℬ) (hg : Function.Surjective g) :
    irrelevant ℬ ≤ (irrelevant 𝒜).map g := by
  rw [irrelevant_le]
  intro n hn b hb
  obtain ⟨a, ha, rfl⟩ := homogeneousPreimage g hg hb
  exact Ideal.mem_map_of_mem (g : R →+* S) (mem_irrelevant_of_mem 𝒜 hn ha)

private theorem awayMap_surjective
    (g : 𝒜 →+*ᵍ ℬ) (hg : Function.Surjective g) {i : ℕ} {a : R} (ha : a ∈ 𝒜 i) :
    Function.Surjective (Away.map g a) := by
  intro x
  obtain ⟨n, b, hb, rfl⟩ := x.mk_surjective ℬ (map_mem g ha)
  obtain ⟨c, hc, rfl⟩ := homogeneousPreimage g hg hb
  exact ⟨Away.mk 𝒜 ha n c hc, Away.map_mk g a ha n c hc⟩

private theorem projMap_closedImmersion
    (g : 𝒜 →+*ᵍ ℬ) (hg : Function.Surjective g) :
    IsClosedImmersion (Proj.map g (irrelevant_le_map_of_surjective g hg)) := by
  let f := Proj.map g (irrelevant_le_map_of_surjective g hg)
  let U (i : (Proj.affineOpenCover 𝒜).I₀) : (Proj 𝒜).affineOpens :=
    ⟨_, Proj.isAffineOpen_basicOpen 𝒜 _ i.2.2 i.1.2⟩
  have hU : ⨆ i, ((U i).1 : (Proj 𝒜).Opens) = ⊤ := by
    rw [← (Proj.affineOpenCover 𝒜).openCover.iSup_opensRange]
    congr 1
    funext i
    exact (Proj.opensRange_awayι 𝒜 _ i.2.2 i.1.2).symm
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion.{u})
    (f := f) (fun i ↦ (U i).1) hU).2
  intro i
  letI : IsAffine ((U i).1).toScheme := (U i).2
  have hpre : f ⁻¹ᵁ (U i).1 = Proj.basicOpen ℬ (g i.2) := rfl
  letI : IsAffine (f ⁻¹ᵁ (U i).1).toScheme :=
    hpre.symm ▸ Proj.isAffineOpen_basicOpen ℬ _ (map_mem g i.2.2) i.1.2
  apply IsClosedImmersion.of_surjective_of_isAffine
  let a := (Proj.basicOpenIsoAway 𝒜 (i.2 : R) i.2.2 i.1.2)
  let b := (Proj.basicOpenIsoAway ℬ (g i.2) (map_mem g i.2.2) i.1.2)
  have happ : a.hom ≫ f.app ((U i).1) =
      CommRingCat.ofHom (Away.map g i.2) ≫ b.hom :=
    Proj.awayToSection_comp_appLE g (irrelevant_le_map_of_surjective g hg) i.2.2
  have hsurj : Function.Surjective (a.hom ≫ f.app ((U i).1)) := by
    rw [happ]
    exact (ConcreteCategory.bijective_of_isIso b.hom).2.comp
      (awayMap_surjective g hg i.2.2)
  have hsurj' : Function.Surjective (f.app ((U i).1)) :=
    Function.Surjective.of_comp hsurj
  rw [morphismRestrict_appTop]
  let ρ := (Proj ℬ).presheaf.map
    (eqToHom (image_morphismRestrict_preimage f (U i).1 ⊤)).op
  change Function.Surjective (ρ ∘ f.app ((U i).1.ι ''ᵁ ⊤))
  apply (ConcreteCategory.bijective_of_isIso ρ).2.comp
  exact (congrArg (fun V : (Proj 𝒜).Opens ↦ Function.Surjective (f.app V))
    (Scheme.Opens.ι_image_top ((U i).1))).mpr hsurj'

end ProjectiveMap

namespace Model

open OMA.S_mo_264553 HomogeneousLocalization
open scoped Graded

private noncomputable def constants (k : Type u) [Field k] :
    k →+* octagonGrading k 0 :=
  (GradedRing.projZeroRingHom' (octagonGrading k)).comp (algebraMap k _)

noncomputable def surfaceMap (k : Type u) [Field k] :
    toricSurface k ⟶ Spec (.of k) :=
  Proj.toSpecZero (octagonGrading k) ≫ Spec.map (CommRingCat.ofHom (constants k))

private noncomputable def embedding (k : Type u) [Field k] :
    toricSurface k ⟶ projectiveSpace k 24 :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 25) (R := k)
  Proj.map (gradedMonomialMap k)
    (irrelevant_le_map_of_surjective _ (monomialMap_surjective k))

private theorem isClosedImmersion_embedding (k : Type u) [Field k] :
    IsClosedImmersion (embedding k) := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin 25) (R := k)
  exact projMap_closedImmersion (gradedMonomialMap k) (monomialMap_surjective k)

private theorem embedding_over_spec (k : Type u) [Field k] :
    embedding k ≫ projectiveSpaceToSpec k 24 = surfaceMap k := by
  letI := MvPolynomial.gradedAlgebra (σ := Fin 25) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 25) k
  let g : 𝒜 →+*ᵍ octagonGrading k := gradedMonomialMap k
  have hg : Function.Surjective g := monomialMap_surjective k
  let hg' := irrelevant_le_map_of_surjective g hg
  apply (Proj.mapAffineOpenCover g hg').openCover.hom_ext
  rintro ⟨⟨d, hdpos⟩, ⟨x, hx⟩⟩
  change x ∈ 𝒜 d at hx
  change Proj.awayι (octagonGrading k) (g x) (Graded.map_mem g hx) hdpos ≫
    (Proj.map g hg' ≫ (Proj.toSpecZero 𝒜 ≫ _)) =
    Proj.awayι (octagonGrading k) (g x) (Graded.map_mem g hx) hdpos ≫
    (Proj.toSpecZero (octagonGrading k) ≫ _)
  simp only [Proj.awayι_comp_map_assoc g hg' hdpos _ hx, Proj.awayι_toSpecZero_assoc]
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  have hr : g (MvPolynomial.C r) = algebraMap k (OctagonRing k) r :=
    (monomialMap k).commutes r
  have hc : MvPolynomial.C r ∈ 𝒜 0 := MvPolynomial.isHomogeneous_C _ _
  have hd : algebraMap k (OctagonRing k) r ∈ octagonGrading k 0 := by
    change AddMonoidAlgebra.single 0 r ∈ _
    exact AddMonoidAlgebra.single_mem_gradeBy _ _ _
  change Away.map g x
      (fromZeroRingHom 𝒜 _ (GradedRing.projZeroRingHom' 𝒜 (MvPolynomial.C r))) =
    fromZeroRingHom (octagonGrading k) _
      (GradedRing.projZeroRingHom' (octagonGrading k) (algebraMap k (OctagonRing k) r))
  conv_lhs => rw [show MvPolynomial.C r = (⟨MvPolynomial.C r, hc⟩ : 𝒜 0).1 from rfl,
    GradedRing.projZeroRingHom'_apply_coe]
  conv_rhs => rw [← hr, show g (MvPolynomial.C r) =
    (⟨g (MvPolynomial.C r), Graded.map_mem g hc⟩ : octagonGrading k 0).1 from rfl,
    GradedRing.projZeroRingHom'_apply_coe]
  have fromZero_eq {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
      {𝒞 : ℕ → σ} [GradedRing 𝒞] {s : A} {d : ℕ} (hs : s ∈ 𝒞 d) (a : 𝒞 0) :
      fromZeroRingHom 𝒞 (Submonoid.powers s) a =
        Away.mk 𝒞 hs 0 a (by simpa using a.prop) := by
    apply HomogeneousLocalization.val_injective
    change Localization.mk (a : A) (1 : Submonoid.powers s) =
      Localization.mk (a : A) (⟨s^0, 0, rfl⟩ : Submonoid.powers s)
    congr 1
    exact Subtype.ext (pow_zero s).symm
  rw [fromZero_eq hx, fromZero_eq (Graded.map_mem g hx)]
  exact Away.map_mk g x hx 0 (MvPolynomial.C r) (by simpa using hc)

theorem isProjective_surfaceMap (k : Type u) [Field k] :
    IsProjective (surfaceMap k) :=
  ⟨24, embedding k, isClosedImmersion_embedding k, embedding_over_spec k⟩

end Model

section Sections

open OMA.S_mo_264553

abbrev Laurent (k : Type u) [Field k] := AddMonoidAlgebra k Lattice

noncomputable def lineSections (k : Type u) [Field k] (n : ℕ) : Submodule k (Laurent k) :=
  AddMonoidAlgebra.supported k k {p | InLinePolytope n p}

noncomputable def anticanonicalSections (k : Type u) [Field k] (n : ℕ) : Submodule k (Laurent k) :=
  AddMonoidAlgebra.supported k k {p | InAnticanonicalPolytope n p}

theorem subsingleton_lineSections_one (k : Type u) [Field k] :
    Subsingleton (lineSections k 1) := by
  constructor
  intro f g
  apply Subtype.ext
  ext p
  have hp : p ∉ {q | InLinePolytope 1 q} := by
    intro h
    have h' := ((inLinePolytope_iff 1 p).mp h).1
    omega
  exact ((AddMonoidAlgebra.mem_supported'.mp f.prop) p hp).trans
    ((AddMonoidAlgebra.mem_supported'.mp g.prop) p hp).symm

theorem not_subsingleton_lineSections_two (k : Type u) [Field k] :
    ¬ Subsingleton (lineSections k 2) := by
  classical
  let p : Lattice := (1, 1)
  have hp : InLinePolytope 2 p := (inLinePolytope_iff _ _).mpr ⟨by decide, by decide⟩
  let f : lineSections k 2 := ⟨AddMonoidAlgebra.single p 1, by
    apply AddMonoidAlgebra.mem_supported'.mpr
    intro q hq
    have hne : p ≠ q := fun h ↦ hq (h ▸ hp)
    simp [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hne, Ne.symm hne]⟩
  intro h
  have he : (f : Laurent k) = 0 := congrArg Subtype.val (h.elim f 0)
  exact (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero) he

private instance : UniqueSums Exponent :=
  UniqueSums.of_injective_addHom OctagonMonoid.subtype.toAddHom
    (fun _ _ h ↦ Subtype.ext h) inferInstance

private noncomputable def genericPoint (k : Type u) [Field k] :
    ProjectiveSpectrum (octagonGrading k) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le := by
    let p : Exponent := exponent 1 0 (by norm_num [InOctagon])
    let a : OctagonRing k := AddMonoidAlgebra.single p 1
    have ha : a ∈ octagonGrading k 1 := AddMonoidAlgebra.single_mem_gradeBy _ _ _
    intro h
    have hzero : a = 0 := Ideal.mem_bot.mp
      (h (HomogeneousIdeal.mem_irrelevant_of_mem (octagonGrading k) (by decide) ha))
    exact AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero hzero

private theorem integral_surface (k : Type u) [Field k] :
    IsIntegral (toricSurface k) := by
  let η : ProjectiveSpectrum (octagonGrading k) := genericPoint k
  have hη : closure ({η} : Set (toricSurface k)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (ProjectiveSpectrum.le_iff_mem_closure (octagonGrading k) η x).mp
      (show η.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  haveI : IrreducibleSpace (toricSurface k) := by
    apply (irreducibleSpace_def _).mpr
    change IsIrreducible (Set.univ : Set (toricSurface k))
    rw [← hη]
    exact isIrreducible_singleton.closure
  haveI (x : toricSurface k) : _root_.IsReduced ((toricSurface k).presheaf.stalk x) := by
    let I := x.asHomogeneousIdeal.toIdeal
    letI : I.IsPrime := x.isPrime
    let T := HomogeneousLocalization.AtPrime (octagonGrading k) I
    haveI : IsDomain (Localization I.primeCompl) :=
      IsLocalization.isDomain_of_local_atPrime x.isPrime
    haveI : IsDomain T := Function.Injective.isDomain
      (algebraMap T (Localization I.primeCompl))
      (HomogeneousLocalization.val_injective _)
    letI : IsDomain ((toricSurface k).presheaf.stalk x) :=
      (Proj.stalkIso (octagonGrading k) x).commRingCatIsoToRingEquiv.toMulEquiv.isDomain T
    infer_instance
  haveI := isReduced_of_isReduced_stalk (toricSurface k)
  exact isIntegral_of_irreducibleSpace_of_isReduced (toricSurface k)

section Fractions

open Opposite TopCat
open OMA.S_mo_264553 HomogeneousLocalization
open ProjectiveSpectrum.StructureSheaf

section Fraction

variable {k : Type u} [Field k]

abbrev Rat (k : Type u) [Field k] := FractionRing (GradedLaurent k)

private noncomputable def ratMap : OctagonRing k →+* Rat k :=
  (algebraMap (GradedLaurent k) (Rat k)).comp (intoGradedLaurent k)

private theorem ratMap_injective : Function.Injective (ratMap (k := k)) :=
  (IsFractionRing.injective (GradedLaurent k) (Rat k)).comp (intoGradedLaurent_injective k)

private instance (x : toricSurface k) : x.asHomogeneousIdeal.toIdeal.IsPrime := x.isPrime

abbrev Fiber (k : Type u) [Field k] (x : toricSurface k) :=
  AtPrime (octagonGrading k) x.asHomogeneousIdeal.toIdeal

private theorem primeCompl_units (x : toricSurface k)
    (s : x.asHomogeneousIdeal.toIdeal.primeCompl) : IsUnit (ratMap s.1) :=
  isUnit_iff_ne_zero.mpr fun h ↦ s.prop <|
    (ratMap_injective (h.trans (map_zero _).symm)) ▸ x.asHomogeneousIdeal.toIdeal.zero_mem

private noncomputable def fiberMap (x : toricSurface k) : Fiber k x →+* Rat k :=
  (IsLocalization.lift (S := Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
    (primeCompl_units x)).comp (algebraMap _ _)

private theorem fiberMap_injective (x : toricSurface k) : Function.Injective (fiberMap x) := by
  let H := IsLocalization.lift (S := Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
    (primeCompl_units x)
  have hH : Function.Injective H := by
    refine (IsLocalization.lift_injective_iff _).mpr fun a b ↦ ⟨?_, ?_⟩
    · intro h
      simpa only [H, IsLocalization.lift_eq] using congrArg H h
    · intro h
      exact congrArg _ (ratMap_injective h)
  exact hH.comp (HomogeneousLocalization.val_injective _)

private theorem fiberMap_mk (x : toricSurface k) (s : NumDenSameDeg (octagonGrading k)
    x.asHomogeneousIdeal.toIdeal.primeCompl) :
    fiberMap x (HomogeneousLocalization.mk s) = ratMap s.num / ratMap s.den := by
  change IsLocalization.lift (S := Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
    (primeCompl_units x) (Localization.mk (s.num : OctagonRing k) ⟨s.den, s.den_mem⟩) = _
  rw [Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).2
  have h := isUnit_iff_ne_zero.mp (primeCompl_units x ⟨s.den, s.den_mem⟩)
  field_simp
  
private noncomputable def character (p : Lattice) : Rat k :=
  algebraMap (GradedLaurent k) (Rat k) (.single (0, p) 1)

private theorem character_zero : character (k := k) 0 = 1 := by
  rw [character, ← map_one (algebraMap (GradedLaurent k) (Rat k)), AddMonoidAlgebra.one_def]
  rfl

private theorem character_add (p q : Lattice) :
    character (k := k) (p + q) = character p * character q := by
  rw [character, character, character, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  rfl

private theorem character_ne_zero (p : Lattice) : character (k := k) p ≠ 0 := by
  intro h
  have hz := character_add (k := k) p (-p)
  rw [add_neg_cancel, character_zero, h, zero_mul] at hz
  exact one_ne_zero hz

private noncomputable def ratEval {U : (toricSurface k).Opens} (x : U) :
    Γ(toricSurface k, U) →+* Rat k :=
  (fiberMap x.1).comp (AlgebraicGeometry.openToLocalization (octagonGrading k) U x.1 x.2).hom

private theorem ratEval_injective_fiber {U : (toricSurface k).Opens} (x : U)
    (a b : Γ(toricSurface k, U)) (h : ratEval x a = ratEval x b) :
    a.1 x = b.1 x :=
  fiberMap_injective x.1 h

private theorem ratEval_res {U V : (toricSurface k).Opens} (i : V ⟶ U)
    (x : V) (a : Γ(toricSurface k, U)) :
    ratEval x ((toricSurface k).presheaf.map i.op a) = ratEval (i x) a := rfl

private def constancy : TopCat.PrelocalPredicate
    (X := (toricSurface k).carrier) (fun _ ↦ Rat k) where
  pred f := ∀ x y, f x = f y
  res i _ hf x y := hf (i x) (i y)

private theorem ratEval_locally_const {U : (toricSurface k).Opens} (a : Γ(toricSurface k, U)) :
    (constancy (k := k)).sheafify.pred (fun x : U ↦ ratEval x a) := by
  intro x
  obtain ⟨V, hx, i, d, r, s, hs, h⟩ := a.prop x
  refine ⟨V, hx, i, ?_⟩
  intro y z
  change fiberMap _ (a.1 (i y)) = fiberMap _ (a.1 (i z))
  have hy : a.1 (i y) = HomogeneousLocalization.mk ⟨d, r, s, hs y⟩ := h y
  have hz : a.1 (i z) = HomogeneousLocalization.mk ⟨d, r, s, hs z⟩ := h z
  erw [hy, hz, fiberMap_mk, fiberMap_mk]

private theorem genericPoint_mem {U : (toricSurface k).Opens} (x : U) :
    genericPoint k ∈ U := by
  have h : x.1 ∈ closure ({genericPoint k} : Set (toricSurface k)) :=
    (ProjectiveSpectrum.le_iff_mem_closure (octagonGrading k) _ _).mp
      (show (genericPoint k).asHomogeneousIdeal ≤ x.1.asHomogeneousIdeal from bot_le)
  obtain ⟨z, hz, he⟩ := (mem_closure_iff.1 h) U U.2 x.2
  exact (Set.mem_singleton_iff.mp he) ▸ hz

private theorem globally_const {U : (toricSurface k).Opens} {a : U → Rat k}
    (ha : (constancy (k := k)).sheafify.pred a) (x : U) :
    a x = a ⟨genericPoint k, genericPoint_mem x⟩ := by
  obtain ⟨V, hx, i, h⟩ := ha x
  exact h ⟨x.1, hx⟩ ⟨genericPoint k, genericPoint_mem (⟨x.1, hx⟩ : V)⟩

private theorem constant_of_local {U : (toricSurface k).Opens} {a : U → Rat k}
    (ha : (constancy (k := k)).sheafify.pred a) (x y : U) : a x = a y :=
  (globally_const ha x).trans (globally_const ha y).symm

private noncomputable def chartSection (i : Chart) :
    VertexRing k i →+* Γ(toricSurface k, vertexOpen k i) :=
  (Proj.awayToSection (octagonGrading k) (vertexMonomial k i)).hom

private theorem chartSection_surjective (i : Chart) : Function.Surjective (chartSection (k := k) i) :=
  (Proj.basicOpenIsoAway (octagonGrading k) (vertexMonomial k i)
    (vertexMonomial_mem k i) Nat.one_pos).commRingCatIsoToRingEquiv.surjective

private theorem ratEval_chart (i : Chart) (x : vertexOpen k i) (a : VertexRing k i) :
    ratEval x (chartSection i a) = algebraMap _ (Rat k) (chartRingMap k i a) := by
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective _ (vertexMonomial_mem k i) a
  let den := (vertexMonomial k i)^n
  have hx : den ∈ x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
    Submonoid.powers_le.mpr x.2 ⟨n, rfl⟩
  change fiberMap x.1 (.mk ⟨n • 1, ⟨b, hb⟩, ⟨den, SetLike.pow_mem_graded n
    (vertexMonomial_mem k i)⟩, hx⟩) = _
  rw [fiberMap_mk]
  have h := (chartRingMap_mk_iff i n b hb _).mp rfl
  have h' := congrArg (algebraMap (GradedLaurent k) (Rat k)) h
  change ratMap b = _ at h'
  rw [map_mul] at h'
  change ratMap b = ratMap den * _ at h'
  have hden : ratMap den ≠ 0 := isUnit_iff_ne_zero.mp (primeCompl_units x.1 ⟨den, hx⟩)
  simpa [div_eq_iff hden, mul_comm] using h'

private theorem chart_character (i : Chart) (p : Lattice) (hp : InTangentCone i p) :
    ∃ a : VertexRing k i, chartRingMap k i a = .single (0, p) 1 := by
  apply (chartRingMap_range i).ge
  refine ⟨.single ⟨p, hp⟩ 1, ?_⟩
  exact tangentIntoGradedLaurent_single k i ⟨p, hp⟩ 1

private theorem vertex_ratio (i j : Chart) (x : toricSurface k)
    (hi : x ∈ vertexOpen k i) (hj : x ∈ vertexOpen k j) :
    ∃ b : Fiber k x, IsUnit b ∧ fiberMap x b = character (vertex j - vertex i) := by
  let f (j : Chart) : octagonGrading k 1 := ⟨vertexMonomial k j, vertexMonomial_mem k j⟩
  let b : Fiber k x := .mk ⟨1, f j, f i, hi⟩
  let c : Fiber k x := .mk ⟨1, f i, f j, hj⟩
  have hratio (i j : Chart) (hi : x ∈ vertexOpen k i) :
      fiberMap x (.mk ⟨1, f j, f i, hi⟩) = character (vertex j - vertex i) := by
    rw [fiberMap_mk]
    have hne := isUnit_iff_ne_zero.mp (primeCompl_units x ⟨(f i).1, hi⟩)
    change ratMap (f j).1 / ratMap (f i).1 = _
    apply (div_eq_iff hne).2
    simp only [f, ratMap, RingHom.comp_apply, vertexMonomial, intoGradedLaurent_single,
      character, ← map_mul, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 2
    exact Prod.ext (zero_add 1).symm (sub_add_cancel _ _).symm
  refine ⟨b, IsUnit.of_mul_eq_one c ?_, hratio i j hi⟩
  apply fiberMap_injective x
  rw [map_mul, map_one, hratio i j hi, hratio j i hj, ← character_add]
  rw [show vertex j - vertex i + (vertex i - vertex j) = 0 by abel, character_zero]

private theorem ratio_in_fiber (i j : Chart) (x : toricSurface k)
    (hi : x ∈ vertexOpen k i) (hj : x ∈ vertexOpen k j) (p : Lattice)
    (hp : InTangentCone i (p + (vertex j - vertex i))) :
    ∃ b : Fiber k x, fiberMap x b = character p := by
  obtain ⟨a, ha⟩ := chart_character (k := k) i _ hp
  obtain ⟨b, hb, hb'⟩ := vertex_ratio i j x hi hj
  let z := (chartSection i a).1 ⟨x, hi⟩
  have hz : fiberMap x z = character (p + (vertex j - vertex i)) := by
    change ratEval (⟨x, hi⟩ : vertexOpen k i) (chartSection i a) = _
    rw [ratEval_chart, ha, character]
  obtain ⟨u, rfl⟩ := hb
  use z * (↑u⁻¹ : Fiber k x)
  rw [map_mul, hz, character_add, mul_assoc, ← hb', ← map_mul, Units.mul_inv, map_one, mul_one]

private def Admissible (e : Chart → Lattice) : Prop :=
  ∀ i j, InTangentCone i (e j - e i + (vertex j - vertex i))

private theorem scaled_ratio (e : Chart → Lattice) (he : Admissible e) (n : ℕ)
    (i j : Chart) (x : toricSurface k) (hi : x ∈ vertexOpen k i) (hj : x ∈ vertexOpen k j) :
    ∃ b : Fiber k x, fiberMap x b = character (n • e j - n • e i) := by
  obtain ⟨b, hb⟩ := ratio_in_fiber i j x hi hj _ (he i j)
  refine ⟨b^n, ?_⟩
  rw [map_pow, hb, ← smul_sub]
  induction n with
  | zero => simp [character_zero]
  | succ n ih => rw [pow_succ, succ_nsmul, character_add, ih]

private noncomputable def fits (e : Chart → Lattice) (n : ℕ) :
    TopCat.LocalPredicate (X := (toricSurface k).carrier) (fun _ ↦ Rat k) where
  pred f := ∀ x i, x.1 ∈ vertexOpen k i →
    ∃ b : Fiber k x.1, f x = character (n • e i) * fiberMap x.1 b
  res i _ hf x := hf (i x)
  locality f hf x := by
    obtain ⟨V, hx, i, h⟩ := hf x
    exact h ⟨x.1, hx⟩

private noncomputable def fractionPredicate (e : Chart → Lattice) (n : ℕ) :
    TopCat.LocalPredicate (X := (toricSurface k).carrier) (fun _ ↦ Rat k) :=
  (constancy (k := k)).sheafify.and (fits e n)

private noncomputable local instance ratModule (U : (toricSurface k).Opens) :
    Module Γ(toricSurface k, U) (U → Rat k) :=
  Module.compHom _ (RingHom.pi fun x : U ↦ ratEval x)

private noncomputable def fractionSubmodule (e : Chart → Lattice) (n : ℕ)
    (U : (toricSurface k).Opens) : Submodule Γ(toricSurface k, U) (U → Rat k) where
  carrier := {a | (fractionPredicate e n).pred a}
  zero_mem' := by
    refine ⟨constancy.sheafifyOf ?_, ?_⟩
    · intro x y
      rfl
    · intro x i hi
      exact ⟨0, by simp⟩
  add_mem' := by
    intro a b ha hb
    change (fractionPredicate e n).pred a at ha
    change (fractionPredicate e n).pred b at hb
    refine ⟨TopCat.PrelocalPredicate.sheafifyOf ?_, ?_⟩
    · intro x y
      exact congrArg₂ (· + ·) (constant_of_local ha.1 x y) (constant_of_local hb.1 x y)
    intro x i hi
    obtain ⟨s, hs⟩ := ha.2 x i hi
    obtain ⟨t, ht⟩ := hb.2 x i hi
    exact ⟨s + t, by simp [hs, ht, mul_add]⟩
  smul_mem' := by
    intro r a ha
    change (fractionPredicate e n).pred a at ha
    change (fractionPredicate e n).pred (fun x ↦ ratEval x r * a x)
    refine ⟨TopCat.PrelocalPredicate.sheafifyOf ?_, ?_⟩
    · intro x y
      exact congrArg₂ (· * ·) (constant_of_local (ratEval_locally_const r) x y) (constant_of_local ha.1 x y)
    intro x i hi
    obtain ⟨s, hs⟩ := ha.2 x i hi
    refine ⟨r.1 x * s, ?_⟩
    change fiberMap x.1 (r.1 x) * a x = _
    rw [hs, map_mul, mul_left_comm]

private noncomputable def fractionPresheaf (e : Chart → Lattice) (n : ℕ) :
    PresheafOfModules (toricSurface k).ringCatSheaf.obj where
  obj U := ModuleCat.of Γ(toricSurface k, U.unop) (fractionSubmodule e n U.unop)
  map {U V} i := by
    let R : RingCat := (toricSurface k).ringCatSheaf.obj.obj U
    let M : ModuleCat R := ModuleCat.of Γ(toricSurface k, U.unop) (fractionSubmodule e n U.unop)
    let N : ModuleCat R := (ModuleCat.restrictScalars (((toricSurface k).ringCatSheaf.obj.map i).hom)).obj
      (ModuleCat.of Γ(toricSurface k, V.unop) (fractionSubmodule e n V.unop))
    change M ⟶ N
    letI : Module R M := M.isModule
    letI : Module R N := N.isModule
    exact ModuleCat.ofHom (R := R) (X := M) (Y := N)
      { toFun := fun a ↦ ⟨fun x ↦ a.1 (i.unop x), (fractionPredicate e n).res _ _ a.prop⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  map_id U := by ext; rfl
  map_comp i j := by ext; rfl


private noncomputable def fractionModule (e : Chart → Lattice) (n : ℕ) :
    (toricSurface k).Modules where
  val := fractionPresheaf e n
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget Ab) _).2
    let F := TopCat.subsheafToTypes (fractionPredicate (k := k) e n)
    let E : (fractionPresheaf e n).presheaf ⋙ forget Ab ≅ F.obj :=
      NatIso.ofComponents (fun _ ↦ Equiv.toIso (Equiv.refl _)) (by intros; rfl)
    exact (CategoryTheory.Presheaf.isSheaf_of_iso_iff E).2 F.property

private theorem trivialization_values (e : Chart → Lattice) (he : Admissible e) (n : ℕ)
    (i : Chart) {U : (toricSurface k).Opens} (hU : U ≤ vertexOpen k i)
    (a : Γ(toricSurface k, U)) :
    (fractionPredicate e n).pred (fun x : U ↦ character (n • e i) * ratEval x a) := by
  refine ⟨TopCat.PrelocalPredicate.sheafify_inductionOn' constancy
    (character (n • e i) * ·) (fun h x y ↦ congrArg (character (n • e i) * ·) (h x y))
    (ratEval_locally_const a), ?_⟩
  intro x j hj
  obtain ⟨b, hb⟩ := scaled_ratio e he n j i x.1 hj (hU x.2)
  have hχ : character (k := k) (n • e i) = character (n • e j) * character (n • e i - n • e j) := by
    rw [← character_add, add_comm, sub_add_cancel]
  refine ⟨b * a.1 x, ?_⟩
  change character (n • e i) * ratEval x a = _
  rw [hχ, mul_assoc, map_mul, hb]
  rfl

private theorem regular_of_const_eval {U : (toricSurface k).Opens}
    (b : ∀ x : U, Fiber k x.1)
    (hb : ∀ x y : U, fiberMap x.1 (b x) = fiberMap y.1 (b y)) :
    (ProjectiveSpectrum.StructureSheaf.isLocallyFraction (octagonGrading k)).pred b := by
  intro x
  obtain ⟨d, hd⟩ := HomogeneousLocalization.mk_surjective (b x)
  let V : (toricSurface k).Opens := U ⊓ Proj.basicOpen (octagonGrading k) (d.den : OctagonRing k)
  have hx : x.1 ∈ V := ⟨x.2, d.den_mem⟩
  let j : V ⟶ U := homOfLE inf_le_left
  refine ⟨V, hx, j, d.deg, d.num, d.den, fun z ↦ z.2.2, ?_⟩
  intro y
  change b (j y) = HomogeneousLocalization.mk ⟨d.deg, d.num, d.den, y.2.2⟩
  apply fiberMap_injective (j y).1
  have h₁ : fiberMap (j y).1 (b (j y)) = fiberMap x.1 (b x) := hb (j y) x
  refine h₁.trans ?_
  have h₂ : fiberMap x.1 (b x) = ratMap d.num / ratMap d.den :=
    (congrArg (fiberMap x.1) hd.symm).trans (fiberMap_mk x.1 d)
  exact h₂.trans (fiberMap_mk (j y).1 ⟨d.deg, d.num, d.den, y.2.2⟩).symm

private theorem lift_fraction_values {U : (toricSurface k).Opens}
    (a : U → Rat k) (ha : (constancy (k := k)).sheafify.pred a)
    (t : Rat k) (ht : t ≠ 0)
    (h : ∀ x : U, ∃ b : Fiber k x.1, a x = t * fiberMap x.1 b) :
    ∃ s : Γ(toricSurface k, U), ∀ x : U, a x = t * ratEval x s := by
  choose b hb using h
  have hconst (x y : U) : fiberMap x.1 (b x) = fiberMap y.1 (b y) :=
    (mul_right_inj' ht).mp ((hb x).symm.trans ((globally_const ha x).trans
      ((globally_const ha y).symm.trans (hb y))))
  let s : Γ(toricSurface k, U) := ⟨b, regular_of_const_eval b hconst⟩
  exact ⟨s, hb⟩

private theorem lift_local_fraction (e : Chart → Lattice) (n : ℕ) (i : Chart)
    {U : (toricSurface k).Opens} (hU : U ≤ vertexOpen k i)
    (a : U → Rat k) (ha : (fractionPredicate e n).pred a) :
    ∃ s : Γ(toricSurface k, U), ∀ x : U, a x = character (n • e i) * ratEval x s :=
  lift_fraction_values a ha.1 _ (character_ne_zero _) (fun x ↦ ha.2 x i (hU x.2))

private noncomputable def chartTrivialization (e : Chart → Lattice) (he : Admissible e) (n : ℕ)
    (i : Chart) {U : (toricSurface k).Opens} (hU : U ≤ vertexOpen k i) :
    Γ(toricSurface k, U) ≃ₗ[Γ(toricSurface k, U)] Γ(fractionModule e n, U) := by
  let f : Γ(toricSurface k, U) →ₗ[Γ(toricSurface k, U)] (fractionSubmodule e n U) :=
    { toFun := fun r ↦ ⟨fun x ↦ character (n • e i) * ratEval x r,
        trivialization_values e he n i hU r⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext x
        change character (k := k) (n • e i) * ratEval x (a + b) = _
        rw [map_add, mul_add]
        rfl
      map_smul' := by
        intro a b
        apply Subtype.ext
        funext x
        change character (k := k) (n • e i) * ratEval x (a * b) =
          ratEval x a * (character (n • e i) * ratEval x b)
        rw [map_mul, mul_left_comm] }
  apply LinearEquiv.ofBijective f
  constructor
  · intro a b h
    apply Subtype.ext
    funext x
    apply ratEval_injective_fiber x
    exact (mul_right_inj' (character_ne_zero (k := k) (n • e i))).1 (congrArg (fun s ↦ s.1 x) h)
  · intro a
    obtain ⟨s, hs⟩ := lift_local_fraction e n i hU a.1 a.prop
    exact ⟨s, Subtype.ext (funext fun x ↦ (hs x).symm)⟩

private noncomputable def vertexScalar (k : Type u) [Field k] (i : Chart) :
    k →+* VertexRing k i :=
  (HomogeneousLocalization.fromZeroRingHom (octagonGrading k)
    (Submonoid.powers (vertexMonomial k i))).comp (Model.constants k)

private theorem vertexScalar_image (k : Type u) [Field k] (i : Chart) (r : k) :
    chartRingMap k i (vertexScalar k i r) = AddMonoidAlgebra.single 0 r := by
  have hr : AddMonoidAlgebra.single 0 r ∈ octagonGrading k 0 :=
    AddMonoidAlgebra.single_mem_gradeBy degree 0 r
  have hs : Model.constants k r = ⟨AddMonoidAlgebra.single 0 r, hr⟩ := by
    exact GradedRing.projZeroRingHom'_apply_coe (octagonGrading k)
      (⟨AddMonoidAlgebra.single 0 r, hr⟩ : octagonGrading k 0)
  change chartRingMap k i (HomogeneousLocalization.fromZeroRingHom (octagonGrading k)
    (Submonoid.powers (vertexMonomial k i)) (Model.constants k r)) = _
  rw [hs]
  have hform : HomogeneousLocalization.fromZeroRingHom (octagonGrading k)
      (Submonoid.powers (vertexMonomial k i)) ⟨.single 0 r, hr⟩ =
      HomogeneousLocalization.Away.mk _ (vertexMonomial_mem k i) 0 (.single 0 r)
        (by simpa using hr) := by
    apply HomogeneousLocalization.val_injective
    change Localization.mk (AddMonoidAlgebra.single 0 r) (1 : Submonoid.powers (vertexMonomial k i)) =
      Localization.mk (AddMonoidAlgebra.single 0 r) (⟨(vertexMonomial k i)^0, 0, rfl⟩ : Submonoid.powers (vertexMonomial k i))
    congr 1
  rw [hform]
  apply (chartRingMap_mk_iff i 0 _ _ _).2
  rw [pow_zero, map_one, one_mul, intoGradedLaurent_single]
  rfl

private theorem chartScalar_eq (i : Chart) :
    sectionScalar (Model.surfaceMap k) (vertexOpen k i) =
      (chartSection i).comp (vertexScalar k i) := by
  let U := vertexOpen k i
  let f := Model.surfaceMap k
  let v := Proj.awayι (octagonGrading k) (vertexMonomial k i) (vertexMonomial_mem k i) Nat.one_pos
  let E : U.toScheme ≅ Spec (CommRingCat.of (VertexRing k i)) :=
    Proj.basicOpenIsoSpec (octagonGrading k) (vertexMonomial k i) (vertexMonomial_mem k i) Nat.one_pos
  have hv : v ≫ f = Spec.map (CommRingCat.ofHom (vertexScalar k i)) := by
    change v ≫ Proj.toSpecZero (octagonGrading k) ≫ Spec.map (CommRingCat.ofHom (Model.constants k)) = _
    rw [show v = Proj.awayι _ _ (vertexMonomial_mem k i) Nat.one_pos from rfl,
      Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
    rfl
  have hu : U.ι ≫ f = E.hom ≫ Spec.map (CommRingCat.ofHom (vertexScalar k i)) := by
    have hcomp : E.inv ≫ U.ι ≫ f = v ≫ f := (Category.assoc E.inv U.ι f).symm
    rw [← cancel_epi E.inv, hcomp, hv, Iso.inv_hom_id_assoc]
  have hl : (U.ι ≫ f).appTop = f.appLE ⊤ U (by simp) ≫ U.topIso.inv := by
    simp only [Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop, Scheme.Hom.appLE, Category.assoc]
    congr 1
  have hE : E.hom.appTop = (Scheme.ΓSpecIso (CommRingCat.of (VertexRing k i))).hom ≫
      Proj.awayToSection (octagonGrading k) (vertexMonomial k i) ≫ U.topIso.inv :=
    Proj.basicOpenToSpec_app_top _ _
  have eq := congrArg Scheme.Hom.appTop hu
  rw [hl, Scheme.Hom.comp_appTop, hE] at eq
  let γ := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let δ := (Scheme.ΓSpecIso (CommRingCat.of (VertexRing k i)))
  let c := CommRingCat.ofHom (vertexScalar k i)
  let t := Proj.awayToSection (octagonGrading k) (vertexMonomial k i)
  let j := U.topIso.inv
  have et : (f.appLE ⊤ U (by simp)) ≫ j = (Spec.map c).appTop ≫ δ.hom ≫ t ≫ j := eq
  have ht : (Spec.map c).appTop ≫ δ.hom = (Scheme.ΓSpecIso (CommRingCat.of k)).hom ≫ c :=
    Scheme.ΓSpecIso_naturality c
  have eq' : (γ ≫ f.appLE ⊤ U (by simp)) ≫ j = (c ≫ t) ≫ j := by
    rw [Category.assoc, et, ← Category.assoc ((Spec.map c).appTop) δ.hom, ht]
    simp only [Category.assoc]
    exact Iso.inv_hom_id_assoc _ _
  have eq'' := (cancel_mono j).mp eq'
  exact congrArg CommRingCat.Hom.hom eq''

private theorem ratEval_global_scalar (i : Chart) (r : k) :
    ratEval (⟨genericPoint k, trivial⟩ : (⊤ : (toricSurface k).Opens))
        (sectionScalar (Model.surfaceMap k) ⊤ r) =
      algebraMap (GradedLaurent k) (Rat k) (.single 0 r) := by
  let j : vertexOpen k i ⟶ ⊤ := homOfLE le_top
  have hi : genericPoint k ∈ vertexOpen k i := by
    change vertexMonomial k i ∉ (⊥ : Ideal (OctagonRing k))
    exact fun h ↦ AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero (Ideal.mem_bot.mp h)
  let x : vertexOpen k i := ⟨genericPoint k, hi⟩
  let f := Model.surfaceMap k
  let γ := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  have hr : (toricSurface k).presheaf.map j.op (sectionScalar f ⊤ r) =
      sectionScalar f (vertexOpen k i) r := by
    change ((γ ≫ f.appLE ⊤ ⊤ (by simp)) ≫ (toricSurface k).presheaf.map j.op) r =
      (γ ≫ f.appLE ⊤ (vertexOpen k i) (by simp)) r
    have h := Scheme.Hom.appLE_map (f := f) (U := ⊤) (e := by simp) j.op
    exact congrArg (fun a ↦ (γ ≫ a) r) h
  calc
    _ = ratEval x ((toricSurface k).presheaf.map j.op (sectionScalar f ⊤ r)) :=
      (ratEval_res j x _).symm
    _ = _ := by rw [hr, chartScalar_eq, RingHom.comp_apply, ratEval_chart, vertexScalar_image]

private theorem vertex_image_le (i : Chart) (U : (vertexOpen k i).toScheme.Opens) :
    (vertexOpen k i).ι ''ᵁ U ≤ vertexOpen k i :=
  ((vertexOpen k i).ι.image_le_opensRange U).trans (vertexOpen k i).opensRange_ι.le

set_option maxHeartbeats 1000000 in
private theorem fraction_lineBundle (e : Chart → Lattice) (he : Admissible e) (n : ℕ) :
    IsLineBundle (fractionModule (k := k) e n) := by
  intro x
  have hx : x ∈ ⨆ i, vertexOpen k i := by rw [iSup_vertexOpen]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let W := vertexOpen k i
  let M := (fractionModule (k := k) e n).restrict W.ι
  let g (U : W.toScheme.Opensᵒᵖ) : M.val.obj U := by
    change fractionSubmodule e n (W.ι ''ᵁ U.unop)
    refine ⟨fun _ ↦ character (n • e i), ?_⟩
    change (fractionPredicate e n).pred (fun _ : W.ι ''ᵁ U.unop ↦ character (n • e i))
    simpa only [map_one, mul_one] using
      trivialization_values e he n i (vertex_image_le i U.unop) 1
  let s : M.sections := PresheafOfModules.sectionsMk g (by intros; apply Subtype.ext; rfl)
  let F : structureModule W.toScheme ⟶ M := (SheafOfModules.unitHomEquiv M).symm s
  have hF : IsIso F := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let E := chartTrivialization e he n i (vertex_image_le i U)
    have hfun (r : Γ(W.toScheme, U)) :
        F.app U r = ((fractionModule e n).restrictAppIso W.ι U).inv (E ((W.ι.appIso U).inv r)) := by
      change (F.app U r : fractionSubmodule e n (W.ι ''ᵁ U)) =
        E ((W.ι.appIso U).inv r)
      apply Subtype.ext
      funext y
      change ratEval y ((W.ι.appIso U).inv r) * character (n • e i) =
        character (n • e i) * ratEval y ((W.ι.appIso U).inv r)
      exact mul_comm _ _
    change Function.Bijective (fun r : Γ(W.toScheme, U) ↦ F.app U r)
    simp only [hfun]
    exact ((ConcreteCategory.bijective_of_isIso ((fractionModule e n).restrictAppIso W.ι U).inv).comp
      E.bijective).comp (ConcreteCategory.bijective_of_isIso (W.ι.appIso U).inv)
  exact ⟨W, hi, ⟨(asIso F).symm⟩⟩

private theorem generic_in_vertex (i : Chart) : genericPoint k ∈ vertexOpen k i := by
  change vertexMonomial k i ∉ (⊥ : Ideal (OctagonRing k))
  exact fun h ↦ AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero (Ideal.mem_bot.mp h)

private noncomputable def generic_of_global : (⊤ : (toricSurface k).Opens) :=
  ⟨genericPoint k, trivial⟩

private theorem fractionGlobal_chart (e : Chart → Lattice) (n : ℕ)
    (a : Γ(fractionModule (k := k) e n, ⊤)) (i : Chart) :
    ∃ c : VertexRing k i, a.1 generic_of_global =
      algebraMap (GradedLaurent k) (Rat k)
        (.single (0, n • e i) 1 * chartRingMap k i c) := by
  let j : vertexOpen k i ⟶ ⊤ := homOfLE le_top
  obtain ⟨s, hs⟩ := lift_local_fraction e n i le_rfl (a.1 ∘ j)
    ((fractionPredicate e n).res j _ a.prop)
  obtain ⟨c, rfl⟩ := chartSection_surjective i s
  refine ⟨c, ?_⟩
  have hv := hs (⟨genericPoint k, generic_in_vertex i⟩ : vertexOpen k i)
  change a.1 generic_of_global = character (n • e i) * _ at hv
  simpa only [ratEval_chart, character, map_mul] using hv

private theorem fractionGlobal_of_chart (e : Chart → Lattice) (n : ℕ)
    (b : GradedLaurent k)
    (hb : ∀ i, ∃ c : VertexRing k i, b = .single (0, n • e i) 1 * chartRingMap k i c) :
    ∃ a : Γ(fractionModule (k := k) e n, ⊤),
      a.1 generic_of_global = algebraMap (GradedLaurent k) (Rat k) b := by
  refine ⟨⟨fun _ ↦ algebraMap (GradedLaurent k) (Rat k) b, ⟨constancy.sheafifyOf (fun _ _ ↦ rfl), ?_⟩⟩, rfl⟩
  intro x i hi
  obtain ⟨c, hc⟩ := hb i
  refine ⟨(chartSection i c).1 ⟨x.1, hi⟩, ?_⟩
  change algebraMap (GradedLaurent k) (Rat k) b =
    character (n • e i) * ratEval (⟨x.1, hi⟩ : vertexOpen k i) (chartSection i c)
  rw [ratEval_chart, character, ← map_mul, hc]

private theorem fractionGlobal_eval_injective (e : Chart → Lattice) (n : ℕ) :
    Function.Injective (fun a : Γ(fractionModule (k := k) e n, ⊤) ↦ a.1 generic_of_global) := by
  intro a b h
  apply Subtype.ext
  funext x
  exact (globally_const a.prop.1 x).trans (h.trans (globally_const b.prop.1 x).symm)

private def chartShift (i : Chart) (q : Lattice) (p : TangentMonoid i) : ℤ × Lattice :=
  (0, q + p.1)

private theorem chartShift_injective (i : Chart) (q : Lattice) :
    Function.Injective (chartShift i q) := by
  intro a b h
  apply Subtype.ext
  exact add_left_cancel (congrArg Prod.snd h)

private theorem chartShift_range (i : Chart) (q : Lattice) (p : ℤ × Lattice) :
    p ∈ Set.range (chartShift i q) ↔ p.1 = 0 ∧ InTangentCone i (p.2 - q) := by
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨rfl, ?_⟩
    change InTangentCone i (q + v.1 - q)
    rw [add_comm q, add_sub_cancel_right]
    exact v.prop
  · rintro ⟨h, hv⟩
    exact ⟨⟨p.2 - q, hv⟩, Prod.ext h.symm (by dsimp [chartShift]; abel)⟩

private theorem chartShift_map (i : Chart) (q : Lattice)
    (a : AddMonoidAlgebra k (TangentMonoid i)) :
    AddMonoidAlgebra.mapDomain (chartShift i q) a =
      AddMonoidAlgebra.single (0, q) 1 * tangentIntoGradedLaurent k i a := by
  let P (a : TangentMonoid i →₀ k) : Prop :=
    AddMonoidAlgebra.mapDomain (chartShift i q) (.ofCoeff a) =
      AddMonoidAlgebra.single (0, q) 1 * tangentIntoGradedLaurent k i (.ofCoeff a)
  change P a.coeff
  refine Finsupp.induction_linear (motive := P) a.coeff ?_ ?_ ?_
  · change AddMonoidAlgebra.mapDomain (chartShift i q) (0 : AddMonoidAlgebra k (TangentMonoid i)) = _
    simp [AddMonoidAlgebra.mapDomain_zero]
  · intro x y hx hy
    have hxy : AddMonoidAlgebra.ofCoeff (x + y) = AddMonoidAlgebra.ofCoeff x + AddMonoidAlgebra.ofCoeff y := rfl
    dsimp [P] at *
    rw [hxy, AddMonoidAlgebra.mapDomain_add, map_add, mul_add, hx, hy]
  · intro p r
    change AddMonoidAlgebra.mapDomain (chartShift i q) (.single p r) = _
    change _ = AddMonoidAlgebra.single (0, q) 1 * tangentIntoGradedLaurent k i (.single p r)
    rw [AddMonoidAlgebra.mapDomain_single, tangentIntoGradedLaurent_single,
      AddMonoidAlgebra.single_mul_single, one_mul]
    rfl

private theorem chart_shift_support (i : Chart) (q : Lattice) (b : GradedLaurent k) :
    (∃ c : VertexRing k i, b = .single (0, q) 1 * chartRingMap k i c) ↔
      ∀ p, b.coeff p ≠ 0 → p.1 = 0 ∧ InTangentCone i (p.2 - q) := by
  have h : (∃ c : VertexRing k i, b = .single (0, q) 1 * chartRingMap k i c) ↔
      b.coeff ∈ Set.range (Finsupp.mapDomain (chartShift i q)) := by
    constructor
    · rintro ⟨c, rfl⟩
      have hc : chartRingMap k i c ∈ (tangentIntoGradedLaurent k i).range :=
        (chartRingMap_range i).le ⟨c, rfl⟩
      obtain ⟨a, ha⟩ := hc
      exact ⟨a.coeff, congrArg AddMonoidAlgebra.coeff ((chartShift_map i q a).trans (congrArg _ ha))⟩
    · rintro ⟨a, ha⟩
      let A : AddMonoidAlgebra k (TangentMonoid i) := .ofCoeff a
      have hs : tangentIntoGradedLaurent k i A ∈ (chartRingMap k i).range :=
        (chartRingMap_range i).ge ⟨A, rfl⟩
      obtain ⟨c, hc⟩ := hs
      refine ⟨c, ?_⟩
      rw [hc, ← chartShift_map]
      exact AddMonoidAlgebra.coeff_injective ha.symm
  refine h.trans ((Finsupp.mem_range_mapDomain_iff _ (chartShift_injective i q) b.coeff).trans ?_)
  simp only [chartShift_range]
  exact forall_congr' fun _ ↦ not_imp_comm

private def degreeZero (p : Lattice) : ℤ × Lattice := (0, p)

private theorem degreeZero_injective : Function.Injective degreeZero :=
  fun _ _ h ↦ congrArg Prod.snd h

private noncomputable def zeroLift (a : Laurent k) : GradedLaurent k :=
  AddMonoidAlgebra.mapDomain degreeZero a

private theorem zeroLift_apply (a : Laurent k) (p : Lattice) :
    (zeroLift a).coeff (0, p) = a.coeff p :=
  Finsupp.mapDomain_apply degreeZero_injective _ _

private theorem zeroLift_nonzero_deg (a : Laurent k) (p : ℤ × Lattice) (hp : p.1 ≠ 0) :
    (zeroLift a).coeff p = 0 :=
  Finsupp.mapDomain_of_notMem_range a.coeff p (by rintro ⟨q, rfl⟩; exact hp rfl)

private def fractionSupport (e : Chart → Lattice) (n : ℕ) : Set Lattice :=
  {p | ∀ i, InTangentCone i (p - n • e i)}

private noncomputable def fractionSupported (k : Type u) [Field k]
    (e : Chart → Lattice) (n : ℕ) : Submodule k (Laurent k) :=
  AddMonoidAlgebra.supported k k (fractionSupport e n)

private theorem zeroLift_supported (e : Chart → Lattice) (a : Laurent k) (n : ℕ) :
    a ∈ fractionSupported k e n ↔
      ∀ i, ∃ c : VertexRing k i, zeroLift a = .single (0, n • e i) 1 * chartRingMap k i c := by
  simp only [chart_shift_support, fractionSupported, AddMonoidAlgebra.mem_supported']
  constructor
  · intro h i p hp
    have hd : p.1 = 0 := by by_contra hne; exact hp (zeroLift_nonzero_deg _ _ hne)
    have hcoeff : a.coeff p.2 ≠ 0 := by
      rwa [← zeroLift_apply, show (0, p.2) = p from Prod.ext hd.symm rfl]
    have hp' : ∀ j, InTangentCone j (p.2 - n • e j) := by by_contra hn; exact hcoeff (h p.2 hn)
    exact ⟨hd, hp' i⟩
  · intro h p hp
    by_contra hc
    apply hp
    intro i
    exact (h i (0, p) (by simpa only [zeroLift_apply] using hc)).2

set_option maxHeartbeats 850000 in
private noncomputable def fraction_sections (e : Chart → Lattice) (n : ℕ) :
    {E : Γ(fractionModule (k := k) e n, ⊤) ≃ fractionSupported k e n //
      ∀ a, algebraMap (GradedLaurent k) (Rat k) (zeroLift (E a).1) = a.1 generic_of_global} := by
  let f (a : fractionSupported k e n) := algebraMap (GradedLaurent k) (Rat k) (zeroLift a.1)
  let g (a : Γ(fractionModule (k := k) e n, ⊤)) := a.1 generic_of_global
  have hg := fractionGlobal_eval_injective (k := k) e n
  have hf : Function.Injective f :=
    (IsFractionRing.injective _ _).comp
      ((AddMonoidAlgebra.mapDomain_injective degreeZero_injective).comp Subtype.val_injective)
  have hgf (a : fractionSupported k e n) : ∃ b, g b = f a :=
    fractionGlobal_of_chart e n (zeroLift a.1) ((zeroLift_supported e a.1 n).mp a.prop)
  classical
  have hfg (a : Γ(fractionModule (k := k) e n, ⊤)) : ∃ b, f b = g a := by
    let i₀ : Chart := (false, false, false)
    obtain ⟨c, hc⟩ := fractionGlobal_chart e n a i₀
    let b : GradedLaurent k := .single (0, n • e i₀) 1 * chartRingMap k i₀ c
    have hb (i : Chart) :
        ∃ c' : VertexRing k i, b = .single (0, n • e i) 1 * chartRingMap k i c' := by
      obtain ⟨c', hc'⟩ := fractionGlobal_chart e n a i
      exact ⟨c', IsFractionRing.injective _ (Rat k) (hc.symm.trans hc')⟩
    have hz : b.coeff ∈ Set.range (Finsupp.mapDomain degreeZero) := by
      apply (Finsupp.mem_range_mapDomain_iff _ degreeZero_injective _).mpr
      intro p hp
      by_contra hn
      have he := ((chart_shift_support i₀ _ _).mp (hb i₀) p hn).1
      exact hp ⟨p.2, Prod.ext he.symm rfl⟩
    obtain ⟨t, ht⟩ := hz
    let T : Laurent k := .ofCoeff t
    have hT : zeroLift T = b := AddMonoidAlgebra.coeff_injective ht
    have hl : T ∈ fractionSupported k e n := (zeroLift_supported e T n).mpr (hT.symm ▸ hb)
    exact ⟨⟨T, hl⟩, (congrArg (algebraMap (GradedLaurent k) (Rat k)) hT).trans hc.symm⟩
  let E : Γ(fractionModule (k := k) e n, ⊤) ≃ fractionSupported k e n :=
    { toFun := fun a ↦ (hfg a).choose
      invFun := fun b ↦ (hgf b).choose
      left_inv := fun a ↦ hg ((hgf _).choose_spec.trans (hfg a).choose_spec)
      right_inv := fun b ↦ hf ((hfg _).choose_spec.trans (hgf b).choose_spec) }
  exact ⟨E, fun a ↦ (hfg a).choose_spec⟩

private noncomputable def fraction_sections_linear (e : Chart → Lattice) (n : ℕ) :
    letI : Module k Γ(fractionModule (k := k) e n, ⊤) :=
      Module.compHom _ (sectionScalar (Model.surfaceMap k) ⊤)
    Γ(fractionModule (k := k) e n, ⊤) ≃ₗ[k] fractionSupported k e n := by
  letI : Module k Γ(fractionModule (k := k) e n, ⊤) :=
    Module.compHom _ (sectionScalar (Model.surfaceMap k) ⊤)
  let E := fraction_sections (k := k) e n
  have hinj : Function.Injective (fun a : fractionSupported k e n ↦
      algebraMap (GradedLaurent k) (Rat k) (zeroLift a.1)) :=
    (IsFractionRing.injective _ _).comp
      ((AddMonoidAlgebra.mapDomain_injective degreeZero_injective).comp Subtype.val_injective)
  refine { E.1 with map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply hinj
    change algebraMap _ (Rat k) (zeroLift (E.1 (a + b)).1) =
      algebraMap _ (Rat k) (zeroLift ((E.1 a).1 + (E.1 b).1))
    rw [E.2, zeroLift, AddMonoidAlgebra.mapDomain_add, map_add]
    exact congrArg₂ (· + ·) (E.2 a).symm (E.2 b).symm
  · intro r a
    apply hinj
    change algebraMap _ (Rat k) (zeroLift (E.1 (r • a)).1) =
      algebraMap _ (Rat k) (zeroLift (r • (E.1 a).1))
    rw [E.2]
    change ratEval generic_of_global (sectionScalar (Model.surfaceMap k) ⊤ r) *
      a.1 generic_of_global = _
    have hsc : ratEval (k := k) generic_of_global
        (sectionScalar (Model.surfaceMap k) ⊤ r) =
        algebraMap (GradedLaurent k) (Rat k) (.single 0 r) :=
      ratEval_global_scalar (false, false, false) r
    have hm : AddMonoidAlgebra.single 0 r * zeroLift (E.1 a).1 =
        zeroLift (r • (E.1 a).1) := by
      apply AddMonoidAlgebra.coeff_injective
      ext p
      rw [AddMonoidAlgebra.coeff_single_zero_mul]
      change r * (Finsupp.mapDomain degreeZero (E.1 a).1.coeff p) =
        Finsupp.mapDomain degreeZero (r • (E.1 a).1.coeff) p
      rw [Finsupp.mapDomain_smul]
      rfl
    exact (congrArg₂ (· * ·) hsc (E.2 a).symm).trans
      (((algebraMap (GradedLaurent k) (Rat k)).map_mul _ _).symm.trans (congrArg _ hm))

open scoped TensorProduct MonoidalCategory

variable {e f g : Chart → Lattice} {l m n : ℕ}

private noncomputable def fractionMul {U : (toricSurface k).Opens}
    (h : ∀ i, n • g i = l • e i + m • f i)
    (a : fractionSubmodule e l U) (b : fractionSubmodule f m U) :
    fractionSubmodule g n U := by
  refine ⟨fun x ↦ a.1 x * b.1 x, ⟨constancy.sheafifyOf ?_, ?_⟩⟩
  · intro x y
    exact congrArg₂ (· * ·) ((globally_const a.prop.1 x).trans (globally_const a.prop.1 y).symm)
      ((globally_const b.prop.1 x).trans (globally_const b.prop.1 y).symm)
  intro x i hi
  obtain ⟨s, hs⟩ := a.prop.2 x i hi
  obtain ⟨t, ht⟩ := b.prop.2 x i hi
  refine ⟨s * t, ?_⟩
  change a.1 x * b.1 x = _
  erw [hs, ht, h i, character_add, map_mul]
  ac_rfl

private noncomputable abbrev fractionTensorPresheaf (k : Type u) [Field k]
    (e f : Chart → Lattice) (l m : ℕ) :=
  PresheafOfModules.Monoidal.tensorObj (R := (toricSurface k).presheaf)
    (fractionModule e l).val (fractionModule f m).val

private noncomputable def fractionTensorMap (h : ∀ i, n • g i = l • e i + m • f i) :
    fractionTensorPresheaf k e f l m ⟶ (fractionModule g n).val where
  app U := by
    let A := (toricSurface k).presheaf.obj U
    let M : ModuleCat A := (fractionModule (k := k) e l).val.obj U
    let N : ModuleCat A := (fractionModule (k := k) f m).val.obj U
    let T : ModuleCat A := (fractionModule (k := k) g n).val.obj U
    change M ⊗ N ⟶ T
    apply ModuleCat.MonoidalCategory.tensorLift (fractionMul h)
    · intro a a' b
      apply Subtype.ext
      funext x
      exact add_mul _ _ _
    · intro r a b
      apply Subtype.ext
      funext x
      exact mul_assoc _ _ _
    · intro a b b'
      apply Subtype.ext
      funext x
      exact mul_add _ _ _
    · intro r a b
      apply Subtype.ext
      funext x
      exact mul_left_comm _ _ _
  naturality {U V} j := by
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    rfl

private theorem fractionTensorMap_bijective (he : Admissible e) (hf : Admissible f)
    (hg : Admissible g) (h : ∀ i, n • g i = l • e i + m • f i)
    (i : Chart) {U : (toricSurface k).Opens} (hU : U ≤ vertexOpen k i) :
    Function.Bijective ((fractionTensorMap (k := k) h).app (.op U)) := by
  let R := Γ(toricSurface k, U)
  let E := chartTrivialization e he l i hU
  let F := chartTrivialization f hf m i hU
  let G := chartTrivialization g hg n i hU
  let C := (TensorProduct.congr E.symm F.symm).trans ((TensorProduct.lid R R).trans G)
  have hh : ((fractionTensorMap (k := k) h).app (.op U)).hom = C.toLinearMap := by
    apply TensorProduct.ext
    ext a b
    apply Subtype.ext
    funext x
    change a.1 x * b.1 x =
      character (n • g i) * ratEval x (E.symm a * F.symm b)
    have hE : a.1 x = character (l • e i) * ratEval x (E.symm a) :=
      congrArg (fun z ↦ z.1 x) (E.apply_symm_apply a).symm
    have hF : b.1 x = character (m • f i) * ratEval x (F.symm b) :=
      congrArg (fun z ↦ z.1 x) (F.apply_symm_apply b).symm
    rw [hE, hF, h i, character_add, map_mul]
    ac_rfl
  change Function.Bijective (((fractionTensorMap (k := k) h).app (.op U)).hom)
  rw [hh]
  exact C.bijective

private theorem in_some_vertex (x : toricSurface k) : ∃ i, x ∈ vertexOpen k i := by
  have hx : x ∈ ⨆ i, vertexOpen k i := by rw [iSup_vertexOpen]; trivial
  simpa only [TopologicalSpace.Opens.mem_iSup] using hx

private noncomputable def sheafifyIsoOnLocalBijection
    {C : Type u} [Category C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u}]
    {R : Sheaf J RingCat.{u}} (P : PresheafOfModules.{u} R.obj)
    (Q : SheafOfModules.{u} R)
    (d : P ⟶ (PresheafOfModules.restrictScalars (𝟙 R.obj)).obj Q.val)
    (hd : J.W ((PresheafOfModules.toPresheaf R.obj).map d)) :
    (PresheafOfModules.sheafification (𝟙 R.obj)).obj P ≅ Q := by
  let F := SheafOfModules.toSheaf R
  let S := (PresheafOfModules.sheafificationHomEquiv (R := R) (P := P) (F := Q) (𝟙 R.obj)).symm d
  let D := (PresheafOfModules.toPresheaf R.obj).map d
  have hS : F.map S = (presheafToSheaf J AddCommGrpCat).map D ≫
      (sheafificationAdjunction J AddCommGrpCat).counit.app (F.obj Q) :=
    (PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm (𝟙 R.obj) d).trans
      ((sheafificationAdjunction J AddCommGrpCat).homEquiv_counit P.presheaf (F.obj Q) D)
  have hD : IsIso ((presheafToSheaf J AddCommGrpCat).map D) := (J.W_iff D).mp hd
  have hcomp := IsIso.comp_isIso' hD
    (isIso_sheafificationAdjunction_counit (F.obj Q))
  letI : IsIso (F.map S) := hS.symm ▸ hcomp
  letI : IsIso S := isIso_of_reflects_iso S F
  exact asIso S

set_option maxHeartbeats 900000 in
private noncomputable def fractionTensorIso (he : Admissible e) (hf : Admissible f)
    (hg : Admissible g) (h : ∀ i, n • g i = l • e i + m • f i) :
    tensor (fractionModule (k := k) e l) (fractionModule f m) ≅ fractionModule g n := by
  let X := toricSurface k
  let J := Opens.grothendieckTopology X.carrier
  let R := X.ringCatSheaf
  let P := fractionTensorPresheaf k e f l m
  let Q := fractionModule (k := k) g n
  let d := fractionTensorMap (k := k) h
  let D : P.presheaf ⟶ Q.val.presheaf := (PresheafOfModules.toPresheaf R.obj).map d
  have hbij (i : Chart) (V : X.Opens) (hV : V ≤ vertexOpen k i) :
      Function.Bijective (D.app (.op V)) := fractionTensorMap_bijective he hf hg h i hV
  have hsurj : Presheaf.IsLocallySurjective J D := by
    apply (TopCat.Presheaf.isLocallySurjective_iff D).mpr
    intro U t x hx
    obtain ⟨i, hi⟩ := in_some_vertex x
    exact ⟨U ⊓ vertexOpen k i, inf_le_left, (hbij i _ inf_le_right).2 _, hx, hi⟩
  have hinj : Presheaf.IsLocallyInjective J D := by
    constructor
    intro U a b hab x hx
    obtain ⟨i, hi⟩ := in_some_vertex x
    let V := U.unop ⊓ vertexOpen k i
    let j : V ⟶ U.unop := homOfLE inf_le_left
    refine ⟨V, j, (hbij i V inf_le_right).1 ?_, hx, hi⟩
    change D.app (.op V) (P.presheaf.map j.op a) = D.app (.op V) (P.presheaf.map j.op b)
    exact (NatTrans.naturality_apply D j.op a).trans
      ((congrArg (fun t ↦ Q.val.presheaf.map j.op t) hab).trans
        (NatTrans.naturality_apply D j.op b).symm)
  have hW : J.W D := (J.W_iff_isLocallyBijective D).mpr ⟨hinj, hsurj⟩
  exact sheafifyIsoOnLocalBijection (R := R) P Q d hW

private noncomputable def fractionZeroLinear (e : Chart → Lattice)
    (U : (toricSurface k).Opens) :
    Γ(toricSurface k, U) ≃ₗ[Γ(toricSurface k, U)] fractionSubmodule e 0 U := by
  let E : Γ(toricSurface k, U) →ₗ[Γ(toricSurface k, U)] fractionSubmodule e 0 U :=
    { toFun := fun r ↦ ⟨fun x ↦ ratEval x r, ⟨ratEval_locally_const r, fun x i hi ↦
        ⟨r.1 x, by simp only [zero_nsmul, character_zero, one_mul]; rfl⟩⟩⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        funext x
        exact map_add (ratEval x) a b
      map_smul' := by
        intro a b
        apply Subtype.ext
        funext x
        exact map_mul (ratEval x) a b }
  apply LinearEquiv.ofBijective E
  constructor
  · intro a b h
    apply Subtype.ext
    funext x
    exact ratEval_injective_fiber x a b (congrArg (fun r ↦ r.1 x) h)
  · intro a
    have h (x : U) : ∃ b : Fiber k x.1, a.1 x = 1 * fiberMap x.1 b := by
      obtain ⟨i, hi⟩ := in_some_vertex x.1
      simpa only [zero_nsmul, character_zero] using a.prop.2 x i hi
    obtain ⟨s, hs⟩ := lift_fraction_values a.1 a.prop.1 1 one_ne_zero h
    exact ⟨s, Subtype.ext (funext fun x ↦ (one_mul _).symm.trans (hs x).symm)⟩

private noncomputable def fractionZeroIso (e : Chart → Lattice) :
    structureModule (toricSurface k) ≅ fractionModule e 0 :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso (PresheafOfModules.isoMk
    (fun U ↦ (fractionZeroLinear (k := k) e U.unop).toModuleIso) (by
      intro U V j
      ext
      apply Subtype.ext
      rfl))

private noncomputable def tensorIso {X : Scheme.{u}} {M M' N N' : X.Modules}
    (e : M ≅ M') (f : N ≅ N') : tensor M N ≅ tensor M' N' :=
  letI F := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  letI E : PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val ≅
      PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M'.val N'.val :=
    MonoidalCategory.tensorIso ((SheafOfModules.forget _).mapIso e)
      ((SheafOfModules.forget _).mapIso f)
  F.mapIso E

private noncomputable def fractionPowerIso (e : Chart → Lattice) (he : Admissible e) :
    (n : ℕ) → tensorPower (fractionModule (k := k) e 1) n ≅ fractionModule e n
  | 0 => fractionZeroIso e
  | n + 1 => (tensorIso (fractionPowerIso e he n) (Iso.refl _)).trans
    (fractionTensorIso he he he (by intro i; rw [add_nsmul, one_nsmul]))



private theorem fraction_anticanonical_admissible : Admissible anticanonicalExponent :=
  fun i j ↦ (anticanonical_transition_in_tangent i j).1

private theorem fraction_canonical_admissible :
    Admissible (fun i ↦ -anticanonicalExponent i) := by
  intro i j
  simpa only [neg_sub_neg] using (anticanonical_transition_in_tangent i j).2

private noncomputable def fractionPowerCoefficientIso (e : Chart → Lattice) (he : Admissible e) (n : ℕ) :
    letI : Module k Γ(tensorPower (fractionModule (k := k) e 1) n, ⊤) :=
      Module.compHom _ (sectionScalar (Model.surfaceMap k) ⊤)
    Γ(tensorPower (fractionModule (k := k) e 1) n, ⊤) ≃ₗ[k]
      fractionSupported k e n := by
  letI : Module k Γ(tensorPower (fractionModule (k := k) e 1) n, ⊤) :=
    Module.compHom _ (sectionScalar (Model.surfaceMap k) ⊤)
  letI : Module k Γ(fractionModule (k := k) e n, ⊤) :=
    Module.compHom _ (sectionScalar (Model.surfaceMap k) ⊤)
  let I := fractionPowerIso (k := k) e he n
  let E := ((SheafOfModules.evaluation _ (.op ⊤)).mapIso I).toLinearEquiv
  let E' : Γ(tensorPower (fractionModule (k := k) e 1) n, ⊤) ≃ₗ[k]
      Γ(fractionModule (k := k) e n, ⊤) :=
    { E.toEquiv with
      map_add' := E.map_add
      map_smul' := fun r a ↦ E.map_smul (sectionScalar (Model.surfaceMap k) ⊤ r) a }
  exact E'.trans (fraction_sections_linear e n)

private theorem anticanonical_big (k : Type u) [Field k] :
    IsBig (Model.surfaceMap k) (fractionModule anticanonicalExponent 1) := by
  refine ⟨4, by omega, fun m ↦ ?_⟩
  let t := m + 1
  let n := 2 * t
  refine ⟨n, by dsimp [n, t]; omega, by dsimp [n, t]; omega, ?_⟩
  let S := fractionSupport anticanonicalExponent n
  have hfinite : S.Finite := by
    apply ((Set.finite_Icc (- (n : ℤ)) n).prod (Set.finite_Icc (- (n : ℤ)) n)).subset
    intro p hp
    have h := (inAnticanonicalPolytope_iff n p).mp hp
    have h₁ := abs_nonneg p.1
    have h₂ := abs_nonneg p.2
    exact ⟨abs_le.mp (by omega), abs_le.mp (by omega)⟩
  letI := hfinite.fintype
  letI : Module k Γ(tensorPower (fractionModule (k := k) anticanonicalExponent 1) n, ⊤) :=
    Module.compHom _ (sectionScalar (Model.surfaceMap k) ⊤)
  let E := fractionPowerCoefficientIso (k := k) anticanonicalExponent fraction_anticanonical_admissible n
  have hnum : h0 (Model.surfaceMap k) (tensorPower (fractionModule anticanonicalExponent 1) n) =
      Fintype.card S := by
    unfold h0
    exact E.finrank_eq.trans ((AddMonoidAlgebra.supportedEquivFinsupp (R := k) (S := k) S).finrank_eq.trans
      (Module.finrank_finsupp_self _))
  let F : Fin t × Fin t → S := fun p ↦ ⟨((p.1.val : ℤ), (p.2.val : ℤ)), by
    apply (inAnticanonicalPolytope_iff _ _).mpr
    simp only [Int.natCast_nonneg, abs_of_nonneg]
    have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    dsimp [n]
    omega⟩
  have hinj : Function.Injective F := by
    intro a b h
    have hab := congrArg Subtype.val h
    have h₁ : (a.1.val : ℤ) = (b.1.val : ℤ) := congrArg Prod.fst hab
    have h₂ : (a.2.val : ℤ) = (b.2.val : ℤ) := congrArg Prod.snd hab
    exact Prod.ext (Fin.ext (Int.ofNat.inj h₁)) (Fin.ext (Int.ofNat.inj h₂))
  have hcard := Fintype.card_le_of_injective F hinj
  simp only [Fintype.card_prod, Fintype.card_fin] at hcard
  rw [hnum, show n ^ 2 = 4 * (t * t) by dsimp [n]; ring]
  exact Nat.mul_le_mul_left _ hcard

private theorem anticanonical_vertex_in_polytope (i : Chart) :
    InAnticanonicalPolytope 1 (anticanonicalExponent i) := by
  apply (inAnticanonicalPolytope_iff _ _).mpr
  rcases i with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private theorem anticanonical_vertex_section (i : Chart) :
    ∃ a : Γ(fractionModule (k := k) anticanonicalExponent 1, ⊤),
      ∀ x : (⊤ : (toricSurface k).Opens), a.1 x = character (anticanonicalExponent i) := by
  let b : GradedLaurent k := .single (0, anticanonicalExponent i) 1
  have hb (j : Chart) : ∃ c : VertexRing k j,
      b = .single (0, 1 • anticanonicalExponent j) 1 * chartRingMap k j c := by
    apply (chart_shift_support j _ b).mpr
    intro p hp
    have he : p = (0, anticanonicalExponent i) := by
      by_contra hn
      exact hp (Finsupp.single_eq_of_ne hn)
    subst p
    exact ⟨rfl, anticanonical_vertex_in_polytope i j⟩
  obtain ⟨a, ha⟩ := fractionGlobal_of_chart anticanonicalExponent 1 b hb
  exact ⟨a, fun x ↦ (globally_const a.prop.1 x).trans ha⟩

private def latticeDet (p q : Lattice) : ℤ := p.1 * q.2 - p.2 * q.1

private theorem canonical_exponent_vertex (i : Chart) :
    (((tangentEquiv i).symm (1, 0) : TangentMonoid i) : Lattice) +
      (((tangentEquiv i).symm (0, 1) : TangentMonoid i) : Lattice) =
      -anticanonicalExponent i := by
  rcases i with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private theorem canonical_det_vertex (i : Chart) :
    let d := latticeDet ((tangentEquiv i).symm (1, 0)).1 ((tangentEquiv i).symm (0, 1)).1
    d = 1 ∨ d = -1 := by
  rcases i with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> decide

private theorem line_sections_on_vertex_charts (k : Type u) [Field k] :
    ∃ L : (toricSurface k).Modules, IsLineBundle L ∧
      Nonempty (Γ(L, ⊤) ≃ lineSections k 1) ∧
      ∀ n : ℕ,
        letI : Module k Γ(tensorPower L n, ⊤) := Module.compHom _ (sectionScalar (Model.surfaceMap k) ⊤)
        Nonempty (Γ(tensorPower L n, ⊤) ≃ₗ[k] lineSections k n) := by
  have h : Admissible lineExponent := fun i j ↦ (line_transition_in_tangent i j).1
  exact ⟨fractionModule lineExponent 1, fraction_lineBundle lineExponent h 1,
    ⟨(fraction_sections_linear lineExponent 1).toEquiv⟩,
    fun n ↦ ⟨fractionPowerCoefficientIso lineExponent h n⟩⟩

end Fraction

end Fractions

private theorem polynomial_standard_smooth (k : Type u) [Field k] :
    (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k).IsStandardSmoothOfRelativeDimension 2 := by
  rw [← MvPolynomial.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  let P : Algebra.SubmersivePresentation k (MvPolynomial (Fin 2) k) (Fin 2) PEmpty.{1} :=
    { toGenerators := Algebra.Generators.mvPolynomial k (Fin 2)
      relation := PEmpty.elim
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_mvPolynomial]
        simp [Set.range_eq_empty]
      map := PEmpty.elim
      map_inj := fun x ↦ PEmpty.elim x
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
          map_one]
        exact isUnit_one }
  apply P.isStandardSmoothOfRelativeDimension
  simp [Algebra.Presentation.dimension]

private theorem vertexRingEquiv_spec (k : Type u) [Field k] (i : Chart) (x : VertexRing k i) :
    tangentIntoGradedLaurent k i (vertexRingEquiv k i x) = chartRingMap k i x := by
  unfold vertexRingEquiv
  simp only [RingEquiv.trans_apply]
  let g := tangentIntoGradedLaurent k i
  let E := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h ↦ tangentIntoGradedLaurent_injective k i (congrArg Subtype.val h),
      g.rangeRestrict_surjective⟩
  change (E (E.symm _) : g.range).1 = _
  rw [RingEquiv.apply_symm_apply]
  rfl

private theorem vertexRingPolynomial_scalar (k : Type u) [Field k] (i : Chart) :
    (vertexRingPolynomial k i).toRingHom.comp (vertexScalar k i) = MvPolynomial.C := by
  apply RingHom.ext
  intro r
  have e : vertexRingEquiv k i (vertexScalar k i r) = AddMonoidAlgebra.single 0 r := by
    apply tangentIntoGradedLaurent_injective k i
    rw [vertexRingEquiv_spec, vertexScalar_image, tangentIntoGradedLaurent_single]
    rfl
  change (AddMonoidAlgebra.domCongr k k (tangentPolynomialMonomials i))
    (vertexRingEquiv k i (vertexScalar k i r)) = _
  rw [e]
  rw [AddMonoidAlgebra.domCongr_single, map_zero]
  rfl

private theorem smooth_surface (k : Type u) [Field k] :
    SmoothOfRelativeDimension 2 (Model.surfaceMap k) := by
  letI : HasRingHomProperty (@SmoothOfRelativeDimension.{u} 2)
      (RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 2)) := inferInstance
  letI : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 2) := HasRingHomProperty.instIsZariskiLocalAtSource
  letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension.{u} 2) :=
    by
      have h := (HasRingHomProperty.isLocal_ringHomProperty (@SmoothOfRelativeDimension.{u} 2)).respectsIso
      rw [HasRingHomProperty.eq_affineLocally (@SmoothOfRelativeDimension.{u} 2)]
      exact affineLocally_respectsIso _ h
  apply (IsZariskiLocalAtSource.iff_of_iSup_eq_top
    (P := @SmoothOfRelativeDimension.{u} 2) (f := Model.surfaceMap k) (vertexOpen k) (iSup_vertexOpen k)).2
  intro i
  let e : (vertexOpen k i).toScheme ≅ Spec (CommRingCat.of (VertexRing k i)) :=
    Proj.basicOpenIsoSpec (octagonGrading k) (vertexMonomial k i)
    (vertexMonomial_mem k i) Nat.one_pos
  have hcancel := MorphismProperty.cancel_left_of_respectsIso (@SmoothOfRelativeDimension.{u} 2)
    e.inv ((vertexOpen k i).ι ≫ Model.surfaceMap k)
  apply hcancel.mp
  have hcomp : Proj.awayι _ _ (vertexMonomial_mem k i) Nat.one_pos ≫ Model.surfaceMap k =
      e.inv ≫ (vertexOpen k i).ι ≫ Model.surfaceMap k :=
    Category.assoc e.inv (vertexOpen k i).ι (Model.surfaceMap k)
  refine hcomp ▸ ?_
  change SmoothOfRelativeDimension 2
    (Proj.awayι _ _ (vertexMonomial_mem k i) Nat.one_pos ≫
      Proj.toSpecZero (octagonGrading k) ≫ Spec.map (CommRingCat.ofHom (Model.constants k)))
  rw [Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  change SmoothOfRelativeDimension 2 (Spec.map (CommRingCat.ofHom (vertexScalar k i)))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} 2)]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  have hs := (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := 2)).left
    (MvPolynomial.C : k →+* MvPolynomial (Fin 2) k) (vertexRingPolynomial k i).symm
    (polynomial_standard_smooth k)
  rw [← vertexRingPolynomial_scalar k i, ← RingHom.comp_assoc] at hs
  have he : (vertexRingPolynomial k i).symm.toRingHom.comp
      (vertexRingPolynomial k i).toRingHom = RingHom.id (VertexRing k i) := by
    ext1 r
    exact (vertexRingPolynomial k i).symm_apply_apply r
  rw [he, RingHom.id_comp] at hs
  exact hs

section Nefness

open Opposite TopCat TopologicalSpace CategoryTheory.Limits
open scoped TensorProduct MonoidalCategory

private theorem pullbackUnit_isIso {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsContinuous J K] [F.Final]
    {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R)
    [(SheafOfModules.pushforward.{u} φ).IsRightAdjoint] :
    IsIso (SheafOfModules.pullbackObjUnitToUnit φ) := inferInstance

private noncomputable def unitPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    structureModule X ≅ (Scheme.Modules.pullback f).obj (structureModule Y) := by
  let F := Opens.map f.base
  haveI : Functor.Final (Opens.map f.base) := by
    let G := Functor.fromPUnit.{0} (⊤ : Y.Opens)
    haveI : G.Final := Functor.final_fromPUnit_of_isTerminal isTerminalTop
    have h : F.obj (⊤ : Y.Opens) = (⊤ : X.Opens) := by
      change f ⁻¹ᵁ (⊤ : Y.Opens) = ⊤
      simp
    haveI : (Functor.fromPUnit.{0} (F.obj (⊤ : Y.Opens))).Final :=
      Functor.final_fromPUnit_of_isTerminal (h.symm ▸ isTerminalTop)
    haveI : (G ⋙ F).Final := Functor.final_of_natIso
      (F := Functor.fromPUnit.{0} (F.obj (⊤ : Y.Opens)))
      (Discrete.natIso (fun _ ↦ Iso.refl _))
    exact Functor.final_of_final_comp G F
  letI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    inferInstanceAs (Scheme.Modules.pushforward f).IsRightAdjoint
  letI : IsIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) :=
    pullbackUnit_isIso (TopologicalSpace.Opens.map f.base) f.toRingCatSheafHom
  exact (asIso (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom)).symm

private noncomputable abbrev pushedUnit {X Y : Scheme.{u}} (f : Y ⟶ X) :=
  (Scheme.Modules.pushforward f).obj (structureModule Y)

private noncomputable abbrev pushedUnitTensor {X Y : Scheme.{u}} (f : Y ⟶ X) :=
  PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) (pushedUnit f).val (pushedUnit f).val

private noncomputable def pushedUnitMulPresheaf {X Y : Scheme.{u}} (f : Y ⟶ X) :
    pushedUnitTensor f ⟶ (pushedUnit f).val := by
  let T := pushedUnit f
  refine { app := fun U ↦ ?_, naturality := ?_ }
  · let A := X.presheaf.obj U
    let B : ModuleCat A := T.val.obj U
    change MonoidalCategory.tensorObj B B ⟶ B
    apply ModuleCat.MonoidalCategory.tensorLift (R := A) (M₁ := B) (M₂ := B) (M₃ := B)
      (fun a b ↦ (fun (r s : Γ(Y, f ⁻¹ᵁ U.unop)) ↦ r * s) a b)
    · exact fun (a b c : Γ(Y, f ⁻¹ᵁ U.unop)) ↦ add_mul a b c
    · intro r a b
      let a' : Γ(Y, f ⁻¹ᵁ U.unop) := a
      let b' : Γ(Y, f ⁻¹ᵁ U.unop) := b
      change (f.app U.unop r * a') * b' = f.app U.unop r * (a' * b')
      exact mul_assoc _ _ _
    · exact fun (a b c : Γ(Y, f ⁻¹ᵁ U.unop)) ↦ mul_add a b c
    · intro r a b
      let a' : Γ(Y, f ⁻¹ᵁ U.unop) := a
      let b' : Γ(Y, f ⁻¹ᵁ U.unop) := b
      change a' * (f.app U.unop r * b') = f.app U.unop r * (a' * b')
      exact mul_left_comm _ _ _
  · intro U V i
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    let q := (Y.presheaf.map ((Opens.map f.base).map i.unop).op).hom
    let a' : Γ(Y, f ⁻¹ᵁ U.unop) := a
    let b' : Γ(Y, f ⁻¹ᵁ U.unop) := b
    change q a' * q b' = q (a' * b')
    exact (map_mul q a' b').symm

private noncomputable def pushedUnitMul {X Y : Scheme.{u}} (f : Y ⟶ X) :
    tensor (pushedUnit f) (pushedUnit f) ⟶ pushedUnit f :=
  (PresheafOfModules.sheafificationHomEquiv
    (R := X.ringCatSheaf) (P := pushedUnitTensor f) (F := pushedUnit f)
      (𝟙 X.ringCatSheaf.obj)).symm (pushedUnitMulPresheaf f)

private noncomputable def sectionTensor {X : Scheme.{u}} {M N : X.Modules}
    (a : Γ(M, ⊤)) (b : Γ(N, ⊤)) : Γ(tensor M N, ⊤) :=
  let P := PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val
  ((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj)).unit.app P).app (.op ⊤) (a ⊗ₜ b)

private noncomputable def pushedPair {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : X.Modules} (g : M ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y))
    (h : N ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y)) :
    tensor M N ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y) :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) g.val h.val) ≫ pushedUnitMul f

private theorem pushedPair_apply {X Y : Scheme.{u}} (f : Y ⟶ X)
    {M N : X.Modules} (g : M ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y))
    (h : N ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y))
    (a : Γ(M, ⊤)) (b : Γ(N, ⊤)) :
    (pushedPair f g h).app ⊤ (sectionTensor a b) =
      (fun (r s : Γ(Y, f ⁻¹ᵁ (⊤ : X.Opens))) ↦ r * s) (g.app ⊤ a) (h.app ⊤ b) := by
  let T := (Scheme.Modules.pushforward f).obj (structureModule Y)
  let A := PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)
  let P := PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) M.val N.val
  let Q := PresheafOfModules.Monoidal.tensorObj (R := X.presheaf) T.val T.val
  let m : P ⟶ Q := PresheafOfModules.Monoidal.tensorHom (R := X.presheaf) g.val h.val
  let d := pushedUnitMul f
  have hd := A.homEquiv_naturality_left m d
  have he := congrArg (fun (e : P ⟶ _) ↦ (e.app (.op ⊤)) (a ⊗ₜ b)) hd
  change (pushedPair f g h).app ⊤ (sectionTensor a b) =
    ((A.homEquiv Q T d).app (.op ⊤)) ((m.app (.op ⊤)) (a ⊗ₜ b)) at he
  refine he.trans ?_
  have hmul : A.homEquiv Q T d = pushedUnitMulPresheaf f := by
    change (PresheafOfModules.sheafificationHomEquiv (𝟙 X.ringCatSheaf.obj))
      ((PresheafOfModules.sheafificationHomEquiv (R := X.ringCatSheaf)
        (P := Q) (F := T) (𝟙 X.ringCatSheaf.obj)).symm (pushedUnitMulPresheaf f)) = _
    exact Equiv.apply_symm_apply _ _
  rw [hmul]
  rfl

private theorem sections_tensorPower_of_split {X Y : Scheme.{u}} (f : Y ⟶ X) [Nonempty Y]
    (N : X.Modules) (a : Γ(N, ⊤))
    (e : N ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y))
    (he : e.app ⊤ a = (1 : Γ(Y, f ⁻¹ᵁ ⊤))) :
    ∀ n : ℕ, ¬ Subsingleton Γ(tensor (structureModule X) (tensorPower N n), ⊤) := by
  let β : structureModule X ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y) :=
    SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom
  have hβ : β.app ⊤ (1 : Γ(X, ⊤)) = (1 : Γ(Y, f ⁻¹ᵁ ⊤)) := (f.app ⊤).hom.map_one
  have go (n : ℕ) : ∃ b : Γ(tensorPower N n, ⊤),
      ∃ d : tensorPower N n ⟶ (Scheme.Modules.pushforward f).obj (structureModule Y),
        d.app ⊤ b = (1 : Γ(Y, f ⁻¹ᵁ ⊤)) := by
    induction n with
    | zero => exact ⟨(1 : Γ(X, ⊤)), β, hβ⟩
    | succ n ih =>
      obtain ⟨b, d, hd⟩ := ih
      refine ⟨sectionTensor b a, pushedPair f d e, ?_⟩
      change (pushedPair f d e).app ⊤ (sectionTensor (M := tensorPower N n) (N := N) b a) =
        (1 : Γ(Y, f ⁻¹ᵁ ⊤))
      exact (pushedPair_apply f d e b a).trans (by rw [hd, he]; exact one_mul (1 : Γ(Y, f ⁻¹ᵁ ⊤)))
  intro n H
  obtain ⟨b, d, hd⟩ := go n
  have hp : (pushedPair f β d).app ⊤ (sectionTensor (M := structureModule X) (1 : Γ(X, ⊤)) b) = (1 : Γ(Y, f ⁻¹ᵁ ⊤)) := by
    simpa only [hβ, hd, one_mul] using pushedPair_apply f β d (1 : Γ(X, ⊤)) b
  rw [Subsingleton.elim (sectionTensor (M := structureModule X) (1 : Γ(X, ⊤)) b) 0, map_zero] at hp
  have ht : f ⁻¹ᵁ (⊤ : X.Opens) = ⊤ := by simp
  letI hn : Nonempty (f ⁻¹ᵁ (⊤ : X.Opens)) := by rw [ht]; exact ⟨⟨Classical.arbitrary Y, trivial⟩⟩
  change (0 : Γ(Y, f ⁻¹ᵁ (⊤ : X.Opens))) = 1 at hp
  exact zero_ne_one hp

private theorem restricted_section_split {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (N : X.Modules) (α : structureModule X ⟶ N)
    [IsIso ((Scheme.Modules.restrictFunctor j).map α)] :
    ∃ e : N ⟶ (Scheme.Modules.pushforward j).obj (structureModule Y),
      e.app ⊤ (α.app ⊤ (1 : Γ(X, ⊤))) = (1 : Γ(Y, j ⁻¹ᵁ ⊤)) := by
  let R := Scheme.Modules.restrictFunctor j
  let J := Scheme.Modules.restrictAdjunction j
  let h : R.obj (structureModule X) ⟶ structureModule Y := (Scheme.Modules.restrictUnitIso j).hom
  let e : N ⟶ (Scheme.Modules.pushforward j).obj (structureModule Y) :=
    J.homEquiv _ _ (inv (R.map α) ≫ h)
  refine ⟨e, ?_⟩
  have he : α ≫ e = J.homEquiv _ _ h := by
    dsimp [e]
    have hh := J.homEquiv_naturality_left α (inv (R.map α) ≫ h)
    change J.homEquiv _ _ (R.map α ≫ inv (R.map α) ≫ h) = _ at hh
    rw [IsIso.hom_inv_id_assoc] at hh
    exact hh.symm
  have hh := congrArg (fun (g : structureModule X ⟶
      (Scheme.Modules.pushforward j).obj (structureModule Y)) ↦ g.app ⊤ (1 : Γ(X, ⊤))) he
  change e.app ⊤ (α.app ⊤ (1 : Γ(X, ⊤))) = _ at hh
  refine hh.trans ?_
  rw [Adjunction.homEquiv_unit]
  change (j.appIso (j ⁻¹ᵁ ⊤)).hom
    ((X.presheaf.map (homOfLE (j.image_preimage_le ⊤)).op) (1 : Γ(X, ⊤))) = _
  rw [map_one, map_one]

private theorem restrict_pullback_isIso {X Y Z W : Scheme.{u}} {i : Y ⟶ X} {j : Z ⟶ Y}
    {w : W ⟶ X} [IsOpenImmersion j] [IsOpenImmersion w] (p : Z ⟶ W)
    (hp : p ≫ w = j ≫ i) {M N : X.Modules} (α : M ⟶ N)
    [IsIso ((Scheme.Modules.restrictFunctor w).map α)] :
    IsIso ((Scheme.Modules.restrictFunctor j).map ((Scheme.Modules.pullback i).map α)) := by
  let E := Functor.isoWhiskerLeft (Scheme.Modules.pullback i)
      (Scheme.Modules.restrictFunctorIsoPullback j) ≪≫
    Scheme.Modules.pullbackComp j i ≪≫ Scheme.Modules.pullbackCongr hp.symm ≪≫
    (Scheme.Modules.pullbackComp p w).symm ≪≫
    Functor.isoWhiskerRight (Scheme.Modules.restrictFunctorIsoPullback w).symm
      (Scheme.Modules.pullback p)
  change IsIso ((Scheme.Modules.pullback i ⋙ Scheme.Modules.restrictFunctor j).map α)
  rw [← NatIso.naturality_1 E.symm α]
  letI : IsIso ((Scheme.Modules.restrictFunctor w ⋙ Scheme.Modules.pullback p).map α) :=
    inferInstanceAs (IsIso ((Scheme.Modules.pullback p).map ((Scheme.Modules.restrictFunctor w).map α)))
  infer_instance

private theorem anticanonical_nef (k : Type u) [Field k] :
    IsNef (fractionModule (k := k) anticanonicalExponent 1) := by
  intro C i _ hC _
  letI : IsIntegral C := hC
  let x : C := Classical.arbitrary C
  obtain ⟨l, hl⟩ := in_some_vertex (i x)
  obtain ⟨a, ha⟩ := anticanonical_vertex_section (k := k) l
  let X := toricSurface k
  let A := fractionModule (k := k) anticanonicalExponent 1
  let W := vertexOpen k l
  let V := i ⁻¹ᵁ W
  let j := V.ι
  letI : Nonempty V.toScheme := ⟨⟨x, hl⟩⟩
  let s : A.sections := PresheafOfModules.sectionsMk
    (fun U ↦ A.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op a) (by
      intro U U' q
      let p : (Opposite.op (⊤ : X.Opens)) ⟶ U :=
        (homOfLE (show U.unop ≤ ⊤ from le_top)).op
      let p' : (Opposite.op (⊤ : X.Opens)) ⟶ U' :=
        (homOfLE (show U'.unop ≤ ⊤ from le_top)).op
      exact (A.val.map_comp_apply p q a).symm.trans
        (A.val.congr_map_apply (Subsingleton.elim (p ≫ q) p') a))
  let αX : structureModule X ⟶ A := (SheafOfModules.unitHomEquiv A).symm s
  let F := (Scheme.Modules.restrictFunctor W.ι).map αX
  letI : IsIso F := by
    apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
    intro U
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let E := chartTrivialization anticanonicalExponent
      (fun i j ↦ (anticanonical_transition_in_tangent i j).1) 1 l (vertex_image_le l U)
    have hfun (r : Γ(X, W.ι ''ᵁ U)) :
        F.app U r = (A.restrictAppIso W.ι U).inv (E r) := by
      change (F.app U r : fractionSubmodule anticanonicalExponent 1 (W.ι ''ᵁ U)) = E r
      apply Subtype.ext
      funext y
      change ratEval y r * a.1 ⟨y.1, trivial⟩ =
        character (1 • anticanonicalExponent l) * ratEval y r
      rw [ha, one_nsmul, mul_comm]
    change Function.Bijective (fun r : Γ(X, W.ι ''ᵁ U) ↦ F.app U r)
    simp only [hfun]
    exact (ConcreteCategory.bijective_of_isIso (A.restrictAppIso W.ι U).inv).comp E.bijective
  have hW : Set.range (j ≫ i) ⊆ Set.range W.ι := by
    change Set.range (j ≫ i) ⊆ (W.ι.opensRange : Set X)
    rw [W.opensRange_ι]
    rintro _ ⟨y, rfl⟩
    exact y.2
  let p := IsOpenImmersion.lift W.ι (j ≫ i) hW
  let N := (Scheme.Modules.pullback i).obj A
  let α : structureModule C ⟶ N := (unitPullback i).hom ≫ (Scheme.Modules.pullback i).map αX
  letI : IsIso ((Scheme.Modules.restrictFunctor j).map ((Scheme.Modules.pullback i).map αX)) :=
    restrict_pullback_isIso p (IsOpenImmersion.lift_fac W.ι (j ≫ i) hW) αX
  haveI : IsIso ((Scheme.Modules.restrictFunctor j).map α) := by
    dsimp only [α]
    rw [Functor.map_comp]
    infer_instance
  obtain ⟨e, he⟩ := restricted_section_split j N α
  refine ⟨structureModule C, ?_, ?_⟩
  · intro z
    exact ⟨⊤, trivial, ⟨Scheme.Modules.restrictUnitIso (⊤ : C.Opens).ι⟩⟩
  · intro n _
    exact sections_tensorPower_of_split j N (α.app ⊤ (1 : Γ(C, ⊤))) e he n

end Nefness

section CanonicalSurface

open Opposite TopCat TopologicalSpace CategoryTheory.Limits
open HomogeneousLocalization ProjectiveSpectrum.StructureSheaf Function
open scoped TensorProduct MonoidalCategory

section WedgeMap

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
variable {M N P : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]

private def restrictAlternating [AddCommGroup P] [Module R P] [Module S P] [IsScalarTower R S P]
    (q : N [⋀^Fin 2]→ₗ[S] P) : N [⋀^Fin 2]→ₗ[R] P where
  toMultilinearMap := q.toMultilinearMap.restrictScalars R
  map_eq_zero_of_eq' := q.map_eq_zero_of_eq'

private noncomputable def wedgeMap (g : M →ₗ[R] N) :
    (⋀[R]^2 M) →ₗ[R] (⋀[S]^2 N) :=
  exteriorPower.alternatingMapLinearEquiv
    ((restrictAlternating (R := R) (exteriorPower.ιMulti S 2)).compLinearMap g)

private theorem wedgeMap_ι (g : M →ₗ[R] N) (a : Fin 2 → M) :
    wedgeMap (S := S) g (exteriorPower.ιMulti R 2 a) = exteriorPower.ιMulti S 2 (g ∘ a) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

private theorem wedgeMap_span (g : M →ₗ[R] N) (hg : Submodule.span S (Set.range g) = ⊤) :
    Submodule.span S (Set.range (wedgeMap (S := S) g)) = ⊤ := by
  apply top_unique
  rw [← exteriorPower.ιMulti_span_of_span _ _ _ hg]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, ha, rfl⟩
  choose b hb using fun i ↦ ha (Set.mem_range_self i)
  exact Submodule.subset_span ⟨exteriorPower.ιMulti R 2 b, by rw [wedgeMap_ι]; congr; funext i; exact hb i⟩

private theorem exterior_basis_map {I : Type u} [LinearOrder I]
    (b : Module.Basis I R M) (c : Module.Basis I S N)
    (g : M →ₗ[R] N) (hg : ∀ i, g (b i) = c i) (a : Set.powersetCard I 2) :
    wedgeMap (S := S) g (b.exteriorPower 2 a) = c.exteriorPower 2 a := by
  simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, wedgeMap_ι]
  congr 1
  funext i
  exact hg _

set_option maxHeartbeats 1000000 in
private theorem wedgeMap_injective [Module.Finite R M] [Module.Projective R M]
    (g : M →ₗ[R] N) (hg : IsBaseChange S g)
    (hs : Injective (algebraMap R S)) : Injective (wedgeMap (S := S) g) := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R M
  obtain ⟨j, hj⟩ := Module.projective_lifting_property p (LinearMap.id : M →ₗ[R] M) hp
  let F := Fin n → R
  let H := S ⊗[R] F
  let q : F →ₗ[R] H := TensorProduct.mk R S F 1
  let t : N →ₗ[S] H := hg.lift (q.comp j)
  have ht (a : M) : t (g a) = q (j a) := IsBaseChange.lift_eq hg _ _
  let b := Pi.basisFun R (Fin n)
  let c := (TensorProduct.isBaseChange R F S).basis b
  have hq : Injective (wedgeMap (S := S) q) := by
    let e := b.exteriorPower 2
    let d := c.exteriorPower 2
    have hbc (i : Fin n) : q (b i) = c i :=
      ((TensorProduct.isBaseChange R F S).basis_apply b i).symm
    have he (i : Set.powersetCard (Fin n) 2) : wedgeMap (S := S) q (e i) = d i := by
      change wedgeMap (S := S) q (b.exteriorPower 2 i) = c.exteriorPower 2 i
      rw [exteriorPower.basis_apply, exteriorPower.basis_apply]
      rw [exteriorPower.ιMulti_family, exteriorPower.ιMulti_family, wedgeMap_ι]
      congr 1
      funext m
      exact hbc _
    have hrepr (a : ⋀[R]^2 F) (i) : d.repr (wedgeMap (S := S) q a) i = algebraMap R S (e.repr a i) := by
      have h : (d.repr.toLinearMap.restrictScalars R).comp (wedgeMap (S := S) q) =
          (Finsupp.mapRange.linearMap (Algebra.linearMap R S)).comp e.repr.toLinearMap := by
        apply e.ext
        intro x
        ext y
        change d.repr (wedgeMap (S := S) q (e x)) y =
          algebraMap R S (e.repr (e x) y)
        rw [he, d.repr_self, e.repr_self]
        by_cases hxy : x = y <;> simp [Finsupp.single_apply, hxy, eq_comm]
      exact DFunLike.congr_fun (LinearMap.congr_fun h a) i
    intro a a' h
    apply e.repr.injective
    ext i
    apply hs
    rw [← hrepr, ← hrepr, h]
  have hcomp : ((exteriorPower.map 2 t).restrictScalars R).comp (wedgeMap (S := S) g) =
      (wedgeMap (S := S) q).comp (exteriorPower.map 2 j) := by
    apply exteriorPower.linearMap_ext
    ext a
    simp [wedgeMap_ι, exteriorPower.map_apply_ιMulti, Function.comp_def, ht]
  intro a a' h
  apply exteriorPower.map_injective (n := 2) p hj
  apply hq
  change ((wedgeMap (S := S) q).comp (exteriorPower.map 2 j)) a =
    ((wedgeMap (S := S) q).comp (exteriorPower.map 2 j)) a'
  rw [← hcomp]
  exact congrArg (exteriorPower.map 2 t) h

end WedgeMap

private theorem twoForm_ext {k A P : Type u} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup P] [Module A P] {g h : (⋀[A]^2 (KaehlerDifferential k A)) →ₗ[A] P}
    (H : ∀ a b : A,
      g (exteriorPower.ιMulti A 2 ![KaehlerDifferential.D k A a, KaehlerDifferential.D k A b]) =
      h (exteriorPower.ιMulti A 2 ![KaehlerDifferential.D k A a, KaehlerDifferential.D k A b])) :
    g = h := by
  rw [Submodule.linearMap_eq_iff_of_span_eq_top g h
    (exteriorPower.ιMulti_span_of_span A 2 _ (KaehlerDifferential.span_range_derivation k A))]
  rintro ⟨_, a, ha, rfl⟩
  obtain ⟨v, hv⟩ := ha (Set.mem_range_self 0)
  obtain ⟨w, hw⟩ := ha (Set.mem_range_self 1)
  have e : a = ![KaehlerDifferential.D k A v, KaehlerDifferential.D k A w] := by
    funext i
    fin_cases i
    · exact hv.symm
    · exact hw.symm
  change g (exteriorPower.ιMulti A 2 a) = h (exteriorPower.ιMulti A 2 a)
  rw [e]
  exact H v w

private noncomputable def twoFormDet {k A F : Type u} [Field k] [CommRing A] [CommRing F]
    [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
    (δ : Fin 2 → Derivation k F F) : (⋀[A]^2 (KaehlerDifferential k A)) →ₗ[A] F :=
  exteriorPower.alternatingMapLinearEquiv <|
    (restrictAlternating (R := A) (Matrix.detRowAlternating (n := Fin 2) (R := F))).compLinearMap <|
      LinearMap.pi (fun i ↦ ((δ i).compAlgebraMap A).liftKaehlerDifferential)

private theorem twoFormDet_wedge {k A F : Type u} [Field k] [CommRing A] [CommRing F]
    [Algebra k A] [Algebra k F] [Algebra A F] [IsScalarTower k A F]
    (δ : Fin 2 → Derivation k F F) (a b : A) :
    twoFormDet δ (exteriorPower.ιMulti A 2 ![KaehlerDifferential.D k A a, KaehlerDifferential.D k A b]) =
      δ 0 (algebraMap A F a) * δ 1 (algebraMap A F b) -
        δ 1 (algebraMap A F a) * δ 0 (algebraMap A F b) := by
  rw [twoFormDet, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change Matrix.det (Matrix.of (fun i j ↦
    ((δ j).compAlgebraMap A).liftKaehlerDifferential
      (![KaehlerDifferential.D k A a, KaehlerDifferential.D k A b] i))) = _
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Derivation.liftKaehlerDifferential_comp_D]
  rfl

private theorem localized_wedge_clear {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {M W : Type u} [AddCommGroup M] [Module R M] [AddCommGroup W] [Module S W]
    [Module R W] [IsScalarTower R S W] (r : R) [IsLocalization.Away r S]
    (g : M →ₗ[R] W) (hg : Submodule.span S (Set.range g) = ⊤) (w : W) :
    ∃ n : ℕ, ∃ v : M, g v = (r ^ n) • w := by
  have hw : w ∈ Submodule.span S (Set.range g) := hg.symm ▸ Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    exact ⟨0, v, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add w z _ _ hw hz =>
    obtain ⟨n, v, hv⟩ := hw
    obtain ⟨m, u, hu⟩ := hz
    refine ⟨n + m, r^m • v + r^n • u, ?_⟩
    simp only [map_add, map_smul, hv, hu, smul_add, smul_smul, ← pow_add]
    rw [Nat.add_comm m n]
  | smul a w _ hw =>
    obtain ⟨n, v, hv⟩ := hw
    obtain ⟨⟨b, c⟩, hc⟩ := IsLocalization.surj (Submonoid.powers r) a
    obtain ⟨m, hm⟩ := c.prop
    have he : algebraMap R S (r ^ m) * a = algebraMap R S b := by
      change r ^ m = c.val at hm
      rw [hm, mul_comm]
      exact hc
    refine ⟨m + n, b • v, ?_⟩
    calc
      g (b • v) = b • ((r ^ n) • w) := by rw [map_smul, hv]
      _ = (r ^ (m + n)) • (a • w) := by
        rw [← IsScalarTower.algebraMap_smul S b, ← IsScalarTower.algebraMap_smul S (r ^ n),
          ← IsScalarTower.algebraMap_smul S (r ^ (m + n))]
        rw [smul_smul, smul_smul, pow_add, map_mul, mul_right_comm _ _ a, he]


section EulerCalculus
abbrev G := ℤ × (ℤ × ℤ)
abbrev B (k : Type u) [Field k] := AddMonoidAlgebra k G
abbrev F (k : Type u) [Field k] := FractionRing (B k)
variable {k : Type u} [Field k]

private noncomputable def eulerLinear (w : G →+ ℤ) : B k →ₗ[k] B k :=
  (Finsupp.linearCombination k fun p ↦ AddMonoidAlgebra.single p (w p : k)).comp
    (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap

private theorem eulerLinear_single (w : G →+ ℤ) (p : G) (a : k) :
    eulerLinear w (AddMonoidAlgebra.single p a) = AddMonoidAlgebra.single p (a * (w p : k)) := by
  simp [eulerLinear, Finsupp.linearCombination_single, AddMonoidAlgebra.smul_single, smul_eq_mul]

private noncomputable def eulerDerivation (w : G →+ ℤ) : Derivation k (B k) (B k) where
  toLinearMap := eulerLinear w
  map_one_eq_zero' := by simp [AddMonoidAlgebra.one_def, eulerLinear_single]
  leibniz' a b := by
    change eulerLinear w (a * b) = a * eulerLinear w b + b * eulerLinear w a
    induction a using AddMonoidAlgebra.induction_on generalizing b with
    | of p =>
      induction b using AddMonoidAlgebra.induction_on with
      | of q =>
        simp only [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.single_mul_single,
          eulerLinear_single, smul_eq_mul, mul_one, one_mul, map_add, Int.cast_add]
        rw [show Multiplicative.toAdd (Multiplicative.ofAdd q) +
          Multiplicative.toAdd (Multiplicative.ofAdd p) =
          Multiplicative.toAdd (Multiplicative.ofAdd p) +
          Multiplicative.toAdd (Multiplicative.ofAdd q) from add_comm _ _,
          ← AddMonoidAlgebra.single_add]
        congr 1
        exact add_comm _ _
      | add b₁ b₂ h₁ h₂ =>
        rw [mul_add, map_add, h₁, h₂]
        simp only [map_add, mul_add, add_mul, add_add_add_comm]
      | smul r b h =>
        simpa [mul_smul_comm, smul_mul_assoc, smul_add] using congrArg (fun x : B k ↦ r • x) h
    | add a₁ a₂ h₁ h₂ => simp [mul_add, add_mul, h₁, h₂, add_add_add_comm]
    | smul r a h =>
      simpa [mul_smul_comm, smul_mul_assoc, smul_add] using congrArg (fun x : B k ↦ r • x) (h b)

private noncomputable def eulerFraction (w : G →+ ℤ) : Derivation k (F k) (F k) :=
  letI : Algebra.FormallyEtale (B k) (F k) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (B k))
  let hc := KaehlerDifferential.isBaseChange_of_formallyEtale k (B k) (F k)
  KaehlerDifferential.linearMapEquivDerivation k (F k) <|
    hc.lift ((IsScalarTower.toAlgHom (B k) (B k) (F k)).toLinearMap.comp
      (eulerDerivation w).liftKaehlerDifferential)

private theorem eulerFraction_algebraMap (w : G →+ ℤ) (a : B k) :
    eulerFraction w (algebraMap (B k) (F k) a) =
      algebraMap (B k) (F k) (eulerLinear w a) := by
  simp only [eulerFraction, KaehlerDifferential.linearMapEquivDerivation_apply_apply,
    ← KaehlerDifferential.map_D k k (B k) (F k), IsBaseChange.lift_eq,
    LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
  rfl


end EulerCalculus

variable {k : Type u} [Field k]

private noncomputable local instance surfaceScalar (U : (toricSurface k).Opens) :
    Algebra k Γ(toricSurface k, U) :=
  (sectionScalar (Model.surfaceMap k) U).toAlgebra

private noncomputable local instance formRatModule (U : (toricSurface k).Opens) :
    Module Γ(toricSurface k, U) (U → Rat k) := ratModule U

private noncomputable abbrev Forms (U : (toricSurface k).Opens) :=
  ⋀[Γ(toricSurface k, U)]^2 (KaehlerDifferential k Γ(toricSurface k, U))

private noncomputable abbrev sectionRes {U V : (toricSurface k).Opens} (h : V ≤ U) :
    Γ(toricSurface k, U) →+* Γ(toricSurface k, V) :=
  ((toricSurface k).presheaf.map (homOfLE h).op).hom

private theorem sectionRes_scalar {U V : (toricSurface k).Opens} (h : V ≤ U) (r : k) :
    sectionRes h (algebraMap k Γ(toricSurface k, U) r) =
      algebraMap k Γ(toricSurface k, V) r := by
  let f := Model.surfaceMap k
  let γ := (Scheme.ΓSpecIso (CommRingCat.of k)).inv
  let j : V ⟶ U := homOfLE h
  change ((γ ≫ f.appLE ⊤ U (by simp)) ≫ (toricSurface k).presheaf.map j.op) r =
    (γ ≫ f.appLE ⊤ V (by simp)) r
  have e := Scheme.Hom.appLE_map (f := f) (U := ⊤) (e := by simp) j.op
  exact congrArg (fun a ↦ (γ ≫ a) r) e

private theorem ratEval_scalar {U : (toricSurface k).Opens} (x : U) (r : k) :
    ratEval x (algebraMap k Γ(toricSurface k, U) r) = algebraMap k (Rat k) r := by
  rw [← sectionRes_scalar (show U ≤ ⊤ from le_top), ratEval_res]
  let a := sectionScalar (Model.surfaceMap k) ⊤ r
  have h := constant_of_local (ratEval_locally_const a) ((homOfLE (show U ≤ ⊤ from le_top)) x)
    (generic_of_global (k := k))
  exact h.trans (ratEval_global_scalar (false, false, false) r)

private def coordinateWeight (j : Fin 2) : (ℤ × Lattice) →+ ℤ :=
  (if j = 0 then AddMonoidHom.fst ℤ ℤ else AddMonoidHom.snd ℤ ℤ).comp
    (AddMonoidHom.snd ℤ Lattice)

private noncomputable def coordinateEuler (j : Fin 2) : Derivation k (Rat k) (Rat k) :=
  eulerFraction (coordinateWeight j)

private theorem coordinateEuler_character (p : Lattice) (j : Fin 2) :
    coordinateEuler (k := k) j (character p) =
      ((if j = 0 then p.1 else p.2 : ℤ) : Rat k) * character p := by
  rw [coordinateEuler, character, eulerFraction_algebraMap, eulerLinear_single, one_mul]
  rw [← map_intCast (algebraMap (GradedLaurent k) (Rat k)), ← map_mul]
  have h (z : ℤ) :
      (z : GradedLaurent k) * AddMonoidAlgebra.single (0, p) 1 =
        AddMonoidAlgebra.single (0, p) (z : k) := by
    rw [← map_intCast (algebraMap k (GradedLaurent k)), ← Algebra.smul_def,
      AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h]
  congr 1
  fin_cases j <;> rfl

private noncomputable def formEvalAt {U : (toricSurface k).Opens} (x : U) :
    letI := (ratEval x).toAlgebra
    Forms U →ₗ[Γ(toricSurface k, U)] Rat k := by
  letI := (ratEval x).toAlgebra
  letI : IsScalarTower k Γ(toricSurface k, U) (Rat k) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ratEval_scalar x r).symm
  exact twoFormDet coordinateEuler

private theorem formEvalAt_wedge {U : (toricSurface k).Opens} (x : U)
    (a b : Γ(toricSurface k, U)) :
    formEvalAt x (wedgeOfDifferentials (Model.surfaceMap k) U a b) =
      coordinateEuler 0 (ratEval x a) * coordinateEuler 1 (ratEval x b) -
        coordinateEuler 1 (ratEval x a) * coordinateEuler 0 (ratEval x b) := by
  letI := (ratEval x).toAlgebra
  letI : IsScalarTower k Γ(toricSurface k, U) (Rat k) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ratEval_scalar x r).symm
  exact twoFormDet_wedge coordinateEuler a b

private noncomputable def formEval (U : (toricSurface k).Opens) :
    Forms U →ₗ[Γ(toricSurface k, U)] (U → Rat k) where
  toFun ω x := formEvalAt x ω
  map_add' a b := by
    funext x
    letI := (ratEval x).toAlgebra
    exact map_add (formEvalAt x) a b
  map_smul' r a := by
    funext x
    letI := (ratEval x).toAlgebra
    exact (formEvalAt x).map_smul r a

private theorem formEval_constant {U : (toricSurface k).Opens} (ω : Forms U)
    (x y : U) : formEval U ω x = formEval U ω y := by
  letI := (ratEval x).toAlgebra
  let H : Forms U →ₗ[Γ(toricSurface k, U)] Rat k := {
    toFun a := formEval U a y
    map_add' a b := congrFun ((formEval U).map_add a b) y
    map_smul' r a := by
      rw [(formEval U).map_smul]
      change ratEval y r * formEval U a y = ratEval x r * formEval U a y
      rw [constant_of_local (ratEval_locally_const r) y x] }
  have e : formEvalAt x = H := by
    apply twoForm_ext
    intro a b
    change formEvalAt x (wedgeOfDifferentials (Model.surfaceMap k) U a b) =
      formEvalAt y (wedgeOfDifferentials (Model.surfaceMap k) U a b)
    rw [formEvalAt_wedge, formEvalAt_wedge,
      constant_of_local (ratEval_locally_const a) x y,
      constant_of_local (ratEval_locally_const b) x y]
  exact LinearMap.congr_fun e ω

private noncomputable def differentialRes {U V : (toricSurface k).Opens} (h : V ≤ U) :
    letI := (sectionRes h).toAlgebra
    KaehlerDifferential k Γ(toricSurface k, U) →ₗ[Γ(toricSurface k, U)]
      KaehlerDifferential k Γ(toricSurface k, V) := by
  letI := (sectionRes h).toAlgebra
  letI : IsScalarTower k Γ(toricSurface k, U) Γ(toricSurface k, V) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (sectionRes_scalar h r).symm
  exact KaehlerDifferential.map k k Γ(toricSurface k, U) Γ(toricSurface k, V)

private noncomputable def formRes {U V : (toricSurface k).Opens} (h : V ≤ U) :
    letI := (sectionRes h).toAlgebra
    Forms U →ₗ[Γ(toricSurface k, U)] Forms V := by
  letI := (sectionRes h).toAlgebra
  exact wedgeMap (S := Γ(toricSurface k, V)) (differentialRes h)

private theorem formRes_wedge {U V : (toricSurface k).Opens} (h : V ≤ U) (a b : Γ(toricSurface k, U)) :
    formRes h (wedgeOfDifferentials (Model.surfaceMap k) U a b) =
      wedgeOfDifferentials (Model.surfaceMap k) V (sectionRes h a) (sectionRes h b) := by
  letI := (sectionRes h).toAlgebra
  letI : IsScalarTower k Γ(toricSurface k, U) Γ(toricSurface k, V) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (sectionRes_scalar h r).symm
  change wedgeMap (S := Γ(toricSurface k, V)) (differentialRes h)
    (exteriorPower.ιMulti _ 2 _) = _
  rw [wedgeMap_ι]
  unfold wedgeOfDifferentials
  congr 1
  funext j
  fin_cases j <;> exact KaehlerDifferential.map_D k k Γ(toricSurface k, U) Γ(toricSurface k, V) _

private theorem formEval_res {U V : (toricSurface k).Opens} (h : V ≤ U)
    (ω : Forms U) (x : V) :
    formEval V (formRes h ω) x = formEval U ω ((homOfLE h : V ⟶ U) x) := by
  let j : V ⟶ U := homOfLE h
  letI := (sectionRes h).toAlgebra
  letI := (ratEval (j x)).toAlgebra
  let g : Forms U →ₗ[Γ(toricSurface k, U)] Rat k := {
    toFun t := formEval V (formRes h t) x
    map_add' a b := by rw [map_add, map_add]; rfl
    map_smul' r a := by
      rw [(formRes h).map_smul]
      change formEval V (sectionRes h r • formRes h a) x = _
      rw [(formEval V).map_smul]
      rfl }
  let d : Forms U →ₗ[Γ(toricSurface k, U)] Rat k := {
    toFun t := formEval U t (j x)
    map_add' a b := by rw [map_add]; rfl
    map_smul' r a := by rw [(formEval U).map_smul]; rfl }
  have hd : g = d := by
    apply twoForm_ext
    intro a b
    change formEvalAt x (formRes h (wedgeOfDifferentials (Model.surfaceMap k) U a b)) =
      formEvalAt (j x) (wedgeOfDifferentials (Model.surfaceMap k) U a b)
    rw [formRes_wedge, formEvalAt_wedge, formEvalAt_wedge]
    rfl
  exact LinearMap.congr_fun hd ω

private theorem sectionRes_etale {U V : (toricSurface k).Opens} (h : V ≤ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    (sectionRes h).Etale := by
  letI : IsAffine V.toScheme := hV
  have hpre : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ U := by
    rw [← V.ι_preimage_self]
    exact Scheme.Hom.preimage_mono _ h
  have he := HasRingHomProperty.appLE (P := @Etale) (f := V.ι)
    (inferInstance : Etale V.ι) ⟨U, hU⟩ ⟨⊤, isAffineOpen_top V.toScheme⟩ hpre
  rw [Scheme.Opens.ι_appLE] at he
  have e : ∀ h' : V.ι ''ᵁ (⊤ : V.toScheme.Opens) ≤ U, (sectionRes h').Etale :=
    fun _ ↦ he
  exact (V.ι_image_top ▸ e) h

private noncomputable def chartPolynomialEquiv (i : Chart) :
    MvPolynomial (Fin 2) k ≃+* Γ(toricSurface k, vertexOpen k i) :=
  (vertexRingPolynomial k i).symm.trans
    (Proj.basicOpenIsoAway (octagonGrading k) (vertexMonomial k i)
      (vertexMonomial_mem k i) Nat.one_pos).commRingCatIsoToRingEquiv

private theorem chartPolynomialScalar (i : Chart) (r : k) :
    chartPolynomialEquiv i (algebraMap k (MvPolynomial (Fin 2) k) r) =
      algebraMap k Γ(toricSurface k, vertexOpen k i) r := by
  change chartSection i ((vertexRingPolynomial k i).symm (MvPolynomial.C r)) =
    sectionScalar (Model.surfaceMap k) (vertexOpen k i) r
  rw [chartScalar_eq]
  apply congrArg (chartSection i)
  exact (vertexRingPolynomial k i).symm_apply_eq.mpr
    (congrArg (fun f : k →+* MvPolynomial (Fin 2) k ↦ f r) (vertexRingPolynomial_scalar k i)).symm

private noncomputable def chartCoordinateExponent (i : Chart) (j : Fin 2) : TangentMonoid i :=
  (tangentEquiv i).symm (if j = 0 then (1, 0) else (0, 1))

private theorem chartCoordinateExponent_monomial (i : Chart) (j : Fin 2) :
    tangentPolynomialMonomials i (chartCoordinateExponent i j) = Finsupp.single j 1 := by
  change Finsupp.addEquivFunOnFinite.symm
    ((finTwoArrowEquiv ℕ).symm ((tangentEquiv i) (chartCoordinateExponent i j))) = _
  rw [chartCoordinateExponent, AddEquiv.apply_symm_apply]
  apply Finsupp.addEquivFunOnFinite.injective
  rw [AddEquiv.apply_symm_apply]
  funext p
  change (finTwoArrowEquiv ℕ).symm (if j = 0 then (1, 0) else (0, 1)) p = Finsupp.single j 1 p
  fin_cases j <;> fin_cases p
  · change 1 = Finsupp.single (0 : Fin 2) (1 : ℕ) 0
    simp
  · change 0 = Finsupp.single (0 : Fin 2) (1 : ℕ) 1
    simp [show (0 : Fin 2) ≠ 1 by decide]
  · change 0 = Finsupp.single (1 : Fin 2) (1 : ℕ) 0
    simp [show (1 : Fin 2) ≠ 0 by decide]
  · change 1 = Finsupp.single (1 : Fin 2) (1 : ℕ) 1
    simp

private theorem chartPolynomialRat (i : Chart) (x : vertexOpen k i) (j : Fin 2) :
    ratEval x (chartPolynomialEquiv i (MvPolynomial.X j)) =
      character (chartCoordinateExponent i j).1 := by
  rw [show chartPolynomialEquiv (k := k) i (MvPolynomial.X j) =
    chartSection i ((vertexRingPolynomial k i).symm (MvPolynomial.X j)) from rfl,
    ratEval_chart]
  congr 1
  rw [← vertexRingEquiv_spec]
  have h : vertexRingEquiv k i ((vertexRingPolynomial k i).symm (MvPolynomial.X j)) =
      AddMonoidAlgebra.single (chartCoordinateExponent i j) 1 := by
    apply (AddMonoidAlgebra.domCongr k k (tangentPolynomialMonomials i)).injective
    rw [AddMonoidAlgebra.domCongr_single, chartCoordinateExponent_monomial]
    exact (vertexRingPolynomial k i).apply_symm_apply _
  rw [h, tangentIntoGradedLaurent_single]

private theorem vertex_affine (i : Chart) : IsAffineOpen (vertexOpen k i) :=
  Proj.isAffineOpen_basicOpen (octagonGrading k) _ (vertexMonomial_mem k i) Nat.one_pos

private noncomputable def chartCoordinates (i : Chart) {U : (toricSurface k).Opens}
    (h : U ≤ vertexOpen k i) (j : Fin 2) : Γ(toricSurface k, U) :=
  sectionRes h (chartPolynomialEquiv i (MvPolynomial.X j))

private theorem chartDifferentialBasis (i : Chart) {U : (toricSurface k).Opens}
    (h : U ≤ vertexOpen k i) (hU : IsAffineOpen U) :
    ∃ b : Module.Basis (Fin 2) Γ(toricSurface k, U) (KaehlerDifferential k Γ(toricSurface k, U)),
      ∀ j, b j = KaehlerDifferential.D k Γ(toricSurface k, U) (chartCoordinates i h j) := by
  let P := MvPolynomial (Fin 2) k
  let R := Γ(toricSurface k, vertexOpen k i)
  let S := Γ(toricSurface k, U)
  let e : P ≃+* R := chartPolynomialEquiv i
  let t : P →+* S := (sectionRes h).comp e.toRingHom
  letI := t.toAlgebra
  letI : IsScalarTower k P S := IsScalarTower.of_algebraMap_eq fun r ↦
    ((congrArg (sectionRes h) (chartPolynomialScalar i r)).trans (sectionRes_scalar h r)).symm
  have ht : t.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective e.bijective)
      (sectionRes_etale h (vertex_affine i) hU)
  letI : Algebra.Etale P S := ht
  let H := KaehlerDifferential.isBaseChange_of_formallyEtale k P S
  let B := KaehlerDifferential.mvPolynomialBasis k (Fin 2)
  refine ⟨H.basis B, fun j ↦ ?_⟩
  rw [H.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply, KaehlerDifferential.map_D]
  rfl

private theorem chartWedgeBasis (i : Chart) {U : (toricSurface k).Opens}
    (h : U ≤ vertexOpen k i) (hU : IsAffineOpen U) :
    ∃ (b : Module.Basis (Set.powersetCard (Fin 2) 2) Γ(toricSurface k, U)
        (twoForms (Model.surfaceMap k) U)),
      ∀ s, b s = wedgeOfDifferentials (Model.surfaceMap k) U
        (chartCoordinates i h 0) (chartCoordinates i h 1) := by
  obtain ⟨b, hb⟩ := chartDifferentialBasis i h hU
  refine ⟨b.exteriorPower 2, fun s ↦ ?_⟩
  change (b.exteriorPower 2) s = (_ : Forms U)
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  have he (j : Fin 2) : (Set.powersetCard.ofFinEmbEquiv.symm s) j = j :=
    congrFun (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono.eq_id j
  unfold wedgeOfDifferentials
  congr 1
  funext j
  rw [Function.comp_apply, he, hb]
  fin_cases j <;> rfl

private theorem chartWedgeValue (i : Chart) {U : (toricSurface k).Opens}
    (h : U ≤ vertexOpen k i) (x : U) :
    formEval U (wedgeOfDifferentials (Model.surfaceMap k) U
      (chartCoordinates i h 0) (chartCoordinates i h 1)) x =
      (latticeDet (chartCoordinateExponent i 0).1 (chartCoordinateExponent i 1).1 : Rat k) *
        character (-anticanonicalExponent i) := by
  change formEvalAt x _ = _
  rw [formEvalAt_wedge, chartCoordinates, chartCoordinates, ratEval_res, ratEval_res,
    chartPolynomialRat, chartPolynomialRat]
  simp only [coordinateEuler_character, if_pos rfl, show (1 : Fin 2) ≠ 0 by decide, if_false, if_true]
  rw [← canonical_exponent_vertex, character_add]
  simp only [latticeDet, Int.cast_sub, Int.cast_mul]
  change _ = _ * (character (chartCoordinateExponent i 0).1 * character (chartCoordinateExponent i 1).1)
  ring

private def canonicalExponent (i : Chart) : Lattice := -anticanonicalExponent i

private theorem canonicalAdmissible : Admissible canonicalExponent := by
  intro i j
  simpa only [canonicalExponent, neg_sub_neg] using (anticanonical_transition_in_tangent i j).2

private theorem chartFormIso (i : Chart) {U : (toricSurface k).Opens} (h : U ≤ vertexOpen k i)
    (hU : IsAffineOpen U) :
    ∃ E : Forms U ≃ₗ[Γ(toricSurface k, U)] fractionSubmodule canonicalExponent 1 U,
      ∀ ω x, (E ω).1 x = formEval U ω x := by
  classical
  obtain ⟨b, hb⟩ := chartWedgeBasis i h hU
  change Module.Basis (Set.powersetCard (Fin 2) 2) Γ(toricSurface k, U) (Forms U) at b
  let J := Set.powersetCard (Fin 2) 2
  let j : J := ⟨Finset.univ, by change (Finset.univ : Finset (Fin 2)).card = 2; simp⟩
  letI : Subsingleton J := ⟨fun a b ↦ Subtype.ext
    ((Finset.eq_univ_of_card a.val a.prop).trans (Finset.eq_univ_of_card b.val b.prop).symm)⟩
  let d := latticeDet (chartCoordinateExponent i 0).1 (chartCoordinateExponent i 1).1
  have hd : d = 1 ∨ d = -1 := canonical_det_vertex i
  have hu : IsUnit (d : Γ(toricSurface k, U)) := by
    rcases hd with hd | hd <;> simp [hd]
  obtain ⟨v, hv⟩ := hu
  let R := Γ(toricSurface k, U)
  let T := chartTrivialization canonicalExponent canonicalAdmissible 1 i h
  let E := (b.repr.trans (Finsupp.uniqueLinearEquiv R R j)).trans
    ((LinearEquiv.smulOfUnit (M := R) v).trans T)
  refine ⟨E, ?_⟩
  let g : Forms U →ₗ[Γ(toricSurface k, U)] (U → Rat k) :=
    (fractionSubmodule canonicalExponent 1 U).subtype.comp E.toLinearMap
  have hg : g = formEval U := by
    apply b.ext
    intro s
    have hs : s = j := Subsingleton.elim _ _
    subst s
    have he : E (b j) = T v := by
      change T (v • ((Finsupp.uniqueLinearEquiv R R j) (b.repr (b j)))) = _
      rw [b.repr_self]
      change T (v • (Finsupp.single j (1 : R)) j) = _
      rw [Finsupp.single_eq_same]
      congr 1
      exact mul_one (v : R)
    change (E (b j)).1 = formEval U (b j)
    rw [he]
    funext x
    have hbx : formEval U (b j) x =
        formEval U (wedgeOfDifferentials (Model.surfaceMap k) U
          (chartCoordinates i h 0) (chartCoordinates i h 1)) x :=
      congrArg (fun z : Forms U ↦ formEval U z x) (hb j)
    rw [hbx, chartWedgeValue]
    change character (1 • canonicalExponent i) * ratEval x (v : R) = _
    rw [hv, map_intCast, one_nsmul, mul_comm]
    rfl
  exact fun ω x ↦ congrFun (LinearMap.congr_fun hg ω) x

private noncomputable def canonicalFormMap {U : (toricSurface k).Opens} (hU : IsAffineOpen U) :
    Forms U →ₗ[Γ(toricSurface k, U)] fractionSubmodule canonicalExponent 1 U where
  toFun ω := ⟨formEval U ω, by
    refine ⟨constancy.sheafifyOf (formEval_constant ω), ?_⟩
    intro x i hi
    obtain ⟨r, hr, hx⟩ := hU.exists_basicOpen_le (V := U ⊓ vertexOpen k i) ⟨x.1, x.2, hi⟩ x.2
    let V := (toricSurface k).basicOpen r
    let h : V ≤ U := hr.trans inf_le_left
    let y : V := ⟨x.1, hx⟩
    obtain ⟨E, hE⟩ := chartFormIso i (hr.trans inf_le_right) (hU.basicOpen r)
    let a := E (formRes h ω)
    obtain ⟨b, hb⟩ := a.prop.2 y i hi
    exact ⟨b, ((formEval_res h ω y).symm.trans (hE _ _).symm).trans hb⟩⟩
  map_add' a b := Subtype.ext ((formEval U).map_add a b)
  map_smul' r a := Subtype.ext ((formEval U).map_smul r a)

private theorem canonicalFormMap_value {U : (toricSurface k).Opens} (hU : IsAffineOpen U)
    (ω : Forms U) (x : U) : (canonicalFormMap hU ω).1 x = formEval U ω x := rfl

private theorem sectionAlgebraSmooth {U : (toricSurface k).Opens} (hU : IsAffineOpen U) :
    Algebra.Smooth k Γ(toricSurface k, U) := by
  let f := Model.surfaceMap k
  letI : SmoothOfRelativeDimension 2 f := smooth_surface k
  have hf : Smooth f := SmoothOfRelativeDimension.smooth 2 f
  have H := HasRingHomProperty.appLE (P := @Smooth) (f := f) hf
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  change (sectionScalar f U).Smooth
  exact RingHom.Smooth.respectsIso.right (f.appLE ⊤ U (by simp)).hom
    (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv.symm H

private theorem forms_subsingleton {U : (toricSurface k).Opens} (h : IsEmpty U) :
    Subsingleton (Forms U) := by
  letI : IsEmpty U := h
  letI : Subsingleton Γ(toricSurface k, U) := ⟨fun a b ↦ Subtype.ext
    (funext (fun (x : U) ↦ h.false x |>.elim))⟩
  exact Module.subsingleton Γ(toricSurface k, U) (Forms U)

set_option maxHeartbeats 1200000 in
private theorem formRes_injective {U V : (toricSurface k).Opens} (h : V ≤ U)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (y : V) : Injective (formRes h) := by
  letI := (sectionRes h).toAlgebra
  letI : IsScalarTower k Γ(toricSurface k, U) Γ(toricSurface k, V) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (sectionRes_scalar h r).symm
  letI : Algebra.Smooth k Γ(toricSurface k, U) := sectionAlgebraSmooth hU
  letI : Algebra.Etale Γ(toricSurface k, U) Γ(toricSurface k, V) := sectionRes_etale h hU hV
  letI : IsIntegral (toricSurface k) := integral_surface k
  letI : Nonempty V := ⟨y⟩
  have hinj : Injective (sectionRes h) := AlgebraicGeometry.map_injective_of_isIntegral (toricSurface k) (homOfLE h : V ⟶ U)
  exact wedgeMap_injective (differentialRes h)
    (KaehlerDifferential.isBaseChange_of_formallyEtale k _ _) hinj

private theorem canonicalFormMap_injective {U : (toricSurface k).Opens} (hU : IsAffineOpen U) :
    Injective (canonicalFormMap hU) := by
  classical
  cases isEmpty_or_nonempty U with
  | inl h =>
    letI := forms_subsingleton h
    exact Function.injective_of_subsingleton _
  | inr h =>
    obtain ⟨x⟩ := h
    obtain ⟨i, hi⟩ := in_some_vertex x.1
    obtain ⟨r, hr, hx⟩ := hU.exists_basicOpen_le (V := U ⊓ vertexOpen k i) ⟨x.1, x.2, hi⟩ x.2
    let V := (toricSurface k).basicOpen r
    let h : V ≤ U := hr.trans inf_le_left
    obtain ⟨E, hE⟩ := chartFormIso i (hr.trans inf_le_right) (hU.basicOpen r)
    intro a b eq
    apply formRes_injective h hU (hU.basicOpen r) ⟨x.1, hx⟩
    apply E.injective
    apply Subtype.ext
    funext y
    rw [hE, hE, formEval_res, formEval_res]
    exact congrArg (fun z : fractionSubmodule canonicalExponent 1 U ↦ z.1 ((homOfLE h : V ⟶ U) y)) eq

private theorem basicOpenForm_clear {U : (toricSurface k).Opens} (hU : IsAffineOpen U)
    (r : Γ(toricSurface k, U)) (w : Forms ((toricSurface k).basicOpen r)) :
    ∃ n : ℕ, ∃ a : Forms U,
      let h := (toricSurface k).basicOpen_le r
      formRes h a = (sectionRes h (r ^ n)) • w := by
  let V := (toricSurface k).basicOpen r
  let h : V ≤ U := (toricSurface k).basicOpen_le r
  let R := Γ(toricSurface k, U)
  let S := Γ(toricSurface k, V)
  letI := (sectionRes h).toAlgebra
  letI : IsScalarTower k R S := IsScalarTower.of_algebraMap_eq fun r ↦ (sectionRes_scalar h r).symm
  letI : Algebra.Etale R S := sectionRes_etale h hU (hU.basicOpen r)
  letI : IsLocalization.Away r S := hU.isLocalization_basicOpen r
  let H := KaehlerDifferential.isBaseChange_of_formallyEtale k R S
  have hspan : Submodule.span S (Set.range (differentialRes h)) = ⊤ := by
    apply top_unique
    intro x _
    exact H.inductionOn x (· ∈ Submodule.span S (Set.range (differentialRes h)))
      (Submodule.zero_mem _) (fun _ ↦ Submodule.subset_span ⟨_, rfl⟩)
      (fun _ _ hx ↦ Submodule.smul_mem _ _ hx) (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
  exact localized_wedge_clear r (formRes h) (wedgeMap_span (differentialRes h) hspan) w

private theorem canonicalFormMap_surjective {U : (toricSurface k).Opens} (hU : IsAffineOpen U) :
    Surjective (canonicalFormMap hU) := by
  intro a
  let F := canonicalFormMap hU
  let I : Ideal Γ(toricSurface k, U) :=
    { carrier := { r | r • a ∈ LinearMap.range F }
      zero_mem' := by
        change (0 : Γ(toricSurface k, U)) • a ∈ LinearMap.range F
        rw [zero_smul]
        exact Submodule.zero_mem _
      add_mem' := by
        intro r s hr hs
        change (r + s) • a ∈ LinearMap.range F
        rw [add_smul]
        exact Submodule.add_mem _ hr hs
      smul_mem' := by
        intro r s hs
        change (r * s) • a ∈ LinearMap.range F
        rw [← smul_smul]
        exact Submodule.smul_mem _ r hs }
  have hcover : U ≤ ⨆ f : (I : Set Γ(toricSurface k, U)), (toricSurface k).basicOpen f.1 := by
    intro x hx
    obtain ⟨i, hi⟩ := in_some_vertex x
    obtain ⟨r, hr, hxr⟩ := hU.exists_basicOpen_le (V := U ⊓ vertexOpen k i) ⟨x, hx, hi⟩ hx
    let V := (toricSurface k).basicOpen r
    let h := (toricSurface k).basicOpen_le r
    let y : V := ⟨x, hxr⟩
    obtain ⟨E, hE⟩ := chartFormIso i (hr.trans inf_le_right) (hU.basicOpen r)
    let a' : fractionSubmodule canonicalExponent 1 V :=
      ⟨fun v ↦ a.1 ((homOfLE h : V ⟶ U) v), (fractionPredicate canonicalExponent 1).res _ _ a.prop⟩
    obtain ⟨n, ω, hω⟩ := basicOpenForm_clear hU r (E.symm a')
    have hn : r ^ n ∈ I := by
      change r ^ n • a ∈ LinearMap.range F
      refine ⟨ω, ?_⟩
      apply Subtype.ext
      funext z
      let t : U := ⟨x, hx⟩
      change formEval U ω z = ratEval z (r ^ n) * a.1 z
      rw [formEval_constant ω z t, constant_of_local (ratEval_locally_const (r ^ n)) z t,
        constant_of_local a.prop.1 z t]
      rw [← show formEval V (formRes h ω) y = formEval U ω t from formEval_res h ω y, hω,
        (formEval V).map_smul]
      change ratEval y (sectionRes h (r ^ n)) * formEval V (E.symm a') y = _
      rw [ratEval_res, ← hE, E.apply_symm_apply]
      rfl
    apply Opens.mem_iSup.mpr
    refine ⟨⟨r ^ n, hn⟩, ?_⟩
    cases n with
    | zero => simpa only [pow_zero, Scheme.basicOpen_one] using hx
    | succ m => simpa only [(toricSurface k).basicOpen_pow r (Nat.succ_pos m)] using hxr
  have hI : I = ⊤ := by simpa only [Ideal.span_eq] using hU.self_le_iSup_basicOpen_iff.mp hcover
  have h1 : (1 : Γ(toricSurface k, U)) ∈ I := hI ▸ Submodule.mem_top
  change (1 : Γ(toricSurface k, U)) • a ∈ LinearMap.range F at h1
  rw [one_smul] at h1
  exact h1

private theorem canonical_fraction (k : Type u) [Field k] :
    IsCanonical (Model.surfaceMap k) (fractionModule (k := k) canonicalExponent 1) := by
  classical
  refine ⟨fun U hU ↦ LinearEquiv.ofBijective (canonicalFormMap hU)
    ⟨canonicalFormMap_injective hU, canonicalFormMap_surjective hU⟩, ?_⟩
  intro U V hU hV h a b
  apply Subtype.ext
  funext x
  change formEval U (wedgeOfDifferentials (Model.surfaceMap k) U a b) ((homOfLE h : V ⟶ U) x) =
    formEval V (wedgeOfDifferentials (Model.surfaceMap k) V (sectionRes h a) (sectionRes h b)) x
  exact (formEval_res h (wedgeOfDifferentials (Model.surfaceMap k) U a b) x).symm.trans
    (congrArg (fun w : Forms V ↦ formEval V w x) (formRes_wedge h a b))

end CanonicalSurface

private theorem anticanonical_surface (k : Type u) [Field k] :
    ∃ K A : (toricSurface k).Modules, IsCanonical (Model.surfaceMap k) K ∧ IsLineBundle A ∧
      Nonempty (tensor K A ≅ structureModule (toricSurface k)) ∧ IsNef A ∧
      IsBig (Model.surfaceMap k) A := by
  let e : Chart → Lattice := fun i ↦ -anticanonicalExponent i
  let K := fractionModule (k := k) e 1
  let A := fractionModule (k := k) anticanonicalExponent 1
  have he : Admissible e := by
    intro i j
    simpa only [e, neg_sub_neg] using (anticanonical_transition_in_tangent i j).2
  have ha : Admissible anticanonicalExponent :=
    fun i j ↦ (anticanonical_transition_in_tangent i j).1
  let I : tensor K A ≅ structureModule (toricSurface k) :=
    (fractionTensorIso (k := k) (g := anticanonicalExponent) (n := 0)
      he ha ha (by intro i; simp [e])).trans (fractionZeroIso _).symm
  have h : IsCanonical (Model.surfaceMap k) K := canonical_fraction k
  exact ⟨K, A, h, fraction_lineBundle _ ha 1, ⟨I⟩, anticanonical_nef k, anticanonical_big k⟩

theorem counterexample (k : Type u) [Field k] :
    ∃ L : (toricSurface k).Modules, IsWeakDelPezzo (Model.surfaceMap k) ∧
      IsLineBundle L ∧ Subsingleton Γ(L, ⊤) ∧ ¬ Subsingleton Γ(tensorPower L 2, ⊤) := by
  obtain ⟨L, hL, ⟨e₁⟩, e⟩ := line_sections_on_vertex_charts k
  have hu : Subsingleton Γ(L, ⊤) := by
    letI := subsingleton_lineSections_one k
    exact e₁.injective.subsingleton
  refine ⟨L, ⟨Model.isProjective_surfaceMap k, integral_surface k, smooth_surface k,
    anticanonical_surface k⟩, hL, hu, ?_⟩
  obtain ⟨e₂⟩ := e 2
  intro h₂
  exact not_subsingleton_lineSections_two k e₂.symm.injective.subsingleton

end Sections

end OMA.Mo264553

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264553.main) := by
  intro h
  let k := AlgebraicClosure (ULift ℚ)
  obtain ⟨L, hWeak, hL, hzero, hnonzero⟩ := OMA.Mo264553.counterexample k
  exact hnonzero (h k (OMA.Mo264553.toricSurface k) (OMA.Mo264553.Model.surfaceMap k)
    hWeak L hL hzero 2 (by decide))
