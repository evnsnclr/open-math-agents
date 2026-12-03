import OMAStatements.S_mo_192327
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/- Crux (Fakhruddin, Proposition 2, over the p-adic integers).
For every prime p, type I, subalgebra A of I → ℤ_[p], ideal m of A,
permutation σ of A, and function τ : I → I, suppose that σ has finite order,
(σ(a))(i) = a(τ(i)) for every a ∈ A and i ∈ I,
p ∣ a(i) for every a ∈ m and i ∈ I, and σ(a) − a ∈ m³ for every a ∈ A.
Then σ is the identity permutation. -/

namespace OMA.Mo192327

private theorem padicSep {p : ℕ} [Fact p.Prime] {x : ℤ_[p]}
    (h : ∀ n : ℕ, (p : ℤ_[p]) ^ n ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hx)
  have hle := (PadicInt.norm_le_pow_iff_mem_span_pow x n).mpr
    (Ideal.mem_span_singleton.mpr (h n))
  exact (not_lt_of_ge hle) hn

private theorem primeCancel {p q : ℕ} [Fact p.Prime] (hq : q.Prime)
    {s : ℕ} {x : ℤ_[p]} (h : (p : ℤ_[p]) ^ (s + 2) ∣ (q : ℤ_[p]) * x) :
    (p : ℤ_[p]) ^ (s + 1) ∣ x := by
  by_cases hqp : q = p
  · subst q
    rw [pow_succ'] at h
    obtain ⟨z, hz⟩ := h
    refine ⟨z, mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) ?_⟩
    simpa only [mul_assoc] using hz
  · have hu : IsUnit (q : ℤ_[p]) := by
      rw [← not_not (a := IsUnit _), PadicInt.not_isUnit_iff]
      rw [← Int.cast_natCast (R := ℤ_[p]), PadicInt.norm_int_lt_one_iff_dvd,
        Int.natCast_dvd_natCast]
      intro h
      exact hqp (((Nat.dvd_prime hq).mp h).resolve_left (Fact.out : p.Prime).ne_one).symm
    exact (pow_dvd_pow _ (Nat.le_succ _)).trans (hu.dvd_mul_left.mp h)

private theorem cubeVariation {p : ℕ} [Fact p.Prime] {I : Type*}
    (A : Subalgebra ℤ_[p] (I → ℤ_[p])) (m : Ideal A) (τ : I → I)
    (s : ℕ) (h : ∀ (a : A) (i : I), (p : ℤ_[p]) ^ s ∣ a.val (τ i) - a.val i)
    (hm : ∀ (a : A), a ∈ m → ∀ i, (p : ℤ_[p]) ∣ a.val i) :
    ∀ a ∈ m ^ 3, ∀ i, (p : ℤ_[p]) ^ (s + 2) ∣ a.val (τ i) - a.val i := by
  have hp (k : ℕ) (a : A) (ha : a ∈ m ^ (k + 1)) :
      (∀ i, (p : ℤ_[p]) ^ (k + 1) ∣ a.val i) ∧
        (∀ i, (p : ℤ_[p]) ^ (s + k) ∣ a.val (τ i) - a.val i) := by
    induction k generalizing a with
    | zero =>
      simpa only [Nat.zero_add, Nat.add_zero, pow_one] using And.intro (hm a (by simpa using ha)) (h a)
    | succ k ih =>
      rw [pow_succ] at ha
      refine Submodule.mul_induction_on (M := m ^ (k + 1)) (N := m) ha ?_ ?_
      · intro b hb c hc
        obtain ⟨hba, hbd⟩ := ih b hb
        constructor
        · intro i
          change _ ∣ b.val i * c.val i
          rw [pow_succ]
          exact mul_dvd_mul (hba i) (hm c hc i)
        · intro i
          change _ ∣ b.val (τ i) * c.val (τ i) - b.val i * c.val i
          rw [show b.val (τ i) * c.val (τ i) - b.val i * c.val i =
            (b.val (τ i) - b.val i) * c.val (τ i) + b.val i * (c.val (τ i) - c.val i) by ring]
          apply dvd_add
          · rw [Nat.add_succ, pow_succ]
            exact mul_dvd_mul (hbd i) (hm c hc (τ i))
          · rw [show s + (k + 1) = k + 1 + s by omega, pow_add]
            exact mul_dvd_mul (hba i) (h c i)
      · intro b c hb hc
        constructor
        · intro i
          exact dvd_add (hb.1 i) (hc.1 i)
        · intro i
          change _ ∣ b.val (τ i) + c.val (τ i) - (b.val i + c.val i)
          rw [show b.val (τ i) + c.val (τ i) - (b.val i + c.val i) =
            (b.val (τ i) - b.val i) + (c.val (τ i) - c.val i) by ring]
          exact dvd_add (hb.2 i) (hc.2 i)
  intro a ha
  exact (hp 2 a ha).2

private theorem primePermutation {p q : ℕ} [Fact p.Prime] {I : Type*}
    (A : Subalgebra ℤ_[p] (I → ℤ_[p])) (m : Ideal A) (σ : Equiv.Perm A) (τ : I → I)
    (hσ : ∀ (a : A) (i : I), (σ a).val i = a.val (τ i))
    (hm : ∀ (a : A), a ∈ m → ∀ i, (p : ℤ_[p]) ∣ a.val i)
    (hcube : ∀ a : A, σ a - a ∈ m ^ 3) (hq : q.Prime) (horder : σ ^ q = 1) :
    σ = 1 := by
  have hpow (a : A) (i : I) (n : ℕ) : ((σ ^ n) a).val i = a.val (τ^[n] i) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih, Function.iterate_succ_apply]
  have hdiv (k : ℕ) : ∀ (a : A) (i : I),
      (p : ℤ_[p]) ^ k ∣ a.val (τ i) - a.val i := by
    induction k with
    | zero => simp
    | succ k ih =>
      intro a i
      let b : A := σ a - a
      have hb (j : I) : b.val j = a.val (τ j) - a.val j := by
        change (σ a).val j - a.val j = _
        rw [hσ]
      have hvar := cubeVariation A m τ k ih hm b (hcube a)
      have hstep (n : ℕ) (j : I) : (p : ℤ_[p]) ^ (k + 2) ∣
          b.val (τ^[n] j) - b.val j := by
        induction n with
        | zero => simp
        | succ n hn =>
          rw [Function.iterate_succ_apply']
          rw [show b.val (τ (τ^[n] j)) - b.val j =
            (b.val (τ (τ^[n] j)) - b.val (τ^[n] j)) + (b.val (τ^[n] j) - b.val j) by ring]
          exact dvd_add (hvar _) hn
      have htel (n : ℕ) : (p : ℤ_[p]) ^ (k + 2) ∣
          a.val (τ^[n] i) - a.val i - (n : ℤ_[p]) * b.val i := by
        induction n with
        | zero => simp
        | succ n hn =>
          rw [Function.iterate_succ_apply', Nat.cast_succ]
          rw [show a.val (τ (τ^[n] i)) - a.val i - ((n : ℤ_[p]) + 1) * b.val i =
            (a.val (τ^[n] i) - a.val i - (n : ℤ_[p]) * b.val i) +
              (a.val (τ (τ^[n] i)) - a.val (τ^[n] i) - b.val i) by ring, ← hb]
          exact dvd_add hn (hstep n i)
      have hclose : a.val (τ^[q] i) = a.val i := by
        rw [← hpow, horder]
        rfl
      have hd := htel q
      rw [hclose, sub_self, zero_sub, dvd_neg] at hd
      rw [← hb]
      exact primeCancel hq hd
  ext a i
  rw [hσ]
  exact sub_eq_zero.mp (padicSep (fun k ↦ hdiv k a i))

private theorem orbitTorsion {p : ℕ} [Fact p.Prime] {I : Type*}
    (A : Subalgebra ℤ_[p] (I → ℤ_[p])) (m : Ideal A) (σ : Equiv.Perm A) (τ : I → I)
    (hσ : ∀ (a : A) (i : I), (σ a).val i = a.val (τ i))
    (hm : ∀ (a : A), a ∈ m → ∀ i, (p : ℤ_[p]) ∣ a.val i)
    (hcube : ∀ a : A, σ a - a ∈ m ^ 3) (hfinite : IsOfFinOrder σ) : σ = 1 := by
  by_contra hn
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hn)
  let n := orderOf σ / q
  have hqorder : orderOf (σ ^ n) = q := orderOf_pow_orderOf_div hfinite.orderOf_pos.ne' hd
  have hpow (a : A) (i : I) (k : ℕ) : ((σ ^ k) a).val i = a.val (τ^[k] i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih, Function.iterate_succ_apply]
  have hc (k : ℕ) (a : A) : (σ ^ k) a - a ∈ m ^ 3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' σ k, Equiv.Perm.mul_apply, ← sub_add_sub_cancel (σ ((σ ^ k) a)) ((σ ^ k) a) a]
      exact (m ^ 3).add_mem (hcube _) ih
  have ho : (σ ^ n) ^ q = 1 := hqorder ▸ pow_orderOf_eq_one (σ ^ n)
  have he := primePermutation A m (σ ^ n) (τ^[n]) (fun a i ↦ hpow a i n)
    hm (hc n) hq ho
  exact hq.ne_one (hqorder ▸ orderOf_eq_one_iff.mpr he)


open MvPolynomial Function
open scoped BigOperators

-- Coefficients can be reduced modulo p³ and each generator can occur with exponent at most two.
private theorem finiteJetCode {p : ℕ} [Fact p.Prime] {J A : Type*} [Fintype J] [CommRing A]
    [Algebra ℤ_[p] A] (m : Ideal A) (g : J → A)
    (hp : algebraMap ℤ_[p] A p ∈ m) (hg : ∀ j, g j ∈ m)
    (hsurj : Surjective (aeval g : MvPolynomial J ℤ_[p] →ₐ[ℤ_[p]] A)) :
    ∃ code : ((J → Fin 3) → Fin (p ^ 3)) → (A ⧸ m ^ 3), Surjective code := by
  classical
  let Q := A ⧸ m ^ 3
  let π : A →+* Q := Ideal.Quotient.mk (m ^ 3)
  let e : MvPolynomial J ℤ_[p] →+* Q := π.comp (aeval (R := ℤ_[p]) g).toRingHom
  let exp : (J → Fin 3) → (J →₀ ℕ) :=
    fun a ↦ Finsupp.equivFunOnFinite.symm (fun j ↦ (a j).val)
  have hexp {a b : J → Fin 3} (h : exp a = exp b) : a = b := by
    funext j
    apply Fin.ext
    exact congrArg (fun t : J →₀ ℕ ↦ t j) h
  have hpower (j : J) : π (g j) ^ 3 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (hg j) 3
  have hcoeff (c : ℤ_[p]) :
      e (C c) = e (C (c.appr 3 : ℤ_[p])) := by
    change π ((aeval (R := ℤ_[p]) g) (C c)) = π ((aeval (R := ℤ_[p]) g) (C (c.appr 3 : ℤ_[p])))
    rw [aeval_C, aeval_C, Ideal.Quotient.mk_eq_mk_iff_sub_mem, ← map_sub]
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec 3 c)
    rw [ha, map_mul, map_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp 3)
  have hvanish (a : J →₀ ℕ) (c : ℤ_[p]) (j : J) (hj : 3 ≤ a j) :
      e (monomial a c) = 0 := by
    have hjs : j ∈ a.support := Finsupp.mem_support_iff.mpr (by omega)
    rw [monomial_eq, Finsupp.prod, map_mul, map_prod]
    apply mul_eq_zero_of_right
    apply Finset.prod_eq_zero hjs
    rw [map_pow, show e (X j) = π (g j) by simp [e]]
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
    rw [hn, pow_add, hpower, zero_mul]
  refine ⟨fun code ↦ ∑ a, e (monomial (exp a) (code a).val), ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨F, rfl⟩ := hsurj y
  refine ⟨fun a ↦ ⟨(coeff (exp a) F).appr 3, (coeff (exp a) F).appr_lt 3⟩, ?_⟩
  change (∑ a, e (monomial (exp a) ↑((coeff (exp a) F).appr 3))) = e F
  conv_rhs => rw [MvPolynomial.as_sum F, map_sum]
  have hreplace (a : J → Fin 3) :
      e (monomial (exp a) ↑((coeff (exp a) F).appr 3)) =
        e (monomial (exp a) (coeff (exp a) F)) := by
    simp only [monomial_eq, map_mul]
    exact congrArg (fun z ↦ z * e ((exp a).prod fun n k ↦ X n ^ k)) (hcoeff _).symm
  simp_rw [hreplace]
  apply Finset.sum_bij_ne_zero (fun a _ _ ↦ exp a)
  · intro a _ ha
    by_contra h
    exact ha (by simp [notMem_support_iff.mp h])
  · intro a _ _ b _ _ hab
    exact hexp hab
  · intro a ha hne
    have hh (j : J) : a j < 3 := by
      by_contra h
      exact hne (hvanish a (coeff a F) j (by omega))
    let b (j : J) : Fin 3 := ⟨a j, hh j⟩
    have hb : exp b = a := by ext j; rfl
    exact ⟨b, Finset.mem_univ _, by rwa [hb], hb⟩
  · intro a _ _
    rfl


private noncomputable def pullback {p : ℕ} [Fact p.Prime] {I : Type*} (τ : I → I) :
    (I → ℤ_[p]) →ₐ[ℤ_[p]] (I → ℤ_[p]) where
  toFun a := a ∘ τ
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

-- The orbit algebra contains the inverse of any element that is a unit at every orbit point.
private theorem unit_of_unit_values {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    (A : Subalgebra ℤ_[p] (I → ℤ_[p])) (a : A) (ha : ∀ i, IsUnit (a.val i)) :
    IsUnit a := by
  classical
  let u (i : I) := (ha i).unit
  let b (i : I) : A := 1 - algebraMap ℤ_[p] A (↑((u i)⁻¹) : ℤ_[p]) * a
  have hprod : ∏ i, b i = 0 := by
    ext i
    change (Pi.evalAlgHom ℤ_[p] (fun _ : I ↦ ℤ_[p]) i) (A.val (∏ j, b j)) = 0
    rw [map_prod, map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    change 1 - (↑((u i)⁻¹) : ℤ_[p]) * a.val i = 0
    rw [← (ha i).unit_spec, Units.inv_mul, sub_self]
  let J : Ideal A := Ideal.span {a}
  have haJ : a ∈ J := Ideal.subset_span (by simp)
  have hJ (s : Finset I) : (∏ i ∈ s, b i) - 1 ∈ J := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs =>
      rw [Finset.prod_insert hi]
      have hbJ : b i - 1 ∈ J := by
        have hh : b i - 1 = -(algebraMap ℤ_[p] A (↑((u i)⁻¹) : ℤ_[p]) * a) := by
          dsimp only [b]
          ring
        rw [hh]
        exact J.neg_mem (J.mul_mem_left _ haJ)
      convert J.add_mem (J.mul_mem_left (b i) hs) hbJ using 1; ring
  have hm := hJ Finset.univ
  rw [hprod, zero_sub, neg_mem_iff] at hm
  exact isUnit_iff_dvd_one.mpr (Ideal.mem_span_singleton.mp hm)

private theorem stable_range {p : ℕ} [Fact p.Prime] {I J : Type*}
    (τ : I → I) (g : J → I → ℤ_[p])
    (h : ∀ j : J, pullback τ (g j) ∈ (aeval (R := ℤ_[p]) g).range) :
    ∀ a ∈ (aeval (R := ℤ_[p]) g).range, pullback τ a ∈ (aeval (R := ℤ_[p]) g).range := by
  let A : Subalgebra ℤ_[p] (I → ℤ_[p]) := (aeval (R := ℤ_[p]) g).range
  let e : MvPolynomial J ℤ_[p] →ₐ[ℤ_[p]] A := aeval (fun j ↦ ⟨pullback τ (g j), h j⟩)
  have he : A.val.comp e = (pullback τ).comp (aeval (R := ℤ_[p]) g) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [e, A]
  rintro a ⟨F, rfl⟩
  exact (show A.val (e F) = pullback τ ((aeval (R := ℤ_[p]) g) F) from DFunLike.congr_fun he F) ▸ (e F).property

private theorem jet_controls_orbit {p : ℕ} [Fact p.Prime] {I J : Type*}
    [Fintype I] [Fintype J] (i₀ : I) (τ : Equiv.Perm I) (g : J → I → ℤ_[p])
    (hg : ∀ j i, PadicInt.toZMod (g j i) = 0)
    (hstable : ∀ j : J, pullback τ (g j) ∈ (aeval (R := ℤ_[p]) g).range) :
    ∀ j i, g j ((τ : I → I)^[Nat.factorial ((p ^ 3) ^ 3 ^ Fintype.card J)] i) =
      g j i := by
  classical
  let e : MvPolynomial J ℤ_[p] →ₐ[ℤ_[p]] (I → ℤ_[p]) := aeval g
  let A := e.range
  let gen (j : J) : A := ⟨g j, ⟨X j, aeval_X g j⟩⟩
  have he : aeval (R := ℤ_[p]) gen = e.rangeRestrict := by
    apply MvPolynomial.algHom_ext
    intro j
    apply Subtype.ext
    simp [e, gen]
  let res (i : I) : A →+* ZMod p :=
    PadicInt.toZMod.comp (((Pi.evalAlgHom ℤ_[p] (fun _ : I ↦ ℤ_[p]) i).comp A.val).toRingHom)
  let m : Ideal A := RingHom.ker (res i₀)
  have hres (i : I) : (res i).comp (aeval (R := ℤ_[p]) gen).toRingHom =
      (res i₀).comp (aeval (R := ℤ_[p]) gen).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change res i (aeval gen (C c)) = res i₀ (aeval gen (C c))
      rw [aeval_C]
      rfl
    · intro j
      simpa [gen, res] using (hg j i).trans (hg j i₀).symm
  have hsame (a : A) (i : I) : res i a = res i₀ a := by
    obtain ⟨F, rfl⟩ := (show Surjective (aeval (R := ℤ_[p]) gen) from he ▸ e.rangeRestrict_surjective) a
    exact DFunLike.congr_fun (hres i) F
  have hm (a : A) (ha : a ∈ m) (i : I) : (p : ℤ_[p]) ∣ a.val i := by
    have hz : PadicInt.toZMod (a.val i) = 0 := (hsame a i).trans ha
    have hk : a.val i ∈ RingHom.ker PadicInt.toZMod := hz
    rwa [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hk
  have hp : algebraMap ℤ_[p] A p ∈ m := by
    change PadicInt.toZMod (p : ℤ_[p]) = 0
    rw [map_natCast, ZMod.natCast_self]
  have hgen (j : J) : gen j ∈ m := hg j i₀
  obtain ⟨code, hcode⟩ := finiteJetCode m gen hp hgen (he ▸ e.rangeRestrict_surjective)
  let σ : A →ₐ[ℤ_[p]] A :=
    ((pullback τ).comp A.val).codRestrict A (fun a ↦ stable_range τ g hstable a.val a.property)
  have hpow (a : A) (i : I) (k : ℕ) : (σ^[k] a).val i = a.val ((τ : I → I)^[k] i) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      exact ih (τ i)
  have hper : σ^[orderOf τ] = id := by
    funext a
    apply Subtype.ext
    funext i
    rw [hpow, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have hτpos := orderOf_pos τ
  have hsucc : (orderOf τ - 1).succ = orderOf τ := Nat.sub_add_cancel hτpos
  have hbij : Bijective σ := by
    refine ⟨?_, ?_⟩
    · apply LeftInverse.injective (g := σ^[orderOf τ - 1])
      intro a
      calc
        _ = σ^[(orderOf τ - 1).succ] a := (iterate_succ_apply (⇑σ) _ _).symm
        _ = a := by rw [hsucc, hper, id_eq]
    · intro a
      refine ⟨σ^[orderOf τ - 1] a, ?_⟩
      calc
        _ = σ^[(orderOf τ - 1).succ] a := (iterate_succ_apply' (⇑σ) _ _).symm
        _ = a := by rw [hsucc, hper, id_eq]
  let ρ : Equiv.Perm A := Equiv.ofBijective σ hbij
  have hρ : IsOfFinOrder ρ := by
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨orderOf τ, hτpos, ?_⟩
    apply Equiv.ext
    intro a
    rw [Equiv.Perm.coe_pow]
    exact congrFun hper a
  have hstablem : m.map σ.toRingHom ≤ m := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change res i₀ (σ a) = 0
    exact (hsame a (τ i₀)).trans ha
  have hstablecube : m ^ 3 ≤ (m ^ 3).comap σ.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mp
    rw [Ideal.map_pow]
    exact pow_le_pow_left' hstablem 3
  -- A common iterate fixes every element of the finite quotient.
  let Q := A ⧸ m ^ 3
  let σQ : Q →+* Q := Ideal.quotientMap (m ^ 3) σ.toRingHom hstablecube
  let π : A →+* Q := Ideal.Quotient.mk (m ^ 3)
  have hsQ : Semiconj π σ σQ := fun _ ↦ rfl
  let : Fintype Q := Fintype.ofSurjective code hcode
  have hcard := Fintype.card_le_of_surjective code hcode
  let B := (p ^ 3) ^ 3 ^ Fintype.card J
  have hcardB : Fintype.card Q ≤ B := hcard.trans_eq (by simp [B, Fintype.card_pi])
  have hQfix (a : A) : IsPeriodicPt σQ B.factorial (π a) := by
    have hQper : IsPeriodicPt σQ (orderOf τ) (π a) := by
      change σQ^[orderOf τ] (π a) = π a
      rw [← (hsQ.iterate_right (orderOf τ)).eq, hper, id_eq]
    have hmem : π a ∈ periodicPts σQ := mk_mem_periodicPts hτpos hQper
    exact isPeriodicPt_iff_minimalPeriod_dvd.mpr
      (Nat.dvd_factorial (minimalPeriod_pos_of_mem_periodicPts hmem)
        (minimalPeriod_le_card.trans hcardB))
  have hcube (a : A) : (ρ ^ B.factorial) a - a ∈ m ^ 3 := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
    rw [Equiv.Perm.coe_pow]
    change π (σ^[B.factorial] a) = π a
    exact ((hsQ.iterate_right _).eq a).trans (hQfix a).eq
  have hρθ := orbitTorsion A m (ρ ^ B.factorial) ((τ : I → I)^[B.factorial])
    (by intro a i; rw [Equiv.Perm.coe_pow]; exact hpow a i _) hm hcube hρ.pow
  intro j i
  change (gen j).val ((τ : I → I)^[B.factorial] i) = (gen j).val i
  rw [← hpow (gen j) i B.factorial]
  have hfix := congrArg (fun e : Equiv.Perm A ↦ e (gen j)) hρθ
  change (ρ ^ B.factorial) (gen j) = gen j at hfix
  rw [Equiv.Perm.coe_pow] at hfix
  exact congrArg (fun a : A ↦ a.val i) hfix

open OMA.S_mo_192327 MvPolynomial
open scoped BigOperators
open Function

variable {p r d : ℕ} [Fact p.Prime]

private theorem homogeneousScale {R K I : Type*} [CommSemiring R] [Field K]
    {F : MvPolynomial I R} {d : ℕ} (hf : F.IsHomogeneous d)
    (f : R →+* K) (x : I → K) (t : K) :
    eval₂Hom f (t • x) F = t ^ d * eval₂Hom f x F := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum F]
  conv_rhs => rw [MvPolynomial.as_sum F]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hdegree : (∑ j ∈ m.support, m j) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hf (mem_support_iff.mp hm)
  simp only [eval₂Hom_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegree]
  ac_rfl

private noncomputable def evaluateAt {R S I : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (F : I → MvPolynomial I R) (x : I → S) : I → S :=
  fun i ↦ eval₂Hom f x (F i)

private theorem evalNaturality {R S T I : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] (f : R →+* S) (g : S →+* T) (F : I → MvPolynomial I R) (x : I → S) :
    g ∘ evaluateAt f F x = evaluateAt (g.comp f) F (g ∘ x) := by
  funext i
  exact map_eval₂Hom f x g (F i)

private theorem evalNonzero {R S I : Type*} [CommSemiring R] [CommSemiring S] [NoZeroDivisors S]
    [Nontrivial S] (f : R →+* S) (F : I → MvPolynomial I R)
    (hF : ∀ i, X i ∈ (Ideal.span (Set.range F)).radical) {x : I → S} (hx : x ≠ 0) :
    evaluateAt f F x ≠ 0 := by
  intro h
  have hspan : Ideal.span (Set.range F) ≤ RingHom.ker (eval₂Hom f x) :=
    Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact congrFun h i)
  apply hx
  funext i
  obtain ⟨n, hn⟩ := hF i
  have hz : eval₂Hom f x (X i ^ n) = 0 := hspan hn
  change x i = 0
  by_contra hxi
  exact pow_ne_zero n hxi (by simpa using hz)

private noncomputable def projAt {K : Type*} [Field K]
    (φ : ProjectiveEndomorphism p r d) (f : ℤ_[p] →+* K) :
    Projectivization K (Fin (r + 1) → K) → Projectivization K (Fin (r + 1) → K) :=
  Projectivization.lift
    (fun x ↦ Projectivization.mk K (evaluateAt f φ.forms x) (evalNonzero f φ.forms φ.noBasePoints x.2))
    (by
      intro a b t h
      apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
      refine ⟨t ^ d, ?_⟩
      funext i
      change t ^ d * eval₂Hom f b.val (φ.forms i) = eval₂Hom f a.val (φ.forms i)
      rw [h, homogeneousScale (φ.homogeneous i)])

private theorem projAt_mk {K : Type*} [Field K]
    (φ : ProjectiveEndomorphism p r d) (f : ℤ_[p] →+* K)
    (x : Fin (r + 1) → K) (hx : x ≠ 0) :
    projAt φ f (Projectivization.mk K x hx) =
      Projectivization.mk K (evaluateAt f φ.forms x) (evalNonzero f φ.forms φ.noBasePoints hx) :=
  rfl

private theorem projAt_padic (φ : ProjectiveEndomorphism p r d) :
    projAt φ (algebraMap ℤ_[p] ℚ_[p]) = φ.onRationalPoints := by
  funext x
  induction x using Projectivization.ind with
  | h v hv => rfl

private theorem radicalBind {R I : Type*} [CommSemiring R]
    (F G : I → MvPolynomial I R)
    (hF : ∀ i, X i ∈ (Ideal.span (Set.range F)).radical)
    (hG : ∀ i, X i ∈ (Ideal.span (Set.range G)).radical) :
    ∀ i, X i ∈ (Ideal.span (Set.range (fun j ↦ bind₁ G (F j)))).radical := by
  let J := Ideal.span (Set.range (fun j ↦ bind₁ G (F j)))
  have hmap : Ideal.span (Set.range F) ≤ J.comap (bind₁ G) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact Ideal.subset_span ⟨j, rfl⟩
  have hg (i : I) : G i ∈ J.radical := by
    obtain ⟨n, hn⟩ := hF i
    have hh := hmap hn
    change bind₁ G (X i ^ n) ∈ J at hh
    exact ⟨n, by simpa using hh⟩
  intro i
  have hi := Ideal.radical_mono (Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩
    exact hg j)) (hG i)
  rwa [Ideal.radical_idem] at hi

private noncomputable def endoIterate (φ : ProjectiveEndomorphism p r d) :
    (n : ℕ) → ProjectiveEndomorphism p r (d ^ n)
  | 0 => ⟨X, isHomogeneous_X _, fun i ↦ Ideal.le_radical (Ideal.subset_span ⟨i, rfl⟩)⟩
  | n + 1 =>
    let ψ := endoIterate φ n
    ⟨fun i ↦ bind₁ ψ.forms (φ.forms i),
      fun i ↦ (φ.homogeneous i).aeval ψ.forms ψ.homogeneous,
      radicalBind φ.forms ψ.forms φ.noBasePoints ψ.noBasePoints⟩

private theorem projAt_iterate {K : Type*} [Field K]
    (φ : ProjectiveEndomorphism p r d) (f : ℤ_[p] →+* K) (n : ℕ) :
    projAt (endoIterate φ n) f = (projAt φ f)^[n] := by
  induction n with
  | zero =>
    funext x
    induction x using Projectivization.ind with
    | h v hv =>
      rw [projAt_mk]
      apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
      refine ⟨1, ?_⟩
      funext i
      simp [endoIterate, evaluateAt]
  | succ n ih =>
    funext x
    induction x using Projectivization.ind with
    | h v hv =>
      rw [Function.iterate_succ_apply', ← ih, projAt_mk, projAt_mk, projAt_mk]
      have hh : evaluateAt f (endoIterate φ (n + 1)).forms v =
          evaluateAt f φ.forms (evaluateAt f (endoIterate φ n).forms v) := by
        funext i
        exact eval₂Hom_bind₁ f v (endoIterate φ n).forms (φ.forms i)
      apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
      exact ⟨1, by simpa using hh.symm⟩

-- A primitive integral vector has a well-defined projective reduction.
private abbrev IntegralRep (p r : ℕ) [Fact p.Prime] :=
  {x : Fin (r + 1) → ℤ_[p] // (PadicInt.toZMod ∘ x) ≠ 0}

private theorem coeVectorNonzero (x : IntegralRep p r) :
    ((algebraMap ℤ_[p] ℚ_[p]) ∘ x.val) ≠ 0 := by
  intro h
  apply x.property
  funext i
  have hi := congrFun h i
  change ((x.val i : ℤ_[p]) : ℚ_[p]) = 0 at hi
  simp [PadicInt.coe_eq_zero.mp hi]

private noncomputable def pointOfIntegral (x : IntegralRep p r) :
    Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p]) :=
  Projectivization.mk _ _ (coeVectorNonzero x)

private noncomputable def residueOfIntegral (x : IntegralRep p r) :
    Projectivization (ZMod p) (Fin (r + 1) → ZMod p) :=
  Projectivization.mk _ _ x.property

private theorem unitOfResidueNeZero {x : ℤ_[p]} (hx : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra hn
  apply hx
  change x ∈ RingHom.ker PadicInt.toZMod
  rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
    ← PadicInt.norm_lt_one_iff_dvd, ← PadicInt.not_isUnit_iff]
  exact hn

private theorem residueOfUnit {x : ℤ_[p]} (hx : IsUnit x) : PadicInt.toZMod x ≠ 0 :=
  (hx.map PadicInt.toZMod).ne_zero

private theorem exists_unit_coordinate (x : IntegralRep p r) :
    ∃ i, IsUnit (x.val i) := by
  by_contra h
  apply x.property
  funext i
  by_contra hi
  exact h ⟨i, unitOfResidueNeZero hi⟩

private theorem integral_surjective : Surjective (@pointOfIntegral p r _) := by
  intro x
  let v := x.rep
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (r + 1)))
    (fun j ↦ ‖v j‖) Finset.univ_nonempty
  have hn : v i ≠ 0 := by
    intro h
    apply x.rep_nonzero
    funext j
    have hj := hi j (Finset.mem_univ j)
    rw [h, norm_zero, norm_le_zero_iff] at hj
    exact hj
  let w (j : Fin (r + 1)) : ℤ_[p] := ⟨v j / v i, by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hn)]
    exact hi j (Finset.mem_univ j)⟩
  have hw : w i = 1 := Subtype.ext (div_self hn)
  let u : IntegralRep p r := ⟨w, by
    intro h
    have hh := congrFun h i
    change PadicInt.toZMod (w i) = 0 at hh
    simp [hw] at hh⟩
  refine ⟨u, ?_⟩
  rw [← Projectivization.mk_rep x]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
  refine ⟨(v i)⁻¹, ?_⟩
  funext j
  change (v i)⁻¹ * v j = v j / v i
  rw [div_eq_mul_inv, mul_comm]

private theorem integral_residue_wellDefined (x y : IntegralRep p r)
    (h : pointOfIntegral x = pointOfIntegral y) : residueOfIntegral x = residueOfIntegral y := by
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp h
  obtain ⟨i, hi⟩ := exists_unit_coordinate y
  obtain ⟨u, hu⟩ := hi
  let s := x.val i * ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])
  have hs : (algebraMap ℤ_[p] ℚ_[p]) s = t := by
    have hh := congrFun ht i
    change t * (algebraMap ℤ_[p] ℚ_[p]) (y.val i) = (algebraMap ℤ_[p] ℚ_[p]) (x.val i) at hh
    rw [← hu] at hh
    dsimp only [s]
    rw [map_mul, ← hh, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
  refine ⟨PadicInt.toZMod s, ?_⟩
  funext j
  have hh := congrFun ht j
  change t * (algebraMap ℤ_[p] ℚ_[p]) (y.val j) = (algebraMap ℤ_[p] ℚ_[p]) (x.val j) at hh
  rw [← hs, ← map_mul] at hh
  have he := IsFractionRing.injective ℤ_[p] ℚ_[p] hh
  change PadicInt.toZMod s * PadicInt.toZMod (y.val j) = PadicInt.toZMod (x.val j)
  rw [← map_mul, he]

private noncomputable def reduction (x : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])) :
    Projectivization (ZMod p) (Fin (r + 1) → ZMod p) :=
  residueOfIntegral ((integral_surjective x).choose)

private theorem reduction_integral (x : IntegralRep p r) :
    reduction (pointOfIntegral x) = residueOfIntegral x :=
  integral_residue_wellDefined _ _ (integral_surjective _).choose_spec

private noncomputable def evalIntegral (φ : ProjectiveEndomorphism p r d) (x : IntegralRep p r) :
    IntegralRep p r :=
  ⟨evaluateAt (RingHom.id ℤ_[p]) φ.forms x.val, by
    rw [evalNaturality, RingHom.comp_id]
    exact evalNonzero PadicInt.toZMod φ.forms φ.noBasePoints x.property⟩

private theorem pointOfIntegral_eval (φ : ProjectiveEndomorphism p r d) (x : IntegralRep p r) :
    pointOfIntegral (evalIntegral φ x) = φ.onRationalPoints (pointOfIntegral x) := by
  rw [← projAt_padic]
  unfold pointOfIntegral
  rw [projAt_mk]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
  refine ⟨1, ?_⟩
  simp only [one_smul, evalIntegral, evalNaturality, RingHom.comp_id]

private theorem reduction_semiconj (φ : ProjectiveEndomorphism p r d) :
    Semiconj (@reduction p r _) φ.onRationalPoints (projAt φ PadicInt.toZMod) := by
  intro x
  obtain ⟨u, rfl⟩ := integral_surjective x
  rw [← pointOfIntegral_eval, reduction_integral, reduction_integral]
  unfold residueOfIntegral
  rw [projAt_mk]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
  refine ⟨1, ?_⟩
  simp only [one_smul, evalIntegral, evalNaturality, RingHom.comp_id]

private theorem unit_of_same_residue_pivot {u v : IntegralRep p r} (k : Fin (r + 1))
    (h : residueOfIntegral u = residueOfIntegral v)
    (hv : PadicInt.toZMod (v.val k) ≠ 0) :
    IsUnit (u.val k) := by
  apply unitOfResidueNeZero
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp h
  have hh := congrFun ht k
  change (t : ZMod p) * PadicInt.toZMod (v.val k) = PadicInt.toZMod (u.val k) at hh
  rw [← hh]
  exact mul_ne_zero (Units.ne_zero _) hv

private theorem exists_normalized (x : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p]))
    (v : IntegralRep p r) (k : Fin (r + 1)) (hr : reduction x = residueOfIntegral v)
    (hv : IsUnit (v.val k)) :
    ∃ u : IntegralRep p r, pointOfIntegral u = x ∧ u.val k = 1 := by
  obtain ⟨a, ha⟩ := integral_surjective x
  have hres : residueOfIntegral a = residueOfIntegral v := by
    rwa [← reduction_integral, ha]
  obtain ⟨t, ht⟩ := unit_of_same_residue_pivot k hres (residueOfUnit hv)
  let w (j : Fin (r + 1)) := (↑(t⁻¹) : ℤ_[p]) * a.val j
  have hk : w k = 1 := by
    dsimp only [w]
    rw [← ht, Units.inv_mul]
  let u : IntegralRep p r := ⟨w, by
    intro h
    have h' := congrFun h k
    change PadicInt.toZMod (w k) = 0 at h'
    simp [hk] at h'⟩
  refine ⟨u, ?_, hk⟩
  rw [← ha]
  apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
  refine ⟨algebraMap ℤ_[p] ℚ_[p] (↑(t⁻¹) : ℤ_[p]), ?_⟩
  funext j
  exact (map_mul (algebraMap ℤ_[p] ℚ_[p]) _ _).symm

private theorem same_normalized_residue {u v : IntegralRep p r} {k : Fin (r + 1)}
    (h : residueOfIntegral u = residueOfIntegral v) (hu : u.val k = 1)
    (hv : v.val k = 1) (j : Fin (r + 1)) :
    PadicInt.toZMod (u.val j) = PadicInt.toZMod (v.val j) := by
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp h
  have hk := congrFun ht k
  change t * PadicInt.toZMod (v.val k) = PadicInt.toZMod (u.val k) at hk
  simp only [hu, hv, map_one, mul_one] at hk
  have hj := congrFun ht j
  change t * PadicInt.toZMod (v.val j) = PadicInt.toZMod (u.val j) at hj
  simpa only [hk, one_mul] using hj.symm

private theorem integral_pivot_relation {u v : IntegralRep p r} {k : Fin (r + 1)}
    (h : pointOfIntegral u = pointOfIntegral v) (hv : v.val k = 1)
    (j : Fin (r + 1)) : u.val j = u.val k * v.val j := by
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp h
  have hk := congrFun ht k
  change t * (algebraMap ℤ_[p] ℚ_[p]) (v.val k) = (algebraMap ℤ_[p] ℚ_[p]) (u.val k) at hk
  simp only [hv, map_one, mul_one] at hk
  have hj := congrFun ht j
  change t * (algebraMap ℤ_[p] ℚ_[p]) (v.val j) = (algebraMap ℤ_[p] ℚ_[p]) (u.val j) at hj
  rw [hk, ← map_mul] at hj
  exact IsFractionRing.injective ℤ_[p] ℚ_[p] hj.symm

private theorem sameResiduePeriod (φ : ProjectiveEndomorphism p r d)
    {x : Projectivization ℚ_[p] (Fin (r + 1) → ℚ_[p])}
    (hx : x ∈ periodicPts φ.onRationalPoints)
    (hr : IsFixedPt (projAt φ PadicInt.toZMod) (reduction x)) :
    IsPeriodicPt φ.onRationalPoints
      (Nat.factorial ((p ^ 3) ^ 3 ^ (r + 1))) x := by
  classical
  let f := φ.onRationalPoints
  let I := Fin (minimalPeriod f x)
  have hpos : 0 < minimalPeriod f x := minimalPeriod_pos_of_mem_periodicPts hx
  let : NeZero (minimalPeriod f x) := ⟨hpos.ne'⟩
  let zero : I := ⟨0, hpos⟩
  let orbit (i : I) := f^[i.val] x
  let τ : Equiv.Perm I := finRotate _
  have horb (i : I) : orbit (τ i) = f (orbit i) := by
    change f^[((finRotate _) i).val] x = f (f^[i.val] x)
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod,
      iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have hres (i : I) : reduction (orbit i) = reduction x := by
    rw [(reduction_semiconj φ).iterate_right i.val |>.eq]
    exact (hr.iterate i.val).eq
  -- Every point in the orbit can be normalized at the same coordinate.
  obtain ⟨v, hv⟩ := integral_surjective x
  obtain ⟨k, hk⟩ := exists_unit_coordinate v
  have hnorm (i : I) :
      ∃ u : IntegralRep p r, pointOfIntegral u = orbit i ∧ u.val k = 1 :=
    exists_normalized _ v k ((hres i).trans (hv ▸ reduction_integral v)) hk
  choose u hu hup using hnorm
  have huRes (i : I) : residueOfIntegral (u i) = residueOfIntegral (u zero) := by
    simp only [← reduction_integral, hu, hres]
  let g (j : Fin (r + 1)) (i : I) := (u i).val j - (u zero).val j
  have hg (j : Fin (r + 1)) (i : I) : PadicInt.toZMod (g j i) = 0 := by
    simp only [g, map_sub, same_normalized_residue (huRes i) (hup i) (hup zero) j, sub_self]
  let A : Subalgebra ℤ_[p] (I → ℤ_[p]) := (aeval (R := ℤ_[p]) g).range
  have hcoord (j : Fin (r + 1)) : (fun i ↦ (u i).val j) ∈ A := by
    have hh : g j ∈ A := ⟨X j, aeval_X g j⟩
    convert A.add_mem hh (A.algebraMap_mem ((u zero).val j)) using 1
    funext i
    change (u i).val j = (u i).val j - (u zero).val j + (u zero).val j
    rw [sub_add_cancel]
  let coord (j : Fin (r + 1)) : A := ⟨_, hcoord j⟩
  let image (j : Fin (r + 1)) : A := aeval coord (φ.forms j)
  have himage (i : I) (j : Fin (r + 1)) : (image j).val i = (evalIntegral φ (u i)).val j := by
    change ((Pi.evalAlgHom ℤ_[p] (fun _ : I ↦ ℤ_[p]) i).comp A.val)
      (aeval coord (φ.forms j)) = eval₂Hom (RingHom.id ℤ_[p]) (u i).val (φ.forms j)
    exact map_aeval coord (((Pi.evalAlgHom ℤ_[p] (fun _ : I ↦ ℤ_[p]) i).comp A.val).toRingHom)
      (φ.forms j)
  have himPoint (i : I) : pointOfIntegral (evalIntegral φ (u i)) = pointOfIntegral (u (τ i)) := by
    rw [pointOfIntegral_eval, hu, hu, horb]
  have hresImage (i : I) :
      residueOfIntegral (evalIntegral φ (u i)) = residueOfIntegral (u (τ i)) :=
    integral_residue_wellDefined _ _ (himPoint i)
  have himUnit : IsUnit (image k) := by
    apply unit_of_unit_values
    intro i
    rw [himage]
    apply unit_of_same_residue_pivot k (hresImage i)
    simp [hup]
  obtain ⟨b, hb⟩ := himUnit
  have hshiftCoord (j : Fin (r + 1)) : (fun i ↦ (u (τ i)).val j) ∈ A := by
    have hh : ((↑(b⁻¹) : A) * image j).val ∈ A := ((↑(b⁻¹) : A) * image j).property
    convert hh using 1
    funext i
    have hbi : (b : A).val i = (evalIntegral φ (u i)).val k := by
      rw [hb, himage]
    have hi : (↑(b⁻¹) : A).val i * (b : A).val i = 1 := by
      change ((Pi.evalAlgHom ℤ_[p] (fun _ : I ↦ ℤ_[p]) i).comp A.val)
        ((↑(b⁻¹) : A) * (b : A)) = 1
      rw [Units.inv_mul, map_one]
    change (u (τ i)).val j = (↑(b⁻¹) : A).val i * (image j).val i
    rw [himage, integral_pivot_relation (himPoint i) (hup (τ i)) j, ← hbi, ← mul_assoc, hi, one_mul]
  have hstab (j : Fin (r + 1)) : pullback τ (g j) ∈ (aeval (R := ℤ_[p]) g).range := by
    exact A.sub_mem (hshiftCoord j) (A.algebraMap_mem ((u zero).val j))
  let B := ((p ^ 3) ^ 3 ^ (r + 1)).factorial
  have hjet (j : Fin (r + 1)) (i : I) : g j ((τ : I → I)^[B] i) = g j i := by
    simpa [B] using jet_controls_orbit zero τ g hg hstab j i
  have hvec : (u ((τ : I → I)^[B] zero)).val = (u zero).val := by
    funext j
    exact sub_left_injective (hjet j zero)
  have hEq : u ((τ : I → I)^[B] zero) = u zero := Subtype.ext hvec
  have hS : Semiconj orbit τ f := horb
  have horigin : orbit zero = x := rfl
  unfold IsPeriodicPt IsFixedPt
  change f^[B] x = x
  rw [← horigin, ← (hS.iterate_right B).eq, ← hu, hEq, hu]

private theorem uniformPeriod (φ : ProjectiveEndomorphism p r d) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ periodicPts φ.onRationalPoints,
      IsPeriodicPt φ.onRationalPoints n x := by
  classical
  let P := Projectivization (ZMod p) (Fin (r + 1) → ZMod p)
  let : Fintype P := Fintype.ofSurjective (Projectivization.mk' (ZMod p))
    (fun x ↦ ⟨⟨x.rep, x.rep_nonzero⟩, x.mk_rep⟩)
  let N := (Fintype.card P).factorial
  let B := ((p ^ 3) ^ 3 ^ (r + 1)).factorial
  refine ⟨N * B, Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _), ?_⟩
  intro x hx
  let ψ := endoIterate φ N
  have hψ : ψ.onRationalPoints = φ.onRationalPoints^[N] := by
    rw [← projAt_padic, projAt_iterate, projAt_padic]
  have hred : reduction x ∈ periodicPts (projAt φ PadicInt.toZMod) := by
    obtain ⟨n, hn, hnx⟩ := hx
    apply mk_mem_periodicPts hn
    change (projAt φ PadicInt.toZMod)^[n] (reduction x) = reduction x
    rw [← ((reduction_semiconj φ).iterate_right n).eq, hnx.eq]
  have hres : IsFixedPt (projAt ψ PadicInt.toZMod) (reduction x) := by
    rw [projAt_iterate]
    exact isPeriodicPt_factorial_card_of_mem_periodicPts hred
  have hper : x ∈ periodicPts ψ.onRationalPoints := by
    obtain ⟨n, hn, hnx⟩ := hx
    exact mk_mem_periodicPts hn (hψ ▸ hnx.iterate N)
  have hfin := sameResiduePeriod ψ hper hres
  change (ψ.onRationalPoints)^[B] x = x at hfin
  rwa [hψ, ← Function.iterate_mul] at hfin

open MvPolynomial Function
open scoped BigOperators

private theorem component_mul_homogeneous {K I : Type*} [Field K] {N D : ℕ}
    (hND : D ≤ N) (G F : MvPolynomial I K) (hF : F.IsHomogeneous D) :
    homogeneousComponent N (G * F) = homogeneousComponent (N - D) G * F := by
  classical
  calc
    _ = homogeneousComponent N
        ((∑ k ∈ Finset.range (G.totalDegree + 1), homogeneousComponent k G) * F) := by
          rw [sum_homogeneousComponent]
    _ = ∑ k ∈ Finset.range (G.totalDegree + 1),
        homogeneousComponent N (homogeneousComponent k G * F) := by
          rw [Finset.sum_mul, map_sum]
    _ = _ := by
      by_cases h : N - D ∈ Finset.range (G.totalDegree + 1)
      · rw [Finset.sum_eq_single_of_mem (N - D) h]
        · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).mul hF),
              if_pos (by omega)]
        · intro k _ hk
          rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).mul hF),
            if_neg (by omega)]
      · have hlt : G.totalDegree < N - D := by
          simp only [Finset.mem_range, not_lt] at h
          omega
        rw [homogeneousComponent_eq_zero (N - D) G hlt, zero_mul]
        apply Finset.sum_eq_zero
        intro k hk
        rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous _ _).mul hF),
          if_neg (show N ≠ k + D by intro he; apply h; rwa [show N - D = k by omega])]

private theorem affineFixedQuotientFinite {K I : Type*} [Field K] [Fintype I]
    {D : ℕ} (hD : 1 < D) (F : I → MvPolynomial I K) (hF : ∀ i, (F i).IsHomogeneous D)
    (hbase : ∀ i, X i ∈ (Ideal.span (Set.range F)).radical) :
    Module.Finite K (MvPolynomial I K ⧸ Ideal.span (Set.range fun i ↦ F i - X i)) := by
  classical
  let J := Ideal.span (Set.range F)
  let L := Ideal.span (Set.range fun i ↦ F i - X i)
  let Q := MvPolynomial I K ⧸ L
  let π : MvPolynomial I K →ₐ[K] Q := Ideal.Quotient.mkₐ K L
  have hpow (i : I) : ∃ n : ℕ, X i ^ n ∈ J := hbase i
  choose n hn using hpow
  let N := D + Finset.univ.sup n
  have hND : D ≤ N := Nat.le_add_right _ _
  have hN (i : I) : X i ^ N ∈ J := by
    have hi := Finset.le_sup (f := n) (Finset.mem_univ i)
    have hle : n i ≤ N := hi.trans (Nat.le_add_left _ _)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk, pow_add]
    exact J.mul_mem_right _ (hn i)
  have hcoef (i : I) : ∃ G : I → MvPolynomial I K, X i ^ N = ∑ j, G j * F j := by
    obtain ⟨G, hG⟩ := Ideal.mem_span_range_iff_exists_fun.mp (hN i)
    exact ⟨G, hG.symm⟩
  choose G hG using hcoef
  let H (i j : I) := homogeneousComponent (N - D) (G i j)
  have heq (i : I) : X i ^ N = ∑ j, H i j * F j := by
    have hh := congrArg (homogeneousComponent N) (hG i)
    rw [homogeneousComponent_eq_self (by simpa using (isHomogeneous_X (R := K) i).pow N),
      map_sum] at hh
    simpa only [component_mul_homogeneous hND _ _ (hF _), H] using hh
  have hπF (j : I) : π (F j) = π (X j) := by
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2
    exact Ideal.subset_span ⟨j, rfl⟩
  have hπN (i : I) : π (X i ^ N) = ∑ j, π (H i j * X j) := by
    rw [heq, map_sum]
    simp only [map_mul, hπF]
  -- Replacing Xᵢᴺ using hπN strictly lowers total degree in the quotient.
  let V := restrictDegree I K (N - 1)
  let f : V →ₗ[K] Q := π.toLinearMap.comp V.subtype
  let W := LinearMap.range f
  have hmem (P : MvPolynomial I K) : π P ∈ W := by
    have hm (k : ℕ) : ∀ a : I →₀ ℕ, a.degree = k → ∀ c : K, π (monomial a c) ∈ W := by
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro a ha c
        by_cases hh : ∀ i, a i < N
        · refine ⟨⟨monomial a c, ?_⟩, rfl⟩
          rw [mem_restrictDegree]
          intro m hm i
          have he := Finset.mem_singleton.mp (support_monomial_subset hm)
          subst m
          have hi := hh i
          omega
        · push Not at hh
          obtain ⟨i, hi⟩ := hh
          let b := a - Finsupp.single i N
          have hb : b + Finsupp.single i N = a :=
            tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
          have hdeg : b.degree + N = k := calc
            _ = (b + Finsupp.single i N).degree := by rw [map_add, Finsupp.degree_single]
            _ = k := by rw [hb, ha]
          have hsplit : monomial a c = (monomial b c) * X i ^ N := by
            rw [X_pow_eq_monomial, monomial_mul, hb, mul_one]
          rw [hsplit, map_mul, hπN, Finset.mul_sum]
          apply W.sum_mem
          intro j _
          rw [← map_mul]
          let T := monomial b c * (H i j * X j)
          have hT : T.totalDegree < k := by
            have hmono : (monomial b c).totalDegree ≤ b.degree := totalDegree_monomial_le _ _
            have hhom : (H i j).totalDegree ≤ N - D :=
              (homogeneousComponent_isHomogeneous _ _).totalDegree_le
            have hinner := totalDegree_mul (H i j) (X j)
            have houter := totalDegree_mul (monomial b c) (H i j * X j)
            rw [totalDegree_X] at hinner
            change T.totalDegree ≤ _ at houter
            omega
          change π T ∈ W
          rw [MvPolynomial.as_sum T, map_sum]
          exact W.sum_mem fun s hs ↦ ih _ ((le_totalDegree hs).trans_lt hT) s rfl _
    rw [MvPolynomial.as_sum P, map_sum]
    exact W.sum_mem fun a _ ↦ hm a.degree a rfl _
  apply Module.Finite.of_surjective f
  intro q
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact hmem P

private theorem affineFixedFinite {K I : Type*} [Field K] [Fintype I]
    {D : ℕ} (hD : 1 < D) (F : I → MvPolynomial I K) (hF : ∀ i, (F i).IsHomogeneous D)
    (hbase : ∀ i, X i ∈ (Ideal.span (Set.range F)).radical) :
    {x : I → K | ∀ i, eval x (F i) = x i}.Finite := by
  classical
  let L := Ideal.span (Set.range fun i ↦ F i - X i)
  let Q := MvPolynomial I K ⧸ L
  let : Module.Finite K Q := affineFixedQuotientFinite hD F hF hbase
  let π : MvPolynomial I K →ₐ[K] Q := Ideal.Quotient.mkₐ K L
  have hi (i : I) : IsIntegral K (π (X i)) := IsIntegral.of_finite K _
  choose P hP hroot using hi
  let S (i : I) := (P i).roots.toFinset
  let (i : I) : Fintype {z : K // z ∈ S i} := Fintype.ofFinset (S i) (by simp)
  have hval (x : I → K) (hx : ∀ i, eval x (F i) = x i) (i : I) : x i ∈ S i := by
    have hl : L ≤ RingHom.ker (aeval x).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change aeval x (F j - X j) = 0
      rw [map_sub, aeval_X, aeval_eq_eval, hx, sub_self]
    let v : Q →ₐ[K] K := Ideal.Quotient.liftₐ L (aeval x) (fun _ ha ↦ hl ha)
    have hv : v (π (X i)) = x i := aeval_X x i
    have hs := congrArg v (hroot i)
    change v (Polynomial.aeval (π (X i)) (P i)) = v 0 at hs
    rw [map_zero, ← Polynomial.aeval_algHom_apply, hv] at hs
    change x i ∈ (P i).roots.toFinset
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots_iff_aeval_eq_zero (hP i).ne_zero).2 hs)
  exact (Set.finite_range (fun y : (∀ i, {z : K // z ∈ S i}) ↦ fun i ↦ (y i).val)).subset
    (fun x hx ↦ ⟨fun i ↦ ⟨x i, hval x hx i⟩, rfl⟩)

private def coordinateMap {K L I : Type*} [Field K] [Field L] (f : K →+* L) :
    (I → K) →ₛₗ[f] (I → L) where
  toFun x := f ∘ x
  map_add' x y := funext fun i ↦ map_add f (x i) (y i)
  map_smul' c x := funext fun i ↦ map_mul f c (x i)

private theorem coordinateMap_injective {K L I : Type*} [Field K] [Field L] (f : K →+* L) :
    Injective (coordinateMap (I := I) f) :=
  fun _ _ h ↦ funext fun i ↦ f.injective (congrFun h i)

private theorem projectiveMap_injective {K L I : Type*} [Field K] [Field L] (f : K →+* L) :
    Injective (Projectivization.map (coordinateMap (I := I) f) (coordinateMap_injective f)) := by
  intro x y h
  induction x using Projectivization.ind with
  | h x hx =>
    induction y using Projectivization.ind with
    | h y hy =>
      simp only [Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at h ⊢
      obtain ⟨t, ht⟩ := h
      have hk : ∃ k, y k ≠ 0 := by
        by_contra! h
        exact hy (funext h)
      obtain ⟨k, hk⟩ := hk
      have htk := congrFun ht k
      change t * f (y k) = f (x k) at htk
      have he : f (x k / y k) = t := by
        rw [map_div₀, div_eq_iff ((map_ne_zero f).mpr hk)]
        exact htk.symm
      refine ⟨x k / y k, funext fun i ↦ f.injective ?_⟩
      have hti := congrFun ht i
      change t * f (y i) = f (x i) at hti
      change f (x k / y k * y i) = f (x i)
      rwa [map_mul, he]

private theorem projectiveBaseChange {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (φ : ProjectiveEndomorphism p r d) (g : ℤ_[p] →+* K) :
    Semiconj (Projectivization.map (coordinateMap (I := Fin (r + 1)) f)
      (coordinateMap_injective f)) (projAt φ g) (projAt φ (f.comp g)) := by
  intro x
  induction x using Projectivization.ind with
  | h x hx =>
    rw [projAt_mk, Projectivization.map_mk, Projectivization.map_mk, projAt_mk]
    apply (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2
    exact ⟨1, by rw [one_smul]; exact (evalNaturality g f φ.forms x).symm⟩

private theorem closedFixedFinite {K : Type*} [Field K] [IsAlgClosed K]
    (φ : ProjectiveEndomorphism p r d) (hd : 1 < d) (f : ℤ_[p] →+* K) :
    {x | IsFixedPt (projAt φ f) x}.Finite := by
  classical
  let A (i : Fin (r + 1)) := MvPolynomial.map f (φ.forms i)
  have hA (i : Fin (r + 1)) : X i ∈ (Ideal.span (Set.range A)).radical := by
    let J := Ideal.span (Set.range A)
    have hm : Ideal.span (Set.range φ.forms) ≤ J.comap (MvPolynomial.map f) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j, rfl⟩
    obtain ⟨n, hn⟩ := φ.noBasePoints i
    have hh := hm hn
    change MvPolynomial.map f (X i ^ n) ∈ J at hh
    exact ⟨n, by simpa using hh⟩
  have hfinite := affineFixedFinite hd A (fun i ↦ (φ.homogeneous i).map f) hA
  let V := {v : Fin (r + 1) → K // v ≠ 0}
  let S : Set V := Subtype.val ⁻¹' {v : Fin (r + 1) → K | ∀ i, eval v (A i) = v i}
  have hS : S.Finite := hfinite.preimage Subtype.val_injective.injOn
  apply (hS.image (Projectivization.mk' K)).subset
  intro x hx
  let v := x.rep
  have hv : v ≠ 0 := x.rep_nonzero
  have he : projAt φ f (Projectivization.mk K v hv) = Projectivization.mk K v hv := by
    rw [Projectivization.mk_rep]
    exact hx
  rw [projAt_mk] at he
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).mp he
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (↑a⁻¹ : K) (show 0 < d - 1 by omega)
  have ht0 : t ≠ 0 := by
    intro hz
    rw [hz, zero_pow (show d - 1 ≠ 0 by omega)] at ht
    exact Units.ne_zero _ ht.symm
  let w : V := ⟨t • v, smul_ne_zero ht0 hv⟩
  have hw : w ∈ S := by
    change ∀ i, eval (t • v) (A i) = (t • v) i
    intro i
    have hai := congrFun ha i
    change ↑a * v i = eval₂Hom f v (φ.forms i) at hai
    change eval (t • v) (MvPolynomial.map f (φ.forms i)) = _
    rw [eval_map, ← coe_eval₂Hom, homogeneousScale (φ.homogeneous i), ← hai]
    change t ^ d * (↑a * v i) = t * v i
    rw [show d = d - 1 + 1 by omega, pow_succ, ht]
    rw [mul_comm (↑a⁻¹ : K) t, mul_assoc, ← mul_assoc (↑a⁻¹ : K), Units.inv_mul, one_mul]
  refine ⟨w, hw, ?_⟩
  rw [← Projectivization.mk_rep x]
  exact (Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨t, rfl⟩

private theorem rationalFixedFinite (φ : ProjectiveEndomorphism p r d) (hd : 1 < d) :
    {x | IsFixedPt φ.onRationalPoints x}.Finite := by
  let K := AlgebraicClosure ℚ_[p]
  let f := algebraMap ℚ_[p] K
  let g := algebraMap ℤ_[p] ℚ_[p]
  let m := Projectivization.map (coordinateMap (I := Fin (r + 1)) f) (coordinateMap_injective f)
  have hi : Injective m := projectiveMap_injective f
  have hs := projectiveBaseChange f φ g
  have hf := closedFixedFinite φ hd (f.comp g)
  apply (hf.preimage hi.injOn).subset
  intro x hx
  change IsFixedPt (projAt φ (f.comp g)) (m x)
  change φ.onRationalPoints x = x at hx
  have he := hs x
  rw [projAt_padic, hx] at he
  exact he.symm

end OMA.Mo192327

open OMA.Mo192327 OMA.S_mo_192327 Function in
theorem OMA.solution : type_of% @OMA.S_mo_192327.main := by
  intro p _ r d hd φ
  obtain ⟨n, hn, hper⟩ := uniformPeriod φ
  let ψ := endoIterate φ n
  have he : ψ.onRationalPoints = φ.onRationalPoints^[n] := by
    rw [← projAt_padic, projAt_iterate, projAt_padic]
  have hf := rationalFixedFinite ψ (one_lt_pow₀ hd hn.ne')
  apply hf.subset
  intro x hx
  change IsFixedPt ψ.onRationalPoints x
  rw [he]
  exact hper x hx
