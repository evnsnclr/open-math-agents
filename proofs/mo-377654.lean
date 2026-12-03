import OMAStatements.S_mo_377654

-- Crux: for every universe level w, let K = ULift.{w} (ZMod 3) and
-- I = Ideal.span {X 0 * X 1, (X 0)^2 + (X 1)^2} in MvPolynomial (Fin 2) K.
-- For all e f : Fin 2 →₀ ℕ, if Ideal.Quotient.mk I (X 0) * monomialClass I e =
-- Ideal.Quotient.mk I (X 1) * monomialClass I f, then both products equal zero.
-- Python verified this by enumerating monomials in the algebra with u² = v² = 0
-- and variable images u + v and u - v.

namespace OMA.S_mo_377654.Counterexample

open MvPolynomial

noncomputable section

universe w

private abbrev K := ULift.{w} (ZMod 3)
private abbrev P := MvPolynomial (Fin 2) K.{w}
private def X₀ : P.{w} := X 0
private def X₁ : P.{w} := X 1
private def I : Ideal P.{w} := Ideal.span {X₀.{w} * X₁.{w}, X₀.{w} ^ 2 + X₁.{w} ^ 2}
private abbrev Q := P.{w} ⧸ I.{w}
private def x : Q.{w} := Ideal.Quotient.mk I.{w} X₀.{w}
private def y : Q.{w} := Ideal.Quotient.mk I.{w} X₁.{w}
private def t : Q.{w} := x.{w} ^ 2

private lemma I_le : I.{w} ≤ variableIdeal K.{w} 2 ^ 2 := by
  have h₀ : X₀.{w} ∈ variableIdeal K.{w} 2 := Ideal.subset_span ⟨0, rfl⟩
  have h₁ : X₁.{w} ∈ variableIdeal K.{w} 2 := Ideal.subset_span ⟨1, rfl⟩
  apply Ideal.span_le.mpr
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · change X₀.{w} * X₁.{w} ∈ variableIdeal K.{w} 2 ^ 2
    simpa only [pow_two] using Ideal.mul_mem_mul h₀ h₁
  · exact Ideal.add_mem _ (Ideal.pow_mem_pow h₀ _) (Ideal.pow_mem_pow h₁ _)

private lemma xy : x.{w} * y.{w} = 0 := by
  rw [x, y, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Set.mem_insert _ _)

private lemma xx : x.{w} * x.{w} = t.{w} := (pow_two x.{w}).symm

private lemma yy : y.{w} * y.{w} = -t.{w} := by
  have h : Ideal.Quotient.mk I.{w} (X₀.{w} ^ 2 + X₁.{w} ^ 2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_add, map_pow, map_pow, ← x, ← y, ← t, pow_two] at h
  linear_combination h

private lemma tx : t.{w} * x.{w} = 0 := by
  linear_combination x.{w} * yy.{w} - y.{w} * xy.{w}

private lemma ty : t.{w} * y.{w} = 0 := by rw [← xx.{w}, mul_assoc, xy.{w}, mul_zero]

private lemma tt : t.{w} * t.{w} = 0 := by
  calc
    t.{w} * t.{w} = (t.{w} * x.{w}) * x.{w} := by rw [mul_assoc, xx.{w}]
    _ = 0 := by rw [tx.{w}, zero_mul]

-- Evaluate in two successive square-zero extensions to detect t.
private abbrev D := TrivSqZeroExt (ZMod 3) (ZMod 3)
private abbrev A := TrivSqZeroExt D D
private def ε : D := TrivSqZeroExt.inr 1
private def u : A := TrivSqZeroExt.inl ε
private def v : A := TrivSqZeroExt.inr 1

private lemma uu : u ^ 2 = 0 := by
  simp [u, ε, pow_two, TrivSqZeroExt.inl_mul_inl, TrivSqZeroExt.inr_mul_inr]
private lemma vv : v ^ 2 = 0 := by
  simp [v, pow_two, TrivSqZeroExt.inr_mul_inr]

private lemma uv_ne : u * v ≠ 0 := by
  intro h
  have h' := congrArg (fun a : A => a.snd.snd) h
  simpa [u, v, ε, TrivSqZeroExt.inl_mul_inr] using h'

private def root : Fin 2 → A := ![u + v, u - v]
private def ev : P.{w} →+* A :=
  MvPolynomial.eval₂Hom
    ((algebraMap (ZMod 3) A).comp (ULift.ringEquiv : K.{w} ≃+* ZMod 3).toRingHom) root

private lemma ev_X₀ : ev.{w} X₀.{w} = u + v := by simp [ev, X₀, root]
private lemma ev_X₁ : ev.{w} X₁.{w} = u - v := by simp [ev, X₁, root]

private lemma I_le_ker : I.{w} ≤ RingHom.ker ev.{w} := by
  apply Ideal.span_le.mpr
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rw [SetLike.mem_coe, RingHom.mem_ker]
  rcases hp with rfl | rfl
  · rw [map_mul, ev_X₀.{w}, ev_X₁.{w}]
    linear_combination uu - vv
  · rw [map_add, map_pow, map_pow, ev_X₀.{w}, ev_X₁.{w}]
    linear_combination 2 * uu + 2 * vv

private lemma t_ne : t.{w} ≠ 0 := by
  intro h
  have hp : X₀.{w} ^ 2 ∈ I.{w} := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [t, x] using h)
  have he := RingHom.mem_ker.mp (I_le_ker.{w} hp)
  rw [map_pow, ev_X₀.{w}] at he
  have hh : (2 : A) * (u * v) = 0 := by linear_combination he - uu - vv
  have h₂ : (2 : A) * 2 = 1 := by
    have hk : (2 : ZMod 3) * 2 = 1 := by decide
    simpa only [map_mul, map_ofNat, map_one] using congrArg (algebraMap (ZMod 3) A) hk
  apply uv_ne
  calc
    u * v = ((2 : A) * 2) * (u * v) := by rw [h₂, one_mul]
    _ = 0 := by rw [mul_assoc, hh, mul_zero]

private def form (a b c d : K.{w}) : Q.{w} := a • (1 : Q.{w}) + b • x.{w} + c • y.{w} + d • t.{w}

private lemma form_add (a b c d a' b' c' d' : K.{w}) :
    form.{w} a b c d + form.{w} a' b' c' d' = form.{w} (a + a') (b + b') (c + c') (d + d') := by
  simp only [form, add_smul]
  abel

private lemma form_mul_x (a b c d : K.{w}) : form.{w} a b c d * x.{w} = form.{w} 0 a 0 b := by
  simp [form, add_mul, smul_mul_assoc, mul_comm y.{w} x.{w}, xy.{w}, xx.{w}, tx.{w}]

private lemma form_mul_y (a b c d : K.{w}) : form.{w} a b c d * y.{w} = form.{w} 0 0 a (-c) := by
  simp [form, add_mul, smul_mul_assoc, xy.{w}, yy.{w}, ty.{w}]

private lemma form_mul_t (a b c d : K.{w}) : form.{w} a b c d * t.{w} = a • t.{w} := by
  simp [form, add_mul, smul_mul_assoc, mul_comm x.{w} t.{w}, mul_comm y.{w} t.{w}, tx.{w}, ty.{w}, tt.{w}]

private lemma exists_form (z : Q.{w}) : ∃ a b c d : K.{w}, z = form.{w} a b c d := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a, 0, 0, 0, ?_⟩
    simp only [form, zero_smul, add_zero]
    calc
      Ideal.Quotient.mk I.{w} (C a) = algebraMap K.{w} Q.{w} a :=
        Ideal.Quotient.mk_algebraMap K.{w} I.{w} a
      _ = a • (1 : Q.{w}) := Algebra.algebraMap_eq_smul_one a
  | add p q hp hq =>
    obtain ⟨a, b, c, d, hp⟩ := hp
    obtain ⟨a', b', c', d', hq⟩ := hq
    exact ⟨a + a', b + b', c + c', d + d', by rw [map_add, hp, hq, form_add.{w}]⟩
  | mul_X p i hp =>
    obtain ⟨a, b, c, d, hp⟩ := hp
    rw [map_mul, hp]
    fin_cases i
    · exact ⟨0, a, 0, b, form_mul_x.{w} a b c d⟩
    · exact ⟨0, 0, a, -c, form_mul_y.{w} a b c d⟩

private lemma finite_Q : Module.Finite K.{w} Q.{w} := by
  let g : K.{w} × K.{w} × K.{w} × K.{w} → Q.{w} := fun z => form.{w} z.1 z.2.1 z.2.2.1 z.2.2.2
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨a, b, c, d, h⟩ := exists_form.{w} z
    exact ⟨(a, b, c, d), h.symm⟩
  letI : Finite Q.{w} := Finite.of_surjective g hg
  infer_instance

private def T : Submodule Q.{w} Q.{w} := Submodule.span Q.{w} {t.{w}}

private lemma T_restrict : (T.{w}).restrictScalars K.{w} = Submodule.span K.{w} {t.{w}} := by
  ext z
  change z ∈ T.{w} ↔ z ∈ Submodule.span K.{w} {t.{w}}
  rw [T, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨a, b, c, d, rfl⟩ := exists_form.{w} r
    exact ⟨a, (form_mul_t.{w} a b c d).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨algebraMap K.{w} Q.{w} a, (Algebra.smul_def a t.{w}).symm⟩

-- Multiplying a nonzero element isolates a nonzero scalar multiple of t.
private lemma T_le_of_ne_bot (S : Submodule Q.{w} Q.{w}) (hS : S ≠ ⊥) : T.{w} ≤ S := by
  have pull (r : K.{w}) (hr : r ≠ 0) (h : r • t.{w} ∈ S) : t.{w} ∈ S := by
    have hh := (S.restrictScalars K.{w}).smul_mem r⁻¹ h
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul] at hh
    exact hh
  obtain ⟨z, hz, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS
  obtain ⟨a, b, c, d, rfl⟩ := exists_form.{w} z
  apply Submodule.span_le.mpr
  intro z hz'
  obtain rfl := Set.mem_singleton_iff.mp hz'
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      by_cases hc : c = 0
      · subst c
        apply pull d
        · intro hd
          exact hz_ne (by simp [form, hd])
        · simpa [form] using hz
      · apply pull (-c) (neg_ne_zero.mpr hc)
        have hm := S.smul_mem y.{w} hz
        change y.{w} * form.{w} 0 0 c d ∈ S at hm
        rw [mul_comm y.{w}, form_mul_y.{w}] at hm
        simpa only [form, zero_smul, zero_add] using hm
    · apply pull b hb
      have hm := S.smul_mem x.{w} hz
      change x.{w} * form.{w} 0 b c d ∈ S at hm
      rw [mul_comm x.{w}, form_mul_x.{w}] at hm
      simpa only [form, zero_smul, zero_add, add_zero] using hm
  · apply pull a ha
    rw [← form_mul_t.{w} a b c d, mul_comm (form.{w} a b c d) t.{w}]
    exact S.smul_mem t.{w} hz

private lemma socle_Q : Module.finrank K.{w} ((socle Q.{w}).restrictScalars K.{w}) = 1 := by
  have hT : T.{w} ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp t_ne.{w}
  have hAtom : IsAtom T.{w} := by
    refine ⟨hT, fun S hS => ?_⟩
    by_contra hn
    exact hS.not_ge (T_le_of_ne_bot.{w} S hn)
  have hset : {S : Submodule Q.{w} Q.{w} | IsAtom S} = {T.{w}} := by
    ext S
    change IsAtom S ↔ S = T.{w}
    exact ⟨fun h => ((h.le_iff_eq hT).mp (T_le_of_ne_bot.{w} S h.ne_bot)).symm,
      fun h => h ▸ hAtom⟩
  rw [socle, hset, sSup_singleton, T_restrict.{w}]
  exact finrank_span_singleton t_ne.{w}

private lemma monomial_eq_powers (e : Fin 2 →₀ ℕ) :
    monomialClass I.{w} e = x.{w} ^ e 0 * y.{w} ^ e 1 := by
  rw [monomialClass, monomial_eq, C_1, one_mul,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, map_mul, map_pow, map_pow]
  rfl

private lemma mul_power_product (a b : Q.{w}) (hab : a * b = 0) (ha : a ^ 3 = 0) (m n : ℕ) :
    a * (a ^ m * b ^ n) = 0 ∨
    a * (a ^ m * b ^ n) = a ∨
    a * (a ^ m * b ^ n) = a * a := by
  cases n with
  | zero =>
    simp only [pow_zero, mul_one, ← pow_succ']
    rcases m with _ | _ | m
    · exact Or.inr (Or.inl (pow_one _))
    · exact Or.inr (Or.inr (pow_two _))
    · left
      rw [show m + 1 + 1 + 1 = 3 + m by omega, pow_add, ha, zero_mul]
  | succ n =>
    left
    calc
      a * (a ^ m * b ^ (n + 1)) = (a * b) * (a ^ m * b ^ n) := by
        rw [pow_succ', mul_left_comm (a ^ m) b, mul_assoc a b]
      _ = 0 := by rw [hab, zero_mul]

private lemma t_ne_neg : t.{w} ≠ -t.{w} := by
  intro h
  have ht : (2 : K.{w}) • t.{w} = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  exact t_ne.{w} ((smul_eq_zero.mp ht).resolve_left (by decide))

private lemma monomial_common_zero (e f : Fin 2 →₀ ℕ)
    (h : x.{w} * monomialClass I.{w} e = y.{w} * monomialClass I.{w} f) :
    x.{w} * monomialClass I.{w} e = 0 := by
  have h₁ := mul_power_product.{w} x.{w} y.{w} xy.{w} (by rw [pow_succ, ← t, tx.{w}]) (e 0) (e 1)
  have h₂ := mul_power_product.{w} y.{w} x.{w} (mul_comm y.{w} x.{w} ▸ xy.{w})
    (by linear_combination y.{w} * yy.{w} - ty.{w}) (f 1) (f 0)
  rw [← monomial_eq_powers.{w} e, xx.{w}] at h₁
  rw [mul_comm (y.{w} ^ f 1), ← monomial_eq_powers.{w} f, yy.{w}] at h₂
  rcases h₁ with h₁ | h₁ | h₁
  · exact h₁
  · rcases h₂ with h₂ | h₂ | h₂
    · exact h.trans h₂
    · exfalso
      have he := congrArg (x.{w} * ·) (h₁.symm.trans (h.trans h₂))
      exact t_ne.{w} (by simpa only [xx.{w}, xy.{w}] using he)
    · exfalso
      have he := h₁.symm.trans (h.trans h₂)
      exact t_ne.{w} (by linear_combination x.{w} * he - tx.{w} - xx.{w})
  · rcases h₂ with h₂ | h₂ | h₂
    · exact h.trans h₂
    · exfalso
      have he := congrArg (· * y.{w}) (h₁.symm.trans (h.trans h₂))
      have he' : 0 = -t.{w} := by simpa only [ty.{w}, yy.{w}] using he
      exact t_ne.{w} (neg_eq_zero.mp he'.symm)
    · exact (t_ne_neg.{w} (h₁.symm.trans (h.trans h₂))).elim

private lemma no_basis : ¬ HasMonomialLatticeBasis I.{w} := by
  rintro ⟨B, _, hvar, _, hl, _, L, hL⟩
  letI : Lattice B := L
  let bx : B := ⟨x.{w}, hvar 0⟩
  let by' : B := ⟨y.{w}, hvar 1⟩
  let z := bx ⊓ by'
  obtain ⟨e, he⟩ := (hL z bx).mp (inf_le_left : z ≤ bx)
  obtain ⟨f, hf⟩ := (hL z by').mp (inf_le_right : z ≤ by')
  have he' : z.val = x.{w} * monomialClass I.{w} e := he
  have hf' : z.val = y.{w} * monomialClass I.{w} f := hf
  exact hl.ne_zero z (he'.trans (monomial_common_zero.{w} e f (he'.symm.trans hf')))

end

end OMA.S_mo_377654.Counterexample

open OMA.S_mo_377654.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_377654.main) := by
  intro h
  refine no_basis (h K (.inr ?_) 2 (by decide) I I_le finite_Q socle_Q)
  rw [K, Nat.card_ulift, Nat.card_eq_fintype_card, ZMod.card]
