import OMAStatements.S_mo_179007

/- Crux. For every pair of distinct primes p and q and every pair of nonempty
Boolean words u and v, if the concatenation u^p v^p u^p v^p is a contiguous
factor of false^q true^q false^q true^q, then u^p v^p = v^p u^p. -/

open OMA.S_mo_179007
open List

namespace IsbellProof

private def template (q : ℕ) : List Bool :=
  (replicate q false ++ replicate q true) ++ (replicate q false ++ replicate q true)

private theorem template_length (q : ℕ) : (template q).length = 4 * q := by
  simp [template]
  omega

private theorem template_get (q i : ℕ) (hi : i < (template q).length) :
    (template q)[i] = true ↔ (q ≤ i ∧ i < 2 * q) ∨ 3 * q ≤ i := by
  simp only [template, getElem_append, length_append, length_replicate, getElem_replicate]
  split <;> split <;> simp_all <;> omega

private theorem no_alternation (q : ℕ) : ¬ [true, false, true, false] <+ template q := by
  intro h
  obtain ⟨f, hf⟩ := sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
  let a : Fin 4 := 0
  let b : Fin 4 := 1
  let c : Fin 4 := 2
  let d : Fin 4 := 3
  have hab : (f a).val < (f b).val := f.strictMono (by decide : a < b)
  have hbc : (f b).val < (f c).val := f.strictMono (by decide : b < c)
  have hcd : (f c).val < (f d).val := f.strictMono (by decide : c < d)
  have ha : (template q)[(f a).val] = true := (hf a).symm
  have hb : (template q)[(f b).val] ≠ true := by rw [← get_eq_getElem, ← hf b]; decide
  have hc : (template q)[(f c).val] = true := (hf c).symm
  have hd : (template q)[(f d).val] ≠ true := by rw [← get_eq_getElem, ← hf d]; decide
  simp only [Ne, template_get] at ha hb hc hd
  omega

private theorem infix_position {w t : List Bool} (h : w <:+: t) :
    ∃ k, ∀ i (hi : i < w.length),
      ∃ hj : k + i < t.length, t[k + i]'hj = w[i] := by
  obtain ⟨pre, post, rfl⟩ := h
  refine ⟨pre.length, fun i hi => ⟨by simp; omega, ?_⟩⟩
  rw [getElem_append_left (by simp; omega), getElem_append_right (by omega)]
  simp

private theorem sandwich {q k : ℕ} (hk : 0 < k)
    (h : (true :: replicate k false ++ [true]) <:+: template q) : k = q := by
  obtain ⟨j, hj⟩ := infix_position h
  obtain ⟨_, h₀⟩ := hj 0 (by simp)
  obtain ⟨_, h₁⟩ := hj 1 (by simp)
  obtain ⟨_, h₂⟩ := hj k (by simp)
  obtain ⟨_, h₃⟩ := hj (k + 1) (by simp)
  have inside (i : ℕ) (hi : i < k) :
      (true :: replicate k false ++ [true])[i+1]'(by simp; omega) = false := by
    change (replicate k false ++ [true])[i]'_ = false
    rw [getElem_append_left (show i < (replicate k false).length by simpa)]
    simp
  have a : (template q)[j + 0] = true := h₀
  have b : (template q)[j + 1] ≠ true := by
    rw [h₁]
    rw [inside 0 hk]
    decide
  have c : (template q)[j + k] ≠ true := by
    rw [h₂]
    cases k with
    | zero => omega
    | succ k => rw [inside k (by omega)]; decide
  have d : (template q)[j + (k + 1)] = true := by
    rw [h₃]
    change (replicate k false ++ [true])[k]'_ = true
    rw [getElem_append_right (show (replicate k false).length ≤ k by simp)]
    simp
  simp only [Ne, template_get] at a b c d
  omega

private def blocks (u : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => blocks u n ++ u

private theorem blocks_replicate (b : Bool) (k p : ℕ) :
    blocks (replicate k b) p = replicate (p * k) b := by
  induction p with
  | zero => simp [blocks]
  | succ p ih => rw [blocks, ih, Nat.succ_mul, List.replicate_add]

private theorem repeat_pair {u : List Bool} {p : ℕ} (hp : 2 ≤ p)
    (ht : true ∈ u) (hf : false ∈ u) : [true, false] <+ blocks u p := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hp
  have h := (singleton_sublist.mpr ht).append (singleton_sublist.mpr hf)
  simp only [Nat.add_comm 2 p, blocks]
  exact h.trans (by simp [append_assoc])

private theorem pure {u : List Bool} (h : ¬ (true ∈ u ∧ false ∈ u)) :
    ∃ b : Bool, u = replicate u.length b := by
  by_cases ht : true ∈ u
  · exact ⟨true, eq_replicate_of_mem (by
      intro b hb
      cases b <;> simp_all)⟩
  · exact ⟨false, eq_replicate_of_mem (by
      intro b hb
      cases b <;> simp_all)⟩

private theorem opposite_infix {k l q : ℕ} (hk : 0 < k) (hl : 0 < l)
    (h : (replicate k false ++ replicate l true) ++
      (replicate k false ++ replicate l true) <:+: template q) : k = q := by
  apply sandwich hk
  apply IsInfix.trans _ h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hl)
  have hr : replicate m.succ true = replicate m true ++ [true] := by
    simpa only [replicate_one] using (List.replicate_add m 1 true)
  refine ⟨replicate k false ++ replicate m true, replicate m true, ?_⟩
  nth_rw 1 [hr]
  rw [replicate_succ]
  simp [append_assoc]

private theorem factor_crux {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {u v : List Bool} (hu : u ≠ []) (hv : v ≠ [])
    (h : (blocks u p ++ blocks v p) ++ (blocks u p ++ blocks v p) <:+: template q) :
    blocks u p ++ blocks v p = blocks v p ++ blocks u p := by
  have hno : ¬ [true, false] <+ blocks u p ++ blocks v p := by
    intro hpair
    exact no_alternation q ((hpair.append hpair).trans h.sublist)
  obtain ⟨a, ha⟩ := pure (u := u) (fun hh =>
    hno ((repeat_pair hp.two_le hh.1 hh.2).trans (sublist_append_left _ _)))
  obtain ⟨b, hb⟩ := pure (u := v) (fun hh =>
    hno ((repeat_pair hp.two_le hh.1 hh.2).trans (sublist_append_right _ _)))
  have hupos : 0 < u.length := length_pos_iff.mpr hu
  have hvpos : 0 < v.length := length_pos_iff.mpr hv
  generalize u.length = k at ha hupos
  generalize v.length = l at hb hvpos
  rw [ha, hb] at h ⊢
  simp only [blocks_replicate] at h ⊢
  cases a <;> cases b
  · rw [← List.replicate_add, ← List.replicate_add, Nat.add_comm]
  · have e := opposite_infix (Nat.mul_pos hp.pos hupos) (Nat.mul_pos hp.pos hvpos) h
    have hd : p ∣ q := ⟨k, e.symm⟩
    exact (hpq ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one)).elim
  · exact (hno (by
      rw [ha, hb]
      simp only [blocks_replicate]
      exact (singleton_sublist.mpr (mem_replicate.mpr ⟨(Nat.mul_pos hp.pos hupos).ne', rfl⟩)).append
        (singleton_sublist.mpr (mem_replicate.mpr ⟨(Nat.mul_pos hp.pos hvpos).ne', rfl⟩)))).elim
  · rw [← List.replicate_add, ← List.replicate_add, Nat.add_comm]

private theorem map_power {A B : Type*} [Semigroup A] [Semigroup B]
    (f : A →ₙ* B) (x : A) (n : ℕ) : f (powSucc x n) = powSucc (f x) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powSucc, map_mul, ih]

private theorem map_lift {X A B : Type*} [Semigroup A] [Semigroup B]
    (f : A →ₙ* B) (a : X → A) (w : FreeSemigroup X) :
    f (FreeSemigroup.lift a w) = FreeSemigroup.lift (f ∘ a) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => rfl
  | ih2 x w _ ih => simp only [map_mul, FreeSemigroup.lift_of, ih, Function.comp_apply]

private class CutClosed {A : Type*} [Semigroup A] (P : A → Prop) : Prop where
  factors : ∀ {x y}, P (x * y) → P x ∧ P y

private def Cut {A : Type*} (P : A → Prop) := Option {x // P x}

namespace Cut

variable {A : Type*} {P : A → Prop}

private def zero : Cut P := none

private noncomputable def of (x : A) : Cut P := by
  classical
  exact if h : P x then some ⟨x, h⟩ else none

private theorem of_good {x : A} (h : P x) : of x = (some ⟨x, h⟩ : Cut P) := by
  classical
  change (if h' : P x then (some ⟨x, h'⟩ : Option {a // P a}) else none) = some ⟨x, h⟩
  exact dif_pos h

private theorem of_bad {x : A} (h : ¬ P x) : of x = (zero : Cut P) := by
  classical
  change (if h' : P x then (some ⟨x, h'⟩ : Option {a // P a}) else none) = none
  exact dif_neg h

private theorem of_eq_zero {x : A} : of x = (zero : Cut P) ↔ ¬ P x := by
  classical
  by_cases h : P x
  · rw [of_good h]
    exact iff_of_false (by change some _ ≠ none; simp) (by simp [h])
  · simp [of_bad h, h]

variable [Semigroup A] [CutClosed P]

private noncomputable def mul : Cut P → Cut P → Cut P
  | some x, some y => of (x.val * y.val)
  | _, _ => none

private theorem mul_of (x y : A) :
    mul (of x : Cut P) (of y) = of (x * y) := by
  classical
  by_cases h : P (x * y)
  · obtain ⟨hx, hy⟩ := CutClosed.factors h
    rw [of_good hx, of_good hy]
    rfl
  · rw [of_bad h]
    by_cases hx : P x <;> by_cases hy : P y
    · rw [of_good hx, of_good hy]
      exact of_bad h
    · rw [of_good hx, of_bad hy]; rfl
    · rw [of_bad hx, of_good hy]; rfl
    · rw [of_bad hx, of_bad hy]; rfl

private noncomputable instance : Semigroup (Cut P) where
  mul := mul
  mul_assoc := by
    intro x y z
    cases x with
    | none => rfl
    | some x =>
      cases y with
      | none => cases z <;> rfl
      | some y =>
        cases z with
        | none =>
          change mul (of (x.val * y.val)) zero = zero
          cases (of (x.val * y.val) : Cut P) <;> rfl
        | some z =>
          change mul (of (x.val * y.val)) (some z) = mul (some x) (of (y.val * z.val))
          rw [← of_good z.property, ← of_good x.property, mul_of, mul_of, mul_assoc]

private noncomputable def hom : A →ₙ* Cut P where
  toFun := of
  map_mul' := fun x y => (mul_of x y).symm

private theorem zero_mul (x : Cut P) : zero * x = zero := rfl

private theorem mul_zero (x : Cut P) : x * zero = zero := by cases x <;> rfl

private theorem zero_power (n : ℕ) : powSucc (zero : Cut P) n = zero := by
  cases n with
  | zero => rfl
  | succ n => exact mul_zero _

private instance [Finite {x // P x}] : Finite (Cut P) := by
  change Finite (Option _)
  infer_instance

private instance : Nonempty (Cut P) := ⟨zero⟩

end Cut

private def chars {X : Type*} (w : FreeSemigroup X) : List X := w.head :: w.tail

private theorem chars_injective {X : Type*} : Function.Injective (@chars X) := by
  rintro ⟨x, xs⟩ ⟨y, ys⟩ h
  change x :: xs = y :: ys at h
  cases h
  rfl

private theorem chars_mul {X : Type*} (x y : FreeSemigroup X) :
    chars (x * y) = chars x ++ chars y := rfl

private theorem chars_pow (w : FreeSemigroup Bool) (n : ℕ) :
    chars (powSucc w n) = blocks (chars w) (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change chars (powSucc w n * w) = blocks (chars w) ((n + 1) + 1)
    rw [chars_mul, ih]
    rfl

private theorem chars_length {X : Type*} (w : FreeSemigroup X) :
    (chars w).length = w.length := rfl

private def FactorGood (q : ℕ) (w : FreeSemigroup Bool) : Prop :=
  chars w <:+: template q

private instance (q : ℕ) : CutClosed (FactorGood q) where
  factors := by
    intro x y h
    change chars x ++ chars y <:+: template q at h
    exact ⟨List.infix_append_left.trans h, List.infix_append_right.trans h⟩

private instance (q : ℕ) : Finite {w // FactorGood q w} :=
  Finite.of_injective (fun w => (⟨chars w.val, List.mem_toFinset.mpr
    (List.mem_sublists.mpr w.property.sublist)⟩ : (template q).sublists.toFinset))
    (fun _ _ h => Subtype.ext (chars_injective (congrArg Subtype.val h)))

private abbrev Factor (q : ℕ) := Cut (FactorGood q)

private def side {A : Type*} [Semigroup A] (p : ℕ) (x y : A) : A :=
  (powSucc x (p - 1) * powSucc y (p - 1)) * (powSucc x (p - 1) * powSucc y (p - 1))

private theorem map_side {A B : Type*} [Semigroup A] [Semigroup B]
    (f : A →ₙ* B) (p : ℕ) (x y : A) : f (side p x y) = side p (f x) (f y) := by
  simp only [side, map_mul, map_power]

private theorem chars_side {p : ℕ} (hp : p.Prime) (x y : FreeSemigroup Bool) :
    chars (side p x y) =
      (blocks (chars x) p ++ blocks (chars y) p) ++ (blocks (chars x) p ++ blocks (chars y) p) := by
  simp only [side, chars_mul, chars_pow, Nat.sub_add_cancel hp.pos]

private theorem sides_of_factor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : FreeSemigroup Bool) (h : FactorGood q (side p x y)) :
    side p x y = side p y x := by
  unfold FactorGood at h
  rw [chars_side hp] at h
  apply chars_injective
  rw [chars_side hp, chars_side hp]
  have e := factor_crux hp hq hpq (u := chars x) (v := chars y) (by cases x; simp [chars])
    (by cases y; simp [chars]) h
  rw [e]

private theorem factor_other {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (x y : Factor q) : side p x y = side p y x := by
  cases x with
  | none =>
    change side p Cut.zero y = side p y Cut.zero
    simp only [side, Cut.zero_power, Cut.zero_mul, Cut.mul_zero]
  | some x =>
    cases y with
    | none =>
      change side (A := Factor q) p (some x) Cut.zero = side (A := Factor q) p Cut.zero (some x)
      simp only [side, Cut.zero_power, Cut.zero_mul, Cut.mul_zero]
    | some y =>
      rw [← Cut.of_good x.property, ← Cut.of_good y.property]
      change side p (Cut.hom x.val : Factor q) (Cut.hom y.val) =
        side p (Cut.hom y.val) (Cut.hom x.val)
      rw [← map_side, ← map_side]
      change (Cut.of (side p x.val y.val) : Factor q) = Cut.of (side p y.val x.val)
      by_cases h : FactorGood q (side p x.val y.val)
      · rw [sides_of_factor hp hq hpq _ _ h]
      · by_cases h' : FactorGood q (side p y.val x.val)
        · rw [sides_of_factor hp hq hpq _ _ h']
        · rw [Cut.of_bad h, Cut.of_bad h']

private theorem factor_fails {q : ℕ} (hq : q.Prime) : ¬ SatisfiesIsbell (S := Factor q) := by
  intro h
  let x := FreeSemigroup.of false
  let y := FreeSemigroup.of true
  have e : (Cut.hom (side q x y) : Factor q) = Cut.hom (side q y x) := by
    rw [map_side, map_side]
    exact h q hq (Cut.hom x) (Cut.hom y)
  have hx : FactorGood q (side q x y) := by
    change chars (side q x y) <:+: template q
    rw [chars_side hq]
    change (blocks (replicate 1 false) q ++ blocks (replicate 1 true) q) ++
      (blocks (replicate 1 false) q ++ blocks (replicate 1 true) q) <:+: template q
    simp only [blocks_replicate, Nat.mul_one, template, infix_rfl]
  have hy : ¬ FactorGood q (side q y x) := by
    intro hh
    change chars (side q y x) <:+: template q at hh
    rw [chars_side hq] at hh
    change (blocks (replicate 1 true) q ++ blocks (replicate 1 false) q) ++
      (blocks (replicate 1 true) q ++ blocks (replicate 1 false) q) <:+: template q at hh
    simp only [blocks_replicate, Nat.mul_one] at hh
    have ht : [true] <+ replicate q true := singleton_sublist.mpr (mem_replicate.mpr ⟨hq.ne_zero, rfl⟩)
    have hf : [false] <+ replicate q false := singleton_sublist.mpr (mem_replicate.mpr ⟨hq.ne_zero, rfl⟩)
    exact no_alternation q (((ht.append hf).append (ht.append hf)).trans hh.sublist)
  change (Cut.of (side q x y) : Factor q) = Cut.of (side q y x) at e
  rw [Cut.of_bad hy] at e
  exact (Cut.of_eq_zero.mp e) hx

private def factorRep (q : ℕ) : Factor q → FreeSemigroup Bool
  | none => ⟨false, template q⟩
  | some x => x.val

private theorem factorRep_of (q : ℕ) (x : Factor q) : Cut.of (factorRep q x) = x := by
  cases x with
  | none =>
    apply Cut.of_bad
    intro h
    have e := (show false :: template q <:+: template q from h).sublist.length_le
    simp at e
  | some x => exact Cut.of_good x.property

private theorem lift_length_ge {X Y : Type*} (a : X → FreeSemigroup Y) (w : FreeSemigroup X) :
    w.length ≤ (FreeSemigroup.lift a w).length := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => simp [FreeSemigroup.length]
  | ih2 x w _ ih =>
    simp only [map_mul, FreeSemigroup.length_mul, FreeSemigroup.lift_of, FreeSemigroup.length_of]
    have : 1 ≤ (a x).length := by simp [FreeSemigroup.length]
    omega

private theorem factor_nil {X : Type*} (q : ℕ) (a : X → Factor q) (w : FreeSemigroup X)
    (hw : 4 * q < w.length) : FreeSemigroup.lift a w = Cut.zero := by
  let b := factorRep q ∘ a
  have e : (Cut.hom : FreeSemigroup Bool →ₙ* Factor q) ∘ b = a := by
    funext x
    exact factorRep_of q (a x)
  rw [← e, ← map_lift]
  apply Cut.of_bad
  intro h
  have hle := h.sublist.length_le
  rw [chars_length, template_length] at hle
  have hge := lift_length_ge b w
  omega

private abbrev Grade := Multiplicative ℕ+

private def charge (g : Grade) : ℕ := (Multiplicative.toAdd g : ℕ+).val

private def generatorGrade : Grade := Multiplicative.ofAdd 1

private theorem charge_mul (x y : Grade) : charge (x * y) = charge x + charge y := rfl

private theorem charge_pos (x : Grade) : 0 < charge x := (Multiplicative.toAdd x).property

private theorem charge_injective : Function.Injective charge := fun _ _ h => Subtype.ext h

private def Within {A : Type*} (bound : ℕ) (x : A × Grade) : Prop := charge x.2 ≤ bound

private instance {A : Type*} [Semigroup A] (bound : ℕ) : CutClosed (@Within A bound) where
  factors := by
    intro x y h
    change charge (x.2 * y.2) ≤ bound at h
    rw [charge_mul] at h
    exact ⟨Nat.le_trans (Nat.le_add_right ..) h, Nat.le_trans (Nat.le_add_left ..) h⟩

private instance {A : Type*} [Finite A] (bound : ℕ) : Finite {x // @Within A bound x} :=
  Finite.of_injective (fun x => (x.val.1, ⟨charge x.val.2, Nat.lt_succ_of_le x.property⟩) :
    {x // @Within A bound x} → A × Fin (bound + 1))
    (by
      intro x y h
      apply Subtype.ext
      exact Prod.ext (congrArg (fun z : A × Fin (bound + 1) => z.1) h)
        (charge_injective (congrArg (fun z : A × Fin (bound + 1) => z.2.val) h)))

private abbrev Cap (A : Type*) (bound : ℕ) := Cut (@Within A bound)

private theorem charge_power (g : Grade) (n : ℕ) :
    charge (powSucc g n) = (n + 1) * charge g := by
  induction n with
  | zero => simp [powSucc]
  | succ n ih =>
    rw [powSucc, charge_mul, ih]
    exact (Nat.succ_mul (n + 1) (charge g)).symm

private theorem charge_side {p : ℕ} (hp : p.Prime) (x y : Grade) :
    charge (side p x y) = 2 * (p * charge x + p * charge y) := by
  simp only [side, charge_mul, charge_power, Nat.sub_add_cancel hp.pos, Nat.two_mul]

private theorem cap_satisfies {A : Type*} [Semigroup A] {bound : ℕ}
    (h : ∀ p : ℕ, p.Prime → 4 * p ≤ bound → ∀ x y : A, side p x y = side p y x) :
    SatisfiesIsbell (S := Cap A bound) := by
  intro p hp x y
  change side p x y = side p y x
  cases x with
  | none =>
    change side p Cut.zero y = side p y Cut.zero
    simp only [side, Cut.zero_power, Cut.zero_mul, Cut.mul_zero]
  | some x =>
    cases y with
    | none =>
      change side (A := Cap A bound) p (some x) Cut.zero =
        side (A := Cap A bound) p Cut.zero (some x)
      simp only [side, Cut.zero_power, Cut.zero_mul, Cut.mul_zero]
    | some y =>
      rw [← Cut.of_good x.property, ← Cut.of_good y.property]
      change side p (Cut.hom x.val : Cap A bound) (Cut.hom y.val) =
        side p (Cut.hom y.val) (Cut.hom x.val)
      rw [← map_side, ← map_side]
      change (Cut.of (side p x.val y.val) : Cap A bound) = Cut.of (side p y.val x.val)
      have ga : charge (side p x.val y.val).2 = 2 * (p * charge x.val.2 + p * charge y.val.2) :=
        (congrArg charge (map_side (MulHom.snd A Grade) p x.val y.val)).trans (charge_side hp ..)
      have gb : charge (side p y.val x.val).2 = 2 * (p * charge y.val.2 + p * charge x.val.2) :=
        (congrArg charge (map_side (MulHom.snd A Grade) p y.val x.val)).trans (charge_side hp ..)
      have geq : charge (side p x.val y.val).2 = charge (side p y.val x.val).2 := by omega
      by_cases ha : Within bound (side p x.val y.val)
      · have hx : p ≤ p * charge x.val.2 := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (charge_pos x.val.2)
        have hy : p ≤ p * charge y.val.2 := by
          simpa only [Nat.mul_one] using Nat.mul_le_mul_left p (charge_pos y.val.2)
        have hsmall : 4 * p ≤ bound := by
          change charge (side p x.val y.val).2 ≤ bound at ha
          omega
        apply congrArg Cut.of
        apply Prod.ext _ (charge_injective geq)
        exact (map_side (MulHom.fst A Grade) p x.val y.val).trans
          ((h p hp hsmall x.val.1 y.val.1).trans (map_side (MulHom.fst A Grade) p y.val x.val).symm)
      · have hb : ¬ Within bound (side p y.val x.val) := by
          simpa only [Within, ← geq] using ha
        rw [Cut.of_bad ha, Cut.of_bad hb]

private def tagged {A X : Type*} [Semigroup A] (a : X → A) (w : FreeSemigroup X) : A × Grade :=
  FreeSemigroup.lift (fun i => (a i, generatorGrade)) w

private theorem tagged_fst {A X : Type*} [Semigroup A] (a : X → A) (w : FreeSemigroup X) :
    (tagged a w).1 = FreeSemigroup.lift a w :=
  map_lift (MulHom.fst A Grade) _ _

private theorem tagged_charge {A X : Type*} [Semigroup A] (a : X → A) (w : FreeSemigroup X) :
    charge (tagged a w).2 = w.length := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => rfl
  | ih2 x w _ ih =>
    have e : tagged a (FreeSemigroup.of x * w) = (a x, generatorGrade) * tagged a w :=
      FreeSemigroup.lift_of_mul _ _ _
    rw [e]
    change charge (generatorGrade * (tagged a w).2) = (FreeSemigroup.of x * w).length
    rw [charge_mul, ih, FreeSemigroup.length_mul]
    rfl

private noncomputable def capAssign {A X : Type*} [Semigroup A]
    (bound : ℕ) (a : X → A) (i : X) : Cap A bound := Cut.of (a i, generatorGrade)

private theorem cap_word {A X : Type*} [Semigroup A] (bound : ℕ)
    (a : X → A) (w : FreeSemigroup X) :
    FreeSemigroup.lift (capAssign bound a) w = Cut.of (tagged a w) :=
  (map_lift (Cut.hom : (A × Grade) →ₙ* Cap A bound) (fun i => (a i, generatorGrade)) w).symm

private theorem cap_word_zero {A X : Type*} [Semigroup A] (bound : ℕ)
    (a : X → A) (w : FreeSemigroup X) :
    FreeSemigroup.lift (capAssign bound a) w = Cut.zero ↔ bound < w.length := by
  rw [cap_word, Cut.of_eq_zero]
  change (¬ charge (tagged a w).2 ≤ bound) ↔ bound < w.length
  rw [tagged_charge, Nat.not_le]

private def capValue {A : Type*} (bound : ℕ) (x : Cap A bound) : Option A :=
  Option.map (fun y => y.val.1) x

private theorem cap_word_value {A X : Type*} [Semigroup A] {bound : ℕ}
    (a : X → A) (w : FreeSemigroup X) (h : w.length ≤ bound) :
    capValue bound (FreeSemigroup.lift (capAssign bound a) w) = some (FreeSemigroup.lift a w) := by
  have hg : Within bound (tagged a w) := by
    change charge (tagged a w).2 ≤ bound
    rwa [tagged_charge]
  rw [cap_word, Cut.of_good hg]
  change some (tagged a w).1 = some (FreeSemigroup.lift a w)
  rw [tagged_fst]

private noncomputable def enumeration (A : Type) [Finite A] [Nonempty A] :
    A ≃ Fin (Nat.card A - 1 + 1) :=
  (Nat.equivFinOfCardPos (Nat.card_pos (α := A)).ne').trans
    (finCongr (Nat.sub_add_cancel (Nat.card_pos (α := A))).symm)

private noncomputable def pack (A : Type) [Semigroup A] [Finite A] [Nonempty A] :
    FiniteSemigroup :=
  ⟨Nat.card A - 1, (enumeration A).symm.semigroup⟩

private noncomputable def packHom (A : Type) [Semigroup A] [Finite A] [Nonempty A] :
    @MulHom A (Fin ((pack A).sizePred + 1)) ‹Semigroup A›.toMul (pack A).semigroup.toMul := by
  refine @MulHom.mk A _ _ (pack A).semigroup.toMul (enumeration A) ?_
  intro x y
  change enumeration A (x * y) =
    enumeration A ((enumeration A).symm (enumeration A x) * (enumeration A).symm (enumeration A y))
  simp only [Equiv.symm_apply_apply]

private noncomputable def unpackHom (A : Type) [Semigroup A] [Finite A] [Nonempty A] :
    @MulHom (Fin ((pack A).sizePred + 1)) A (pack A).semigroup.toMul ‹Semigroup A›.toMul := by
  refine @MulHom.mk _ A (pack A).semigroup.toMul _ (enumeration A).symm ?_
  intro x y
  change (enumeration A).symm (enumeration A ((enumeration A).symm x * (enumeration A).symm y)) =
    (enumeration A).symm x * (enumeration A).symm y
  exact (enumeration A).symm_apply_apply _

private theorem surj_isbell {A B : Type*} [Semigroup A] [Semigroup B] (f : A →ₙ* B)
    (hf : Function.Surjective f) :
    SatisfiesIsbell (S := A) → SatisfiesIsbell (S := B) := by
  intro h p hp x y
  obtain ⟨x, rfl⟩ := hf x
  obtain ⟨y, rfl⟩ := hf y
  change side p (f x) (f y) = side p (f y) (f x)
  rw [← map_side f, ← map_side f]
  exact congrArg f (h p hp x y)

private theorem pack_isbell (A : Type) [Semigroup A] [Finite A] [Nonempty A] :
    @SatisfiesIsbell (Fin ((pack A).sizePred + 1)) (pack A).semigroup ↔ SatisfiesIsbell (S := A) :=
  ⟨@surj_isbell _ A (pack A).semigroup _ (unpackHom A) (enumeration A).symm.surjective,
    @surj_isbell A _ _ (pack A).semigroup (packHom A) (enumeration A).surjective⟩

private noncomputable def observation {n : ℕ} {A : Type} [Semigroup A] [Finite A] [Nonempty A]
    (a : Fin n → A) : Evaluation n :=
  ⟨pack A, fun i => enumeration A (a i)⟩

private noncomputable def observe {n : ℕ} {A : Type} [Semigroup A] [Finite A] [Nonempty A]
    (u : Pseudoword n) (a : Fin n → A) : A :=
  (enumeration A).symm (u.eval (observation a))

private theorem observe_approx {n : ℕ} {A : Type} [Semigroup A] [Finite A] [Nonempty A]
    (u : Pseudoword n) (a : Fin n → A) (w : FreeSemigroup (Fin n))
    (h : u.eval (observation a) = (observation a).evalWord w) :
    observe u a = FreeSemigroup.lift a w := by
  have hw : (observation a).evalWord w = enumeration A (FreeSemigroup.lift a w) :=
    (@map_lift (Fin n) A _ _ (pack A).semigroup (packHom A) a w).symm
  simp only [observe, h, hw, Equiv.symm_apply_apply]

private theorem approx_three {n : ℕ} {A B C : Type} [Semigroup A] [Finite A] [Nonempty A]
    [Semigroup B] [Finite B] [Nonempty B] [Semigroup C] [Finite C] [Nonempty C]
    (u : Pseudoword n) (a : Fin n → A) (b : Fin n → B) (c : Fin n → C) :
    ∃ w : FreeSemigroup (Fin n), observe u a = FreeSemigroup.lift a w ∧
      observe u b = FreeSemigroup.lift b w ∧ observe u c = FreeSemigroup.lift c w := by
  classical
  obtain ⟨w, hw⟩ := u.approximable {observation a, observation b, observation c}
  exact ⟨w, observe_approx u a w (hw _ (by simp)), observe_approx u b w (hw _ (by simp)),
    observe_approx u c w (hw _ (by simp))⟩

private theorem observe_iff {A : Type} [Semigroup A] [Finite A] [Nonempty A]
    (id : Pseudoidentity) : id.Holds (pack A) ↔
      ∀ a : Fin (id.arityPred + 1) → A, observe id.lhs a = observe id.rhs a := by
  constructor
  · intro h a
    exact congrArg (enumeration A).symm (h (observation a).assignment)
  · intro h b
    let a := fun i => (enumeration A).symm (b i)
    have hb : (fun i => enumeration A (a i)) = b :=
      funext (fun i => (enumeration A).apply_symm_apply (b i))
    have e := h a
    change (enumeration A).symm (id.lhs.eval ⟨pack A, fun i => enumeration A (a i)⟩) =
      (enumeration A).symm (id.rhs.eval ⟨pack A, fun i => enumeration A (a i)⟩) at e
    rw [hb] at e
    exact (enumeration A).symm.injective e

private noncomputable def lengthAssign {n : ℕ} (bound : ℕ) : Fin n → Cap PUnit bound :=
  capAssign bound (fun _ => PUnit.unit)

private noncomputable def lengthValue {n : ℕ} (u : Pseudoword n) (bound : ℕ) : Cap PUnit bound :=
  observe u (lengthAssign bound)

private theorem length_satisfies (bound : ℕ) : SatisfiesIsbell (S := Cap PUnit bound) :=
  cap_satisfies (fun _ _ _ _ _ => Subsingleton.elim _ _)

private theorem length_word_zero {n : ℕ} (bound : ℕ) (w : FreeSemigroup (Fin n)) :
    FreeSemigroup.lift (lengthAssign bound) w = Cut.zero ↔ bound < w.length :=
  cap_word_zero bound (fun _ => PUnit.unit) w

end IsbellProof

open IsbellProof

theorem OMA.solution : type_of% @OMA.S_mo_179007.main := by
  classical
  rintro ⟨basis, hbasis⟩
  have hlength (id : Pseudoidentity) (hi : id ∈ basis) (N : ℕ) :
      lengthValue id.lhs N = lengthValue id.rhs N :=
    (observe_iff id).mp
      ((hbasis (pack (Cap PUnit N))).mp ((pack_isbell _).mpr (length_satisfies N)) id hi)
      (lengthAssign N)
  let boundOf (id : Pseudoidentity) : ℕ :=
    if h : ∃ N, lengthValue id.lhs N ≠ Cut.zero then Classical.choose h else 0
  let L := basis.sup boundOf
  obtain ⟨q, hqL, hq⟩ := Nat.exists_infinite_primes (L + 1)
  have hcap : SatisfiesIsbell (S := Cap (Factor q) L) :=
    cap_satisfies (fun p hp hsmall => factor_other hp hq (by omega))
  have hholds (id : Pseudoidentity) (hi : id ∈ basis) :
      id.Holds (pack (Cap (Factor q) L)) :=
    (hbasis (pack (Cap (Factor q) L))).mp ((pack_isbell _).mpr hcap) id hi
  apply factor_fails hq
  apply (pack_isbell (Factor q)).mp
  apply (hbasis (pack (Factor q))).mpr
  intro id hi
  apply (observe_iff id).mpr
  intro a
  by_cases hb : ∃ N, lengthValue id.lhs N ≠ Cut.zero
  · let N := boundOf id
    have hN : N ≤ L := Finset.le_sup (f := boundOf) hi
    have hnl : lengthValue id.lhs N ≠ Cut.zero := by
      dsimp only [N, boundOf]
      rw [dif_pos hb]
      exact Classical.choose_spec hb
    have hnr : lengthValue id.rhs N ≠ Cut.zero := (hlength id hi N) ▸ hnl
    obtain ⟨v, hvA, hvLen, hvCap⟩ := approx_three id.lhs a (lengthAssign N) (capAssign L a)
    obtain ⟨w, hwA, hwLen, hwCap⟩ := approx_three id.rhs a (lengthAssign N) (capAssign L a)
    have hvN : v.length ≤ N := by
      by_contra! h
      exact hnl (hvLen.trans ((length_word_zero N v).mpr h))
    have hwN : w.length ≤ N := by
      by_contra! h
      exact hnr (hwLen.trans ((length_word_zero N w).mpr h))
    have e := (observe_iff id).mp (hholds id hi) (capAssign L a)
    have e' := hvCap.symm.trans (e.trans hwCap)
    have e'' := (cap_word_value a v (hvN.trans hN)).symm.trans
      ((congrArg (capValue L) e').trans (cap_word_value a w (hwN.trans hN)))
    exact hvA.trans ((Option.some.inj e'').trans hwA.symm)
  · have hl : lengthValue id.lhs (4 * q) = Cut.zero := Classical.not_not.mp (fun hn => hb ⟨_, hn⟩)
    have hr : lengthValue id.rhs (4 * q) = Cut.zero := (hlength id hi _).symm.trans hl
    obtain ⟨v, hvA, hvLen, _⟩ := approx_three id.lhs a (lengthAssign (4 * q)) a
    obtain ⟨w, hwA, hwLen, _⟩ := approx_three id.rhs a (lengthAssign (4 * q)) a
    have hv := factor_nil q a v ((length_word_zero _ _).mp (hvLen.symm.trans hl))
    have hw := factor_nil q a w ((length_word_zero _ _).mp (hwLen.symm.trans hr))
    exact (hvA.trans hv).trans (hwA.trans hw).symm
