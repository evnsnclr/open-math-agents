import OMAStatements.S_mo_304070

/- Crux. For every type k with Field k and Finite k, and for every
   r n : ℕ with 2 ≤ r and 1 ≤ n, assuming Finite (U k r (n + 2)),
   Nat.card k ^ (r ^ n * r ^ n) ≤
     Nat.card (U k r (n + 2)) * Nat.card k ^ (2 * r * r * r ^ n).
   Each coefficient function gives a different ideal in the truncated free
   algebra. Within a fixed isomorphism class, the images of the r generators
   under chosen isomorphisms determine the ideal, so tuples bound each fiber. -/

open OMA.S_mo_304070
open scoped BigOperators

namespace OMA.Mo304070

private abbrev rad (A : Type) [Ring A] : Ideal A := (⊥ : Ideal A).jacobson

private abbrev radLayer (k A : Type) [Field k] [Ring A] [Algebra k A] :=
  ((rad A).restrictScalars k) ⧸
    (((rad A) ^ 2).restrictScalars k).comap ((rad A).restrictScalars k).subtype

private abbrev RadWord (r l : ℕ) := Σ i : Fin l, Fin i.val → Fin r
private abbrev Normal (r l : ℕ) := Fin r ⊕ RadWord r l

section Words

variable {k A : Type} [Field k] [Ring A] [Algebra k A] {r : ℕ}

private def word (x : Fin r → A) (w : List (Fin r)) : A := (w.map x).prod

private theorem word_cons (x : Fin r → A) (i : Fin r) (w : List (Fin r)) :
    word x (i :: w) = x i * word x w := rfl

private theorem word_append (x : Fin r → A) (w v : List (Fin r)) :
    word x (w ++ v) = word x w * word x v := by
  simp [word]

private theorem word_mem_pow (I : Ideal A) [I.IsTwoSided] {x : Fin r → A}
    (hx : ∀ i, x i ∈ I) (w : List (Fin r)) : word x w ∈ I ^ w.length := by
  induction w with
  | nil => simp [word, Submodule.pow_zero]
  | cons i w ih =>
    rw [List.length_cons, Ideal.IsTwoSided.pow_succ, word_cons]
    exact Ideal.mul_mem_mul (hx i) ih

private abbrev posSpan (k : Type) [Field k] {A : Type} [Ring A] [Algebra k A]
    {r : ℕ} (x : Fin r → A) : Submodule k A :=
  Submodule.span k {a | ∃ w : List (Fin r), w ≠ [] ∧ word x w = a}

private theorem mul_mem_of_span {T : Submodule k A} {s : Set A} {b : A}
    (ha : ∀ a ∈ s, a * b ∈ T) {a : A} (h : a ∈ Submodule.span k s) :
    a * b ∈ T := by
  induction h using Submodule.span_induction with
  | mem a h => exact ha a h
  | zero => simpa using T.zero_mem
  | add a a' _ _ h h' => simpa [add_mul] using T.add_mem h h'
  | smul c a _ h => simpa [Algebra.smul_mul_assoc] using T.smul_mem c h

private theorem mem_span_mul {T : Submodule k A} {s : Set A} {a : A}
    (hb : ∀ b ∈ s, a * b ∈ T) {b : A} (h : b ∈ Submodule.span k s) :
    a * b ∈ T := by
  induction h using Submodule.span_induction with
  | mem b h => exact hb b h
  | zero => simpa using T.zero_mem
  | add b b' _ _ h h' => simpa [mul_add] using T.add_mem h h'
  | smul c b _ h => simpa [Algebra.mul_smul_comm] using T.smul_mem c h

private theorem posSpan_mul (x : Fin r → A) {a b : A}
    (ha : a ∈ posSpan k x) (hb : b ∈ posSpan k x) :
    a * b ∈ posSpan k x := by
  apply mul_mem_of_span (s := {a | ∃ w : List (Fin r), w ≠ [] ∧ word x w = a}) _ ha
  rintro _ ⟨u, hu, rfl⟩
  apply mem_span_mul (s := {a | ∃ w : List (Fin r), w ≠ [] ∧ word x w = a}) _ hb
  rintro _ ⟨v, hv, rfl⟩
  exact Submodule.subset_span ⟨u ++ v, by simpa [hu], word_append x u v⟩

private theorem gen_mem_posSpan (x : Fin r → A) (i : Fin r) :
    x i ∈ posSpan k x :=
  Submodule.subset_span ⟨[i], by simp, by simp [word]⟩

private theorem posSpan_le (I : Ideal A) [I.IsTwoSided] {x : Fin r → A} (hx : ∀ i, x i ∈ I) :
    posSpan k x ≤ I.restrictScalars k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, hw, rfl⟩
  have hh : 1 ≤ w.length := by cases w <;> simp_all
  exact Ideal.pow_le_self (Nat.ne_of_gt hh) (word_mem_pow I hx w)

private theorem span_pow (I : Ideal A) [I.IsTwoSided] {x : Fin r → A}
    (hx : ∀ i, x i ∈ I)
    (hgen : I.restrictScalars k ≤
      Submodule.span k (Set.range x) ⊔ (I ^ 2).restrictScalars k) (n : ℕ) :
    (I ^ (n + 1)).restrictScalars k ≤ posSpan k x ⊔ (I ^ (n + 2)).restrictScalars k := by
  have hsmall : Submodule.span k (Set.range x) ≤ posSpan k x :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr (gen_mem_posSpan x))
  induction n with
  | zero =>
    simpa [Submodule.pow_one] using hgen.trans (sup_le_sup_right hsmall _)
  | succ n ih =>
    intro z hz
    change z ∈ I ^ (n + 1 + 1) at hz
    rw [Ideal.IsTwoSided.pow_succ] at hz
    change z ∈ I • I ^ (n + 1) at hz
    refine Submodule.smul_induction_on hz ?_ (fun _ _ ha hb => Submodule.add_mem _ ha hb)
    intro a ha b hb
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp (hgen ha)
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (ih hb)
    have hsI : s ∈ I := posSpan_le I hx (hsmall hs)
    have htb : t * b ∈ I ^ (n + 1 + 2) := by
      rw [show n + 1 + 2 = 2 + (n + 1) by omega, Ideal.IsTwoSided.pow_add]
      exact Ideal.mul_mem_mul ht hb
    have hsv : s * v ∈ I ^ (n + 1 + 2) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, Ideal.IsTwoSided.pow_succ]
      exact Ideal.mul_mem_mul hsI hv
    change (s + t) * b ∈ _
    rw [add_mul, ← huv, mul_add]
    refine Submodule.mem_sup.mpr
      ⟨s * u, posSpan_mul x (hsmall hs) hu, s * v + t * (u + v),
        (I ^ (n + 1 + 2)).add_mem hsv ?_, (add_assoc _ _ _).symm⟩
    simpa only [huv] using htb

private theorem posSpan_eq (I : Ideal A) [I.IsTwoSided] {x : Fin r → A}
    (hx : ∀ i, x i ∈ I)
    (hgen : I.restrictScalars k ≤
      Submodule.span k (Set.range x) ⊔ (I ^ 2).restrictScalars k)
    {l : ℕ} (hl₀ : 0 < l) (hl : I ^ l = ⊥) : posSpan k x = I.restrictScalars k := by
  refine le_antisymm (posSpan_le I hx) ?_
  have h : ∀ n : ℕ, I.restrictScalars k ≤ posSpan k x ⊔ (I ^ (n + 1)).restrictScalars k := by
    intro n
    induction n with
    | zero =>
      simpa [Submodule.pow_one] using
        (le_sup_right : I.restrictScalars k ≤ posSpan k x ⊔ I.restrictScalars k)
    | succ n ih =>
      exact ih.trans (sup_le le_sup_left (span_pow I hx hgen n))
  obtain _ | n := l
  · omega
  · have hzero : (I ^ (n + 1)).restrictScalars k = ⊥ := by rw [hl]; rfl
    simpa [hzero] using h n

end Words

section Generators

variable {k A : Type} [Field k] [Ring A] [Algebra k A] {r l : ℕ}

private theorem span_sup_quotient {V : Type} [AddCommGroup V] [Module k V]
    (P : Submodule k V) {ι : Type} (x : ι → V)
    (h : Submodule.span k (Set.range (P.mkQ ∘ x)) = ⊤) :
    Submodule.span k (Set.range x) ⊔ P = ⊤ := by
  rw [sup_comm, ← P.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp]
  exact h

private theorem choose_radical [Finite A] (hr : Module.finrank k (radLayer k A) = r) :
    ∃ x : Fin r → A, (∀ i, x i ∈ rad A) ∧
      (rad A).restrictScalars k ≤
        Submodule.span k (Set.range x) ⊔ ((rad A) ^ 2).restrictScalars k := by
  let J := (rad A).restrictScalars k
  let Q := ((rad A ^ 2).restrictScalars k).comap J.subtype
  let b := Module.finBasisOfFinrankEq k (radLayer k A) hr
  choose x hx using fun i => Q.mkQ_surjective (b i)
  have hspan : Submodule.span k (Set.range (Q.mkQ ∘ x)) = ⊤ := by
    rw [show (Q.mkQ ∘ x) = ⇑b from funext hx]
    exact b.span_eq
  have h := span_sup_quotient Q x hspan
  refine ⟨fun i => (x i).val, fun i => (x i).property, ?_⟩
  intro a ha
  have ha' : (⟨a, ha⟩ : J) ∈ Submodule.span k (Set.range x) ⊔ Q := by
    rw [h]; trivial
  obtain ⟨s, hs, t, ht, heq⟩ := Submodule.mem_sup.mp ha'
  have hs' : (s : A) ∈ Submodule.span k (Set.range fun i => (x i).val) := by
    change (s : A) ∈ Submodule.span k (Set.range (J.subtype ∘ x))
    rw [Set.range_comp, ← Submodule.map_span]
    exact Submodule.mem_map.mpr ⟨s, hs, rfl⟩
  exact Submodule.mem_sup.mpr ⟨s, hs', t, ht, congrArg Subtype.val heq⟩

private theorem mem_rad_of_nonunit [Finite A] [IsLocalRing A] {x : A}
    (hx : ¬ IsUnit x) : x ∈ rad A := by
  apply Ideal.mem_jacobson_iff.mpr
  intro y
  have hu : IsUnit (y * x + 1) := by
    have hn : ¬ IsUnit (-(y * x)) := by
      intro h
      exact hx (IsUnit.mul_iff.mp ((IsUnit.neg_iff _).mp h)).2
    apply (IsLocalRing.isUnit_or_isUnit_of_add_one
      (a := -(y * x)) (b := y * x + 1) (by abel)).resolve_left hn
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv'.mp hu
  refine ⟨z, Ideal.mem_bot.mpr ?_⟩
  rw [mul_assoc, ← mul_add_one, hz, sub_self]

private theorem residue_finrank_le [Finite A] [IsLocalRing A] (hr : 0 < r)
    (hd : Module.finrank k (radLayer k A) = r) :
    Module.finrank k (A ⧸ (rad A).restrictScalars k) ≤ r := by
  let J := (rad A).restrictScalars k
  let Q := ((rad A ^ 2).restrictScalars k).comap J.subtype
  let b := Module.finBasisOfFinrankEq k (radLayer k A) hd
  let i : Fin r := ⟨0, hr⟩
  obtain ⟨x, hx⟩ := Q.mkQ_surjective (b i)
  have hx' : (x : A) ∉ rad A ^ 2 := by
    intro h
    have h' : Q.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr h
    exact b.ne_zero i (hx.symm.trans h')
  let f : A →ₗ[k] J := (LinearMap.mulRight k (x : A)).codRestrict J
    (fun a => (rad A).mul_mem_left a x.property)
  let g := Q.mkQ.comp f
  have hker : LinearMap.ker g = J := by
    ext a
    change g a = 0 ↔ a ∈ J
    rw [show g a = Q.mkQ (f a) by rfl, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change a * (x : A) ∈ rad A ^ 2 ↔ a ∈ rad A
    refine ⟨?_, fun ha => by
      rw [show (2 : ℕ) = 1 + 1 by rfl, Submodule.pow_succ, Submodule.pow_one]
      exact Ideal.mul_mem_mul ha x.property⟩
    intro hm
    apply mem_rad_of_nonunit
    rintro ⟨u, rfl⟩
    apply hx'
    simpa [← mul_assoc] using (rad A ^ 2).mul_mem_left (↑u⁻¹) hm
  let e : (A ⧸ J) →ₗ[k] radLayer k A := J.liftQ g hker.ge
  have he : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot]
    apply bot_unique
    intro a ha
    obtain ⟨a, rfl⟩ := J.mkQ_surjective a
    change g a = 0 at ha
    exact (Submodule.mem_bot k).mpr ((Submodule.Quotient.mk_eq_zero J).mpr (hker.le ha))
  simpa only [hd] using LinearMap.finrank_le_finrank_of_injective he

private theorem choose_residue [Finite A] [IsLocalRing A] (hr : 0 < r)
    (hd : Module.finrank k (radLayer k A) = r) :
    ∃ t : Fin r → A,
      Submodule.span k (Set.range t) ⊔ (rad A).restrictScalars k = ⊤ := by
  classical
  let J := (rad A).restrictScalars k
  let d := Module.finrank k (A ⧸ J)
  have h := residue_finrank_le hr hd
  let b := Module.finBasis k (A ⧸ J)
  choose t ht using fun i => J.mkQ_surjective (b i)
  let t' : Fin r → A := fun i => if hi : i.val < d then t ⟨i.val, hi⟩ else 0
  refine ⟨t', span_sup_quotient J t' (top_unique ?_)⟩
  rw [← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have hi : i.val < d := i.isLt
  apply Submodule.subset_span
  refine ⟨Fin.castLE h i, ?_⟩
  simpa [t', hi] using ht i

private def allSpan (k : Type) [Field k] {A : Type} [Ring A] [Algebra k A]
    {r : ℕ} (x t : Fin r → A) : Submodule k A :=
  Submodule.span k (Set.range t ∪ Set.range (word x))

private theorem pos_le_all (x t : Fin r → A) : posSpan k x ≤ allSpan k x t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨w, _, rfl⟩
  exact Submodule.subset_span (Or.inr ⟨w, rfl⟩)

private theorem choose_generators [Finite A] (h : HasRadicalBounds k A r l)
    (hr : 0 < r) (hl : 0 < l) :
    ∃ x t : Fin r → A, (∀ i, x i ∈ rad A) ∧
      posSpan k x = (rad A).restrictScalars k ∧ allSpan k x t = ⊤ := by
  obtain ⟨hlocal, hnil, hd⟩ := h
  letI := hlocal
  obtain ⟨x, hx, hxgen⟩ := choose_radical hd
  obtain ⟨t, htgen⟩ := choose_residue hr hd
  have heq := posSpan_eq (rad A) hx hxgen hl hnil
  refine ⟨x, t, hx, heq, top_unique ?_⟩
  rw [← htgen, ← heq]
  refine sup_le (Submodule.span_le.mpr ?_) (pos_le_all x t)
  exact fun _ ha => Submodule.subset_span (Or.inl ha)

end Generators

section Coding

variable {k A B : Type} [Field k] [Ring A] [Algebra k A]
  [Ring B] [Algebra k B] {r l : ℕ}

private def normalEval (x t : Fin r → A) : Normal r l → A :=
  Sum.elim t (fun w => word x (List.ofFn w.2))

private def posEval (x : Fin r → A) : Normal r l → A :=
  Sum.elim (fun _ => 0) (fun w => if w.1.val = 0 then 0 else word x (List.ofFn w.2))

private theorem word_eq_zero (I : Ideal A) [I.IsTwoSided] {x : Fin r → A}
    (hx : ∀ i, x i ∈ I) (hl : I ^ l = ⊥) {w : List (Fin r)} (hw : l ≤ w.length) :
    word x w = 0 := by
  have h := (Ideal.pow_le_pow_right (I := I) hw) (word_mem_pow I hx w)
  rwa [hl, Ideal.mem_bot] at h

private theorem span_posEval {x : Fin r → A}
    (hz : ∀ w : List (Fin r), l ≤ w.length → word x w = 0) :
    Submodule.span k (Set.range (posEval (l := l) x)) = posSpan k x := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i | w, rfl⟩
    · exact Submodule.zero_mem _
    · change (if w.1.val = 0 then 0 else word x (List.ofFn w.2)) ∈ _
      split_ifs with h
      · exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨List.ofFn w.2, by
          intro he
          apply h
          simpa using congrArg List.length he, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    by_cases h : w.length < l
    · apply Submodule.subset_span
      refine ⟨Sum.inr ⟨⟨w.length, h⟩, w.get⟩, ?_⟩
      have hpos : w.length ≠ 0 := by simpa using hw
      simp [posEval, hpos, List.ofFn_get]
    · rw [hz w (Nat.le_of_not_lt h)]
      exact Submodule.zero_mem _

private theorem span_normalEval {x t : Fin r → A}
    (hz : ∀ w : List (Fin r), l ≤ w.length → word x w = 0) :
    Submodule.span k (Set.range (normalEval (l := l) x t)) = allSpan k x t := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨i | w, rfl⟩
    · exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
    · exact Submodule.subset_span (Or.inr ⟨List.ofFn w.2, rfl⟩)
  · rintro _ (⟨i, rfl⟩ | ⟨w, rfl⟩)
    · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
    · by_cases h : w.length < l
      · exact Submodule.subset_span ⟨Sum.inr ⟨⟨w.length, h⟩, w.get⟩,
          by simp [normalEval, List.ofFn_get]⟩
      · rw [hz w (Nat.le_of_not_lt h)]
        exact Submodule.zero_mem _

private abbrev Code (k : Type) (r l : ℕ) :=
  ((Fin 3 × Fin r × Fin r) → Normal r l → k) × (Normal r l → k)

private def fits (d : Code k r l) (x t : Fin r → A) (f : A →ₗ[k] k) : Prop :=
  (∀ i j, x i * t j = Fintype.linearCombination k (posEval x) (d.1 (0, i, j))) ∧
  (∀ i j, t i * x j = Fintype.linearCombination k (posEval x) (d.1 (1, i, j))) ∧
  (∀ i j, t i * t j = Fintype.linearCombination k (normalEval x t) (d.1 (2, i, j))) ∧
  (∀ i, f (normalEval x t i) = d.2 i)

private theorem exists_code [Finite A] (h : HasRadicalBounds k A r l)
    (hr : 0 < r) (hl : 0 < l) (f : A →ₗ[k] k) :
    ∃ x t : Fin r → A, allSpan k x t = ⊤ ∧ (∀ i, x i ∈ rad A) ∧
      ∃ d : Code k r l, fits d x t f := by
  classical
  obtain ⟨x, t, hx, hp, ht⟩ := choose_generators h hr hl
  have hnil := h.2.1
  have hz : ∀ w : List (Fin r), l ≤ w.length → word x w = 0 :=
    fun _ => word_eq_zero (rad A) hx hnil
  have hpos : ∀ a ∈ rad A, ∃ c : Normal r l → k,
      Fintype.linearCombination k (posEval x) c = a := by
    intro a ha
    change a ∈ LinearMap.range (Fintype.linearCombination k (posEval x))
    rw [Fintype.range_linearCombination, span_posEval hz, hp]
    exact ha
  have hall : Function.Surjective (Fintype.linearCombination k (normalEval (l := l) x t)) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, span_normalEval hz, ht]
  choose u hu using fun i j => hpos (x i * t j) ((rad A).mul_mem_right _ (hx i))
  choose v hv using fun i j => hpos (t i * x j) ((rad A).mul_mem_left _ (hx j))
  choose w hw using fun i j => hall (t i * t j)
  let d : Code k r l :=
    (fun p => if p.1 = 0 then u p.2.1 p.2.2 else
      if p.1 = 1 then v p.2.1 p.2.2 else w p.2.1 p.2.2, fun i => f (normalEval x t i))
  refine ⟨x, t, ht, hx, d, ?_, ?_, ?_, fun _ => rfl⟩
  · intro i j
    simpa [d] using (hu i j).symm
  · intro i j
    simpa [d] using (hv i j).symm
  · intro i j
    simpa [d] using (hw i j).symm

private def present (x t : Fin r → A) : FreeAlgebra k (Fin r ⊕ Fin r) →ₐ[k] A :=
  FreeAlgebra.lift k (Sum.elim x t)

private theorem map_word (f : A →ₐ[k] B) (x : Fin r → A) (w : List (Fin r)) :
    f (word x w) = word (f ∘ x) w := by
  induction w with
  | nil => simp [word]
  | cons i w ih => simp [word_cons, ih]

private theorem present_surjective (x t : Fin r → A) (ht : allSpan k x t = ⊤) :
    Function.Surjective (present (k := k) x t) := by
  let F := present (k := k) x t
  have h : allSpan k x t ≤ F.range.toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨w, rfl⟩)
    · exact F.mem_range.mpr ⟨FreeAlgebra.ι k (Sum.inr i), by simp [F, present]⟩
    · refine F.mem_range.mpr ⟨word (fun i => FreeAlgebra.ι k (Sum.inl i)) w, ?_⟩
      rw [map_word]
      congr 1
      funext i
      simp [F, present]
  intro a
  apply F.mem_range.mp
  apply h
  simp [ht]

private theorem present_mem_allSpan (x t : Fin r → A)
    (hxt : ∀ i j, x i * t j ∈ allSpan k x t)
    (htx : ∀ i j, t i * x j ∈ posSpan k x)
    (htt : ∀ i j, t i * t j ∈ allSpan k x t)
    (a : FreeAlgebra k (Fin r ⊕ Fin r)) : present x t a ∈ allSpan k x t := by
  let S := allSpan k x t
  have h1 : (1 : A) ∈ S := Submodule.subset_span (Or.inr ⟨[], rfl⟩)
  have hmul : ∀ a : FreeAlgebra k (Fin r ⊕ Fin r), ∀ z ∈ S, present x t a * z ∈ S := by
    intro a
    refine FreeAlgebra.induction k (Fin r ⊕ Fin r)
      (motive := fun a => ∀ z ∈ S, present x t a * z ∈ S)
      ?_ ?_ ?_ ?_ a
    · intro c z hz
      rw [(present (k := k) x t).commutes, ← Algebra.smul_def]
      exact S.smul_mem c hz
    · intro i z hz
      change z ∈ Submodule.span k (Set.range t ∪ Set.range (word x)) at hz
      apply mem_span_mul _ hz
      rcases i with i | i
      · change ∀ z ∈ _, present (k := k) x t (FreeAlgebra.ι k (Sum.inl i)) * z ∈ _
        simp only [present, FreeAlgebra.lift_ι_apply, Sum.elim_inl]
        rintro _ (⟨j, rfl⟩ | ⟨w, rfl⟩)
        · exact hxt i j
        · exact Submodule.subset_span (Or.inr ⟨i :: w, rfl⟩)
      · change ∀ z ∈ _, present (k := k) x t (FreeAlgebra.ι k (Sum.inr i)) * z ∈ _
        simp only [present, FreeAlgebra.lift_ι_apply, Sum.elim_inr]
        rintro _ (⟨j, rfl⟩ | ⟨w, rfl⟩)
        · exact htt i j
        · cases w with
          | nil =>
            change t i * 1 ∈ S
            rw [mul_one]
            exact Submodule.subset_span (Or.inl ⟨i, rfl⟩)
          | cons j w =>
            rw [word_cons, ← mul_assoc]
            apply pos_le_all x t
            cases w with
            | nil => simpa [word] using htx i j
            | cons j' w =>
              exact posSpan_mul x (htx i j) (Submodule.subset_span ⟨j' :: w, by simp, rfl⟩)
    · intro a b ha hb z hz
      rw [map_mul, mul_assoc]
      exact ha _ (hb _ hz)
    · intro a b ha hb z hz
      rw [map_add, add_mul]
      exact S.add_mem (ha _ hz) (hb _ hz)
  simpa using hmul a 1 h1

private theorem word_pair (x : Fin r → A) (y : Fin r → B) (w : List (Fin r)) :
    word (fun i => (x i, y i)) w = (word x w, word y w) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [word_cons, ih, word_cons, word_cons]; rfl

private theorem lin_pair {ι : Type} [Fintype ι] (u : ι → A) (v : ι → B) (c : ι → k) :
    Fintype.linearCombination k (fun i => (u i, v i)) c =
      (Fintype.linearCombination k u c, Fintype.linearCombination k v c) := by
  classical
  apply Prod.ext <;>
    simp [Fintype.linearCombination_apply, Prod.fst_sum, Prod.snd_sum]

private theorem iso_of_code (d : Code k r l) (x t : Fin r → A) (y s : Fin r → B)
    (f : A →ₗ[k] k) (g : B →ₗ[k] k)
    (hf : ∀ a, (∀ b, f (a * b) = 0) → a = 0)
    (hg : ∀ a, (∀ b, g (a * b) = 0) → a = 0)
    (hA : allSpan k x t = ⊤) (hB : allSpan k y s = ⊤)
    (hx : ∀ w : List (Fin r), l ≤ w.length → word x w = 0)
    (hy : ∀ w : List (Fin r), l ≤ w.length → word y w = 0)
    (hdA : fits d x t f) (hdB : fits d y s g) : Nonempty (A ≃ₐ[k] B) := by
  let X : Fin r → A × B := fun i => (x i, y i)
  let T : Fin r → A × B := fun i => (t i, s i)
  have hz : ∀ w : List (Fin r), l ≤ w.length → word X w = 0 := by
    intro w h
    rw [word_pair, hx w h, hy w h]
    rfl
  have hp : posEval (l := l) X = fun i => (posEval x i, posEval y i) := by
    funext i
    rcases i with i | w
    · rfl
    · simp only [posEval, Sum.elim_inr]
      split_ifs <;> first | rfl | exact word_pair _ _ _
  have hn : normalEval (l := l) X T = fun i => (normalEval x t i, normalEval y s i) := by
    funext i
    rcases i with i | w
    · rfl
    · exact word_pair _ _ _
  have hpos (i j : Fin r) :
      X i * T j ∈ posSpan k X ∧ T i * X j ∈ posSpan k X := by
    rw [← span_posEval hz, ← Fintype.range_linearCombination]
    constructor
    · refine ⟨d.1 (0, i, j), ?_⟩
      rw [hp, lin_pair, ← hdA.1 i j, ← hdB.1 i j]
      rfl
    · refine ⟨d.1 (1, i, j), ?_⟩
      rw [hp, lin_pair, ← hdA.2.1 i j, ← hdB.2.1 i j]
      rfl
  have htt (i j : Fin r) : T i * T j ∈ allSpan k X T := by
    rw [← span_normalEval (t := T) hz, ← Fintype.range_linearCombination]
    refine ⟨d.1 (2, i, j), ?_⟩
    rw [hn, lin_pair, ← hdA.2.2.1 i j, ← hdB.2.2.1 i j]
    rfl
  let F := present (k := k) x t
  let G := present (k := k) y s
  have hF : Function.Surjective F := present_surjective x t hA
  have hG : Function.Surjective G := present_surjective y s hB
  have hpair : present (k := k) X T = F.prod G := by
    apply FreeAlgebra.hom_ext
    funext i
    cases i <;> simp [present, F, G, X, T]
  let L : (A × B) →ₗ[k] k :=
    f.comp (AlgHom.fst k A B).toLinearMap - g.comp (AlgHom.snd k A B).toLinearMap
  have hL : allSpan k X T ≤ LinearMap.ker L := by
    rw [← span_normalEval (t := T) hz]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [hn]
    change f (normalEval x t i) - g (normalEval y s i) = 0
    rw [hdA.2.2.2 i, hdB.2.2.2 i, sub_self]
  have hfg (a : FreeAlgebra k (Fin r ⊕ Fin r)) : f (F a) = g (G a) := by
    have hh := present_mem_allSpan X T
      (fun i j => pos_le_all X T (hpos i j).1) (fun i j => (hpos i j).2) htt a
    rw [hpair] at hh
    exact sub_eq_zero.mp (hL hh)
  have hker : RingHom.ker F.toRingHom = RingHom.ker G.toRingHom := by
    ext a
    change F a = 0 ↔ G a = 0
    constructor
    · intro ha
      apply hg
      intro b
      obtain ⟨b, rfl⟩ := hG b
      simpa [map_mul, ha] using (hfg (a * b)).symm
    · intro ha
      apply hf
      intro b
      obtain ⟨b, rfl⟩ := hF b
      simpa [map_mul, ha] using hfg (a * b)
  exact ⟨(Ideal.quotientKerAlgEquivOfSurjective hF).symm.trans
    ((Ideal.quotientEquivAlgOfEq k hker).trans (Ideal.quotientKerAlgEquivOfSurjective hG))⟩

end Coding

private theorem card_normal (r l : ℕ) :
    Nat.card (Normal r l) = r + ∑ i ∈ Finset.range l, r ^ i := by
  rw [Nat.card_sum, Nat.card_fin, Nat.card_sigma]
  simp only [Nat.card_fun, Nat.card_fin]
  rw [Fin.sum_univ_eq_sum_range]

private theorem card_code (k : Type) (r l : ℕ) :
    Nat.card (Code k r l) =
      Nat.card k ^ ((3 * r * r + 1) * (r + ∑ i ∈ Finset.range l, r ^ i)) := by
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, card_normal]
  rw [← pow_mul, ← pow_add]
  congr 1
  ring

private theorem frobenius_count (k : Type) [Field k] [Finite k] (r l : ℕ)
    (hr : 0 < r) (hl : 0 < l) :
    Nat.card (W k r l) ≤
      Nat.card k ^ ((3 * r * r + 1) * (r + ∑ i ∈ Finset.range l, r ^ i)) := by
  classical
  let P (A : AlgebraModel k) := HasRadicalBounds k A.Carrier r l ∧ IsFrobenius k A.Carrier
  let R (A B : {A : AlgebraModel k // P A}) :=
    Nonempty (A.val.Carrier ≃ₐ[k] B.val.Carrier)
  change Nat.card (Quot R) ≤ _
  choose rep hrep using fun a : Quot R => Quot.exists_rep a
  have hdata (a : Quot R) : ∃ d : Code k r l,
      ∃ (x t : Fin r → (rep a).val.Carrier) (f : (rep a).val.Carrier →ₗ[k] k),
        (∀ u, (∀ v, f (u * v) = 0) → u = 0) ∧
        allSpan k x t = ⊤ ∧ (∀ i, x i ∈ rad _) ∧ fits d x t f := by
    haveI : Finite (rep a).val.Carrier := Finite.of_equiv (Fin (rep a).val.size) (Equiv.refl _)
    obtain ⟨f, hf, _⟩ := (rep a).property.2
    obtain ⟨x, t, ht, hx, d, hd⟩ := exists_code (rep a).property.1 hr hl f
    exact ⟨d, x, t, f, hf, ht, hx, hd⟩
  choose enc henc using hdata
  rw [← card_code k r l]
  apply Nat.card_le_card_of_injective enc
  intro a b hab
  obtain ⟨x, t, f, hf, hA, hx, hda⟩ := henc a
  obtain ⟨y, s, g, hg, hB, hy, hdb⟩ := henc b
  rw [← hab] at hdb
  rw [← hrep a, ← hrep b]
  apply Quot.sound
  exact iso_of_code (enc a) x t y s f g hf hg hA hB
    (fun _ => word_eq_zero _ hx (rep a).property.1.2.1)
    (fun _ => word_eq_zero _ hy (rep b).property.1.2.1) hda hdb

private abbrev WordAlg (k : Type) (r : ℕ) [Field k] := MonoidAlgebra k (FreeMonoid (Fin r))

private noncomputable abbrev monomial (k : Type) [Field k] {r : ℕ} (w : FreeMonoid (Fin r)) :
    WordAlg k r := MonoidAlgebra.single w 1

private noncomputable def degreeSpan (k : Type) [Field k] (r d : ℕ) : Submodule k (WordAlg k r) :=
  MonoidAlgebra.supported k k {w | d ≤ w.length}

private theorem degreeSpan_eq (k : Type) [Field k] (r d : ℕ) :
    degreeSpan k r d = Submodule.span k (monomial k '' {w | d ≤ w.length}) :=
  MonoidAlgebra.supported_eq_span_single _ _

private theorem monomial_mem (k : Type) [Field k] {r d : ℕ} {w : FreeMonoid (Fin r)}
    (h : d ≤ w.length) : monomial k w ∈ degreeSpan k r d := by
  rw [degreeSpan_eq]
  exact Submodule.subset_span ⟨w, h, rfl⟩

private theorem degreeSpan_zero (k : Type) [Field k] (r : ℕ) : degreeSpan k r 0 = ⊤ := by
  rw [degreeSpan_eq]
  rw [show {w : FreeMonoid (Fin r) | 0 ≤ w.length} = Set.univ by ext; simp, Set.image_univ]
  exact (MonoidAlgebra.basis (FreeMonoid (Fin r)) k).span_eq

private theorem degreeSpan_anti (k : Type) [Field k] (r : ℕ) {e d : ℕ} (h : d ≤ e) :
    degreeSpan k r e ≤ degreeSpan k r d := by
  rw [degreeSpan_eq, degreeSpan_eq]
  exact Submodule.span_mono (Set.image_mono fun _ hw => h.trans hw)

private theorem degreeSpan_mul (k : Type) [Field k] {r d e : ℕ} {a b : WordAlg k r}
    (ha : a ∈ degreeSpan k r d) (hb : b ∈ degreeSpan k r e) :
    a * b ∈ degreeSpan k r (d + e) := by
  rw [degreeSpan_eq] at ha hb
  apply mul_mem_of_span _ ha
  rintro _ ⟨u, hu, rfl⟩
  apply mem_span_mul _ hb
  rintro _ ⟨v, hv, rfl⟩
  have hh : d + e ≤ (u * v).length := by
    rw [FreeMonoid.length_mul]
    exact Nat.add_le_add hu hv
  simpa only [monomial, MonoidAlgebra.single_mul_single, mul_one] using monomial_mem k hh

private theorem coeff_zero_of_degree (k : Type) [Field k] {r d : ℕ} {a : WordAlg k r}
    (ha : a ∈ degreeSpan k r d) (w : FreeMonoid (Fin r)) (hw : w.length < d) :
    a.coeff w = 0 := (MonoidAlgebra.mem_supported').1 ha w (Nat.not_le_of_lt hw)

private noncomputable def degreeIdeal (k : Type) [Field k] (r d : ℕ) : Ideal (WordAlg k r) where
  carrier := degreeSpan k r d
  zero_mem' := (degreeSpan k r d).zero_mem
  add_mem' := (degreeSpan k r d).add_mem
  smul_mem' a b hb := by
    change a * b ∈ degreeSpan k r d
    simpa only [zero_add] using degreeSpan_mul k
      (show a ∈ degreeSpan k r 0 by rw [degreeSpan_zero]; trivial) hb

private instance (k : Type) [Field k] (r d : ℕ) : (degreeIdeal k r d).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    change a * b ∈ degreeSpan k r d
    simpa only [add_zero] using degreeSpan_mul k ha
      (show b ∈ degreeSpan k r 0 by rw [degreeSpan_zero]; trivial)

private theorem degreeIdeal_pow (k : Type) [Field k] (r d : ℕ) :
    (degreeIdeal k r 1) ^ d = degreeIdeal k r d := by
  induction d with
  | zero =>
    rw [Submodule.pow_zero, Ideal.one_eq_top]
    ext a
    change a ∈ (⊤ : Ideal (WordAlg k r)) ↔ a ∈ degreeSpan k r 0
    rw [degreeSpan_zero]
    simp
  | succ d ih =>
    rw [Ideal.IsTwoSided.pow_succ, ih]
    apply le_antisymm
    · refine Ideal.mul_le.mpr fun a ha b hb => ?_
      change a * b ∈ degreeSpan k r (d + 1)
      rw [Nat.add_comm]
      exact degreeSpan_mul k (show a ∈ degreeSpan k r 1 from ha)
        (show b ∈ degreeSpan k r d from hb)
    · change degreeSpan k r (d + 1) ≤ (degreeIdeal k r 1 * degreeIdeal k r d).restrictScalars k
      rw [degreeSpan_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective w
      cases w with
      | nil => have : d + 1 ≤ 0 := hw; omega
      | cons i w =>
        have h : d ≤ (FreeMonoid.ofList w).length := by
          change d + 1 ≤ w.length + 1 at hw
          exact Nat.le_of_succ_le_succ hw
        have he : monomial k (FreeMonoid.of i) * monomial k (FreeMonoid.ofList w) =
            monomial k (FreeMonoid.ofList (i :: w)) := by
          simp only [monomial, MonoidAlgebra.single_mul_single, mul_one, FreeMonoid.ofList_cons]
        rw [← he]
        exact Ideal.mul_mem_mul
          (show monomial k (FreeMonoid.of i) ∈ degreeIdeal k r 1 from monomial_mem k (by simp))
          (show monomial k (FreeMonoid.ofList w) ∈ degreeIdeal k r d from monomial_mem k h)

section LowerFamily

variable {k : Type} [Field k] {r n : ℕ}

private theorem band_closed {S : Submodule k (WordAlg k r)}
    (hhigh : degreeSpan k r (n + 2) ≤ S) (hlow : S ≤ degreeSpan k r (n + 1))
    {z : WordAlg k r} (hz : z ∈ S) (a : WordAlg k r) : a * z ∈ S ∧ z * a ∈ S := by
  have ha : a ∈ Submodule.span k (monomial k '' {w | 0 ≤ w.length}) := by
    rw [← degreeSpan_eq, degreeSpan_zero]
    trivial
  have h (w : FreeMonoid (Fin r)) : monomial k w * z ∈ S ∧ z * monomial k w ∈ S := by
    by_cases hw : w = 1
    · subst w
      simpa only [monomial, ← MonoidAlgebra.one_def, one_mul, mul_one] using And.intro hz hz
    · have hw' : 1 ≤ w.length := Nat.one_le_iff_ne_zero.mpr
        (FreeMonoid.length_eq_zero.not.mpr hw)
      have hm := monomial_mem k hw'
      constructor
      · apply hhigh
        simpa only [Nat.add_comm 1 (n + 1)] using degreeSpan_mul k hm (hlow hz)
      · exact hhigh (degreeSpan_mul k (d := n + 1) (e := 1) (hlow hz) hm)
  exact ⟨mul_mem_of_span (by rintro _ ⟨w, _, rfl⟩; exact (h w).1) ha,
    mem_span_mul (by rintro _ ⟨w, _, rfl⟩; exact (h w).2) ha⟩

private noncomputable def bandIdeal (S : Submodule k (WordAlg k r))
    (hhigh : degreeSpan k r (n + 2) ≤ S) (hlow : S ≤ degreeSpan k r (n + 1)) :
    Ideal (WordAlg k r) where
  carrier := S
  zero_mem' := S.zero_mem
  add_mem' := S.add_mem
  smul_mem' a _ hz := (band_closed hhigh hlow hz a).1

private theorem bandIdeal_twoSided (S : Submodule k (WordAlg k r))
    (hhigh : degreeSpan k r (n + 2) ≤ S) (hlow : S ≤ degreeSpan k r (n + 1)) :
    (bandIdeal S hhigh hlow).IsTwoSided where
  mul_mem_of_left {_} a hz := (band_closed hhigh hlow hz a).2

private abbrev Block (r n : ℕ) := Fin n → Fin r

private def pref (i : Fin r) (a : Block r n) : FreeMonoid (Fin r) :=
  FreeMonoid.ofList (i :: List.ofFn a)

private theorem pref_length (i : Fin r) (a : Block r n) : (pref i a).length = n + 1 := by
  change (i :: List.ofFn a).length = n + 1
  simp

private theorem pref_eq {i j : Fin r} {a b : Block r n} : pref i a = pref j b ↔ i = j ∧ a = b := by
  change (i :: List.ofFn a) = (j :: List.ofFn b) ↔ i = j ∧ a = b
  simp [List.ofFn_injective.eq_iff]

private noncomputable def coeffAt (w : FreeMonoid (Fin r)) : WordAlg k r →ₗ[k] k :=
  (Finsupp.lapply w).comp (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

private noncomputable def graphCheck (i j : Fin r) (f : Block r n → Block r n → k)
    (b : Block r n) : WordAlg k r →ₗ[k] k :=
  coeffAt (pref j b) + ∑ a, f a b • coeffAt (pref i a)

private theorem graphCheck_apply (i j : Fin r) (f : Block r n → Block r n → k)
    (b : Block r n) (z : WordAlg k r) :
    graphCheck i j f b z = z.coeff (pref j b) + ∑ a, f a b * z.coeff (pref i a) := by
  classical
  simp [graphCheck, coeffAt, LinearMap.sum_apply, smul_eq_mul]

private noncomputable def graphSpace (i j : Fin r) (f : Block r n → Block r n → k) :
    Submodule k (WordAlg k r) := degreeSpan k r (n + 1) ⊓ ⨅ b, LinearMap.ker (graphCheck i j f b)

private theorem graphSpace_high (i j : Fin r) (f : Block r n → Block r n → k) :
    degreeSpan k r (n + 2) ≤ graphSpace i j f := by
  intro z hz
  refine ⟨degreeSpan_anti k r (by omega) hz, (Submodule.mem_iInf _).mpr fun b => ?_⟩
  rw [LinearMap.mem_ker, graphCheck_apply]
  have h (t : Fin r) (a : Block r n) : z.coeff (pref t a) = 0 :=
    coeff_zero_of_degree k hz _ (by rw [pref_length]; omega)
  simp only [h, mul_zero, Finset.sum_const_zero, add_zero]

private noncomputable def graphIdeal (i j : Fin r) (f : Block r n → Block r n → k) :
    Ideal (WordAlg k r) := bandIdeal (graphSpace i j f) (graphSpace_high i j f) inf_le_left

private instance (i j : Fin r) (f : Block r n → Block r n → k) :
    (graphIdeal i j f).IsTwoSided :=
  bandIdeal_twoSided (graphSpace i j f) (graphSpace_high i j f) inf_le_left

private noncomputable def relator (i j : Fin r) (f : Block r n → Block r n → k)
    (a : Block r n) : WordAlg k r :=
  monomial k (pref i a) - ∑ b, f a b • monomial k (pref j b)

private theorem relator_left (i j : Fin r) (hij : i ≠ j) (f : Block r n → Block r n → k)
    (a b : Block r n) : (relator i j f a).coeff (pref i b) = if a = b then 1 else 0 := by
  classical
  simp [relator, monomial, Finsupp.single_apply, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_sub, pref_eq, Ne.symm hij]

private theorem relator_right (i j : Fin r) (hij : i ≠ j) (f : Block r n → Block r n → k)
    (a b : Block r n) : (relator i j f a).coeff (pref j b) = -f a b := by
  classical
  simp [relator, monomial, Finsupp.single_apply, MonoidAlgebra.coeff_sum,
    MonoidAlgebra.coeff_sub, pref_eq, hij, smul_eq_mul]

private theorem graphCheck_relator (i j : Fin r) (hij : i ≠ j)
    (f g : Block r n → Block r n → k) (a b : Block r n) :
    graphCheck i j g b (relator i j f a) = -f a b + g a b := by
  classical
  rw [graphCheck_apply, relator_right i j hij]
  simp [relator_left i j hij, mul_ite]

private theorem graphIdeal_injective (i j : Fin r) (hij : i ≠ j) :
    Function.Injective (graphIdeal (k := k) (n := n) i j) := by
  intro f g hfg
  funext a b
  have hf : relator i j f a ∈ graphIdeal i j f := by
    change relator i j f a ∈ graphSpace i j f
    constructor
    · apply Submodule.sub_mem
      · exact monomial_mem k (by rw [pref_length])
      · apply Submodule.sum_mem
        intro u _
        exact Submodule.smul_mem _ _ (monomial_mem k (by rw [pref_length]))
    · apply (Submodule.mem_iInf _).mpr
      intro u
      rw [LinearMap.mem_ker, graphCheck_relator i j hij, neg_add_cancel]
  have hg : relator i j f a ∈ graphIdeal i j g := hfg ▸ hf
  change relator i j f a ∈ graphSpace i j g at hg
  have hz := (Submodule.mem_iInf _).mp hg.2 b
  rw [LinearMap.mem_ker, graphCheck_relator i j hij] at hz
  exact neg_add_eq_zero.mp hz

private theorem wordAlg_hom_ext {B : Type} [Ring B] [Algebra k B]
    {F G : WordAlg k r →ₐ[k] B}
    (h : ∀ i : Fin r, F (monomial k (FreeMonoid.of i)) = G (monomial k (FreeMonoid.of i))) :
    F = G := by
  apply (MonoidAlgebra.lift k B (FreeMonoid (Fin r))).symm.injective
  apply FreeMonoid.hom_eq
  exact h

private theorem map_ideal_pow {A B : Type} [Ring A] [Ring B]
    (F : A →+* B) (hF : Function.Surjective F) (I : Ideal A) (d : ℕ) :
    (I ^ d).map F = (I.map F) ^ d := by
  have hmul (P Q : Ideal A) : (P * Q).map F = P.map F * Q.map F := by
    apply le_antisymm
    · apply Ideal.map_le_iff_le_comap.mpr
      apply Ideal.mul_le.mpr
      intro a ha b hb
      change F (a * b) ∈ P.map F * Q.map F
      rw [map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem F ha) (Ideal.mem_map_of_mem F hb)
    · apply Ideal.mul_le.mpr
      intro a ha b hb
      obtain ⟨x, hx, hxa⟩ := (Ideal.mem_map_iff_of_surjective F hF).mp ha
      obtain ⟨y, hy, hyb⟩ := (Ideal.mem_map_iff_of_surjective F hF).mp hb
      rw [← hxa, ← hyb, ← map_mul]
      exact Ideal.mem_map_of_mem F (Ideal.mul_mem_mul hx hy)
  induction d with
  | zero => simp only [Submodule.pow_zero, Ideal.one_eq_top, Ideal.map_top]
  | succ d ih => rw [Submodule.pow_succ, Submodule.pow_succ, hmul, ih]

private theorem band_radical {I : Ideal (WordAlg k r)} [I.IsTwoSided]
    (hhigh : degreeIdeal k r (n + 2) ≤ I) (hlow : I ≤ degreeIdeal k r (n + 1)) :
    IsLocalRing (WordAlg k r ⧸ I) ∧
      rad (WordAlg k r ⧸ I) = (degreeIdeal k r 1).map (Ideal.Quotient.mk I) ∧
      rad (WordAlg k r ⧸ I) ^ (n + 2) = ⊥ := by
  let B := WordAlg k r ⧸ I
  let F := Ideal.Quotient.mkₐ k I
  let J := (degreeIdeal k r 1).map F.toRingHom
  have hJ : J ^ (n + 2) = ⊥ := by
    change ((degreeIdeal k r 1).map F.toRingHom) ^ (n + 2) = ⊥
    rw [← map_ideal_pow F.toRingHom (Ideal.Quotient.mkₐ_surjective k I), degreeIdeal_pow]
    exact (Ideal.map_eq_bot_iff_le_ker F.toRingHom).2 fun z hz =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (hhigh hz)
  have h1 : (1 : B) ≠ 0 := by
    intro h
    have hI : (1 : WordAlg k r) ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h)
    have hzero := coeff_zero_of_degree k (hlow hI) 1 (by simp)
    simpa using hzero
  haveI : Nontrivial B := ⟨⟨1, 0, h1⟩⟩
  have hnil {z : B} (hz : z ∈ J) : IsNilpotent z := ⟨n + 2, by
    have hh := Ideal.pow_mem_pow hz (n + 2)
    rwa [hJ, Ideal.mem_bot] at hh⟩
  have hu {z : B} (hz : z ∉ J) : IsUnit z := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I z
    let c := a.coeff 1
    let b := a - c • (1 : WordAlg k r)
    have hb : b ∈ degreeIdeal k r 1 := by
      change b ∈ MonoidAlgebra.supported k k {w | 1 ≤ w.length}
      apply (MonoidAlgebra.mem_supported').2
      intro w hw
      have hw1 : w = 1 := FreeMonoid.length_eq_zero.mp (by simp only [Set.mem_setOf_eq] at hw; omega)
      subst w
      simp [b, c, MonoidAlgebra.coeff_sub]
    have hFb : F b ∈ J := Ideal.mem_map_of_mem F.toRingHom hb
    have hsum : F a = F b + algebraMap k B c := by
      rw [show b = a - c • 1 by rfl, map_sub, map_smul, map_one, Algebra.smul_def,
        mul_one, sub_add_cancel]
    change F a ∉ J at hz
    have hc : c ≠ 0 := by
      intro hc
      rw [hsum, hc, map_zero, add_zero] at hz
      exact hz hFb
    change IsUnit (F a)
    rw [hsum, add_comm]
    exact (hnil hFb).isUnit_add_left_of_commute ((isUnit_iff_ne_zero.mpr hc).map _)
      (Algebra.commutes c (F b)).symm
  have hlocal : IsLocalRing B := by
    refine ⟨?_⟩
    intro a b hab
    by_cases ha : a ∈ J
    · right
      apply hu
      intro hb
      exact (hnil (hab ▸ J.add_mem ha hb)).not_isUnit isUnit_one
    · exact Or.inl (hu ha)
  have hr : rad B = J := by
    apply le_antisymm
    · intro z hz
      by_contra hj
      obtain ⟨u, rfl⟩ := hu hj
      obtain ⟨a, ha⟩ := Ideal.mem_jacobson_iff.mp hz (-(↑u⁻¹ : B))
      have huv : (-(↑u⁻¹ : B)) * (u : B) = -1 := by rw [neg_mul, Units.inv_mul]
      rw [Ideal.mem_bot, mul_assoc, huv, mul_neg, mul_one, neg_add_cancel, zero_sub] at ha
      exact (neg_ne_zero.mpr one_ne_zero) ha
    · intro z hz
      apply Ideal.mem_jacobson_iff.mpr
      intro y
      obtain ⟨u, hu⟩ := (hnil (J.mul_mem_left y hz)).isUnit_add_one
      refine ⟨(↑u⁻¹ : B), Ideal.mem_bot.mpr ?_⟩
      rw [mul_assoc, ← mul_add_one, ← hu]
      simp
  exact ⟨hlocal, hr, hr ▸ hJ⟩

private noncomputable def wordCombination {ι : Type} [Fintype ι]
    (w : ι → FreeMonoid (Fin r)) (c : ι → k) : WordAlg k r :=
  ∑ i, c i • monomial k (w i)

private theorem coeff_wordCombination {ι : Type} [Fintype ι]
    (w : ι → FreeMonoid (Fin r)) (hw : Function.Injective w) (c : ι → k) (i : ι) :
    (wordCombination w c).coeff (w i) = c i := by
  classical
  change coeffAt (w i) (wordCombination w c) = _
  rw [wordCombination, map_sum, Finset.sum_eq_single i]
  · simp [coeffAt, MonoidAlgebra.coeff_single]
  · intro j _ hji
    have h : w j ≠ w i := fun h => hji (hw h)
    simp [coeffAt, MonoidAlgebra.coeff_single, h]
  · intro h
    exact (h (Finset.mem_univ _)).elim

private def boundedWord {d : ℕ} (u : RadWord r d) : FreeMonoid (Fin r) :=
  FreeMonoid.ofList (List.ofFn u.2)

private theorem boundedWord_injective (r d : ℕ) :
    Function.Injective (boundedWord (r := r) (d := d)) := by
  intro a b h
  have hab : (⟨a.1.val, a.2⟩ : Σ l : ℕ, Fin l → Fin r) = ⟨b.1.val, b.2⟩ :=
    (List.equivSigmaTuple (α := Fin r)).symm.injective (FreeMonoid.ofList.injective h)
  rcases a with ⟨⟨i, hi⟩, f⟩
  rcases b with ⟨⟨j, hj⟩, g⟩
  change (⟨i, f⟩ : Σ l : ℕ, Fin l → Fin r) = ⟨j, g⟩ at hab
  cases hab
  rfl

private theorem quotient_size [Finite k] {I : Ideal (WordAlg k r)} [I.IsTwoSided]
    {d : ℕ} (hhigh : degreeIdeal k r d ≤ I) :
    ∃ _ : Finite (WordAlg k r ⧸ I),
      Nat.card (WordAlg k r ⧸ I) ≤ Nat.card k ^ (∑ j ∈ Finset.range d, r ^ j) := by
  classical
  let F := Ideal.Quotient.mkₐ k I
  let p : (RadWord r d → k) → WordAlg k r ⧸ I := fun c => F (wordCombination boundedWord c)
  have hp : Function.Surjective p := by
    intro b
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mkₐ_surjective k I b
    refine ⟨fun i => z.coeff (boundedWord i), ?_⟩
    apply sub_eq_zero.mp
    change F (wordCombination boundedWord (fun i => z.coeff (boundedWord i))) - F z = 0
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply hhigh
    apply (MonoidAlgebra.mem_supported').mpr
    intro w hw
    have hlen : w.length < d := Nat.lt_of_not_ge hw
    let i : RadWord r d := ⟨⟨w.length, hlen⟩, (FreeMonoid.toList w).get⟩
    have hi : boundedWord i = w := by
      simp [boundedWord, i, FreeMonoid.length]
    rw [← hi]
    change (wordCombination boundedWord (fun i => z.coeff (boundedWord i))).coeff
      (boundedWord i) - z.coeff (boundedWord i) = 0
    rw [coeff_wordCombination _ (boundedWord_injective r d), sub_self]
  refine ⟨Finite.of_surjective p hp, ?_⟩
  have hcard : Nat.card (RadWord r d) = ∑ i ∈ Finset.range d, r ^ i := by
    rw [Nat.card_sigma]
    simp only [Nat.card_fun, Nat.card_fin]
    rw [Fin.sum_univ_eq_sum_range]
  simpa only [Nat.card_fun, hcard] using Nat.card_le_card_of_surjective p hp

private theorem presentation_finrank {B : Type} [Ring B] [Algebra k B]
    (F : WordAlg k r →ₐ[k] B) (hF : Function.Surjective F)
    (hrad : (degreeIdeal k r 1).map F.toRingHom = rad B)
    (hker : RingHom.ker F.toRingHom ≤ degreeIdeal k r 2) :
    Module.finrank k (radLayer k B) = r := by
  classical
  let D := degreeSpan k r 1
  let J := (rad B).restrictScalars k
  let Q := ((rad B ^ 2).restrictScalars k).comap J.subtype
  let G : D →ₗ[k] J := (F.toLinearMap.comp D.subtype).codRestrict J (fun a => by
    change F a.val ∈ rad B
    rw [← hrad]
    exact Ideal.mem_map_of_mem F.toRingHom a.property)
  have hG : Function.Surjective G := by
    intro b
    have hb : b.val ∈ (degreeIdeal k r 1).map F.toRingHom := hrad.symm ▸ b.property
    obtain ⟨a, ha, he⟩ := (Ideal.mem_map_iff_of_surjective F.toRingHom hF).mp hb
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩
  have hmap : (degreeIdeal k r 2).map F.toRingHom = rad B ^ 2 := by
    rw [← degreeIdeal_pow, map_ideal_pow F.toRingHom hF, hrad]
  let L := Q.mkQ.comp G
  have hL : Function.Surjective L := Q.mkQ_surjective.comp hG
  let C : D →ₗ[k] (Fin r → k) :=
    LinearMap.pi fun i => (coeffAt (FreeMonoid.of i)).comp D.subtype
  have hC : Function.Surjective C := by
    intro c
    let z := wordCombination FreeMonoid.of c
    have hz : z ∈ D := Submodule.sum_mem D fun i _ =>
      Submodule.smul_mem D _ (monomial_mem k (by simp))
    refine ⟨⟨z, hz⟩, funext fun i => ?_⟩
    exact coeff_wordCombination _ FreeMonoid.of_injective c i
  have heq : LinearMap.ker L = LinearMap.ker C := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    have hLzero : L a = 0 ↔ a.val ∈ degreeIdeal k r 2 := by
      change Q.mkQ (G a) = 0 ↔ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      change F a.val ∈ rad B ^ 2 ↔ _
      rw [← hmap, Ideal.mem_map_iff_of_surjective F.toRingHom hF]
      constructor
      · rintro ⟨z, hz, he⟩
        have hsub : a.val - z ∈ RingHom.ker F.toRingHom := by
          show F (a.val - z) = 0
          rw [map_sub, ← he]
          exact sub_self _
        simpa using (degreeIdeal k r 2).add_mem (hker hsub) hz
      · exact fun ha => ⟨a.val, ha, rfl⟩
    rw [hLzero]
    constructor
    · intro ha
      funext i
      exact coeff_zero_of_degree k ha (FreeMonoid.of i) (by simp)
    · intro ha
      apply (MonoidAlgebra.mem_supported').mpr
      intro w hw
      have hw' : w.length < 2 := Nat.lt_of_not_ge hw
      obtain ⟨w, rfl⟩ := FreeMonoid.ofList.surjective w
      cases w with
      | nil => exact coeff_zero_of_degree k a.property _ (show 0 < 1 by decide)
      | cons i w =>
        have hl : w.length + 1 < 2 := hw'
        have he : w = [] := List.length_eq_zero_iff.mp (by omega)
        subst w
        exact congrFun ha i
  let e := (L.quotKerEquivOfSurjective hL).symm.trans
    ((Submodule.quotEquivOfEq _ _ heq).trans (C.quotKerEquivOfSurjective hC))
  simpa using e.finrank_eq

private theorem band_exists_model {I : Ideal (WordAlg k r)} [I.IsTwoSided] [Finite k]
    (hn : 1 ≤ n) (hhigh : degreeIdeal k r (n + 2) ≤ I) (hlow : I ≤ degreeIdeal k r (n + 1)) :
    ∃ M : {A : AlgebraModel k // HasRadicalBounds k A.Carrier r (n + 2)},
      Nonempty (M.val.Carrier ≃ₐ[k] WordAlg k r ⧸ I) := by
  classical
  let B := WordAlg k r ⧸ I
  haveI : Finite B := (quotient_size hhigh).1
  letI : Fintype B := Fintype.ofFinite B
  let E : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  let M : AlgebraModel k := ⟨Fintype.card B, E.ring, E.algebra k⟩
  let e : M.Carrier ≃ₐ[k] B := E.algEquiv k
  obtain ⟨hlocal, hrad, hnil⟩ := band_radical hhigh hlow
  letI : IsLocalRing B := hlocal
  letI : Nontrivial M.Carrier := e.toEquiv.nontrivial
  have hM : IsLocalRing M.Carrier := by
    refine ⟨fun {a b} hab => ?_⟩
    have h : e a + e b = 1 := by rw [← map_add, hab, map_one]
    have hu := IsLocalRing.isUnit_or_isUnit_of_add_one h
    have hu' : IsUnit (e.symm (e a)) ∨ IsUnit (e.symm (e b)) :=
      hu.imp (e.symm.toRingHom.isUnit_map) (e.symm.toRingHom.isUnit_map)
    simpa only [e.symm_apply_apply] using hu'
  have hradE : (rad B).map e.symm.toRingHom = rad M.Carrier := by
    simpa only [rad, Ideal.map_bot] using
      (Ideal.map_jacobson_of_bijective (I := (⊥ : Ideal B)) (f := e.symm.toRingHom) e.symm.bijective)
  let F := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k I)
  have hF : Function.Surjective F :=
    e.symm.surjective.comp (Ideal.Quotient.mkₐ_surjective k I)
  have hradF : (degreeIdeal k r 1).map F.toRingHom = rad M.Carrier := by
    change (degreeIdeal k r 1).map (e.symm.toRingHom.comp (Ideal.Quotient.mk I)) = _
    rw [← Ideal.map_map, ← hrad, hradE]
  have hker : RingHom.ker F.toRingHom ≤ degreeIdeal k r 2 := by
    intro z hz
    change e.symm ((Ideal.Quotient.mk I) z) = 0 at hz
    have hz' : (Ideal.Quotient.mk I) z = 0 :=
      e.symm.injective (by simpa only [map_zero] using hz)
    exact degreeSpan_anti k r (by omega : 2 ≤ n + 1)
      (hlow (Ideal.Quotient.eq_zero_iff_mem.mp hz'))
  have hnilM : rad M.Carrier ^ (n + 2) = ⊥ := by
    rw [← hradE, ← map_ideal_pow e.symm.toRingHom e.symm.surjective, hnil, Ideal.map_bot]
  exact ⟨⟨M, hM, hnilM, presentation_finrank F hF hradF hker⟩, ⟨e⟩⟩

end LowerFamily

private theorem geom_le (r : ℕ) (hr : 2 ≤ r) (m : ℕ) :
    (∑ i ∈ Finset.range (m + 1), r ^ i) ≤ 2 * r ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hh := Nat.mul_le_mul_left (r ^ m) hr
    nlinarith only [hh, ih]

private theorem all_count_lower (k : Type) [Field k] [Finite k] (r n : ℕ)
    (hr : 2 ≤ r) (hn : 1 ≤ n) [Finite (U k r (n + 2))] :
    Nat.card k ^ (r ^ n * r ^ n) ≤
      Nat.card (U k r (n + 2)) * Nat.card k ^ (2 * r * r * r ^ n) := by
  classical
  let i : Fin r := ⟨0, by omega⟩
  let j : Fin r := ⟨1, by omega⟩
  have hij : i ≠ j := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let Params := Block r n → Block r n → k
  let I (f : Params) := graphIdeal i j f
  let B (f : Params) := WordAlg k r ⧸ I f
  let Models := {A : AlgebraModel k // HasRadicalBounds k A.Carrier r (n + 2)}
  have hhigh (f : Params) : degreeIdeal k r (n + 2) ≤ I f := graphSpace_high i j f
  have hlow (f : Params) : I f ≤ degreeIdeal k r (n + 1) :=
    show graphSpace i j f ≤ degreeSpan k r (n + 1) from inf_le_left
  have hmodels (f : Params) : ∃ M : Models, Nonempty (M.val.Carrier ≃ₐ[k] B f) :=
    band_exists_model hn (hhigh f) (hlow f)
  choose model he using hmodels
  let e (f : Params) : (model f).val.Carrier ≃ₐ[k] B f := (he f).some
  let R : Setoid Models := {
    r := fun A B => Nonempty (A.val.Carrier ≃ₐ[k] B.val.Carrier)
    iseqv := ⟨fun A => ⟨AlgEquiv.refl⟩, fun ⟨a⟩ => ⟨a.symm⟩,
      fun ⟨a⟩ ⟨b⟩ => ⟨a.trans b⟩⟩ }
  let cls : Params → U k r (n + 2) := fun f => Quotient.mk R (model f)
  let Fiber (a : U k r (n + 2)) := {f : Params // cls f = a}
  let q := Nat.card k
  have hq : 0 < q := Nat.card_pos
  let D := 2 * r * r * r ^ n
  have hfiber (a : U k r (n + 2)) : Nat.card (Fiber a) ≤ q ^ D := by
    by_cases h : Nonempty (Fiber a)
    · obtain ⟨base⟩ := h
      obtain ⟨hfinite, hsize⟩ := quotient_size (hhigh base.val)
      letI : Finite (B base.val) := hfinite
      have sameClass (f : Fiber a) :
          Nonempty ((model f.val).val.Carrier ≃ₐ[k] (model base.val).val.Carrier) :=
        @Quotient.exact _ R _ _ (f.property.trans base.property.symm)
      let iso (f : Fiber a) : B f.val ≃ₐ[k] B base.val :=
        (e f.val).symm.trans ((sameClass f).some.trans (e base.val))
      let F (f : Fiber a) : WordAlg k r →ₐ[k] B base.val :=
        (iso f).toAlgHom.comp (Ideal.Quotient.mkₐ k (I f.val))
      let gen (f : Fiber a) (i : Fin r) := F f (monomial k (FreeMonoid.of i))
      have hzero (f : Fiber a) (z : WordAlg k r) : F f z = 0 ↔ z ∈ I f.val := by
        change iso f (Ideal.Quotient.mk (I f.val) z) = 0 ↔ _
        rw [← map_zero (iso f), (iso f).injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
      have hgen : Function.Injective gen := by
        intro f g hfg
        apply Subtype.ext
        apply graphIdeal_injective i j hij
        have hF : F f = F g := wordAlg_hom_ext (congrFun hfg)
        ext z
        rw [← hzero f z, ← hzero g z, hF]
      calc
        Nat.card (Fiber a) ≤ Nat.card (Fin r → B base.val) :=
          Nat.card_le_card_of_injective gen hgen
        _ ≤ q ^ ((∑ t ∈ Finset.range (n + 2), r ^ t) * r) := by
          rw [Nat.card_fun, Nat.card_fin, pow_mul]
          exact Nat.pow_le_pow_left hsize _
        _ ≤ q ^ D := by
          apply Nat.pow_le_pow_right hq
          have hgeom := Nat.mul_le_mul_right r (geom_le r hr (n + 1))
          rw [pow_succ] at hgeom
          simpa only [D, mul_assoc, mul_left_comm, mul_comm] using hgeom
    · letI : IsEmpty (Fiber a) := not_nonempty_iff.mp h
      simp
  letI : Fintype (U k r (n + 2)) := Fintype.ofFinite _
  have hsum : Nat.card Params ≤ Nat.card (U k r (n + 2)) * q ^ D := calc
    _ = Nat.card (Σ a, Fiber a) := Nat.card_congr (Equiv.sigmaFiberEquiv cls).symm
    _ = ∑ a, Nat.card (Fiber a) := Nat.card_sigma
    _ ≤ ∑ _a : U k r (n + 2), q ^ D := Finset.sum_le_sum fun a _ => hfiber a
    _ = _ := by simp [Nat.card_eq_fintype_card]
  simpa only [Params, Block, Nat.card_fun, Nat.card_fin, ← pow_mul, q, D] using hsum

private theorem succ_le_pow (r : ℕ) (hr : 2 ≤ r) (n : ℕ) : n + 1 ≤ r ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (r ^ n) hr
    nlinarith only [h, ih]

private theorem ratio_tendsto (k : Type) [Field k] [Finite k] (r : ℕ) (hr : 2 ≤ r) :
    Filter.Tendsto
      (fun n : ℕ => (Nat.card (W k r (n + 2)) : ℝ) / (Nat.card (U k r (n + 2)) : ℝ))
      Filter.atTop (nhds 0) := by
  let q := Nat.card k
  have hq : 2 ≤ q := by
    have hi : Function.Injective (fun b : Bool => if b then (1 : k) else 0) := by
      intro a b hab
      cases a <;> cases b <;> simp_all
    simpa [q] using Nat.card_le_card_of_injective _ hi
  have hqp : 0 < q := by omega
  have hqr : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqpr : (0 : ℝ) < q := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => ((q : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((inv_lt_one₀ hqpr).2 hqr)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun n => by positivity) ?_
  let C := (3 * r * r + 1) * (3 * r) + 2 * r * r
  filter_upwards [Filter.eventually_ge_atTop (C + 1)] with n hn
  by_cases hu : Nat.card (U k r (n + 2)) = 0
  · simp [hu, le_of_lt hqpr]
  letI : Finite (U k r (n + 2)) := Nat.finite_of_card_ne_zero hu
  let p := r ^ n
  let E := (3 * r * r + 1) * (r + ∑ i ∈ Finset.range (n + 2), r ^ i)
  let D := 2 * r * r * p
  have hnp : n + 1 ≤ p := succ_le_pow r hr n
  have hp : 1 ≤ p := by omega
  have hs := geom_le r hr (n + 1)
  rw [pow_succ] at hs
  change (∑ i ∈ Finset.range (n + 2), r ^ i) ≤ 2 * (p * r) at hs
  have hsmall : r + (∑ i ∈ Finset.range (n + 2), r ^ i) ≤ 3 * r * p := by
    have h := Nat.mul_le_mul_left r hp
    nlinarith only [h, hs]
  have hE : E ≤ (3 * r * r + 1) * (3 * r) * p := by
    simpa only [E, mul_assoc] using Nat.mul_le_mul_left (3 * r * r + 1) hsmall
  have hC := Nat.mul_le_mul_right p (show C + 1 ≤ p by omega)
  have hexp : n + E + D ≤ p * p := by
    dsimp only [C] at hC
    change n + E + 2 * r * r * p ≤ p * p
    nlinarith only [hC, hE, hnp]
  have hupper : Nat.card (W k r (n + 2)) ≤ q ^ E :=
    frobenius_count k r (n + 2) (by omega) (by omega)
  have hlower : q ^ (p * p) ≤ Nat.card (U k r (n + 2)) * q ^ D :=
    all_count_lower k r n hr (by omega)
  have hmul : (q ^ n * Nat.card (W k r (n + 2))) * q ^ D ≤
      Nat.card (U k r (n + 2)) * q ^ D := calc
    _ ≤ (q ^ n * q ^ E) * q ^ D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hupper)
    _ = q ^ (n + E + D) := by rw [pow_add, pow_add]
    _ ≤ q ^ (p * p) := Nat.pow_le_pow_right hqp hexp
    _ ≤ _ := hlower
  have hnum : q ^ n * Nat.card (W k r (n + 2)) ≤ Nat.card (U k r (n + 2)) :=
    Nat.le_of_mul_le_mul_right hmul (pow_pos hqp _)
  have hreal : (q : ℝ) ^ n * (Nat.card (W k r (n + 2)) : ℝ) ≤
      (Nat.card (U k r (n + 2)) : ℝ) := by exact_mod_cast hnum
  have hur : (0 : ℝ) < Nat.card (U k r (n + 2)) := by
    exact_mod_cast Nat.pos_of_ne_zero hu
  rw [inv_pow]
  apply (div_le_iff₀ hur).2
  rw [← div_eq_inv_mul]
  apply (le_div_iff₀ (pow_pos hqpr n)).2
  simpa only [mul_comm] using hreal

end OMA.Mo304070

theorem OMA.solution : type_of% @OMA.S_mo_304070.main := by
  exact OMA.Mo304070.ratio_tendsto
