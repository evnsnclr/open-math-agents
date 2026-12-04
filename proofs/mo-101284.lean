import OMAStatements.S_mo_101284

/- Crux (Brieussel and Gournay, Lemma 3.2 and Proposition 3.4).
For every natural n ≥ 2, every natural C with 0 < C ≤ n, and every
pair of lamplighter configurations x and y, suppose y is obtained from x
by moving one step in either direction and optionally switching the lamps
at departure and arrival. Suppose x has strictly positive cursor, no lit
negative lamp, and either its cursor or a lit lamp is at a coordinate ≥ n.
If y lies in the closed word ball of radius n - 1 + C about the identity
and outside the closed word ball of radius n - 1, then y has strictly
positive cursor, no lit negative lamp, and either its cursor or a lit
lamp is at a coordinate ≥ n, and the lamp at zero is the same in x and y.
-/

noncomputable section

namespace Lamplighter101284

open OMA.S_mo_101284

universe u

private abbrev Lamps := ℤ →₀ ZMod 2

-- The witness is available in the universe of the quantified group.
private structure State : Type u where
  pos : ℤ
  lamps : Lamps

private theorem state_ext {x y : State.{u}} (hp : x.pos = y.pos)
    (hf : ∀ i, x.lamps i = y.lamps i) : x = y := by
  have h := Finsupp.ext hf
  cases x
  cases y
  congr

private def shift (p : ℤ) (f : Lamps) : Lamps :=
  Finsupp.domCongr (Equiv.addRight p) f

private theorem shift_apply (p : ℤ) (f : Lamps) (i : ℤ) :
    shift p f i = f (i - p) := by
  simp [shift, sub_eq_add_neg]

-- Multiply in the opposite order so that a left Cayley edge acts by
-- switching at the current cursor, walking, and switching at arrival.
private def comp (s x : State.{u}) : State.{u} :=
  ⟨x.pos + s.pos, x.lamps + shift x.pos s.lamps⟩

private def rev (x : State.{u}) : State.{u} :=
  ⟨-x.pos, -shift (-x.pos) x.lamps⟩

private instance : Group State.{u} where
  mul := comp
  one := ⟨0, 0⟩
  inv := rev
  mul_assoc a b c := by
    apply state_ext
    · change c.pos + (b.pos + a.pos) = c.pos + b.pos + a.pos
      omega
    · intro i
      change (c.lamps + shift c.pos (b.lamps + shift b.pos a.lamps)) i =
        ((c.lamps + shift c.pos b.lamps) + shift (c.pos + b.pos) a.lamps) i
      simp only [Finsupp.add_apply, shift_apply]
      rw [show i - c.pos - b.pos = i - (c.pos + b.pos) by omega, add_assoc]
  one_mul a := by
    apply state_ext
    · change a.pos + 0 = a.pos
      simp
    · intro i
      change (a.lamps + shift a.pos 0) i = _
      simp [shift_apply]
  mul_one a := by
    apply state_ext
    · change 0 + a.pos = a.pos
      simp
    · intro i
      change ((0 : Lamps) + shift 0 a.lamps) i = _
      simp [shift_apply]
  inv_mul_cancel a := by
    apply state_ext
    · change a.pos + -a.pos = 0
      simp
    · intro i
      change (a.lamps + shift a.pos (-shift (-a.pos) a.lamps)) i = 0
      simp only [Finsupp.add_apply, Finsupp.neg_apply, shift_apply]
      rw [show i - a.pos - -a.pos = i by omega, add_neg_cancel]

private def move (x : State.{u}) (d : ℤ) (a b : ZMod 2) : State.{u} :=
  ⟨x.pos + d, x.lamps + Finsupp.single x.pos a + Finsupp.single (x.pos + d) b⟩

private theorem move_pos (x : State.{u}) (d : ℤ) (a b : ZMod 2) :
    (move x d a b).pos = x.pos + d := rfl

private theorem move_lamps (x : State.{u}) (d : ℤ) (a b : ZMod 2) :
    (move x d a b).lamps =
      x.lamps + Finsupp.single x.pos a + Finsupp.single (x.pos + d) b := rfl

private theorem move_preserves (x : State.{u}) (d i : ℤ) (a b : ZMod 2)
    (h₀ : i ≠ x.pos) (h₁ : i ≠ (move x d a b).pos) :
    (move x d a b).lamps i = x.lamps i := by
  rw [move_pos] at h₁
  simp [move_lamps, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁]

private def generator (d : ℤ) (a b : ZMod 2) : State.{u} :=
  ⟨d, Finsupp.single 0 a + Finsupp.single d b⟩

private theorem generator_mul (x : State.{u}) (d : ℤ) (a b : ZMod 2) :
    generator d a b * x = move x d a b := by
  apply state_ext
  · rfl
  intro i
  change (x.lamps + shift x.pos (Finsupp.single 0 a + Finsupp.single d b)) i = _
  have h₀ : 0 = i - x.pos ↔ x.pos = i := by omega
  have hd : d = i - x.pos ↔ x.pos + d = i := by omega
  simp only [Finsupp.add_apply, shift_apply, Finsupp.single_apply, h₀, hd, move_lamps, add_assoc]

private theorem generator_as_move (d : ℤ) (a b : ZMod 2) :
    generator.{u} d a b = move 1 d a b := by rw [← generator_mul, mul_one]

private theorem reverse_move (x : State.{u}) (d : ℤ) (a b : ZMod 2) :
    move (move x d a b) (-d) (-b) (-a) = x := by
  apply state_ext
  · simp only [move_pos]
    omega
  · intro i
    simp only [move_lamps, move_pos, Finsupp.add_apply]
    rw [show x.pos + d + -d = x.pos by omega, Finsupp.single_neg, Finsupp.single_neg]
    simp only [Finsupp.neg_apply]
    abel

private theorem generator_inv (d : ℤ) (a b : ZMod 2) :
    (generator.{u} d a b)⁻¹ = generator (-d) (-b) (-a) := by
  have h : generator.{u} (-d) (-b) (-a) * generator d a b = 1 := by
    rw [generator_mul, generator_as_move d a b]
    exact reverse_move 1 d a b
  calc
    (generator d a b)⁻¹ = (generator (-d) (-b) (-a) * generator d a b) *
        (generator d a b)⁻¹ := by rw [h, one_mul]
    _ = _ := by simp [mul_assoc]

private def generators : Finset State.{u} := by
  classical
  exact Finset.univ.image fun t : Bool × ZMod 2 × ZMod 2 =>
    generator (if t.1 then 1 else -1) t.2.1 t.2.2

private theorem mem_generators (s : State.{u}) :
    s ∈ generators ↔ ∃ d : ℤ, (d = 1 ∨ d = -1) ∧
      ∃ a b : ZMod 2, s = generator d a b := by
  classical
  simp only [generators, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨t, a, b⟩, rfl⟩
    cases t
    · exact ⟨-1, Or.inr rfl, a, b, rfl⟩
    · exact ⟨1, Or.inl rfl, a, b, rfl⟩
  · rintro ⟨d, rfl | rfl, a, b, rfl⟩
    · exact ⟨(true, a, b), rfl⟩
    · exact ⟨(false, a, b), rfl⟩

private theorem letter_mem {s : State.{u}} (h : isLetter generators s) :
    s ∈ generators := by
  rcases h with h | h
  · exact h
  obtain ⟨d, hd, a, b, he⟩ := (mem_generators s⁻¹).mp h
  have hs : s = generator (-d) (-b) (-a) := by
    rw [← generator_inv, ← he, inv_inv]
  exact (mem_generators s).mpr ⟨-d, by rcases hd with rfl | rfl <;> simp, -b, -a, hs⟩

private def Adj (x y : State.{u}) : Prop :=
  ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∃ a b : ZMod 2, y = move x d a b

private theorem adj_iff (x y : State.{u}) :
    Adj x y ↔ isLetter generators (y * x⁻¹) := by
  constructor
  · rintro ⟨d, hd, a, b, rfl⟩
    rw [← generator_mul, mul_assoc, mul_inv_cancel, mul_one]
    exact Or.inl ((mem_generators _).mpr ⟨d, hd, a, b, rfl⟩)
  · intro h
    obtain ⟨d, hd, a, b, he⟩ := (mem_generators _).mp (letter_mem h)
    refine ⟨d, hd, a, b, ?_⟩
    rw [← generator_mul, ← he, mul_assoc, inv_mul_cancel, mul_one]

private theorem adj_symm {x y : State.{u}} (h : Adj x y) : Adj y x := by
  obtain ⟨d, hd, a, b, rfl⟩ := h
  exact ⟨-d, by rcases hd with rfl | rfl <;> simp, -b, -a, (reverse_move x d a b).symm⟩

private theorem ball_iff (x : State.{u}) (R : ℕ) :
    x ∈ wordBall generators 1 R ↔ ∃ w : List State.{u}, w.length ≤ R ∧
      (∀ s ∈ w, isLetter generators s) ∧ w.prod = x := by
  simp [wordBall]

private theorem adj_ball {x y : State.{u}} {R : ℕ}
    (h : Adj x y) (hx : x ∈ wordBall generators 1 R) :
    y ∈ wordBall generators 1 (R + 1) := by
  obtain ⟨w, hw, hl, he⟩ := (ball_iff x R).mp hx
  refine (ball_iff y (R + 1)).mpr ⟨(y * x⁻¹) :: w, ?_, ?_, ?_⟩
  · simp [List.length_cons, hw]
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact (adj_iff x y).mp h
    · exact hl s hs
  · simp [he, mul_assoc]

-- A word reaching a lit lamp has to walk from zero via that lamp to
-- the final cursor. Only this lower bound on word length is needed.
private def Bounds (x : State.{u}) (R : ℕ) : Prop :=
  |x.pos| ≤ (R : ℤ) ∧ ∀ i : ℤ, x.lamps i ≠ 0 → |i| + |i - x.pos| ≤ (R : ℤ)

private theorem move_bounds {x : State.{u}} {d : ℤ} {a b : ZMod 2} {R : ℕ}
    (hd : d = 1 ∨ d = -1) (hx : Bounds x R) :
    Bounds (move x d a b) (R + 1) := by
  have habs : |d| = 1 := by rcases hd with rfl | rfl <;> decide
  have hp : |x.pos + d| ≤ (R : ℤ) + 1 := by
    have ht := abs_add_le x.pos d
    rw [habs] at ht
    have h := hx.1
    omega
  constructor
  · simpa only [move_pos, Nat.cast_add, Nat.cast_one] using hp
  · intro i hi
    change |i| + |i - (x.pos + d)| ≤ ((R + 1 : ℕ) : ℤ)
    by_cases h₀ : i = x.pos
    · rw [h₀, show x.pos - (x.pos + d) = -d by omega, abs_neg, habs]
      have h := hx.1
      omega
    by_cases h₁ : i = x.pos + d
    · rw [h₁, sub_self, abs_zero, add_zero]
      exact_mod_cast hp
    have hold := hx.2 i (by rwa [move_preserves x d i a b h₀ h₁] at hi)
    have ht := abs_add_le (i - x.pos) (-d)
    rw [abs_neg, habs, show i - x.pos + -d = i - (x.pos + d) by omega] at ht
    omega

private theorem word_bounds (w : List State.{u}) (hw : ∀ s ∈ w, isLetter generators s) :
    Bounds w.prod w.length := by
  induction w with
  | nil =>
    constructor
    · change |(0 : ℤ)| ≤ 0
      simp
    · intro i hi
      exact (hi rfl).elim
  | cons s w ih =>
    have htail := ih (fun t ht => hw t (List.mem_cons_of_mem _ ht))
    obtain ⟨d, hd, a, b, rfl⟩ := (mem_generators s).mp (letter_mem (hw s (by simp)))
    simpa only [List.prod_cons, List.length_cons, generator_mul] using move_bounds hd htail

private theorem ball_bounds {x : State.{u}} {R : ℕ} (h : x ∈ wordBall generators 1 R) :
    Bounds x R := by
  obtain ⟨w, hw, hl, rfl⟩ := (ball_iff x R).mp h
  have h := word_bounds w hl
  have hr : (w.length : ℤ) ≤ (R : ℤ) := by exact_mod_cast hw
  exact ⟨h.1.trans hr, fun i hi => (h.2 i hi).trans hr⟩

private theorem monotone_ball (m : ℕ) (f : Lamps)
    (hf : ∀ i, f i ≠ 0 → 0 ≤ i ∧ i ≤ (m : ℤ) + 1) :
    (⟨(m : ℤ) + 1, f⟩ : State.{u}) ∈ wordBall generators 1 (m + 1) := by
  induction m generalizing f with
  | zero =>
    have eq : generator 1 (f 0) (f 1) = (⟨(0 : ℕ) + (1 : ℤ), f⟩ : State.{u}) := by
      apply state_ext
      · rfl
      intro i
      change (Finsupp.single 0 (f 0) + Finsupp.single 1 (f 1) : Lamps) i = f i
      by_cases h₀ : i = 0
      · subst i
        simp
      by_cases h₁ : i = 1
      · subst i
        simp
      simp [Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁]
      by_contra hn
      have hb := hf i (Ne.symm hn)
      omega
    apply adj_ball (x := 1) (R := 0)
    · exact ⟨1, Or.inl rfl, f 0, f 1, eq.symm.trans (generator_as_move 1 (f 0) (f 1))⟩
    · exact (ball_iff 1 0).mpr ⟨[], by simp⟩
  | succ m ih =>
    let j : ℤ := (m : ℤ) + 1 + 1
    let f' : Lamps := f.erase j
    have hsup : ∀ i, f' i ≠ 0 → 0 ≤ i ∧ i ≤ (m : ℤ) + 1 := by
      intro i hi
      have hne : j ≠ i := by rintro rfl; exact hi (by simp [f'])
      have hv : f i ≠ 0 := by simpa [f', Finsupp.erase_apply, Ne.symm hne] using hi
      have hb := hf i hv
      dsimp [j] at hne
      omega
    have he : move (⟨(m : ℤ) + 1, f'⟩ : State.{u}) 1 0 (f j) =
        ⟨(↑(m + 1) : ℤ) + 1, f⟩ := by
      apply state_ext
      · simp [move_pos]
      · intro i
        change (f' + Finsupp.single ((m : ℤ) + 1) (0 : ZMod 2) + Finsupp.single j (f j)) i = f i
        by_cases hi : j = i
        · subst i
          simp [f']
        · simp [f', Finsupp.erase_apply, Finsupp.single_apply, hi, Ne.symm hi]
    exact adj_ball ⟨1, Or.inl rfl, 0, f j, he.symm⟩ (ih f' hsup)

private def Positive (n : ℕ) (x : State.{u}) : Prop :=
  0 < x.pos ∧ (∀ i < 0, x.lamps i = 0) ∧
    ((n : ℤ) ≤ x.pos ∨ ∃ i : ℤ, (n : ℤ) ≤ i ∧ x.lamps i ≠ 0)

private theorem annulus_step {n C : ℕ} (hn : 2 ≤ n) (hC : C ≤ n)
    {x y : State.{u}} (hx : Positive n x) (hxy : Adj x y)
    (hout : y ∉ wordBall generators 1 (n - 1))
    (hin : y ∈ wordBall generators 1 (n - 1 + C)) :
    Positive n y ∧ y.lamps 0 = x.lamps 0 := by
  obtain ⟨d, hd, a, b, rfl⟩ := hxy
  let y := move x d a b
  change Positive n y ∧ y.lamps 0 = x.lamps 0
  have hstep : y.pos = x.pos + 1 ∨ y.pos = x.pos - 1 := by
    change x.pos + d = x.pos + 1 ∨ x.pos + d = x.pos - 1
    omega
  have hsame (i : ℤ) (h₀ : i ≠ x.pos) (h₁ : i ≠ y.pos) :
      y.lamps i = x.lamps i := move_preserves x d i a b h₀ h₁
  have hypos : 0 < y.pos := by
    by_contra! hp
    have hxp := hx.1
    rcases hx.2.2 with h | ⟨i, hi, hilit⟩
    · omega
    · have hneq : i ≠ x.pos := by omega
      have hneq' : i ≠ y.pos := by omega
      have h := (ball_bounds hin).2 i (by rwa [hsame i hneq hneq'])
      change |i| + |i - y.pos| ≤ ((n - 1 + C : ℕ) : ℤ) at h
      rw [abs_of_nonneg (by omega : 0 ≤ i),
        abs_of_nonneg (by omega : 0 ≤ i - y.pos)] at h
      omega
  have hneg (i : ℤ) (hi : i < 0) : y.lamps i = 0 :=
    (hsame i (by have := hx.1; omega) (by omega)).trans (hx.2.1 i hi)
  refine ⟨⟨hypos, hneg, ?_⟩, hsame 0 (ne_of_lt hx.1) (ne_of_lt hypos)⟩
  by_contra! h
  obtain ⟨hpos, hlamps⟩ := h
  have hxp : (n : ℤ) ≤ x.pos := by
    rcases hx.2.2 with h | ⟨i, hi, hilit⟩
    · exact h
    · by_contra! h
      exact hilit ((hsame i (by omega) (by omega)).symm.trans (hlamps i hi))
  have hy : y.pos = (n : ℤ) - 1 := by omega
  have he : (⟨((n - 2 : ℕ) : ℤ) + 1, y.lamps⟩ : State.{u}) = y :=
    state_ext (by change ((n - 2 : ℕ) : ℤ) + 1 = y.pos; omega) (fun _ => rfl)
  have hb := monotone_ball (n - 2) y.lamps (by
    intro i hi
    have hlo : 0 ≤ i := by by_contra! hh; exact hi (hneg i hh)
    have hhi : i < (n : ℤ) := by by_contra! hh; exact hi (hlamps i hh)
    omega)
  rw [he, show n - 2 + 1 = n - 1 by omega] at hb
  exact hout hb

private theorem join_refl {U : Set State.{u}} {x : State.{u}} (hx : x ∈ U) :
    joinedIn generators U x x :=
  ⟨hx, hx, .refl⟩

private theorem join_edge {U : Set State.{u}} {x y : State.{u}}
    (hx : x ∈ U) (hy : y ∈ U) (h : Adj x y) :
    joinedIn generators U x y :=
  ⟨hx, hy, .single ⟨hx, hy, (adj_iff x y).mp h⟩⟩

private theorem join_trans {U : Set State.{u}} {x y z : State.{u}}
    (h₁ : joinedIn generators U x y) (h₂ : joinedIn generators U y z) :
    joinedIn generators U x z :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

private theorem join_symm {U : Set State.{u}} {x y : State.{u}} (h : joinedIn generators U x y) :
    joinedIn generators U y x := by
  refine ⟨h.2.1, h.1, Relation.ReflTransGen.mono ?_ y x (h.2.2.swap y x)⟩
  intro a b e
  exact ⟨e.2.1, e.1, (adj_iff a b).mp (adj_symm ((adj_iff b a).mpr e.2.2))⟩

private theorem walk_nat {U : Set State.{u}} (z : ℤ) (k : ℕ) (f : Lamps)
    (hU : ∀ i, z ≤ i → i ≤ z + (k : ℤ) → (⟨i, f⟩ : State.{u}) ∈ U) :
    joinedIn generators U ⟨z, f⟩ ⟨z + (k : ℤ), f⟩ := by
  induction k with
  | zero =>
    simpa using join_refl (hU z (by omega) (by omega))
  | succ k ih =>
    have hprev := ih (fun i h₁ h₂ => hU i h₁ (by omega))
    have he : Adj (⟨z + (k : ℤ), f⟩ : State.{u}) ⟨z + (↑(k + 1) : ℤ), f⟩ := by
      refine ⟨1, Or.inl rfl, 0, 0, state_ext ?_ ?_⟩
      · change z + (↑(k + 1) : ℤ) = z + (k : ℤ) + 1
        omega
      · intro i
        simp [move_lamps]
    exact join_trans hprev (join_edge hprev.2.1 (hU _ (by omega) (by omega)) he)

private theorem walk {U : Set State.{u}} (z z' : ℤ) (f : Lamps)
    (hU : ∀ i, min z z' ≤ i → i ≤ max z z' → (⟨i, f⟩ : State.{u}) ∈ U) :
    joinedIn generators U ⟨z, f⟩ ⟨z', f⟩ := by
  wlog h : z ≤ z' generalizing z z'
  · apply join_symm
    exact this z' z (by simpa only [min_comm, max_comm] using hU) (le_of_not_ge h)
  have he : z + (Int.toNat (z' - z) : ℤ) = z' := by omega
  have hpath := walk_nat z (Int.toNat (z' - z)) f (by
    rw [he]
    simpa only [min_eq_left h, max_eq_right h] using hU)
  simpa only [he] using hpath

private theorem outside_pos {x : State.{u}} {R : ℕ} (h : (R : ℤ) < |x.pos|) :
    x ∈ (wordBall generators 1 R)ᶜ := by
  intro hx
  exact (not_le_of_gt h) (ball_bounds hx).1

private theorem outside_lamp {x : State.{u}} {R : ℕ} {i : ℤ}
    (hp : (R : ℤ) < |i|) (hi : x.lamps i ≠ 0) :
    x ∈ (wordBall generators 1 R)ᶜ := by
  intro hx
  have h := (ball_bounds hx).2 i hi
  have := abs_nonneg (i - x.pos)
  omega

private theorem outside_ray (n : ℕ) (hn : 1 ≤ n) (f : Lamps) :
    (⟨(n : ℤ), f⟩ : State.{u}) ∈ unboundedOutsideComponent generators 1 (n - 1) := by
  intro T
  let k := n + T + 1
  refine ⟨⟨(k : ℤ), f⟩, ?_, ?_⟩
  · change (⟨(k : ℤ), f⟩ : State.{u}) ∈ (wordBall generators 1 T)ᶜ
    apply outside_pos
    change (T : ℤ) < |(k : ℤ)|
    dsimp [k]
    rw [abs_of_nonneg (by omega)]
    omega
  · apply walk
    intro i hi _
    have h : (n : ℤ) ≤ (k : ℤ) := by dsimp [k]; omega
    rw [min_eq_left h] at hi
    apply outside_pos
    change ((n - 1 : ℕ) : ℤ) < |i|
    rw [abs_of_nonneg (by omega)]
    omega

private theorem annulus_invariant {n C : ℕ} (hn : 2 ≤ n) (hC : C ≤ n)
    {x y : State.{u}} (hx : Positive n x)
    (h : joinedIn generators
      (unboundedOutsideComponent generators 1 (n - 1) ∩
        wordBall generators 1 (n - 1 + C)) x y) :
    Positive n y ∧ y.lamps 0 = x.lamps 0 := by
  have hp := h.2.2
  clear h
  induction hp with
  | refl => exact ⟨hx, rfl⟩
  | @tail u v _ he ih =>
    have hv := he.2.1
    obtain ⟨_, _, hvout⟩ := hv.1 0
    obtain ⟨hpos, hlamp⟩ := annulus_step hn hC ih.1 ((adj_iff u v).mpr he.2.2)
      hvout.1 hv.2
    exact ⟨hpos, hlamp.trans ih.2⟩

private theorem not_connected : ¬ connectedSpheres generators.{u} := by
  rintro ⟨C, hC, hall⟩
  let n := C + 1
  have hn : 2 ≤ n := by omega
  let f : Lamps := Finsupp.single (n : ℤ) 1
  let g : Lamps := f + Finsupp.single 0 1
  let x : State.{u} := ⟨(n : ℤ), f⟩
  let y : State.{u} := ⟨(n : ℤ), g⟩
  have hfn (i : ℤ) (hi : i ≠ (n : ℤ)) : f i = 0 := by
    simp [f, Finsupp.single_apply, Ne.symm hi]
  have hf : ∀ i, f i ≠ 0 → 0 ≤ i ∧ i ≤ (n : ℤ) := by
    intro i hi
    have he : i = (n : ℤ) := by by_contra hh; exact hi (hfn i hh)
    omega
  have hg : ∀ i, g i ≠ 0 → 0 ≤ i ∧ i ≤ (n : ℤ) := by
    intro i hi
    by_cases he : i = 0
    · omega
    have he' : f i ≠ 0 := by
      simpa [g, Finsupp.single_apply, Ne.symm he] using hi
    exact hf i he'
  have hb (w : Lamps) (hw : ∀ i, w i ≠ 0 → 0 ≤ i ∧ i ≤ (n : ℤ)) :
      (⟨(n : ℤ), w⟩ : State.{u}) ∈ wordBall generators 1 (n - 1 + C) := by
    have he : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
    have hm := monotone_ball (n - 1) w (by simpa only [he] using hw)
    rw [he] at hm
    obtain ⟨l, hl, hs, ht⟩ := (ball_iff _ _).mp hm
    exact (ball_iff _ _).mpr ⟨l, by omega, hs, ht⟩
  have hx : Positive n x := by
    change 0 < (n : ℤ) ∧ (∀ i < 0, f i = 0) ∧
      ((n : ℤ) ≤ (n : ℤ) ∨ _)
    exact ⟨by omega, fun i hi => hfn i (by omega), Or.inl le_rfl⟩
  have hpath := hall 1 (n - 1) x ⟨outside_ray n (by omega) f, hb f hf⟩
    y ⟨outside_ray n (by omega) g, hb g hg⟩
  have he := (annulus_invariant hn (by omega : C ≤ n) hx hpath).2
  change g 0 = f 0 at he
  have hz : f 0 = 0 := hfn 0 (by omega)
  have hg0 : g 0 = 1 := by simp [g, hz]
  rw [hg0, hz] at he
  exact one_ne_zero he

private theorem join_add_single {U : Set State.{u}} (z i : ℤ) (f : Lamps) (a : ZMod 2)
    (hf : ∀ p, (⟨p, f⟩ : State.{u}) ∈ U)
    (hg : ∀ p, (⟨p, f + Finsupp.single i a⟩ : State.{u}) ∈ U) :
    joinedIn generators U ⟨z, f⟩ ⟨z, f + Finsupp.single i a⟩ := by
  have he₁ : Adj (⟨i, f⟩ : State.{u}) ⟨i + 1, f + Finsupp.single i a⟩ := by
    refine ⟨1, Or.inl rfl, a, 0, state_ext ?_ ?_⟩
    · rfl
    · intro t
      simp [move_lamps]
  have he₂ : Adj (⟨i + 1, f + Finsupp.single i a⟩ : State.{u})
      ⟨i, f + Finsupp.single i a⟩ := by
    refine ⟨-1, Or.inr rfl, 0, 0, state_ext ?_ ?_⟩
    · change i = i + 1 + -1
      omega
    · intro t
      simp [move_lamps]
  exact join_trans (walk z i f (fun p _ _ => hf p))
    (join_trans (join_edge (hf i) (hg (i + 1)) he₁)
      (join_trans (join_edge (hg (i + 1)) (hg i) he₂)
        (walk i z _ (fun p _ _ => hg p))))

-- With the lamps in P fixed, the other lamps can be changed one at a time.
private theorem join_fixed {U : Set State.{u}} (P : Set ℤ) (z z' : ℤ) (f g : Lamps)
    (he : ∀ i ∈ P, g i = f i)
    (hU : ∀ p v, (∀ i ∈ P, v i = f i) → (⟨p, v⟩ : State.{u}) ∈ U) :
    joinedIn generators U ⟨z, f⟩ ⟨z', g⟩ := by
  have hadd (v : Lamps) : (∀ i ∈ P, v i = 0) →
      joinedIn generators U ⟨z, f⟩ ⟨z, f + v⟩ := by
    refine Finsupp.induction v ?_ ?_
    · intro _
      simpa using join_refl (hU z f (fun _ _ => rfl))
    · intro i a v hi ha ih h
      have hvi : v i = 0 := Finsupp.notMem_support_iff.mp hi
      have hiP : i ∉ P := by
        intro hiP
        exact ha (by simpa [hvi] using h i hiP)
      have hv (j : ℤ) (hj : j ∈ P) : v j = 0 := by
        have hne : i ≠ j := by rintro rfl; exact hiP hj
        simpa [Finsupp.single_apply, hne] using h j hj
      have hsum : f + (Finsupp.single i a + v) = f + v + Finsupp.single i a := by
        abel
      rw [hsum]
      refine join_trans (ih hv) (join_add_single z i (f + v) a ?_ ?_)
      · intro p
        apply hU
        intro j hj
        simp [hv j hj]
      · intro p
        apply hU
        intro j hj
        have hne : i ≠ j := by rintro rfl; exact hiP hj
        simp [hv j hj, Finsupp.single_apply, hne]
  have hp := hadd (g - f) (fun i hi => by simp [he i hi])
  have hsum : f + (g - f) = g := by abel
  rw [hsum] at hp
  exact join_trans hp (walk z z' g (fun p _ _ => hU p g he))

private theorem all_reachable (x : State.{u}) : joinedIn generators Set.univ 1 x := by
  have hp := join_fixed (U := Set.univ) (∅ : Set ℤ) 0 x.pos 0 x.lamps
    (by simp) (by simp)
  exact hp

private theorem exists_ball (x : State.{u}) : ∃ R, x ∈ wordBall generators 1 R := by
  have hp := (all_reachable x).2.2
  induction hp with
  | refl => exact ⟨0, (ball_iff 1 0).mpr ⟨[], by simp⟩⟩
  | @tail u v _ he ih =>
    obtain ⟨R, hR⟩ := ih
    exact ⟨R + 1, adj_ball ((adj_iff u v).mpr he.2.2) hR⟩

private theorem generates : Subgroup.closure (↑generators : Set State.{u}) = ⊤ := by
  refine top_unique ?_
  intro x _
  obtain ⟨R, hR⟩ := exists_ball x
  obtain ⟨w, _, hw, rfl⟩ := (ball_iff x R).mp hR
  exact (Subgroup.closure (↑generators : Set State.{u})).list_prod_mem
    (fun g hg => Subgroup.subset_closure (letter_mem (hw g hg)))

private def box (R : ℕ) : Set State.{u} :=
  {x | |x.pos| ≤ (R : ℤ) ∧ ∀ i : ℤ, x.lamps i ≠ 0 → |i| ≤ (R : ℤ)}

private theorem finite_box (R : ℕ) : (box.{u} R).Finite := by
  let I := Finset.Icc (-(R : ℤ)) (R : ℤ)
  have hin (i : ℤ) (hi : |i| ≤ (R : ℤ)) : i ∈ I :=
    Finset.mem_Icc.mpr (abs_le.mp hi)
  let code (x : box.{u} R) : I × (I → ZMod 2) :=
    (⟨x.1.pos, hin _ x.2.1⟩, fun i => x.1.lamps i.1)
  have hcode : Function.Injective code := by
    intro x y h
    apply Subtype.ext
    apply state_ext
    · exact congrArg (fun p : I × (I → ZMod 2) => p.1.val) h
    · intro i
      by_cases hi : |i| ≤ (R : ℤ)
      · exact congrArg (fun p : I × (I → ZMod 2) => p.2 ⟨i, hin i hi⟩) h
      · have hz (w : box.{u} R) : w.1.lamps i = 0 := by
          by_contra hh
          exact hi (w.2.2 i hh)
        exact (hz x).trans (hz y).symm
  letI : Finite (box.{u} R) := Finite.of_injective code hcode
  exact Set.toFinite _

private theorem box_covered (R : ℕ) :
    ∃ T, R ≤ T ∧ box.{u} R ⊆ wordBall generators 1 T := by
  classical
  let rad (x : State.{u}) := Classical.choose (exists_ball x)
  let s := (finite_box.{u} R).toFinset
  refine ⟨max R (s.sup rad), le_max_left _ _, ?_⟩
  intro x hx
  have hrad := Classical.choose_spec (exists_ball x)
  have hxs : x ∈ s := (finite_box R).mem_toFinset.mpr hx
  have hle : rad x ≤ s.sup rad := Finset.le_sup hxs
  obtain ⟨w, hw, hl, he⟩ := (ball_iff x (rad x)).mp hrad
  exact (ball_iff x _).mpr ⟨w, hw.trans (hle.trans (le_max_right _ _)), hl, he⟩

private theorem join_with_lamp {R : ℕ} {p : ℤ} {x y : State.{u}}
    (hp : (R : ℤ) < |p|) (hx : x.lamps p ≠ 0) (hy : y.lamps p = x.lamps p) :
    joinedIn generators (wordBall generators 1 R)ᶜ x y := by
  refine join_fixed {p} x.pos y.pos x.lamps y.lamps ?_ ?_
  · intro i hi
    rw [Set.mem_singleton_iff.mp hi]
    exact hy
  · intro z f hf
    apply outside_lamp hp
    exact (hf p (Set.mem_singleton p)).symm ▸ hx

private def hub (R : ℕ) : State.{u} :=
  ⟨0, Finsupp.single ((R : ℤ) + 1) 1⟩

-- Keep the existing distant lamp lit while lighting the lamp at R + 1.
-- Then use the lamp at R + 1 to keep the rest of the path outside the ball.
private theorem join_hub_of_lamp {R : ℕ} {x : State.{u}} {p : ℤ}
    (hp : (R : ℤ) < |p|) (hx : x.lamps p ≠ 0) :
    joinedIn generators (wordBall generators 1 R)ᶜ x (hub R) := by
  let q : ℤ := (R : ℤ) + 1
  have hq : (R : ℤ) < |q| := by
    have hq0 : 0 ≤ q := by dsimp [q]; omega
    rw [abs_of_nonneg hq0]
    dsimp [q]
    omega
  have hhub : (hub.{u} R).lamps q = 1 := Finsupp.single_eq_same
  by_cases he : p = q
  · subst p
    have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact join_with_lamp hp hx (hhub.trans (h01 _ hx).symm)
  · let f : Lamps := x.lamps + Finsupp.single q (1 - x.lamps q)
    let y : State.{u} := ⟨0, f⟩
    have hpy : y.lamps p = x.lamps p := by
      change (x.lamps + Finsupp.single q (1 - x.lamps q)) p = x.lamps p
      simp [Finsupp.single_apply, Ne.symm he]
    have hqy : y.lamps q = 1 := by
      change (x.lamps + Finsupp.single q (1 - x.lamps q)) q = 1
      simp only [Finsupp.add_apply, Finsupp.single_eq_same]
      abel
    exact join_trans (join_with_lamp hp hx hpy)
      (join_with_lamp hq (hqy.symm ▸ one_ne_zero) (hhub.trans hqy.symm))

private theorem join_hub {R : ℕ} {x : State.{u}} (hx : x ∉ box R) :
    joinedIn generators (wordBall generators 1 R)ᶜ x (hub R) := by
  by_cases ha : ∃ i : ℤ, (R : ℤ) < |i| ∧ x.lamps i ≠ 0
  · obtain ⟨p, hp, hlit⟩ := ha
    exact join_hub_of_lamp hp hlit
  have hpos : (R : ℤ) < |x.pos| := by
    by_contra! h
    apply hx
    refine ⟨h, ?_⟩
    intro i hi
    by_contra! hb
    exact ha ⟨i, hb, hi⟩
  have hz : x.lamps x.pos = 0 := by
    by_contra hn
    exact ha ⟨x.pos, hpos, hn⟩
  let y := move x 1 1 0
  have hy : y.lamps x.pos ≠ 0 := by
    change (move x 1 1 0).lamps x.pos ≠ 0
    simp [move_lamps, hz]
  exact join_trans (join_edge (outside_pos hpos) (outside_lamp hpos hy)
    ⟨1, Or.inl rfl, 1, 0, rfl⟩) (join_hub_of_lamp hpos hy)

private theorem one_ended : oneEnded generators.{u} := by
  constructor
  · exact Infinite.of_injective (fun z : ℤ => (⟨z, 0⟩ : State.{u}))
      (fun _ _ h => congrArg State.pos h)
  · intro R
    obtain ⟨T, hRT, hcover⟩ := box_covered R
    refine ⟨T, hRT, ?_⟩
    intro x y hx hy
    exact join_trans (join_hub (fun h => hx (hcover h)))
      (join_symm (join_hub (fun h => hy (hcover h))))

end Lamplighter101284

open Lamplighter101284 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101284.main) := by
  intro h
  exact not_connected (h _ generators generates one_ended)
