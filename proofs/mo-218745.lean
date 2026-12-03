import OMAStatements.S_mo_218745

/-
Crux. For every k : ℕ there exists m : ℕ with 0 < m such that for every b : ℤ,
the cardinality of {a : ZMod m | IsSquare (-16 * (4 * a^3 + 27 * (b : ZMod m)^2))}
is at most (m : ℝ) * (2 / 3 : ℝ)^k.
Each additional prime congruent to 2 modulo 3 multiplies the bound by 2/3.

The MathOverflow discussion detects thinness through the squareness of j - 1728.
For B ≠ 0 this is the same obstruction because (j - 1728) * Δ = (864 * B)^2.
The congruence counts impose the obstruction directly on Δ in the coefficient box.
https://mathoverflow.net/questions/218745#comment539113_218745
-/

namespace OMA.MO218745

open Filter
open scoped Topology

private def delta {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

private theorem discriminant_eq (c : ℤ × ℤ) :
    S_mo_218745.discriminant c = delta c.1 c.2 := by
  simp [S_mo_218745.discriminant, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, delta]
  ring

private theorem map_delta {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : R) : f (delta a b) = delta (f a) (f b) := by
  simp only [delta, map_neg, map_mul, map_add, map_pow, map_ofNat]

private def residues (m : ℕ) (b : ℤ) : Set (ZMod m) :=
  {a | IsSquare (delta a (b : ZMod m))}

private theorem residue_of_square (a b : ℤ) (m : ℕ)
    (h : IsSquare (S_mo_218745.discriminant (a, b) : ℚ)) :
    (a : ZMod m) ∈ residues m b := by
  obtain ⟨r, hr⟩ := Rat.isSquare_intCast_iff.mp h
  change IsSquare (delta ((Int.castRingHom (ZMod m)) a) ((Int.castRingHom (ZMod m)) b))
  rw [← map_delta]
  refine ⟨(Int.castRingHom (ZMod m)) r, ?_⟩
  simpa only [discriminant_eq, map_mul] using congrArg (Int.castRingHom (ZMod m)) hr

private theorem cube_injective (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2) :
    Function.Injective (fun x : ZMod p => x ^ 3) := by
  have hexp : 3 * (2 * (p / 3) + 1) = (p - 1) * 2 + 1 := by omega
  have hinv (x : ZMod p) : (x ^ 3) ^ (2 * (p / 3) + 1) = x := by
    rw [← pow_mul, hexp]
    by_cases hx : x = 0
    · simp [hx]
    · rw [pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, one_mul]
  intro x y hxy
  change x ^ 3 = y ^ 3 at hxy
  exact (hinv x).symm.trans ((congrArg (fun z : ZMod p => z ^ (2 * (p / 3) + 1)) hxy).trans (hinv y))

private theorem square_residue_count (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    {a : ZMod p | IsSquare a}.ncard ≤ p / 2 + 1 := by
  classical
  have hpos : 0 < p / 2 := by omega
  let P : Polynomial (ZMod p) := Polynomial.X ^ (p / 2) - 1
  have hP : P ≠ 0 := by
    simpa [P] using
      (Polynomial.X_pow_sub_C_ne_zero (R := ZMod p) hpos (1 : ZMod p))
  let T : Finset (ZMod p) := insert 0 P.roots.toFinset
  have hs : {a : ZMod p | IsSquare a} ⊆ (T : Set (ZMod p)) := by
    intro x hx
    change IsSquare x at hx
    change x ∈ T
    by_cases hzero : x = 0
    · simp [T, hzero]
    · have heuler := (FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; omega) hzero).mp hx
      rw [ZMod.card] at heuler
      refine Finset.mem_insert_of_mem ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
      simp [Polynomial.IsRoot, P, heuler]
  calc
    _ ≤ T.card := by simpa using Set.ncard_le_ncard hs T.finite_toSet
    _ ≤ P.roots.toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ p / 2 + 1 := by
      have hroots := (Multiset.toFinset_card_le P.roots).trans (Polynomial.card_roots' P)
      have hdeg : P.natDegree ≤ p / 2 := by
        simpa [P] using
          (Polynomial.natDegree_sub_le (Polynomial.X ^ (p / 2) : Polynomial (ZMod p)) 1)
      exact Nat.add_le_add_right (hroots.trans hdeg) 1

private theorem prime_residues (p : ℕ) (hp : p.Prime) (hgt : 3 < p)
    (hmod : p % 3 = 2) (b : ℤ) :
    ((residues p b).ncard : ℝ) ≤ (p : ℝ) * (2 / 3 : ℝ) := by
  letI : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt (by omega : 2 < p)) (Nat.le_of_dvd (by decide) hd)
  have hc : (-16 : ZMod p) ≠ 0 := by
    rw [show (-16 : ZMod p) = -(2 ^ 4) by ring]
    exact neg_ne_zero.mpr (pow_ne_zero _ htwo)
  have h₄ : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 ^ 2 by ring]
    exact pow_ne_zero _ htwo
  have hinj : Function.Injective (fun a : ZMod p => delta a (b : ZMod p)) := by
    intro a a' ha
    apply cube_injective p hmod
    exact mul_left_cancel₀ h₄ (add_right_cancel (mul_left_cancel₀ hc ha))
  have hcard : (residues p b).ncard ≤ p / 2 + 1 :=
    (Set.ncard_le_ncard_of_injOn (t := {a : ZMod p | IsSquare a})
      (fun a => delta a (b : ZMod p)) (fun _ h => h) hinj.injOn).trans
      (square_residue_count p hgt)
  have hbound : 3 * (p / 2 + 1) ≤ 2 * p := by omega
  have h' : (3 : ℝ) * ((residues p b).ncard : ℝ) ≤ 2 * (p : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul_left 3 hcard).trans hbound
  linarith

private theorem residue_sieve (k : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ b : ℤ,
      ((residues m b).ncard : ℝ) ≤ (m : ℝ) * (2 / 3 : ℝ) ^ k := by
  induction k with
  | zero =>
    refine ⟨1, by decide, fun b => ?_⟩
    have h := Set.ncard_le_ncard (Set.subset_univ (residues 1 b))
    simpa [Nat.card_zmod] using h
  | succ k ih =>
    obtain ⟨m, hm, ih⟩ := ih
    obtain ⟨p, hpgt, hp, hpmod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq (q := 3) (a := 2) (max m 3) (by decide) (by decide)
    have hp₃ : 3 < p := lt_of_le_of_lt (le_max_right _ _) hpgt
    have hpm : m < p := lt_of_le_of_lt (le_max_left _ _) hpgt
    have hmod : p % 3 = 2 := by simpa [Nat.ModEq] using hpmod
    have hcop : m.Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hpm) (Nat.le_of_dvd hm h))).symm
    letI : NeZero m := ⟨hm.ne'⟩
    letI : Fact p.Prime := ⟨hp⟩
    let e := ZMod.chineseRemainder hcop
    refine ⟨m * p, Nat.mul_pos hm hp.pos, fun b => ?_⟩
    have hcard : (residues (m * p) b).ncard ≤ (residues m b).ncard * (residues p b).ncard := by
      rw [← Set.ncard_prod]
      refine Set.ncard_le_ncard_of_injOn e ?_ e.injective.injOn
      intro a ha
      obtain ⟨r, hr⟩ := ha
      change delta a (b : ZMod (m * p)) = r * r at hr
      have h := congrArg e.toRingHom hr
      rw [map_delta, map_intCast, map_mul] at h
      constructor
      · refine ⟨(e r).1, ?_⟩
        simpa [delta] using congrArg Prod.fst h
      · refine ⟨(e r).2, ?_⟩
        simpa [delta] using congrArg Prod.snd h
    calc
      _ ≤ ((residues m b).ncard : ℝ) * ((residues p b).ncard : ℝ) := by exact_mod_cast hcard
      _ ≤ ((m : ℝ) * (2 / 3 : ℝ) ^ k) * ((p : ℝ) * (2 / 3 : ℝ)) :=
        mul_le_mul (ih b) (prime_residues p hp hp₃ hmod b) (by positivity) (by positivity)
      _ = ((m * p : ℕ) : ℝ) * (2 / 3 : ℝ) ^ (k + 1) := by
        push_cast
        rw [pow_succ]
        ring

open scoped BigOperators

private noncomputable def window (x : ℕ) : Finset ℤ :=
  Finset.Icc (-(x : ℤ)) (x : ℤ)

private theorem window_card (x : ℕ) : (window x).card = 2 * x + 1 := by
  rw [window, Int.card_Icc]
  omega

private theorem mem_window {a : ℤ} {x : ℕ} : a ∈ window x ↔ a.natAbs ≤ x := by
  rw [window, Finset.mem_Icc]
  omega

private noncomputable def squareFiber (x : ℕ) (b : ℤ) : Finset ℤ := by
  classical
  exact (window x).filter (fun a => IsSquare (S_mo_218745.discriminant (a, b) : ℚ))

-- A quotient and a residue determine the first coefficient in each horizontal slice.
private theorem fiber_count (m x : ℕ) (hm : 0 < m) (b : ℤ) :
    (squareFiber x b).card ≤ (2 * x / m + 1) * (residues m b).ncard := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  let Q := Finset.Icc (0 : ℤ) ((↑(2 * x / m : ℕ)) : ℤ)
  let R := (residues m b).toFinset
  let f (a : ℤ) : ℤ × ZMod m := ((a + (x : ℤ)) / (m : ℤ), a)
  have hQ : Q.card = 2 * x / m + 1 := by
    change (Finset.Icc (0 : ℤ) (↑(2 * x / m : ℕ) : ℤ)).card = _
    rw [Int.card_Icc, sub_zero, ← Nat.cast_succ, Int.toNat_natCast]
  have hR : R.card = (residues m b).ncard := (Set.ncard_eq_toFinset_card' _).symm
  rw [← hQ, ← hR, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro a ha
    have ⟨hw, hs⟩ := Finset.mem_filter.mp ha
    have hwin := Finset.mem_Icc.mp (show a ∈ Finset.Icc (-(x : ℤ)) ↑x from hw)
    have h₀ : 0 ≤ a + (x : ℤ) := by omega
    have h₁ : a + (x : ℤ) ≤ (↑(2 * x : ℕ) : ℤ) := by omega
    apply Finset.mem_product.mpr
    constructor
    · change (a + (x : ℤ)) / (m : ℤ) ∈ Q
      change _ ∈ Finset.Icc (0 : ℤ) (↑(2 * x / m : ℕ) : ℤ)
      rw [Finset.mem_Icc, Int.natCast_ediv]
      exact ⟨Int.ediv_nonneg h₀ (by positivity), Int.ediv_le_ediv (by positivity) h₁⟩
    · exact Set.mem_toFinset.mpr (residue_of_square a b m hs)
  · intro a _ a' _ ha
    have hmod := (ZMod.intCast_eq_intCast_iff a a' m).mp (congrArg Prod.snd ha)
    have hrem : (a + (x : ℤ)) % (m : ℤ) = (a' + (x : ℤ)) % (m : ℤ) :=
      hmod.add_right _
    have hdiv : (a + (x : ℤ)) / (m : ℤ) = (a' + (x : ℤ)) / (m : ℤ) :=
      congrArg Prod.fst ha
    have h₁ := Int.emod_add_mul_ediv (a + (x : ℤ)) (m : ℤ)
    have h₂ := Int.emod_add_mul_ediv (a' + (x : ℤ)) (m : ℤ)
    rw [hrem, hdiv, h₂] at h₁
    omega

private noncomputable def squareBox (x y : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((window x).product (window y)).filter
    (fun c => IsSquare (S_mo_218745.discriminant c : ℚ))

private theorem squareBox_bound (m x y : ℕ) (hm : 0 < m) (hx : m ≤ x) (hy : 1 ≤ y)
    (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ b : ℤ, ((residues m b).ncard : ℝ) ≤ (m : ℝ) * r) :
    ((squareBox x y).card : ℝ) ≤ 9 * (x : ℝ) * (y : ℝ) * r := by
  classical
  have hsum : (squareBox x y).card = ∑ b ∈ window y, (squareFiber x b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (s := squareBox x y) (f := Prod.snd) (t := window y)
      (fun c hc => (Finset.mem_product.mp (Finset.mem_filter.mp hc).1).2)]
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.card_bij (fun c _ => c.1)
    · intro c hc
      obtain ⟨hc, hcb⟩ := Finset.mem_filter.mp hc
      have ⟨hw, hsquare⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hw).1, ?_⟩
      change c.2 = b at hcb
      change IsSquare (S_mo_218745.discriminant (c.1, b) : ℚ)
      rw [← hcb]
      exact hsquare
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Prod.ext hab (ha'.trans hb'.symm)
    · intro a ha
      have ⟨haw, has⟩ := Finset.mem_filter.mp ha
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨haw, hb⟩, has⟩, rfl⟩, rfl⟩
  have hquot : ((2 * x / m + 1 : ℕ) : ℝ) * (m : ℝ) ≤ 3 * (x : ℝ) := by
    have hd : ((2 * x / m : ℕ) : ℝ) * (m : ℝ) ≤ 2 * (x : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2 * x) m
    have hmx : (m : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    push_cast
    linarith
  have hf (b : ℤ) : ((squareFiber x b).card : ℝ) ≤ 3 * (x : ℝ) * r := calc
    _ ≤ ((2 * x / m + 1 : ℕ) : ℝ) * ((residues m b).ncard : ℝ) := by
      exact_mod_cast fiber_count m x hm b
    _ ≤ ((2 * x / m + 1 : ℕ) : ℝ) * ((m : ℝ) * r) :=
      mul_le_mul_of_nonneg_left (hs b) (by positivity)
    _ = (((2 * x / m + 1 : ℕ) : ℝ) * (m : ℝ)) * r := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hquot hr
  rw [hsum, Nat.cast_sum]
  calc
    _ ≤ ∑ b ∈ window y, (3 * (x : ℝ) * r) := Finset.sum_le_sum fun b _ => hf b
    _ = ((2 * y + 1 : ℕ) : ℝ) * (3 * (x : ℝ) * r) := by simp [window_card]
    _ ≤ (3 * (y : ℝ)) * (3 * (x : ℝ) * r) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hy' : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      push_cast
      linarith
    _ = _ := by ring

private noncomputable def goodA (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range x).filter (fun a => ∀ d : ℕ, 2 ≤ d → ¬ d ^ 4 ∣ a + 1)

-- A union bound over fourth powers leaves at least half of the positive first coefficients.
private theorem goodA_count (x : ℕ) : x ≤ 2 * (goodA x).card := by
  classical
  let P (a : ℕ) := ∀ d : ℕ, 2 ≤ d → ¬ d ^ 4 ∣ a + 1
  let bad := (Finset.range x).filter (fun a => ¬ P a)
  let multiples (i : ℕ) := (Finset.range x).filter (fun a => (i + 2) ^ 4 ∣ a + 1)
  have hb : bad ⊆ (Finset.range x).biUnion multiples := by
    intro a ha
    obtain ⟨ha, hn⟩ := Finset.mem_filter.mp ha
    simp only [P, not_forall, not_not] at hn
    obtain ⟨d, hd, hdiv⟩ := hn
    have hdx : d ≤ x := by
      have h₀ : d ^ 4 ≤ a + 1 := Nat.le_of_dvd (by omega) hdiv
      have h₁ : d ≤ d ^ 4 := by
        calc
          d = d ^ 1 := by simp
          _ ≤ d ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      exact h₁.trans (h₀.trans (by simpa using Finset.mem_range.mp ha))
    refine Finset.mem_biUnion.mpr ⟨d - 2, Finset.mem_range.mpr (by omega), ?_⟩
    exact Finset.mem_filter.mpr ⟨ha, by simpa [show d - 2 + 2 = d by omega] using hdiv⟩
  have hbd : bad.card ≤ ∑ i ∈ Finset.range x, x / (i + 2) ^ 4 := by
    calc
      _ ≤ ((Finset.range x).biUnion multiples).card := Finset.card_le_card hb
      _ ≤ ∑ i ∈ Finset.range x, (multiples i).card := Finset.card_biUnion_le
      _ = _ := by simp [multiples, Nat.card_multiples]
  have hterm (i : ℕ) : ((x / (i + 2) ^ 4 : ℕ) : ℝ) ≤
      (x : ℝ) / 2 * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := by
    have h₀ : ((x / (i + 2) ^ 4 : ℕ) : ℝ) * ((i : ℝ) + 2) ^ 4 ≤ (x : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self x ((i + 2) ^ 4)
    have h₁ : (2 : ℝ) * ((i : ℝ) + 1) * ((i : ℝ) + 2) ≤ ((i : ℝ) + 2) ^ 4 := by
      have hi : 0 ≤ (i : ℝ) := by positivity
      nlinarith [sq_nonneg (i : ℝ), pow_nonneg hi 3, pow_nonneg hi 4]
    have heq : (x : ℝ) / 2 * (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) =
        (x : ℝ) / (2 * ((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
      field_simp
      <;> ring
    rw [heq, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans h₀
  have htel (n : ℕ) :
      (∑ i ∈ Finset.range n, (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2))) =
        1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hbad : (bad.card : ℝ) ≤ (x : ℝ) / 2 := calc
    _ ≤ ∑ i ∈ Finset.range x, ((x / (i + 2) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hbd
    _ ≤ ∑ i ∈ Finset.range x, (x : ℝ) / 2 *
        (1 / ((i : ℝ) + 1) - 1 / ((i : ℝ) + 2)) := Finset.sum_le_sum fun i _ => hterm i
    _ = (x : ℝ) / 2 * (1 - 1 / ((x : ℝ) + 1)) := by rw [← Finset.mul_sum, htel]
    _ ≤ (x : ℝ) / 2 := by
      simpa using mul_le_mul_of_nonneg_left
        (sub_le_self (1 : ℝ) (by positivity : 0 ≤ 1 / ((x : ℝ) + 1)))
        (by positivity : 0 ≤ (x : ℝ) / 2)
  have hsum : (goodA x).card + bad.card = x := by
    simpa [goodA, bad, P] using (Finset.card_filter_add_card_filter_not (s := Finset.range x) P)
  have hle : (x : ℝ) ≤ 2 * ((goodA x).card : ℝ) := by
    have hsum' : ((goodA x).card : ℝ) + (bad.card : ℝ) = (x : ℝ) := by exact_mod_cast hsum
    linarith
  exact_mod_cast hle

open S_mo_218745 (curvesAtHeight discriminant)

private def aBound (H : ℕ) : ℕ := Nat.nthRoot 3 (H / 4)
private def bBound (H : ℕ) : ℕ := Nat.nthRoot 2 (H / 27)

private theorem height_iff (H : ℕ) (c : ℤ × ℤ) :
    max (4 * c.1.natAbs ^ 3) (27 * c.2.natAbs ^ 2) ≤ H ↔
      c.1 ∈ window (aBound H) ∧ c.2 ∈ window (bBound H) := by
  rw [max_le_iff, mem_window, mem_window, aBound, bBound,
    Nat.le_nthRoot_iff (by decide), Nat.le_nthRoot_iff (by decide),
    Nat.le_div_iff_mul_le (by decide), Nat.le_div_iff_mul_le (by decide)]
  simp only [Nat.mul_comm]

private noncomputable def curves (H : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact ((window (aBound H)).product (window (bBound H))).filter (· ∈ curvesAtHeight H)

private theorem mem_curves {c : ℤ × ℤ} {H : ℕ} : c ∈ curves H ↔ c ∈ curvesAtHeight H := by
  classical
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ((height_iff H c).mp h.2.2), h⟩

private theorem curves_card_lower (H : ℕ) :
    aBound H * bBound H ≤ 2 * (curves H).card := by
  classical
  let x := aBound H
  let y := bBound H
  have hprod : ((goodA x).product (window y)).card ≤ (curves H).card := by
    refine Finset.card_le_card_of_injOn (fun c : ℕ × ℤ => ((↑(c.1 + 1) : ℤ), c.2)) ?_ ?_
    · intro c hc
      obtain ⟨hc₁, hc₂⟩ := Finset.mem_product.mp hc
      have ⟨hcx, hfree⟩ := Finset.mem_filter.mp hc₁
      have hA : (0 : ℤ) < ↑(c.1 + 1 : ℕ) := by positivity
      have hgood : ∀ d : ℕ, 2 ≤ d → ¬ d ^ 4 ∣ c.1 + 1 := hfree
      apply mem_curves.mpr
      refine ⟨?_, ?_, (height_iff H _).mpr ⟨mem_window.mpr ?_, hc₂⟩⟩
      · rw [discriminant_eq, delta]
        change -16 * (4 * (↑(c.1 + 1 : ℕ) : ℤ) ^ 3 + 27 * c.2 ^ 2) ≠ 0
        have h : (0 : ℤ) < 4 * (↑(c.1 + 1 : ℕ) : ℤ) ^ 3 + 27 * c.2 ^ 2 :=
          add_pos_of_pos_of_nonneg (by positivity) (by positivity)
        exact mul_ne_zero (by decide) h.ne'
      · intro p hp hdiv
        apply hgood p hp.two_le
        have hd : (p : ℤ) ^ 4 ∣ (↑(c.1 + 1 : ℕ) : ℤ) := hdiv.1
        exact_mod_cast hd
      · change (↑(c.1 + 1 : ℕ) : ℤ).natAbs ≤ x
        simpa only [Int.natAbs_natCast] using (Nat.succ_le_of_lt (Finset.mem_range.mp hcx))
    · intro c _ c' _ h
      apply Prod.ext
      · have h' := congrArg Prod.fst h
        change (↑(c.1 + 1 : ℕ) : ℤ) = ↑(c'.1 + 1 : ℕ) at h'
        omega
      · exact congrArg (Prod.snd : ℤ × ℤ → ℤ) h
  have heq : ((goodA x).product (window y)).card = (goodA x).card * (window y).card :=
    Finset.card_product _ _
  rw [heq, window_card] at hprod
  calc
    x * y ≤ (2 * (goodA x).card) * y := Nat.mul_le_mul_right y (goodA_count x)
    _ = 2 * ((goodA x).card * y) := by ring
    _ ≤ 2 * ((goodA x).card * (2 * y + 1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ ≤ 2 * (curves H).card := Nat.mul_le_mul_left 2 hprod

private theorem eventual_bounds (m : ℕ) :
    ∀ᶠ H in atTop, m ≤ aBound H ∧ 1 ≤ bBound H := by
  refine eventually_atTop.mpr ⟨max (m ^ 3 * 4) 27, fun H hH => ?_⟩
  rw [aBound, bBound, Nat.le_nthRoot_iff (by decide), Nat.le_nthRoot_iff (by decide),
    Nat.le_div_iff_mul_le (by decide), Nat.le_div_iff_mul_le (by decide)]
  exact ⟨(le_max_left _ _).trans hH, by simpa using (le_max_right _ _).trans hH⟩

private noncomputable def sqCurves (H : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (curves H).filter (fun c => IsSquare (discriminant c : ℚ))

private noncomputable def nsCurves (H : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (curves H).filter (fun c => ¬ IsSquare (discriminant c : ℚ))

private theorem sq_curves_bound (H m : ℕ) (hm : 0 < m) (hx : m ≤ aBound H) (hy : 1 ≤ bBound H)
    (r : ℝ) (hr : 0 ≤ r)
    (hs : ∀ b : ℤ, ((residues m b).ncard : ℝ) ≤ (m : ℝ) * r) :
    ((sqCurves H).card : ℝ) ≤ 9 * (aBound H : ℝ) * (bBound H : ℝ) * r := by
  classical
  have hsub : sqCurves H ⊆ squareBox (aBound H) (bBound H) := by
    intro c hc
    have ⟨hcur, hsq⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ((height_iff H c).mp (mem_curves.mp hcur).2.2), hsq⟩
  have hcard : ((sqCurves H).card : ℝ) ≤ ((squareBox (aBound H) (bBound H)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (squareBox_bound m _ _ hm hx hy r hr hs)

private theorem card_partition (H : ℕ) :
    ((sqCurves H).card : ℝ) + ((nsCurves H).card : ℝ) = ((curves H).card : ℝ) := by
  classical
  have h : (sqCurves H).card + (nsCurves H).card = (curves H).card :=
    Finset.card_filter_add_card_filter_not (s := curves H) (fun c => IsSquare (discriminant c : ℚ))
  exact_mod_cast h

private theorem proportion :
    Tendsto (fun H : ℕ => ((nsCurves H).card : ℝ) / ((curves H).card : ℝ)) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hlim : Tendsto (fun k : ℕ => 18 * (2 / 3 : ℝ) ^ k) atTop (𝓝 (0 : ℝ)) := by
      simpa using Tendsto.const_mul (18 : ℝ)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 / 3 : ℝ)) (by norm_num))
    obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 (1 - a) (sub_pos.mpr ha)).exists
    obtain ⟨m, hm, hres⟩ := residue_sieve k
    filter_upwards [eventual_bounds m] with H hH
    obtain ⟨hx, hy⟩ := hH
    have hlower : (aBound H : ℝ) * (bBound H : ℝ) ≤ 2 * ((curves H).card : ℝ) := by
      exact_mod_cast curves_card_lower H
    have hpos : (0 : ℝ) < ((curves H).card : ℝ) := by
      have hxreal : (0 : ℝ) < (aBound H : ℝ) := by exact_mod_cast hm.trans_le hx
      have hyreal : (0 : ℝ) < (bBound H : ℝ) := by exact_mod_cast (show 0 < bBound H by omega)
      nlinarith [mul_pos hxreal hyreal]
    let r := (2 / 3 : ℝ) ^ k
    have hr : 0 ≤ r := by dsimp [r]; positivity
    have hsq := sq_curves_bound H m hm hx hy r hr hres
    have hsq' : ((sqCurves H).card : ℝ) ≤ (18 * r) * ((curves H).card : ℝ) := by
      calc
        _ ≤ 9 * (aBound H : ℝ) * (bBound H : ℝ) * r := hsq
        _ = (9 * r) * ((aBound H : ℝ) * (bBound H : ℝ)) := by ring
        _ ≤ (9 * r) * (2 * ((curves H).card : ℝ)) :=
          mul_le_mul_of_nonneg_left hlower (by positivity)
        _ = _ := by ring
    have hlt := hsq'.trans_lt (mul_lt_mul_of_pos_right hk hpos)
    have hp := card_partition H
    change a < ((nsCurves H).card : ℝ) / ((curves H).card : ℝ)
    apply (lt_div_iff₀ hpos).2
    linarith
  · apply Eventually.of_forall
    intro H
    change ((nsCurves H).card : ℝ) / ((curves H).card : ℝ) < b
    by_cases h : (curves H).card = 0
    · simpa [h] using (zero_lt_one.trans hb)
    · have hp : (0 : ℝ) < ((curves H).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hs : ((nsCurves H).card : ℝ) ≤ ((curves H).card : ℝ) := by
        linarith [card_partition H, (show (0 : ℝ) ≤ ((sqCurves H).card : ℝ) by positivity)]
      exact ((div_le_iff₀ hp).2 (by simpa using hs)).trans_lt hb

end OMA.MO218745

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_218745.main := by
  classical
  open OMA.MO218745 in
  have h₁ (H : ℕ) : (OMA.S_mo_218745.curvesAtHeight H : Set (ℤ × ℤ)) = ↑(curves H) := by
    ext c
    exact mem_curves.symm
  open OMA.MO218745 in
  have h₂ (H : ℕ) : {c ∈ OMA.S_mo_218745.curvesAtHeight H |
        ¬ IsSquare (OMA.S_mo_218745.discriminant c : ℚ)} = ↑(nsCurves H) := by
    ext c
    simp [nsCurves, mem_curves]
  simp_rw [h₂, h₁, Set.ncard_coe_finset]
  exact OMA.MO218745.proportion
