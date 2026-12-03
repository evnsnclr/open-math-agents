import OMAStatements.S_mo_237187

/- Crux (finite-block dispersion). For every commutative group G, field F,
monoid homomorphism ρ : G →* F, sequence x : ℕ → F, natural numbers d, m, w,
N, a, L with w ≤ m ≤ L and N ≤ a, and symmetric finite C ⊆ G containing 1,
write Near(D,u,v) for ∃ g ∈ D, u = ρ(g) * v. Suppose:
* for every n ≥ N with x(n+w) ≠ 0 there is j in [n,n+w) with x(j) ≠ 0
  and Near(C,x(n+w),x(j));
* for every n ≥ N with x(n) ≠ 0 there is j in (n,n+w] with x(j) ≠ 0
  and Near(C,x(n),x(j));
* for every b ≥ N every tuple of d+1 nonzero entries in [b,b+m] has two
  distinct tuple indices whose entries are Near(C);
* there are d nonzero entries in [a,a+m] with all distinct tuple indices
  pairwise outside Near(C^(2*(L+1)+1)).
Then the nonzero entries of [a,a+L] can be labeled by Fin d so that every
subwindow [b,b+m] in that block has every label, any two nonzero entries of
the block that are Near(C) have the same label, and any two nonzero entries
with the same label in a subwindow [b,b+m] are Near(C).
-/

open OMA.S_mo_237187
open scoped BigOperators Pointwise

namespace Separation237187

section Blocks

variable {G F : Type*} [CommGroup G] [Field F] [DecidableEq G]
variable (ρ : G →* F)

private def Near (D : Finset G) (x y : F) : Prop :=
  ∃ g ∈ D, x = ρ g * y

private theorem near_mono {D E : Finset G} {x y : F}
    (h : D ⊆ E) (hxy : Near ρ D x y) : Near ρ E x y := by
  obtain ⟨g, hg, hxy⟩ := hxy
  exact ⟨g, h hg, hxy⟩

private theorem near_refl {D : Finset G} (h : 1 ∈ D) (x : F) :
    Near ρ D x x :=
  ⟨1, h, by simp⟩

private theorem near_trans {D E : Finset G} {x y z : F}
    (hxy : Near ρ D x y) (hyz : Near ρ E y z) : Near ρ (D * E) x z := by
  obtain ⟨g, hg, hxy⟩ := hxy
  obtain ⟨t, ht, hyz⟩ := hyz
  exact ⟨g * t, Finset.mul_mem_mul hg ht, by rw [hxy, hyz, map_mul, mul_assoc]⟩

private theorem near_symm {D : Finset G} (hD : D⁻¹ = D) {x y : F}
    (hxy : Near ρ D x y) : Near ρ D y x := by
  obtain ⟨g, hg, rfl⟩ := hxy
  refine ⟨g⁻¹, ?_, ?_⟩
  · rw [← hD]
    exact Finset.inv_mem_inv hg
  · rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

private theorem inv_pow_eq {D : Finset G} (hD : D⁻¹ = D) (n : ℕ) :
    (D ^ n)⁻¹ = D ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    ext g
    rw [Finset.mem_inv', Finset.mem_mul, Finset.mem_mul]
    constructor
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨x⁻¹, ?_, y⁻¹, ?_, ?_⟩
      · rw [← ih]; exact Finset.inv_mem_inv hx
      · rw [← hD]; exact Finset.inv_mem_inv hy
      · simpa only [mul_inv, inv_inv] using congrArg Inv.inv hxy
    · rintro ⟨x, hx, y, hy, hxy⟩
      refine ⟨x⁻¹, ?_, y⁻¹, ?_, ?_⟩
      · rw [← ih]; exact Finset.inv_mem_inv hx
      · rw [← hD]; exact Finset.inv_mem_inv hy
      · simpa only [mul_inv] using congrArg Inv.inv hxy

private def Packed (x : ℕ → F) (m d : ℕ) (D : Finset G) (a : ℕ) : Prop :=
  ∃ v : Fin d → ℕ,
    (∀ k, a ≤ v k ∧ v k ≤ a + m ∧ x (v k) ≠ 0) ∧
    ∀ k l, k ≠ l → ¬ Near ρ D (x (v k)) (x (v l))

private theorem packed_snoc {x : ℕ → F} {m d a : ℕ} {C : Finset G}
    (hC : C⁻¹ = C) {v : Fin d → ℕ} {n : ℕ}
    (hv : ∀ k, a ≤ v k ∧ v k ≤ a + m ∧ x (v k) ≠ 0)
    (hn : a ≤ n ∧ n ≤ a + m ∧ x n ≠ 0)
    (sep : ∀ k l, k ≠ l → ¬ Near ρ C (x (v k)) (x (v l)))
    (hnv : ∀ k, ¬ Near ρ C (x n) (x (v k))) :
    Packed ρ x m (d + 1) C a := by
  refine ⟨Fin.snoc v n, ?_, ?_⟩
  · intro k
    induction k using Fin.lastCases with
    | last => simpa using hn
    | cast k => simpa using hv k
  · intro k l hkl hnear
    induction k using Fin.lastCases <;> induction l using Fin.lastCases
    · exact hkl rfl
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hnear
      exact hnv _ hnear
    · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hnear
      exact hnv _ (near_symm ρ hC hnear)
    · simp only [Fin.snoc_castSucc] at hnear
      exact sep _ _ (fun he => hkl (congrArg Fin.castSucc he)) hnear

private theorem near_anchor {x : ℕ → F} {m w d N a L : ℕ} {C : Finset G}
    (hwm : w ≤ m) (ha : N ≤ a) (h1 : 1 ∈ C) (hC : C⁻¹ = C)
    (prev : ∀ n ≥ N, x (n + w) ≠ 0 → ∃ j, n ≤ j ∧ j < n + w ∧
      x j ≠ 0 ∧ Near ρ C (x (n + w)) (x j))
    (upper : ∀ b ≥ N, ¬ Packed ρ x m (d + 1) C b)
    {v : Fin d → ℕ} (hv : ∀ k, a ≤ v k ∧ v k ≤ a + m ∧ x (v k) ≠ 0)
    (sep : ∀ k l, k ≠ l → ¬ Near ρ (C ^ (2 * (L + 1) + 1)) (x (v k)) (x (v l))) :
    ∀ n, a ≤ n → x n ≠ 0 → ∃ k, Near ρ (C ^ (n - a + 1)) (x n) (x (v k)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hxn
    by_cases hb : n ≤ a + m
    · have hex : ∃ k, Near ρ C (x n) (x (v k)) := by
        by_contra h
        push Not at h
        apply upper a ha
        refine packed_snoc ρ hC hv ⟨hn, hb, hxn⟩ (fun k l hkl hk => ?_) h
        exact sep k l hkl (near_mono ρ (Finset.subset_pow h1 (by omega)) hk)
      obtain ⟨k, hk⟩ := hex
      exact ⟨k, near_mono ρ (Finset.subset_pow h1 (by omega)) hk⟩
    · have he : n - w + w = n := by omega
      obtain ⟨j, hj, hjn, hxj, hnj⟩ := prev (n - w) (by omega) (by rwa [he])
      rw [he] at hjn hnj
      obtain ⟨k, hk⟩ := ih j hjn (by omega) hxj
      refine ⟨k, near_mono ρ ?_ (near_trans ρ hnj hk)⟩
      rw [← pow_succ']
      exact Finset.pow_subset_pow_right h1 (by omega)

private theorem block_coloring {x : ℕ → F} {m w d N a L : ℕ} {C : Finset G}
    (hwm : w ≤ m) (hmL : m ≤ L) (ha : N ≤ a)
    (h1 : 1 ∈ C) (hC : C⁻¹ = C)
    (prev : ∀ n ≥ N, x (n + w) ≠ 0 → ∃ j, n ≤ j ∧ j < n + w ∧
      x j ≠ 0 ∧ Near ρ C (x (n + w)) (x j))
    (next : ∀ n ≥ N, x n ≠ 0 → ∃ j, n < j ∧ j ≤ n + w ∧
      x j ≠ 0 ∧ Near ρ C (x n) (x j))
    (upper : ∀ b ≥ N, ¬ Packed ρ x m (d + 1) C b)
    (lower : Packed ρ x m d (C ^ (2 * (L + 1) + 1)) a) :
    ∃ color : ℕ → Option (Fin d),
      (∀ n, a ≤ n → n ≤ a + L → x n ≠ 0 → ∃ k, color n = some k) ∧
      (∀ b, a ≤ b → b + m ≤ a + L → ∀ k,
        ∃ j, b ≤ j ∧ j ≤ b + m ∧ x j ≠ 0 ∧ color j = some k) ∧
      (∀ i j, a ≤ i → i ≤ a + L → a ≤ j → j ≤ a + L →
        x i ≠ 0 → x j ≠ 0 → Near ρ C (x i) (x j) → color i = color j) ∧
      (∀ b i j, a ≤ b → b + m ≤ a + L → b ≤ i → i ≤ b + m →
        b ≤ j → j ≤ b + m → x i ≠ 0 → x j ≠ 0 →
        color i = color j → Near ρ C (x i) (x j)) := by
  classical
  obtain ⟨v, hv, hsep⟩ := lower
  let P (n : ℕ) (k : Fin d) := Near ρ (C ^ (L + 1)) (x n) (x (v k))
  have compat {i j k l} (hi : P i k) (hj : P j l)
      (hij : Near ρ C (x i) (x j)) : k = l := by
    by_contra h
    apply hsep k l h
    have hki := near_symm ρ (inv_pow_eq hC (L + 1)) hi
    have hh := near_trans ρ (near_trans ρ hki hij) hj
    have he : (C ^ (L + 1) * C) * C ^ (L + 1) = C ^ (2 * (L + 1) + 1) := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    rwa [he] at hh
  let color (n : ℕ) : Option (Fin d) :=
    if h : ∃ k, P n k then some (Classical.choose h) else none
  have color_of {n k} (h : P n k) : color n = some k := by
    have he : ∃ k, P n k := ⟨k, h⟩
    simp only [color, dif_pos he]
    congr 1
    exact compat (Classical.choose_spec he) h (near_refl ρ h1 _)
  have cover {n} (hn : a ≤ n) (hL : n ≤ a + L) (hx : x n ≠ 0) : ∃ k, P n k := by
    obtain ⟨k, hk⟩ := near_anchor ρ hwm ha h1 hC prev upper hv hsep n hn hx
    exact ⟨k, near_mono ρ (Finset.pow_subset_pow_right h1 (by omega)) hk⟩
  have color_near {i j} (hia : a ≤ i) (hiL : i ≤ a + L)
      (hja : a ≤ j) (hjL : j ≤ a + L) (hi : x i ≠ 0) (hj : x j ≠ 0)
      (hij : Near ρ C (x i) (x j)) : color i = color j := by
    obtain ⟨k, hk⟩ := cover hia hiL hi
    obtain ⟨l, hl⟩ := cover hja hjL hj
    rw [color_of hk, color_of hl, compat hk hl hij]
  have every (b : ℕ) (hb : a ≤ b) (hL : b + m ≤ a + L) (k : Fin d) :
      ∃ j, b ≤ j ∧ j ≤ b + m ∧ x j ≠ 0 ∧ color j = some k := by
    induction b, hb using Nat.le_induction with
    | base =>
      obtain ⟨hva, hvb, hvx⟩ := hv k
      exact ⟨v k, hva, hvb, hvx, color_of (near_refl ρ (Finset.one_mem_pow h1) _)⟩
    | succ b hb ih =>
      obtain ⟨j, hj, hjm, hx, hcolor⟩ := ih (by omega)
      by_cases he : b < j
      · exact ⟨j, by omega, by omega, hx, hcolor⟩
      · have hjb : j = b := by omega
        rw [hjb] at hx hcolor
        obtain ⟨j, hj, hjm, hxj, hnj⟩ := next b (ha.trans hb) hx
        exact ⟨j, by omega, by omega, hxj,
          (color_near hb (by omega) (by omega) (by omega) hx hxj hnj).symm.trans hcolor⟩
  refine ⟨color, fun n hn hL hx => ?_, every, fun _ _ => color_near, ?_⟩
  · obtain ⟨k, hk⟩ := cover hn hL hx
    exact ⟨k, color_of hk⟩
  · intro b i j hb hL hbi him hbj hjm hxi hxj hc
    obtain ⟨k, hk⟩ := cover (hb.trans hbi) (him.trans hL) hxi
    have hci := color_of hk
    have hcj := hc.symm.trans hci
    by_contra hfar
    apply upper b (ha.trans hb)
    choose u hu using every b hb hL
    let t (l : Fin d) : ℕ := if l = k then i else u l
    have ht (l : Fin d) : b ≤ t l ∧ t l ≤ b + m ∧ x (t l) ≠ 0 ∧ color (t l) = some l := by
      by_cases h : l = k
      · subst l
        simpa [t] using And.intro hbi (And.intro him (And.intro hxi hci))
      · simpa [t, h] using hu l
    have aux {s t : ℕ} (hs : b ≤ s) (hsm : s ≤ b + m) (hxs : x s ≠ 0)
        (ht : b ≤ t) (htm : t ≤ b + m) (hxt : x t ≠ 0) :
        Near ρ C (x s) (x t) → color s = color t :=
      color_near (hb.trans hs) (hsm.trans hL) (hb.trans ht) (htm.trans hL) hxs hxt
    refine packed_snoc ρ hC (fun l => ⟨(ht l).1, (ht l).2.1, (ht l).2.2.1⟩)
      ⟨hbj, hjm, hxj⟩ ?_ ?_
    · intro l l' hne hnear
      have he := aux (ht l).1 (ht l).2.1 (ht l).2.2.1
        (ht l').1 (ht l').2.1 (ht l').2.2.1 hnear
      rw [(ht l).2.2.2, (ht l').2.2.2] at he
      exact hne (Option.some.inj he)
    · intro l hnear
      have he := aux hbj hjm hxj (ht l).1 (ht l).2.1 (ht l).2.2.1 hnear
      rw [hcj, (ht l).2.2.2] at he
      have hl := (Option.some.inj he).symm
      subst l
      exact hfar (near_symm ρ hC (by simpa [t] using hnear))

end Blocks

section Recurrence

variable {F : Type*} [Field F] {w : ℕ}

private def Rec (b : Fin (w + 1) → F) (x : ℕ → F) (n : ℕ) : Prop :=
  ∑ i : Fin (w + 1), b i * x (n + i) = 0

private theorem rec_unique {b : Fin (w + 1) → F} (hb : b (Fin.last w) ≠ 0)
    {x y : ℕ → F} {a T : ℕ}
    (hx : ∀ n, a ≤ n → n + w ≤ T → Rec b x n)
    (hy : ∀ n, a ≤ n → n + w ≤ T → Rec b y n)
    (init : ∀ i : Fin w, x (a + i) = y (a + i)) :
    ∀ j, a ≤ j → j ≤ T → x j = y j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro haj hjT
    by_cases hj : j < a + w
    · have he : a + (j - a) = j := by omega
      simpa only [he] using init ⟨j - a, by omega⟩
    · let n := j - w
      have hn : a ≤ n := by dsimp [n]; omega
      have he : n + w = j := by dsimp [n]; omega
      have hnt : n + w ≤ T := he ▸ hjT
      have ex := hx n hn hnt
      have ey := hy n hn hnt
      unfold Rec at ex ey
      rw [Fin.sum_univ_castSucc] at ex ey
      have heq : (∑ i : Fin w, b i.castSucc * x (n + i)) =
          ∑ i : Fin w, b i.castSucc * y (n + i) := by
        apply Finset.sum_congr rfl
        intro i _
        have hi := i.isLt
        rw [ih _ (by omega) (by omega) (by omega)]
      simp only [Fin.val_castSucc, Fin.val_last, he] at ex ey
      rw [heq] at ex
      apply mul_left_cancel₀ hb
      exact add_left_cancel (ex.trans ey.symm)

private theorem rec_extend {b : Fin (w + 1) → F} (hb : b (Fin.last w) ≠ 0)
    (init : Fin w → F) :
    ∃ z : ℕ → F, (∀ n, Rec b z n) ∧ ∀ i : Fin w, z i = init i := by
  let E : LinearRecurrence F := ⟨w, fun i => -b i.castSucc / b (Fin.last w)⟩
  refine ⟨E.mkSol init, ?_, E.mkSol_eq_init init⟩
  intro n
  have hz := E.is_sol_mkSol init n
  change E.mkSol init (n + w) =
    ∑ i : Fin w, (-b i.castSucc / b (Fin.last w)) * E.mkSol init (n + i) at hz
  unfold Rec
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_last, Fin.val_castSucc]
  rw [hz, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← mul_assoc, mul_div_cancel₀ _ hb, neg_mul, add_neg_cancel]

private theorem rec_scale (b : Fin (w + 1) → F) (c : F)
    {x : ℕ → F} {n : ℕ} (h : Rec b x n) :
    Rec b (fun i => c * x i) n := by
  unfold Rec at *
  calc
    _ = c * ∑ i : Fin (w + 1), b i * x (n + i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 0 := by rw [h, mul_zero]

private theorem rec_sum {d : ℕ} (b : Fin (w + 1) → F)
    (z : Fin d → ℕ → F) (n : ℕ) (h : ∀ k, Rec b (z k) n) :
    Rec b (fun i => ∑ k, z k i) n := by
  unfold Rec at *
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [h]

end Recurrence

section Normalize

variable {G F : Type*} [CommGroup G] [Field F]
variable (ρ : G →* F)

private theorem monoidHom_ne_zero (g : G) : ρ g ≠ 0 := by
  intro h
  have he : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  simp [h] at he

private theorem near_div {D : Finset G} {x y : F} (hy : y ≠ 0) :
    Near ρ D x y ↔ x / y ∈ ρ '' (D : Set G) := by
  simp only [Near, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, (mul_div_cancel_right₀ _ hy).symm⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, (div_eq_iff hy).mp h.symm⟩

private theorem normalize_state [DecidableEq F] {w : ℕ} {C : Finset G} (x : Fin w → F)
    (hx : ∀ i, x i = 0 ∨ x i ∈ Set.range ρ)
    (near : ∀ i j, x i ≠ 0 → x j ≠ 0 → Near ρ C (x i) (x j)) :
    ∃ c : G, ∃ y : Fin w → ↥(insert (0 : F) (C.image ρ)),
      ∀ i, x i = ρ c * (y i : F) := by
  classical
  by_cases h : ∃ j, x j ≠ 0
  · obtain ⟨j, hj⟩ := h
    obtain ⟨c, hc⟩ := (hx j).resolve_left hj
    have hin (i : Fin w) : x i / x j ∈ insert (0 : F) (C.image ρ) := by
      by_cases hi : x i = 0
      · simp [hi]
      · have hh := (near_div ρ hj).mp (near i j hi hj)
        exact Finset.mem_insert_of_mem (by simpa using hh)
    refine ⟨c, fun i => ⟨x i / x j, hin i⟩, fun i => ?_⟩
    change x i = ρ c * (x i / x j)
    rw [hc, mul_comm, div_mul_cancel₀ _ hj]
  · refine ⟨1, fun _ => ⟨0, Finset.mem_insert_self _ _⟩, fun i => ?_⟩
    have hi : x i = 0 := not_ne_iff.mp (fun hi => h ⟨i, hi⟩)
    simp [hi]

end Normalize


section Extension

variable {G F : Type*} [CommGroup G] [Field F] [DecidableEq G] [DecidableEq F]
variable (ρ : G →* F)

private abbrev States (C : Finset G) (d w : ℕ) :=
  Fin d → Fin w → ↥(insert (0 : F) (C.image ρ))

private theorem block_extend {d w m a L : ℕ} {C : Finset G}
    (hwm : w ≤ m) (hL : Fintype.card (States ρ C d w) + m ≤ L)
    {b : Fin (w + 1) → F} (hb : b (Fin.last w) ≠ 0)
    (x : ℕ → F) (y : Fin d → ℕ → F)
    (hx : ∀ n ≥ a, Rec b x n)
    (hy : ∀ k n, a ≤ n → n + w ≤ a + L → Rec b (y k) n)
    (hysum : ∀ n, a ≤ n → n ≤ a + L → ∑ k, y k n = x n)
    (hymono : ∀ k n, a ≤ n → n ≤ a + L → y k n = 0 ∨ y k n ∈ Set.range ρ)
    (hyn : ∀ k s i j, a ≤ s → s + m ≤ a + L → s ≤ i → i ≤ s + m →
      s ≤ j → j ≤ s + m →
      y k i ≠ 0 → y k j ≠ 0 → Near ρ C (y k i) (y k j)) :
    ∃ A : ℕ, ∃ z : Fin d → ℕ → F,
      (∀ n, ∑ k, z k n = x (A + n)) ∧
      (∀ k n, z k n = 0 ∨ z k n ∈ Set.range ρ) ∧
      ∀ k i j, i ≤ j → j ≤ i + m → z k i ≠ 0 → z k j ≠ 0 →
        Near ρ C (z k i) (z k j) := by
  classical
  let M := Fintype.card (States ρ C d w)
  have hML : M + m ≤ L := hL
  have prep (s : Fin (M + 1)) (k : Fin d) :
      ∃ c : G, ∃ u : Fin w → ↥(insert (0 : F) (C.image ρ)),
        ∀ i : Fin w, y k (a + s + i) = ρ c * (u i : F) := by
    have hs := s.isLt
    apply normalize_state ρ
    · intro i
      have hi := i.isLt
      exact hymono k _ (by omega) (by omega)
    · intro i j hxi hxj
      have hi := i.isLt
      have hj := j.isLt
      have hbase : a + (s : ℕ) + m ≤ a + L := by omega
      exact hyn k (a + s) _ _ (by omega) hbase (by omega) (by omega)
        (by omega) (by omega) hxi hxj
  choose pivot state hstate using prep
  have hcard : Fintype.card (States ρ C d w) < Fintype.card (Fin (M + 1)) := by
    simp [M]
  obtain ⟨s, t, hst, hstates⟩ : ∃ s t : Fin (M + 1), (s : ℕ) < t ∧ state s = state t := by
    obtain ⟨s, t, hst, he⟩ := Fintype.exists_ne_map_eq_of_card_lt state hcard
    rcases lt_or_gt_of_ne (fun h : (s : ℕ) = t => hst (Fin.ext h)) with h | h
    · exact ⟨s, t, h, he⟩
    · exact ⟨t, s, h, he.symm⟩
  have hs := s.isLt
  have ht := t.isLt
  let A := a + (s : ℕ)
  let p := (t : ℕ) - s
  let T := a + L - A
  have hA : a ≤ A := by dsimp [A]; omega
  have hp : 0 < p := by dsimp [p]; omega
  have hAt : A + p = a + (t : ℕ) := by dsimp [A, p]; omega
  have hpT : p + m ≤ T := by dsimp [T]; omega
  have hT : A + T ≤ a + L := by dsimp [T, A]; omega
  choose z hzrec hz0 using fun k : Fin d => rec_extend hb (fun i => y k (A + i))
  have hz_agree (k : Fin d) (n : ℕ) (hn : n ≤ T) : z k n = y k (A + n) := by
    apply rec_unique (a := 0) (T := T) hb (fun n _ _ => hzrec k n) ?_ ?_ n (Nat.zero_le _) hn
    · intro j _ hj
      simpa only [Rec, Nat.add_assoc] using hy k (A + j) (by omega) (by omega)
    · simpa only [zero_add] using hz0 k
  let c (k : Fin d) := pivot t k * (pivot s k)⁻¹
  have hcp (k : Fin d) : ρ (c k) * ρ (pivot s k) = ρ (pivot t k) := by
    rw [← map_mul]
    simp [c, mul_assoc]
  have hshift (k : Fin d) (n : ℕ) : z k (n + p) = ρ (c k) * z k n := by
    apply rec_unique (a := 0) (T := n) hb ?_ ?_ ?_ n (Nat.zero_le _) le_rfl
    · intro j _ _
      simpa only [Rec, Nat.add_right_comm] using hzrec k (j + p)
    · exact fun j _ _ => rec_scale b (ρ (c k)) (hzrec k j)
    · intro i
      have hi := i.isLt
      simp only [zero_add]
      rw [hz_agree k _ (by omega), hz_agree k _ (by omega)]
      have he : A + ((i : ℕ) + p) = a + (t : ℕ) + i := by omega
      rw [he, hstate t k i, hstate s k i, ← mul_assoc, hcp, hstates]
  have hpow (k : Fin d) (v n : ℕ) : z k (n + p * v) = ρ (c k ^ v) * z k n := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, hshift, ih, pow_succ']
      simp only [map_mul, mul_assoc]
  refine ⟨A, z, ?_, ?_, ?_⟩
  · intro n
    apply rec_unique (a := 0) (T := n) hb ?_ ?_ ?_ n (Nat.zero_le _) le_rfl
    · exact fun j _ _ => rec_sum b z j (fun k => hzrec k j)
    · intro j _ _
      simpa only [Rec, Nat.add_assoc] using hx (A + j) (by omega)
    · intro i
      have hi := i.isLt
      simp only [zero_add, hz0]
      exact hysum _ (by omega) (by omega)
  · intro k n
    have hn := Nat.mod_add_div n p
    have hm := Nat.mod_lt n hp
    have he : z k n = ρ (c k ^ (n / p)) * y k (A + n % p) := by
      conv_lhs => rw [← hn]
      rw [hpow, hz_agree k _ (by omega)]
    rcases hymono k (A + n % p) (by omega) (by omega) with h | ⟨g, hg⟩
    · left
      simp [he, h]
    · right
      exact ⟨c k ^ (n / p) * g, by rw [map_mul, hg, he]⟩
  · intro k i j hij hjm hxi hxj
    let r := i % p
    let s := r + (j - i)
    let v := i / p
    have hi : r + p * v = i := Nat.mod_add_div i p
    have hj : s + p * v = j := by dsimp [s]; omega
    have hr : r < p := Nat.mod_lt i hp
    have hrs : r ≤ s := by dsimp [s]; omega
    have hsm : s ≤ r + m := by dsimp [s]; omega
    have ei : z k i = ρ (c k ^ v) * y k (A + r) := by
      rw [← hi, hpow, hz_agree k _ (by omega)]
    have ej : z k j = ρ (c k ^ v) * y k (A + s) := by
      rw [← hj, hpow, hz_agree k _ (by omega)]
    have hi' : y k (A + r) ≠ 0 := by intro h; simp [ei, h] at hxi
    have hj' : y k (A + s) ≠ 0 := by intro h; simp [ej, h] at hxj
    obtain ⟨g, hg, he⟩ := hyn k (A + r) (A + r) (A + s)
      (by omega) (by omega) le_rfl (by omega) (by omega) (by omega) hi' hj'
    exact ⟨g, hg, by rw [ei, ej, he]; ring⟩

end Extension


section GroupRing

variable {G : Type*} [CommGroup G] [Module.Free ℤ (Additive G)]

private noncomputable def monomial : G →* CoefficientField G :=
  (algebraMap (MonoidAlgebra ℤ G) (CoefficientField G)).toMonoidHom.comp
    (MonoidAlgebra.of ℤ G)

private theorem monomial_inj : Function.Injective (monomial (G := G)) :=
  (IsFractionRing.injective (MonoidAlgebra ℤ G) _).comp MonoidAlgebra.of_injective

private theorem coeff_mul_monomial (b : MonoidAlgebra ℤ G) (g u : G) :
    (b * MonoidAlgebra.of ℤ G g).coeff u = b.coeff (u / g) := by
  change (b * MonoidAlgebra.single g 1).coeff u = _
  rw [MonoidAlgebra.coeff_mul_single_eq_coeff_mul (u / g), mul_one]
  intro v _
  constructor
  · intro h
    rw [← h, mul_div_cancel_right]
  · intro h
    rw [h, div_mul_cancel]

private theorem cancel_filtered {ι : Type*} [Fintype ι]
    (v : ι → MonoidAlgebra ℤ G) (P : ι → Prop) [DecidablePred P]
    (hv : ∑ i, v i = 0)
    (disj : ∀ i j, P i → ¬ P j → ∀ g, (v i).coeff g ≠ 0 → (v j).coeff g = 0) :
    ∑ i, (if P i then v i else 0) = 0 := by
  ext g
  have ht := congrArg (fun z : MonoidAlgebra ℤ G => z.coeff g) hv
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_zero,
    Finsupp.finset_sum_apply, Finsupp.zero_apply] at ht ⊢
  classical
  by_cases h : ∃ i, P i ∧ (v i).coeff g ≠ 0
  · obtain ⟨i, hi, hig⟩ := h
    rw [← ht]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : P j
    · simp [hj]
    · simp [hj, disj i j hi hj g hig]
  · apply Finset.sum_eq_zero
    intro j _
    by_cases hj : P j
    · have hjg : (v j).coeff g = 0 := by
        by_contra hne
        exact h ⟨j, hj, hne⟩
      simp [hj, hjg]
    · simp [hj]

private theorem split_over_support {ι : Type*} [Fintype ι] [DecidableEq G]
    (b : ι → CoefficientField G) :
    ∃ D : Finset G, ∀ (x : ι → CoefficientField G)
      (_ : ∀ i, x i = 0 ∨ x i ∈ Set.range (monomial (G := G)))
      (_ : ∑ i, b i * x i = 0)
      (P : ι → Prop) [DecidablePred P],
      (∀ i j, P i → ¬ P j → x i ≠ 0 → x j ≠ 0 →
        ¬ Near (monomial (G := G)) D (x i) (x j)) →
      ∑ i, b i * (if P i then x i else 0) = 0 := by
  classical
  let R := MonoidAlgebra ℤ G
  let F := CoefficientField G
  let ιR := algebraMap R F
  let δ := IsLocalization.commonDenom (nonZeroDivisors R) Finset.univ b
  let B (i : ι) : R :=
    IsLocalization.integerMultiple (nonZeroDivisors R) Finset.univ b ⟨i, Finset.mem_univ i⟩
  have hB (i : ι) : ιR (B i) = ιR (δ : R) * b i := by
    have h := IsLocalization.map_integerMultiple (nonZeroDivisors R) Finset.univ b
      ⟨i, Finset.mem_univ i⟩
    change ιR (B i) = (δ : R) • b i at h
    rw [Algebra.smul_def] at h
    exact h
  have hδ : ιR (δ : R) ≠ 0 :=
    fun h => (mem_nonZeroDivisors_iff_ne_zero.mp δ.prop)
      (IsFractionRing.injective R F (h.trans (map_zero ιR).symm))
  let E : Finset G := Finset.univ.biUnion (fun i => (B i).coeff.support)
  refine ⟨E / E, ?_⟩
  intro x hx hx0 P inst hP
  let g (i : ι) : G := if h : x i ≠ 0 then Classical.choose ((hx i).resolve_left h) else 1
  have hg (i : ι) (hi : x i ≠ 0) : monomial (g i) = x i := by
    simp only [g, dif_pos hi]
    exact Classical.choose_spec ((hx i).resolve_left hi)
  let V (i : ι) : R := if x i = 0 then 0 else B i * MonoidAlgebra.of ℤ G (g i)
  have hV (i : ι) : ιR (V i) = ιR (δ : R) * (b i * x i) := by
    by_cases hi : x i = 0
    · simp [V, hi]
    · simp only [V, if_neg hi]
      rw [map_mul, hB, mul_assoc, ← hg i hi] <;> rfl
  have hV0 : ∑ i, V i = 0 := by
    apply IsFractionRing.injective R F
    change ιR (∑ i, V i) = ιR 0
    simp only [map_sum, map_zero, hV, ← Finset.mul_sum, hx0, mul_zero]
  have hVp : ∑ i, (if P i then V i else 0) = 0 := by
    apply cancel_filtered V P hV0
    intro i j hi hj u hui
    by_contra huj
    have hx_i : x i ≠ 0 := by
      intro h
      simp [V, h] at hui
    have hx_j : x j ≠ 0 := by
      intro h
      simp [V, h] at huj
    simp only [V, if_neg hx_i] at hui
    simp only [V, if_neg hx_j] at huj
    change (B i * MonoidAlgebra.of ℤ G (g i)).coeff u ≠ 0 at hui
    change (B j * MonoidAlgebra.of ℤ G (g j)).coeff u ≠ 0 at huj
    rw [coeff_mul_monomial] at hui huj
    have hei : u / g i ∈ E :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finsupp.mem_support_iff.mpr hui⟩
    have hej : u / g j ∈ E :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finsupp.mem_support_iff.mpr huj⟩
    apply hP i j hi hj hx_i hx_j
    have hratio : (u / g j) / (u / g i) = g i / g j := div_div_div_cancel_left _ _ _
    refine ⟨g i / g j, hratio ▸ Finset.div_mem_div hej hei, ?_⟩
    rw [← hg i hx_i, ← hg j hx_j, ← map_mul, div_mul_cancel]
  have hVp' := congrArg ιR hVp
  simp only [map_sum, map_zero] at hVp'
  apply (mul_eq_zero.mp ?_).resolve_left hδ
  rw [Finset.mul_sum]
  calc
    _ = ∑ i, ιR (if P i then V i else 0) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : P i
      · simp [hi, hV]
      · simp [hi]
    _ = 0 := hVp'

private theorem polynomial_rec (f : PowerSeries (CoefficientField G))
    (p q : Polynomial (CoefficientField G)) (hq : q ≠ 0)
    (h : q.toPowerSeries * f = p.toPowerSeries) :
    ∃ w ≤ q.natDegree, ∃ b : Fin (w + 1) → CoefficientField G,
      b 0 ≠ 0 ∧ b (Fin.last w) ≠ 0 ∧
      ∀ n ≥ p.natDegree + 1, Rec b (fun i => f.coeff i) n := by
  classical
  let m := q.natDegree
  let t := q.natTrailingDegree
  let w := m - t
  have htm : t ≤ m := q.natTrailingDegree_le_natDegree
  let b (i : Fin (w + 1)) := q.coeff (m - i)
  refine ⟨w, by dsimp [w]; omega, b, ?_, ?_, ?_⟩
  · change q.coeff (m - 0) ≠ 0
    rw [Nat.sub_zero]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq
  · change q.coeff (m - w) ≠ 0
    have he : m - w = t := by dsimp [w]; omega
    rw [he]
    exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq
  · intro n hn
    have hn' : p.natDegree < n + m := by omega
    have he := congrArg (PowerSeries.coeff (n + m)) h
    rw [PowerSeries.coeff_mul, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt hn',
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
    simp only [Polynomial.coeff_coe] at he
    unfold Rec
    rw [← he]
    trans ∑ j ∈ Finset.Icc t m, q.coeff j * f.coeff (n + m - j)
    · refine Finset.sum_bij (fun i _ => m - (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i _
        have hi := i.isLt
        dsimp [w] at hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i _ j _ hij
        have hi := i.isLt
        have hj := j.isLt
        dsimp [w] at hi hj
        exact Fin.ext (by omega)
      · intro j hj
        obtain ⟨hj₀, hj₁⟩ := Finset.mem_Icc.mp hj
        exact ⟨⟨m - j, by dsimp [w]; omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro i _
        have hi := i.isLt
        dsimp [w] at hi
        have hh : n + m - (m - (i : ℕ)) = n + i := by omega
        simp [b, hh]
    · apply Finset.sum_subset
      · intro j hj
        have hj' := (Finset.mem_Icc.mp hj).2
        exact Finset.mem_range.mpr (by omega)
      · intro j _ hj
        have hor : j < t ∨ m < j := by
          by_contra hh
          push Not at hh
          exact hj (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        rcases hor with ht | hm
        · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree ht, zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hm, zero_mul]

end GroupRing


section Dispersion

variable {G F : Type*} [CommGroup G] [Field F]
variable (ρ : G →* F)

private def Rich (x : ℕ → F) (m d : ℕ) : Prop :=
  ∀ (D : Finset G) (N : ℕ), ∃ a, N ≤ a ∧ Packed ρ x m d D a

private theorem rich_zero (x : ℕ → F) (m : ℕ) : Rich ρ x m 0 :=
  fun _ N => ⟨N, le_rfl, Fin.elim0, fun k => k.elim0, fun k => k.elim0⟩

private theorem exists_neighbor {ι : Type*} [Fintype ι] {D : Finset G}
    (b x : ι → F)
    (split : ∀ (P : ι → Prop) [DecidablePred P],
      (∀ i j, P i → ¬ P j → x i ≠ 0 → x j ≠ 0 → ¬ Near ρ D (x i) (x j)) →
      ∑ i, b i * (if P i then x i else 0) = 0)
    (i : ι) (hb : b i ≠ 0) (hx : x i ≠ 0) :
    ∃ j, j ≠ i ∧ x j ≠ 0 ∧ Near ρ D (x i) (x j) := by
  classical
  by_contra h
  have he := split (fun j => j = i) (by
    intro k j hk hj _ hxj hnear
    subst k
    exact h ⟨j, hj, hxj, hnear⟩)
  have hs : (∑ j, b j * (if j = i then x j else 0)) = b i * x i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  exact mul_ne_zero hb hx (hs.symm.trans he)

end Dispersion

section Construct

variable {G : Type*} [CommGroup G] [Module.Free ℤ (Additive G)]

private theorem dispersion_tail [DecidableEq G]
    {f : PowerSeries (CoefficientField G)} {m w N d : ℕ}
    (hwm : w ≤ m) (hθ : InTheta f)
    {b : Fin (w + 1) → CoefficientField G} (hb₀ : b 0 ≠ 0)
    (hbw : b (Fin.last w) ≠ 0)
    (hrec : ∀ n ≥ N, Rec b (fun j => f.coeff j) n)
    (hrich : Rich (monomial (G := G)) (fun j => f.coeff j) m d)
    (hpoor : ¬ Rich (monomial (G := G)) (fun j => f.coeff j) m (d + 1)) :
    ∃ C : Finset G, C⁻¹ = C ∧ ∃ A : ℕ, ∃ z : Fin d → ℕ → CoefficientField G,
      (∀ n, ∑ k, z k n = f.coeff (A + n)) ∧
      (∀ k n, z k n = 0 ∨ z k n ∈ Set.range (monomial (G := G))) ∧
      ∀ k i j, i ≤ j → j ≤ i + m → z k i ≠ 0 → z k j ≠ 0 →
        Near monomial C (z k i) (z k j) := by
  classical
  let ρ := monomial (G := G)
  let x (i : ℕ) := f.coeff i
  change ¬ Rich ρ x m (d + 1) at hpoor
  unfold Rich at hpoor
  push Not at hpoor
  obtain ⟨D, B, hB⟩ := hpoor
  obtain ⟨E, hE⟩ := split_over_support b
  let V : Finset G := insert 1 (D ∪ E)
  let C : Finset G := V ∪ V⁻¹
  have hD : D ⊆ C := by intro g hg; simp [C, V, hg]
  have hEC : E ⊆ C := by intro g hg; simp [C, V, hg]
  have h1 : 1 ∈ C := by simp [C, V]
  have hC : C⁻¹ = C := by
    ext g
    simp only [C, Finset.mem_inv', Finset.mem_union, inv_inv]
    exact or_comm
  let B₀ := max B N
  have hu (n : ℕ) (hn : B₀ ≤ n) : ¬ Packed ρ x m (d + 1) C n := by
    rintro ⟨v, hv, hs⟩
    exact hB n (by dsimp [B₀] at hn; omega)
      ⟨v, hv, fun i j hij h => hs i j hij (near_mono ρ hD h)⟩
  have hθ' (i : ℕ) : x i = 0 ∨ x i ∈ Set.range ρ := hθ i
  have hspl (n : ℕ) (hn : B₀ ≤ n) (P : Fin (w + 1) → Prop) [DecidablePred P]
      (hP : ∀ i j, P i → ¬ P j → x (n + i) ≠ 0 → x (n + j) ≠ 0 →
        ¬ Near ρ C (x (n + i)) (x (n + j))) :
      ∑ i : Fin (w + 1), b i * (if P i then x (n + i) else 0) = 0 := by
    apply hE (fun i => x (n + i)) (fun i => hθ' _) (hrec n (by dsimp [B₀] at hn; omega)) P
    intro i j hi hj hxi hxj he
    exact hP i j hi hj hxi hxj (near_mono ρ hEC he)
  have prev (n : ℕ) (hn : B₀ ≤ n) (hx : x (n + w) ≠ 0) :
      ∃ j, n ≤ j ∧ j < n + w ∧ x j ≠ 0 ∧ Near ρ C (x (n + w)) (x j) := by
    obtain ⟨j, hj, hxj, hnear⟩ :=
      exists_neighbor ρ b (fun i => x (n + i)) (hspl n hn) (Fin.last w) hbw hx
    have hj' := j.isLt
    have hne : (j : ℕ) ≠ w := fun h => hj (Fin.ext h)
    exact ⟨n + j, by omega, by omega, hxj, hnear⟩
  have next (n : ℕ) (hn : B₀ ≤ n) (hx : x n ≠ 0) :
      ∃ j, n < j ∧ j ≤ n + w ∧ x j ≠ 0 ∧ Near ρ C (x n) (x j) := by
    obtain ⟨j, hj, hxj, hnear⟩ :=
      exists_neighbor ρ b (fun i => x (n + i)) (hspl n hn) 0 hb₀ (by simpa using hx)
    have hj' := j.isLt
    have hne : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
    exact ⟨n + j, by omega, by omega, hxj, by simpa using hnear⟩
  let L := Fintype.card (States ρ C d w) + m
  have hmL : m ≤ L := by dsimp [L]; omega
  obtain ⟨a, ha, hv⟩ := hrich (C ^ (2 * (L + 1) + 1)) B₀
  obtain ⟨color, hcover, _, hsep, hnear⟩ :=
    block_coloring ρ hwm hmL ha h1 hC prev next hu hv
  let y (k : Fin d) (i : ℕ) := if color i = some k then x i else 0
  have hyrec (k : Fin d) (n : ℕ) (hn : a ≤ n) (hnw : n + w ≤ a + L) :
      Rec b (y k) n := by
    apply hspl n (ha.trans hn) (fun i => color (n + i) = some k)
    intro i j hi hj hxi hxj he
    have hiw := i.isLt
    have hjw := j.isLt
    exact hj ((hsep (n + i) (n + j) (by omega) (by omega) (by omega) (by omega)
      hxi hxj he).symm.trans hi)
  have hysum (n : ℕ) (hna : a ≤ n) (hnL : n ≤ a + L) : ∑ k, y k n = x n := by
    by_cases hx : x n = 0
    · simp [y, hx]
    · obtain ⟨k, hk⟩ := hcover n hna hnL hx
      simp [y, hk, Finset.sum_ite_eq']
  have hymono (k : Fin d) (n : ℕ) (_ : a ≤ n) (_ : n ≤ a + L) :
      y k n = 0 ∨ y k n ∈ Set.range ρ := by
    by_cases h : color n = some k
    · simpa [y, h] using hθ' n
    · simp [y, h]
  refine ⟨C, hC, block_extend ρ hwm le_rfl hbw x y ?_ hyrec hysum hymono ?_⟩
  · intro n hn
    exact hrec n (by dsimp [B₀] at ha; omega)
  · intro k s i j hsa hsL his hism hjs hjsm hxi hxj
    have hi : color i = some k := by by_contra hi; simp [y, hi] at hxi
    have hj : color j = some k := by by_contra hj; simp [y, hj] at hxj
    simp only [y, hi, hj, if_true] at hxi hxj ⊢
    exact hnear s i j hsa hsL his hism hjs hjsm hxi hxj (hi.trans hj.symm)

end Construct


section Assembly

variable {G : Type*} [CommGroup G] [Module.Free ℤ (Additive G)]

private theorem compact_prefix {d : ℕ} (y : Fin d → ℕ → CoefficientField G)
    (hθ : ∀ k i, y k i = 0 ∨ y k i ∈ Set.range (monomial (G := G)))
    (A : ℕ) :
    ∃ K : Finset G, ∀ k i j, i ≤ A → j ≤ A →
      y k i ≠ 0 → y k j ≠ 0 → Near monomial K (y k i) (y k j) := by
  classical
  let values (v : Fin d × Fin (A + 1) × Fin (A + 1)) :=
    y v.1 v.2.1 / y v.1 v.2.2
  have hfin : (monomial (G := G) ⁻¹' Set.range values).Finite :=
    (Set.finite_range values).preimage (monomial_inj (G := G)).injOn
  refine ⟨hfin.toFinset, ?_⟩
  intro k i j hi hj hxi hxj
  obtain ⟨g, hg⟩ := (hθ k i).resolve_left hxi
  obtain ⟨h, hh⟩ := (hθ k j).resolve_left hxj
  have he : monomial (g / h) * y k j = y k i := by
    rw [← hh, ← map_mul, div_mul_cancel, hg]
  refine ⟨g / h, ?_, he.symm⟩
  apply hfin.mem_toFinset.mpr
  exact ⟨(k, ⟨i, by omega⟩, ⟨j, by omega⟩), (div_eq_iff hxj).mpr he.symm⟩

private theorem attach_prefix [DecidableEq G]
    {f : PowerSeries (CoefficientField G)} {m d A : ℕ} {C : Finset G}
    (hd : 0 < d) (hθ : InTheta f) (hC : C⁻¹ = C)
    (z : Fin d → ℕ → CoefficientField G)
    (hsum : ∀ n, ∑ k, z k n = f.coeff (A + n))
    (hz : ∀ k n, z k n = 0 ∨ z k n ∈ Set.range (monomial (G := G)))
    (hnear : ∀ k i j, i ≤ j → j ≤ i + m → z k i ≠ 0 → z k j ≠ 0 →
        Near monomial C (z k i) (z k j)) :
    ∃ parts : Fin d → PowerSeries (CoefficientField G), IsDecomposition m f parts := by
  classical
  let k₀ : Fin d := ⟨0, hd⟩
  let y (k : Fin d) (n : ℕ) :=
    if n < A then (if k = k₀ then f.coeff n else 0) else z k (n - A)
  have hθ' (n : ℕ) : f.coeff n = 0 ∨ f.coeff n ∈ Set.range (monomial (G := G)) := hθ n
  have hθy (k : Fin d) (n : ℕ) : y k n = 0 ∨ y k n ∈ Set.range (monomial (G := G)) := by
    by_cases hn : n < A
    · by_cases hk : k = k₀
      · simpa only [y, if_pos hn, if_pos hk] using hθ' n
      · simp [y, hn, hk]
    · simpa only [y, if_neg hn] using hz k (n - A)
  obtain ⟨K, hK⟩ := compact_prefix y hθy (A + m)
  refine ⟨fun k => PowerSeries.mk (y k), ?_, ?_, C ∪ K, ?_⟩
  · ext n
    simp only [map_sum, PowerSeries.coeff_mk]
    by_cases hn : n < A
    · simp [y, hn, Finset.sum_ite_eq']
    · have he : A + (n - A) = n := by omega
      simpa only [y, if_neg hn, he] using hsum (n - A)
  · intro k n
    change (PowerSeries.mk (y k)).coeff n = 0 ∨
      (PowerSeries.mk (y k)).coeff n ∈ Set.range (monomial (G := G))
    simpa only [PowerSeries.coeff_mk] using hθy k n
  · intro k i j hij hxi hxj
    simp only [PowerSeries.coeff_mk] at hxi hxj ⊢
    apply (near_div (monomial (G := G)) hxj).mp
    by_cases ha : A ≤ i ∧ A ≤ j
    · apply near_mono (monomial (G := G)) Finset.subset_union_left
      have hi : ¬ i < A := by omega
      have hj : ¬ j < A := by omega
      simp only [y, if_neg hi, if_neg hj] at hxi hxj ⊢
      rcases le_total i j with he | he
      · rw [Nat.dist_eq_sub_of_le he] at hij
        exact hnear k _ _ (by omega) (by omega) hxi hxj
      · rw [Nat.dist_eq_sub_of_le_right he] at hij
        exact near_symm monomial hC (hnear k _ _ (by omega) (by omega) hxj hxi)
    · apply near_mono (monomial (G := G)) Finset.subset_union_right
      have hab : i ≤ A + m ∧ j ≤ A + m := by
        unfold Nat.dist at hij
        omega
      exact hK k i j hab.1 hab.2 hxi hxj

private noncomputable def augment :
    MonoidAlgebra ℤ G →ₐ[ℤ] ℤ := MonoidAlgebra.lift ℤ ℤ G 1

private theorem lift_theta (x : CoefficientField G) [Decidable (x ≠ 0)]
    (hx : x = 0 ∨ x ∈ Set.range (monomial (G := G))) :
    ∃ v : MonoidAlgebra ℤ G,
      algebraMap (MonoidAlgebra ℤ G) (CoefficientField G) v = x ∧
      augment (G := G) v = if x ≠ 0 then 1 else 0 := by
  classical
  rcases hx with rfl | ⟨g, rfl⟩
  · exact ⟨0, by simp⟩
  · refine ⟨MonoidAlgebra.of ℤ G g, rfl, ?_⟩
    rw [if_pos (monoidHom_ne_zero monomial g)]
    exact MonoidAlgebra.lift_of 1 g

private theorem coeff_partition {r : ℕ} (y : Fin r → CoefficientField G)
    (x : CoefficientField G) (hs : ∑ k, y k = x)
    (hx : x = 0 ∨ x ∈ Set.range (monomial (G := G)))
    (hy : ∀ k, y k = 0 ∨ y k ∈ Set.range (monomial (G := G))) :
    (∀ k, y k ≠ 0 → y k = x) ∧ (x ≠ 0 → ∃ k, y k ≠ 0) := by
  classical
  obtain ⟨v, hv, hva⟩ := lift_theta x hx
  choose u hu hua using fun k => lift_theta (y k) (hy k)
  have hsum : ∑ k, u k = v := by
    apply IsFractionRing.injective (MonoidAlgebra ℤ G) (CoefficientField G)
    simpa only [map_sum, hu, hv] using hs
  have ht := congrArg (augment (G := G)) hsum
  simp only [map_sum, hua, hva, Finset.sum_boole] at ht
  have hcard : (Finset.univ.filter (fun k => y k ≠ 0)).card ≤ 1 := by
    split_ifs at ht <;> omega
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [← hs, Finset.sum_eq_single k]
    · intro j _ hj
      by_contra hne
      have he := Finset.card_le_one_iff.mp hcard
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
      exact hj he
    · simp
  · intro hn
    by_contra h
    push Not at h
    exact hn (by simpa [h] using hs.symm)

private theorem packed_separates [DecidableEq G]
    {m r : ℕ} {f : PowerSeries (CoefficientField G)}
    (hθ : InTheta f) {parts : Fin r → PowerSeries (CoefficientField G)}
    (hparts : IsDecomposition m f parts)
    (hrich : Rich (monomial (G := G)) (fun i => f.coeff i) m r)
    (S : Finset G) :
    Set.Infinite {a : ℕ | ∀ i ∈ Set.Icc a (a + m),
        ∀ j ∈ Set.Icc a (a + m), ∀ k l : Fin r, k ≠ l →
          (parts k).coeff i ≠ 0 → (parts l).coeff j ≠ 0 →
          (parts k).coeff i / (parts l).coeff j ∉ groupElement '' (S : Set G)} := by
  classical
  let ρ := monomial (G := G)
  let x (i : ℕ) := f.coeff i
  obtain ⟨hsum, hpartsθ, K, hK⟩ := hparts
  have hcoeff (n : ℕ) :
      (∀ k, (parts k).coeff n ≠ 0 → (parts k).coeff n = x n) ∧
      (x n ≠ 0 → ∃ k, (parts k).coeff n ≠ 0) := by
    apply coeff_partition (fun k => (parts k).coeff n) (x n)
    · simpa only [map_sum] using congrArg (PowerSeries.coeff n) hsum
    · exact hθ n
    · exact fun k => hpartsθ k n
  let D := K ∪ (K * S * K)
  rw [Set.infinite_iff_exists_gt]
  intro N
  obtain ⟨a, ha, v, hv, hs⟩ := hrich D (N + 1)
  have hd (i j : ℕ) (hi : i ∈ Set.Icc a (a + m)) (hj : j ∈ Set.Icc a (a + m)) :
      Nat.dist i j ≤ m := by
    obtain ⟨hi₁, hi₂⟩ := hi
    obtain ⟨hj₁, hj₂⟩ := hj
    unfold Nat.dist
    omega
  have hv' (k) : v k ∈ Set.Icc a (a + m) := ⟨(hv k).1, (hv k).2.1⟩
  choose label hl using fun k => (hcoeff (v k)).2 (hv k).2.2
  have hlabel : Function.Injective label := by
    intro i j hij
    by_contra hne
    have hlj : (parts (label i)).coeff (v j) ≠ 0 := hij.symm ▸ hl j
    have h := hK (label i) (v i) (v j) (hd _ _ (hv' i) (hv' j)) (hl i) hlj
    apply hs i j hne
    apply near_mono ρ Finset.subset_union_left
    change Near ρ K (x (v i)) (x (v j))
    rw [← (hcoeff (v i)).1 (label i) (hl i), ← (hcoeff (v j)).1 (label i) hlj]
    exact (near_div ρ hlj).mpr h
  have hsurj := Finite.injective_iff_surjective.mp hlabel
  refine ⟨a, ?_, by omega⟩
  intro i hi j hj k l hkl hxi hxj hij
  obtain ⟨u, hu⟩ := hsurj k
  obtain ⟨v₀, hv₀⟩ := hsurj l
  have hne : u ≠ v₀ := fun h => hkl (hu.symm.trans ((congrArg label h).trans hv₀))
  have hxu : (parts k).coeff (v u) ≠ 0 := hu ▸ hl u
  have hxv : (parts l).coeff (v v₀) ≠ 0 := hv₀ ▸ hl v₀
  apply hs u v₀ hne
  apply near_mono ρ Finset.subset_union_right
  change Near ρ (K * S * K) (x (v u)) (x (v v₀))
  rw [← (hcoeff (v u)).1 k hxu, ← (hcoeff (v v₀)).1 l hxv]
  exact near_trans ρ (near_trans ρ
    ((near_div ρ hxi).mpr (hK k (v u) i (hd _ _ (hv' u) hi) hxu hxi))
    ((near_div ρ hxj).mpr hij))
    ((near_div ρ hxv).mpr (hK l j (v v₀) (hd _ _ hj (hv' v₀)) hxj hxv))

private theorem rich_of_minimal [DecidableEq G]
    {f : PowerSeries (CoefficientField G)} {q : Polynomial (CoefficientField G)}
    (hθ : InTheta f) (hq : q ≠ 0)
    (hrat : ∃ p : Polynomial (CoefficientField G), q.toPowerSeries * f = p.toPowerSeries)
    {r : ℕ} (hr : 1 < r)
    (hmin : ∀ s (other : Fin s → PowerSeries (CoefficientField G)),
      IsDecomposition q.natDegree f other → r ≤ s) :
    Rich (monomial (G := G)) (fun i => f.coeff i) q.natDegree r := by
  classical
  by_contra hn
  obtain ⟨p, hp⟩ := hrat
  obtain ⟨w, hwm, b, hb₀, hbw, hrec⟩ := polynomial_rec f p q hq hp
  let P (n : ℕ) := ¬ Rich (monomial (G := G)) (fun i => f.coeff i) q.natDegree n
  have he : ∃ n, P n := ⟨r, hn⟩
  let t := Nat.find he
  have ht : t ≤ r := Nat.find_min' he hn
  have hpoor : P t := Nat.find_spec he
  have ht0 : 0 < t := by
    by_contra hh
    have heq : t = 0 := by omega
    exact hpoor (heq ▸ rich_zero monomial (fun i => f.coeff i) q.natDegree)
  let d := t - 1
  have hdt : d < t := by dsimp [d]; omega
  have hrich : Rich (monomial (G := G)) (fun i => f.coeff i) q.natDegree d :=
    not_not.mp (Nat.find_min he hdt)
  have hdpoor : P (d + 1) := by
    have hh : d + 1 = t := by dsimp [d]; omega
    rwa [hh]
  obtain ⟨C, hC, A, z, hzsum, hzθ, hzn⟩ :=
    dispersion_tail hwm hθ hb₀ hbw hrec hrich hdpoor
  by_cases hpos : 0 < d
  · obtain ⟨u, hu⟩ := attach_prefix hpos hθ hC z hzsum hzθ hzn
    have := hmin d u hu
    omega
  · have hd : d = 0 := by omega
    letI : IsEmpty (Fin d) := hd.symm ▸ (inferInstance : IsEmpty (Fin 0))
    have hz (n : ℕ) : f.coeff (A + n) = 0 := by
      have h := hzsum n
      rw [Finset.sum_of_isEmpty] at h
      exact h.symm
    obtain ⟨u, hu⟩ := attach_prefix (d := 1) (A := A) (by omega) hθ hC
      (fun _ _ => 0) (fun n => by simp [hz]) (fun _ _ => Or.inl rfl)
      (by intro k i j _ _ h; exact (h rfl).elim)
    exact (Nat.not_le_of_lt hr) (hmin 1 u hu)

end Assembly

end Separation237187

open Separation237187 in
theorem OMA.solution : type_of% @OMA.S_mo_237187.main := by
  classical
  intro G _ _ f q hθ hq hrat r parts hparts hmin S
  by_cases hr : 1 < r
  · exact packed_separates hθ hparts (rich_of_minimal hθ hq hrat hr hmin) S
  · rw [Set.infinite_iff_exists_gt]
    intro N
    refine ⟨N + 1, ?_, by omega⟩
    intro i hi j hj k l hkl
    have hk := k.isLt
    have hl := l.isLt
    exact (hkl (Fin.ext (by omega))).elim
