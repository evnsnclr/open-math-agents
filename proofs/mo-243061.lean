import OMAStatements.S_mo_243061

/-
Crux (graded Leibniz rule). For every group G and ring A in Type u, every
MulSemiringAction G A, every p q : ℕ, every f : (Fin p → G) → A and every
h : (Fin q → G) → A, write d n for inhomogeneousCochains.d (coefficientRep G A) n.
Then d (p + q) (cupCochain f h) equals the sum of
cupCochain (d p f) h transported from degree (p + 1) + q to p + q + 1,
and (-1 : ℤ)^p • cupCochain f (d q h), as functions (Fin (p + q + 1) → G) → A.
-/

open OMA.S_mo_243061 CategoryTheory
open scoped BigOperators
namespace CupProof
universe u
variable {G A : Type u} [Group G] [Ring A] [MulSemiringAction G A]

private abbrev C (G A : Type u) (n : ℕ) := (Fin n → G) → A
private abbrev HC (G A : Type u) (n : ℕ) := C G A (n + 1)

private def slice {G : Type u} {n : ℕ} (s k : ℕ) (b : s + k ≤ n)
    (g : Fin n → G) : Fin k → G :=
  fun i => g ⟨s + i.val, by omega⟩

private def erase {G : Type u} {n : ℕ} (g : Fin (n + 1) → G) (j : Fin (n + 1)) :
    Fin n → G := fun i => g (j.succAbove i)

private theorem skip_val {n : ℕ} (j : Fin (n + 1)) (i : Fin n) :
    (j.succAbove i).val = if i.val < j.val then i.val else i.val + 1 := by
  split
  · rw [Fin.succAbove_of_castSucc_lt j i (by assumption)]
    rfl
  · rw [Fin.succAbove_of_le_castSucc j i (by simpa only [Fin.le_def, Fin.val_castSucc] using Nat.le_of_not_gt ‹_›)]
    rfl

private theorem slice_erase_before {G : Type u} {n : ℕ} (g : Fin (n + 1) → G)
    (j : Fin (n + 1)) (s k : ℕ) (h : s + k ≤ j.val) :
    slice s k (by omega) (erase g j) = slice s k (by omega) g := by
  funext i
  apply congrArg g
  apply Fin.ext
  simp only [slice, erase, skip_val]
  rw [if_pos (by omega)]

private theorem slice_erase_after {G : Type u} {n : ℕ} (g : Fin (n + 1) → G)
    (j : Fin (n + 1)) (s k : ℕ) (h : j.val ≤ s) (b : s + k ≤ n) :
    slice s k b (erase g j) = slice (s + 1) k (by omega) g := by
  funext i
  apply congrArg g
  apply Fin.ext
  simp only [slice, erase, skip_val]
  rw [if_neg (by omega)]
  omega

private theorem slice_erase_inside {G : Type u} {n : ℕ} (g : Fin (n + 1) → G)
    (j : Fin (n + 1)) (s k : ℕ) (h : s ≤ j.val) (h' : j.val < s + (k + 1))
    (b : s + k ≤ n) :
    slice s k b (erase g j) =
      erase (slice s (k + 1) (by omega) g) ⟨j.val - s, by omega⟩ := by
  funext i
  apply congrArg g
  apply Fin.ext
  simp only [slice, erase, skip_val]
  by_cases hi : i.val < j.val - s
  · rw [if_pos hi, if_pos (by omega)]
  · rw [if_neg hi, if_neg (by omega)]
    omega

private def edges {n : ℕ} (g : Fin (n + 1) → G) : Fin n → G :=
  fun i => (g i.castSucc)⁻¹ * g i.succ

private def homify {n : ℕ} (f : C G A n) : HC G A n :=
  fun g => g 0 • f (edges g)

private theorem homify_injective {n : ℕ} : Function.Injective (homify (G := G) (A := A) (n := n)) := by
  intro f h e
  funext g
  have v := congrFun e (Fin.partialProd g)
  have he : edges (Fin.partialProd g) = g := funext (Fin.partialProd_right_inv g)
  simpa [homify, he] using v

private def homDiff {n : ℕ} (f : HC G A n) : HC G A (n + 1) :=
  fun g => ∑ j : Fin (n + 2), (-1 : ℤ) ^ j.val • f (erase g j)

private def homCup {p q n : ℕ} (f : HC G A p) (h : HC G A q) (g : Fin n → G)
    (b : p + q + 1 ≤ n) : A :=
  f (slice 0 (p + 1) (by omega) g) * h (slice p (q + 1) (by omega) g)

private theorem homDiff_cup {p q : ℕ} (f : HC G A p) (h : HC G A q)
    (g : Fin (p + q + 2) → G) :
    homDiff (fun t => homCup f h t (Nat.le_refl _)) g =
      homCup (homDiff f) h g (by omega) +
        (-1 : ℤ) ^ p • homCup f (homDiff h) g (by omega) := by
  let term (j : Fin (p + q + 2)) :=
    (-1 : ℤ) ^ j.val • homCup f h (erase g j) (Nat.le_refl _)
  change (∑ j, term j) = _
  have splitSum : (∑ j, term j) =
      (∑ j : Fin (p + 1), term ⟨j.val, by omega⟩) +
      (∑ j : Fin (q + 1), term ⟨p + 1 + j.val, by omega⟩) := by
    rw [← Fin.sum_congr' term (show (p + 1) + (q + 1) = p + q + 2 by omega),
      Fin.sum_univ_add]
    rfl
  rw [splitSum]
  let left (j : Fin (p + 2)) : A :=
    (-1 : ℤ) ^ j.val • f (erase (slice 0 (p + 2) (by omega) g) j) *
      h (slice (p + 1) (q + 1) (by omega) g)
  let right (j : Fin (q + 2)) : A :=
    f (slice 0 (p + 1) (by omega) g) *
      ((-1 : ℤ) ^ j.val • h (erase (slice p (q + 2) (by omega) g) j))
  have hl (j : Fin (p + 1)) : term ⟨j.val, by omega⟩ = left j.castSucc := by
    dsimp only [term, left, homCup]
    rw [slice_erase_inside g _ 0 (p + 1) (Nat.zero_le _) (by simpa using j.isLt),
      slice_erase_after g _ p (q + 1) (by change j.val ≤ p; have := j.isLt; omega)]
    rw [smul_mul_assoc]
    rfl
  have hr (j : Fin (q + 1)) :
      term ⟨p + 1 + j.val, by omega⟩ = (-1 : ℤ) ^ p • right j.succ := by
    dsimp only [term, right, homCup]
    rw [slice_erase_before g _ 0 (p + 1) (by change 0 + (p + 1) ≤ p + 1 + j.val; omega),
      slice_erase_inside g _ p (q + 1) (by change p ≤ p + 1 + j.val; omega)
        (by change p + 1 + j.val < p + (q + 1 + 1); omega)]
    have hi : (⟨p + 1 + j.val - p, by omega⟩ : Fin (q + 2)) = j.succ := by
      apply Fin.ext
      simp
      omega
    rw [hi, mul_smul_comm, smul_smul, ← pow_add]
    congr 2
    simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
  have hlr : left (Fin.last (p + 1)) + (-1 : ℤ) ^ p • right 0 = 0 := by
    have h1 : erase (slice 0 (p + 2) (by omega) g) (Fin.last (p + 1)) =
        slice 0 (p + 1) (by omega) g := by
      funext i
      apply congrArg g
      apply Fin.ext
      simp only [erase, slice, skip_val, Fin.val_last]
      rw [if_pos i.isLt]
    have h2 : erase (slice p (q + 2) (by omega) g) 0 =
        slice (p + 1) (q + 1) (by omega) g := by
      funext i
      apply congrArg g
      apply Fin.ext
      simp [erase, slice, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    simp only [left, right, h1, h2, Fin.val_last, Fin.val_zero, pow_zero, one_zsmul,
      pow_succ, mul_neg_one, neg_zsmul, neg_mul, smul_mul_assoc, neg_add_cancel]
  have sl : homCup (homDiff f) h g (by omega) = ∑ j, left j := by
    simp only [homCup, homDiff, left, Finset.sum_mul]
  have sr : homCup f (homDiff h) g (by omega) = ∑ j, right j := by
    simp only [homCup, homDiff, right, Finset.mul_sum]
  simp only [hl, hr, sl, sr]
  rw [Fin.sum_univ_castSucc left, Fin.sum_univ_succ right, smul_add, ← Finset.smul_sum]
  rw [show left (Fin.last (p + 1)) = -(((-1 : ℤ) ^ p) • right 0) by
    exact eq_neg_of_add_eq_zero_left hlr]
  abel

private abbrev dC (n : ℕ) (f : C G A n) : C G A (n + 1) :=
  inhomogeneousCochains.d (coefficientRep G A) n f

private theorem dC_apply {n : ℕ} (f : C G A n) (g : Fin (n + 1) → G) :
    dC n f g = g 0 • f (Fin.tail g) +
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ (j.val + 1) • f (j.contractNth (· * ·) g) := by
  change (inhomogeneousCochains.d (coefficientRep G A) n).hom f g = _
  rw [inhomogeneousCochains.d_hom_apply]
  rfl

private theorem edges_erase_zero {n : ℕ} (g : Fin (n + 2) → G) :
    edges (erase g 0) = Fin.tail (edges g) := by
  funext i
  simp only [edges, erase, Fin.succAbove_zero, Fin.tail, Fin.castSucc_succ]

private theorem edges_erase_succ {n : ℕ} (g : Fin (n + 2) → G) (j : Fin (n + 1)) :
    edges (erase g j.succ) = j.contractNth (· * ·) (edges g) := by
  funext k
  rcases lt_trichotomy k.val j.val with h | h | h
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ h]
    have h₁ : j.succ.succAbove k.castSucc = k.castSucc.castSucc := by
      apply Fin.succAbove_of_castSucc_lt
      simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      omega
    have h₂ : j.succ.succAbove k.succ = k.succ.castSucc := by
      apply Fin.succAbove_of_castSucc_lt
      simpa only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Nat.add_lt_add_iff_right] using h
    simp only [edges, erase, h₁, h₂, Fin.castSucc_succ]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ h]
    have h₁ : j.succ.succAbove k.castSucc = k.castSucc.castSucc := by
      apply Fin.succAbove_of_castSucc_lt
      simp only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc]
      omega
    have h₂ : j.succ.succAbove k.succ = k.succ.succ := by
      apply Fin.succAbove_of_le_castSucc
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc, h, le_refl]
    simp only [edges, erase, h₁, h₂, Fin.castSucc_succ, mul_assoc, mul_inv_cancel_left]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ h]
    have h₁ : j.succ.succAbove k.castSucc = k.castSucc.succ := by
      apply Fin.succAbove_of_le_castSucc
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    have h₂ : j.succ.succAbove k.succ = k.succ.succ := by
      apply Fin.succAbove_of_le_castSucc
      simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
      omega
    simp only [edges, erase, h₁, h₂, Fin.castSucc_succ]

private theorem homify_dC {n : ℕ} (f : C G A n) :
    homify (dC n f) = homDiff (homify f) := by
  funext g
  rw [homDiff, Fin.sum_univ_succ]
  simp only [homify, dC_apply, smul_add, Finset.smul_sum, pow_zero, one_zsmul, Fin.val_zero,
    edges_erase_zero, edges_erase_succ, Fin.val_succ]
  congr 1
  · rw [← mul_smul]
    congr 1
    simp [erase, edges]
  · apply Finset.sum_congr rfl
    intro j _
    have hj : erase g j.succ 0 = g 0 := by
      unfold erase
      rw [Fin.succAbove_of_castSucc_lt]
      · rfl
      · simp [Fin.lt_def]
    rw [hj, smul_comm]

private theorem homify_cup {p q : ℕ} (f : C G A p) (h : C G A q)
    (g : Fin (p + q + 1) → G) :
    homify (cupCochain f h) g = homCup (homify f) (homify h) g (le_refl _) := by
  let a := slice 0 (p + 1) (by omega) g
  let b := slice p (q + 1) (by omega) g
  have hp : g 0 * (List.ofFn (edges a)).prod = b 0 := by
    have he := congrFun (Fin.partialProd_left_inv a) (Fin.last p)
    change a 0 * Fin.partialProd (edges a) (Fin.last p) = a (Fin.last p) at he
    simpa [Fin.partialProd, List.take_of_length_le, a, b, slice] using he
  have ha : (fun i : Fin p => edges g (Fin.castAdd q i)) = edges a := by
    funext i
    simp only [edges, a, slice]
    congr 3 <;> apply Fin.ext <;> simp
  have hb : (fun i : Fin q => edges g (Fin.natAdd p i)) = edges b := by
    funext i
    rfl
  change g 0 • (f _ * (_ • h _)) = (a 0 • f (edges a)) * (b 0 • h (edges b))
  rw [show (fun i : Fin p => edges g (Fin.castAdd q i)) = edges a from ha,
    show (fun i : Fin q => edges g (Fin.natAdd p i)) = edges b from hb,
    smul_mul', ← mul_smul, hp]
  rfl

private def castC {m n : ℕ} (e : m = n) (f : C G A m) : C G A n :=
  e ▸ f

private theorem homify_cast_cup {p q m : ℕ} (e : p + q = m)
    (f : C G A p) (h : C G A q) (g : Fin (m + 1) → G) :
    homify (castC e (cupCochain f h)) g = homCup (homify f) (homify h) g (by omega) := by
  subst m
  exact homify_cup f h g

private theorem cup_leibniz {p q : ℕ} (f : C G A p) (h : C G A q) :
    dC (p + q) (cupCochain f h) =
      castC (Nat.succ_add p q) (cupCochain (dC p f) h) +
        (-1 : ℤ) ^ p • cupCochain f (dC q h) := by
  apply homify_injective
  funext g
  rw [homify_dC]
  have hf : homify (cupCochain f h) = fun t => homCup (homify f) (homify h) t (le_refl _) :=
    funext (homify_cup f h)
  rw [hf, homDiff_cup, ← homify_dC, ← homify_dC]
  simp only [homify, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (g 0)]
  change _ = homify (castC (Nat.succ_add p q) (cupCochain (dC p f) h)) g +
    (-1 : ℤ) ^ p • homify (cupCochain f (dC q h)) g
  rw [homify_cast_cup, homify_cup]

private theorem dC_one : dC (G := G) 0 (fun _ => (1 : A)) = 0 := by
  funext g
  simp [dC_apply, Fin.sum_univ_one]

private theorem slice_slice {G : Type u} {n : ℕ} (g : Fin n → G)
    {t l s k : ℕ} (b : t + l ≤ n) (c : s + k ≤ l) :
    slice s k c (slice t l b g) = slice (t + s) k (by omega) g := by
  funext i
  apply congrArg g
  apply Fin.ext
  simp [slice, Nat.add_assoc]

private theorem slice_all {G : Type u} {n : ℕ} (g : Fin n → G) :
    slice 0 n (by omega) g = g := by
  funext i
  apply congrArg g
  apply Fin.ext
  simp [slice]

private theorem cup_one_left {p : ℕ} (f : C G A p) :
    castC (Nat.zero_add p) (cupCochain (fun _ => 1) f) = f := by
  apply homify_injective
  funext g
  rw [homify_cast_cup]
  simp [homCup, slice_all, homify, smul_one]

private theorem cup_one_right {p : ℕ} (f : C G A p) :
    cupCochain f (fun _ : Fin 0 → G => 1) = f := by
  apply homify_injective
  funext g
  rw [homify_cup]
  simp [homCup, slice_all, homify, smul_one]

private theorem cup_assoc {p q r : ℕ} (f : C G A p) (h : C G A q) (k : C G A r) :
    castC (Nat.add_assoc p q r) (cupCochain (cupCochain f h) k) = cupCochain f (cupCochain h k) := by
  apply homify_injective
  funext g
  rw [homify_cast_cup, homify_cup]
  simp only [homCup, homify_cup, slice_slice, mul_assoc]
  have hs : slice (0 + p) (q + 1) (by omega) g = slice p (q + 1) (by omega) g := by
    funext i
    apply congrArg g
    apply Fin.ext
    simp [slice]
  rw [hs]
  rfl

private noncomputable abbrev K (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A] :=
  groupCohomology.inhomogeneousCochains (coefficientRep G A)
private noncomputable abbrev Z (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A] (n : ℕ) :=
  groupCohomology.cocycles (coefficientRep G A) n
private noncomputable abbrev H (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A] (n : ℕ) :=
  groupCohomology (coefficientRep G A) n
private noncomputable abbrev incl {n : ℕ} (z : Z G A n) : C G A n :=
  (groupCohomology.iCocycles (coefficientRep G A) n).hom z
private noncomputable abbrev pi {n : ℕ} (z : Z G A n) : H G A n :=
  (groupCohomology.π (coefficientRep G A) n).hom z
private noncomputable abbrev boundary (n : ℕ) (f : C G A n) : Z G A (n + 1) :=
  groupCohomology.toCocycles (coefficientRep G A) n (n + 1) f

private theorem incl_injective {n : ℕ} :
    Function.Injective (incl (G := G) (A := A) (n := n)) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

private theorem pi_surjective {n : ℕ} :
    Function.Surjective (pi (G := G) (A := A) (n := n)) := by
  intro x
  exact groupCohomology_induction_on (A := coefficientRep G A) x (fun z => ⟨z, rfl⟩)

private theorem dC_incl {n : ℕ} (z : Z G A n) : dC n (incl z) = 0 := by
  have h := (K G A).iCycles_d n (n + 1)
  rw [groupCohomology.inhomogeneousCochains.d_def] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) z

private theorem incl_boundary {n : ℕ} (f : C G A n) : incl (boundary n f) = dC n f := by
  have h := (K G A).toCycles_i n (n + 1)
  rw [groupCohomology.inhomogeneousCochains.d_def] at h
  exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom h) f

private theorem pi_boundary {n : ℕ} (f : C G A n) : pi (boundary n f) = 0 :=
  DFunLike.congr_fun (congrArg ModuleCat.Hom.hom ((K G A).toCycles_comp_homologyπ n (n + 1))) f

private theorem exists_toCycles_of_pi_eq_zero {n : ℕ} (z : Z G A n) (hz : pi z = 0) :
    ∃ f : (K G A).X ((ComplexShape.up ℕ).prev n),
      (K G A).toCycles ((ComplexShape.up ℕ).prev n) n f = z := by
  let i := (ComplexShape.up ℕ).prev n
  let S := ShortComplex.mk ((K G A).toCycles i n) ((K G A).homologyπ n)
    ((K G A).toCycles_comp_homologyπ i n)
  have hS : S.Exact := S.exact_of_g_is_cokernel ((K G A).homologyIsCokernel i n rfl)
  exact (S.moduleCat_exact_iff.mp hS) z hz

private theorem pi_zero_degree (z : Z G A 0) (hz : pi z = 0) : z = 0 := by
  obtain ⟨f, hf⟩ := exists_toCycles_of_pi_eq_zero z hz
  have he := (K G A).toCycles_eq_zero
    (i := (ComplexShape.up ℕ).prev 0) (j := 0) (by simp [ComplexShape.up])
  rw [he] at hf
  exact hf.symm

private theorem pi_zero_succ {n : ℕ} (z : Z G A (n + 1)) (hz : pi z = 0) :
    ∃ f : C G A n, boundary n f = z := by
  have e : (ComplexShape.up ℕ).prev (n + 1) = n := (ComplexShape.up ℕ).prev_eq' rfl
  have h := exists_toCycles_of_pi_eq_zero z hz
  rw [e] at h
  exact h

private theorem kill_boundary {m n : ℕ} (e : m + 1 = n) (a : ℤ) (f : C G A m)
    (z : Z G A n) (hz : incl z = a • castC e (dC m f)) : pi z = 0 := by
  subst n
  have h : z = a • boundary m f := by
    apply incl_injective
    rw [show incl (a • boundary m f) = a • incl (boundary m f) from map_zsmul _ _ _,
      incl_boundary]
    exact hz
  rw [h]
  change ((groupCohomology.π (coefficientRep G A) (m + 1)).hom) (a • boundary m f) = 0
  rw [map_zsmul, show ((groupCohomology.π (coefficientRep G A) (m + 1)).hom) (boundary m f) = 0
    from pi_boundary f, smul_zero]

private theorem cast_cochain_zero {m n : ℕ} (e : m = n) :
    castC e (0 : C G A m) = 0 := by
  subst n
  rfl

private theorem castC_symm {m n : ℕ} (e : m = n) (f : C G A m) :
    castC e.symm (castC e f) = f := by
  subst n
  rfl

private theorem cup_zero_left {p q : ℕ} (h : C G A q) :
    cupCochain (0 : C G A p) h = 0 := by
  funext g
  simp [cupCochain]
private theorem cup_zero_right {p q : ℕ} (f : C G A p) :
    cupCochain f (0 : C G A q) = 0 := by
  funext g
  simp [cupCochain]

private noncomputable def mulZ {p q : ℕ} (x : Z G A p) (y : Z G A q) : Z G A (p + q) :=
  groupCohomology.cocyclesMk (cupCochain (incl x) (incl y)) (by
    change dC (p + q) (cupCochain (incl x) (incl y)) = 0
    rw [cup_leibniz, dC_incl, dC_incl, cup_zero_left, cup_zero_right, cast_cochain_zero,
      smul_zero, add_zero])

private theorem incl_mulZ {p q : ℕ} (x : Z G A p) (y : Z G A q) :
    incl (mulZ x y) = cupCochain (incl x) (incl y) := by
  unfold mulZ
  apply groupCohomology.iCocycles_mk

private noncomputable def oneZ : Z G A 0 :=
  groupCohomology.cocyclesMk (fun _ => 1) dC_one

private theorem incl_oneZ : incl (oneZ (G := G) (A := A)) = fun _ => 1 :=
  groupCohomology.iCocycles_mk _ dC_one

private theorem mulZ_zero_left {p q : ℕ} (y : Z G A q) : mulZ (0 : Z G A p) y = 0 := by
  apply incl_injective
  rw [incl_mulZ]
  simp [cup_zero_left]

private theorem mulZ_zero_right {p q : ℕ} (x : Z G A p) : mulZ x (0 : Z G A q) = 0 := by
  apply incl_injective
  rw [incl_mulZ]
  simp [cup_zero_right]

private theorem mulZ_add_left {p q : ℕ} (x x' : Z G A p) (y : Z G A q) :
    mulZ (x + x') y = mulZ x y + mulZ x' y := by
  apply incl_injective
  rw [incl_mulZ, show incl (x + x') = incl x + incl x' from map_add _ _ _,
    show incl (mulZ x y + mulZ x' y) = incl (mulZ x y) + incl (mulZ x' y) from map_add _ _ _,
    incl_mulZ, incl_mulZ]
  funext g
  simp [cupCochain, add_mul]

private theorem mulZ_add_right {p q : ℕ} (x : Z G A p) (y y' : Z G A q) :
    mulZ x (y + y') = mulZ x y + mulZ x y' := by
  apply incl_injective
  rw [incl_mulZ, show incl (y + y') = incl y + incl y' from map_add _ _ _,
    show incl (mulZ x y + mulZ x y') = incl (mulZ x y) + incl (mulZ x y') from map_add _ _ _,
    incl_mulZ, incl_mulZ]
  funext g
  simp [cupCochain, smul_add, mul_add]

private theorem pi_mulZ_zero_left {p q : ℕ} (x : Z G A p) (y : Z G A q) (hx : pi x = 0) :
    pi (mulZ x y) = 0 := by
  cases p with
  | zero => rw [pi_zero_degree x hx, mulZ_zero_left]; exact map_zero _
  | succ p =>
    obtain ⟨f, rfl⟩ := pi_zero_succ x hx
    apply kill_boundary (Nat.succ_add p q).symm 1 (cupCochain f (incl y))
    rw [incl_mulZ, incl_boundary, one_zsmul, cup_leibniz, dC_incl, cup_zero_right,
      smul_zero, add_zero]
    rw [castC_symm]

private theorem pi_mulZ_zero_right {p q : ℕ} (x : Z G A p) (y : Z G A q) (hy : pi y = 0) :
    pi (mulZ x y) = 0 := by
  cases q with
  | zero => rw [pi_zero_degree y hy, mulZ_zero_right]; exact map_zero _
  | succ q =>
    obtain ⟨h, rfl⟩ := pi_zero_succ y hy
    apply kill_boundary (m := p + q) rfl ((-1 : ℤ) ^ p) (cupCochain (incl x) h)
    rw [incl_mulZ, incl_boundary, cup_leibniz, dC_incl x, cup_zero_left, cast_cochain_zero, zero_add]
    change _ = (-1 : ℤ) ^ p • ((-1 : ℤ) ^ p • cupCochain (incl x) (dC q h))
    rw [smul_smul, ← mul_pow]
    simp

private noncomputable def mulZLeft {p q : ℕ} (y : Z G A q) :
    Z G A p →+ Z G A (p + q) where
  toFun x := mulZ x y
  map_zero' := mulZ_zero_left y
  map_add' x x' := mulZ_add_left x x' y

private noncomputable def mulZRight {p q : ℕ} (x : Z G A p) :
    Z G A q →+ Z G A (p + q) where
  toFun y := mulZ x y
  map_zero' := mulZ_zero_right x
  map_add' y y' := mulZ_add_right x y y'

private theorem pi_sub {n : ℕ} (x y : Z G A n) : pi (x - y) = pi x - pi y :=
  map_sub _ _ _

private theorem pi_mulZ_congr_left {p q : ℕ} (x x' : Z G A p) (y : Z G A q)
    (h : pi x = pi x') : pi (mulZ x y) = pi (mulZ x' y) := by
  apply sub_eq_zero.mp
  rw [← pi_sub]
  change pi (mulZLeft y x - mulZLeft y x') = 0
  rw [← map_sub]
  exact pi_mulZ_zero_left (x - x') y (by rw [pi_sub, h, sub_self])

private theorem pi_mulZ_congr_right {p q : ℕ} (x : Z G A p) (y y' : Z G A q)
    (h : pi y = pi y') : pi (mulZ x y) = pi (mulZ x y') := by
  apply sub_eq_zero.mp
  rw [← pi_sub]
  change pi (mulZRight x y - mulZRight x y') = 0
  rw [← map_sub]
  exact pi_mulZ_zero_right x (y - y') (by rw [pi_sub, h, sub_self])

private noncomputable def rep {p : ℕ} (x : H G A p) : Z G A p :=
  Function.surjInv pi_surjective x

private theorem pi_rep {p : ℕ} (x : H G A p) : pi (rep x) = x :=
  Function.rightInverse_surjInv pi_surjective x

private noncomputable def mulH {p q : ℕ} (x : H G A p) (y : H G A q) : H G A (p + q) :=
  pi (mulZ (rep x) (rep y))

private theorem mulH_pi {p q : ℕ} (x : Z G A p) (y : Z G A q) :
    mulH (pi x) (pi y) = pi (mulZ x y) := by
  unfold mulH
  rw [pi_mulZ_congr_left (rep (pi x)) x _ (pi_rep (pi x)),
    pi_mulZ_congr_right x (rep (pi y)) y (pi_rep (pi y))]

private theorem pi_zero {n : ℕ} : pi (0 : Z G A n) = 0 := map_zero _

private theorem pi_add {n : ℕ} (x y : Z G A n) : pi (x + y) = pi x + pi y :=
  map_add _ _ _

private noncomputable abbrev grade (G A : Type u) [Group G] [Ring A] [MulSemiringAction G A]
    (n : ℕ) : Type u := H G A n

private theorem sigma_pi_eq {m n : ℕ} (e : m = n) (x : Z G A m) (y : Z G A n)
    (h : castC e (incl x) = incl y) :
    (⟨m, pi x⟩ : GradedMonoid (grade G A)) = ⟨n, pi y⟩ := by
  subst n
  exact congrArg (fun z : Z G A m => (⟨m, pi z⟩ : GradedMonoid (grade G A))) (incl_injective h)

private noncomputable def cupRing : DirectSum.GRing (grade G A) := by
  letI one : GradedMonoid.GOne (grade G A) := ⟨pi oneZ⟩
  letI mul : GradedMonoid.GMul (grade G A) := ⟨mulH⟩
  exact {
    toGOne := one
    toGMul := mul
    gnpow := GradedMonoid.GMonoid.gnpowRec
    gnpow_zero' := GradedMonoid.GMonoid.gnpowRec_zero
    gnpow_succ' := GradedMonoid.GMonoid.gnpowRec_succ
    one_mul := by
      rintro ⟨p, x⟩
      obtain ⟨x, rfl⟩ := pi_surjective x
      change (⟨0 + p, mulH (pi oneZ) (pi x)⟩ : GradedMonoid (grade G A)) = ⟨p, pi x⟩
      rw [mulH_pi]
      apply sigma_pi_eq (Nat.zero_add p)
      rw [incl_mulZ, incl_oneZ, cup_one_left]
    mul_one := by
      rintro ⟨p, x⟩
      obtain ⟨x, rfl⟩ := pi_surjective x
      change (⟨p + 0, mulH (pi x) (pi oneZ)⟩ : GradedMonoid (grade G A)) = ⟨p, pi x⟩
      rw [mulH_pi]
      apply sigma_pi_eq rfl
      change incl (mulZ x oneZ) = incl x
      rw [incl_mulZ, incl_oneZ, cup_one_right]
    mul_assoc := by
      rintro ⟨p, x⟩ ⟨q, y⟩ ⟨r, z⟩
      obtain ⟨x, rfl⟩ := pi_surjective x
      obtain ⟨y, rfl⟩ := pi_surjective y
      obtain ⟨z, rfl⟩ := pi_surjective z
      change (⟨(p + q) + r, mulH (mulH (pi x) (pi y)) (pi z)⟩ : GradedMonoid (grade G A)) =
        ⟨p + (q + r), mulH (pi x) (mulH (pi y) (pi z))⟩
      simp only [mulH_pi]
      apply sigma_pi_eq (Nat.add_assoc p q r)
      simp only [incl_mulZ, cup_assoc]
    mul_zero := by
      intro p q x
      obtain ⟨x, rfl⟩ := pi_surjective x
      change mulH (pi x) (0 : H G A q) = 0
      simpa only [pi_zero, mulZ_zero_right] using mulH_pi x (0 : Z G A q)
    zero_mul := by
      intro p q y
      obtain ⟨y, rfl⟩ := pi_surjective y
      change mulH (0 : H G A p) (pi y) = 0
      simpa only [pi_zero, mulZ_zero_left] using mulH_pi (0 : Z G A p) y
    mul_add := by
      intro p q x y z
      obtain ⟨x, rfl⟩ := pi_surjective x
      obtain ⟨y, rfl⟩ := pi_surjective y
      obtain ⟨z, rfl⟩ := pi_surjective z
      change mulH (pi x) (pi y + pi z) = mulH (pi x) (pi y) + mulH (pi x) (pi z)
      rw [← pi_add y z, mulH_pi, mulH_pi, mulH_pi, mulZ_add_right, pi_add]
    add_mul := by
      intro p q x y z
      obtain ⟨x, rfl⟩ := pi_surjective x
      obtain ⟨y, rfl⟩ := pi_surjective y
      obtain ⟨z, rfl⟩ := pi_surjective z
      change mulH (pi x + pi y) (pi z) = mulH (pi x) (pi z) + mulH (pi y) (pi z)
      rw [← pi_add x y, mulH_pi, mulH_pi, mulH_pi, mulZ_add_left, pi_add]
    natCast n := n • pi oneZ
    natCast_zero := zero_nsmul _
    natCast_succ n := succ_nsmul _ _
    intCast z := z • pi oneZ
    intCast_ofNat := natCast_zsmul _
    intCast_negSucc_ofNat := negSucc_zsmul _
  }

end CupProof

theorem OMA.solution : type_of% @OMA.S_mo_243061.main := by
  intro G A _ _ _ _
  refine ⟨CupProof.cupRing, ⟨⟨CupProof.oneZ, ?_, rfl⟩, ?_⟩⟩
  · intro g
    exact congrFun CupProof.incl_oneZ g
  · intro p q x y
    exact ⟨CupProof.mulZ x y, fun g => congrFun (CupProof.incl_mulZ x y) g, (CupProof.mulH_pi x y).symm⟩
