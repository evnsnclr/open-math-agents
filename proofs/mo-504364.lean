import OMAStatements.S_mo_504364

/-
Crux. For every g : G, its order and centralizer size satisfy
  (orderOf g = 1 ∧ Nat.card (Subgroup.centralizer ({g} : Set G)) = 60) ∨
  (orderOf g = 2 ∧ Nat.card (Subgroup.centralizer ({g} : Set G)) = 4) ∨
  (orderOf g = 3 ∧ Nat.card (Subgroup.centralizer ({g} : Set G)) = 3) ∨
  (orderOf g = 5 ∧ Nat.card (Subgroup.centralizer ({g} : Set G)) = 5).
-/

open scoped BigOperators
open Module

namespace OMA.S_mo_504364

def posOrder {K : Type*} [Group K] [DecidableEq K] (x : K) : ℕ :=
  if x = 1 then 1 else if x ^ 2 = 1 then 2 else if x ^ 3 = 1 then 3
  else if x ^ 5 = 1 then 5 else 0

lemma orderOf_posOrder {K : Type*} [Group K] [DecidableEq K] (x : K)
    (hx : posOrder x ≠ 0) : orderOf x = posOrder x := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  unfold posOrder at *
  split_ifs at hx ⊢ with h₁ h₂ h₃ h₅
  · simp [h₁]
  · exact orderOf_eq_prime h₂ h₁
  · exact orderOf_eq_prime h₃ h₁
  · exact orderOf_eq_prime h₅ h₁
  · contradiction

def block : Subgroup G where
  carrier := {g | ∀ i : Fin 5, (g.val i : ℕ) < 3 ↔ (i : ℕ) < 3}
  one_mem' := by intro i; rfl
  mul_mem' := by
    intro a b ha hb i
    exact (ha (b.val i)).trans (hb i)
  inv_mem' := by
    intro a ha i
    simpa using (ha (a.val.symm i)).symm

instance : DecidablePred (· ∈ block) := fun g =>
  inferInstanceAs (Decidable (∀ i : Fin 5, (g.val i : ℕ) < 3 ↔ (i : ℕ) < 3))

def blockElt (a : Fin 3) (b : Fin 2) : G := cycle123 ^ (a : ℕ) * swap12swap45 ^ (b : ℕ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma block_classify : ∀ g : G, g ∈ block ↔ ∃ (a : Fin 3) (b : Fin 2), blockElt a b = g := by
  decide +kernel

lemma H_eq_block : H = block := by
  apply le_antisymm
  · apply (Subgroup.closure_le block).2
    simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
    change cycle123 ∈ block ∧ swap12swap45 ∈ block
    exact ⟨by decide +kernel, by decide +kernel⟩
  · intro g hg
    obtain ⟨a, b, rfl⟩ := (block_classify g).mp hg
    apply H.mul_mem
    · apply H.pow_mem
      exact Subgroup.subset_closure (by simp)
    · apply H.pow_mem
      exact Subgroup.subset_closure (by simp)


def centralizerCount {K : Type*} [Group K] [DecidableEq K] [Fintype K] (x : K) : ℕ :=
  (Finset.univ.filter fun y : K => y * x = x * y).card

lemma centralizer_eq_count {K : Type*} [Group K] [DecidableEq K] [Fintype K] (x : K) :
    Nat.card (Subgroup.centralizer ({x} : Set K)) = centralizerCount x := by
  classical
  let E : Subgroup.centralizer ({x} : Set K) ≃
      {y : K // y ∈ Finset.univ.filter (fun y : K => y * x = x * y)} :=
    Equiv.subtypeEquivRight fun y => by
      simp [Subgroup.mem_centralizer_singleton_iff, eq_comm]
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma gProfile : ∀ g : G,
    (posOrder g = 1 ∧ centralizerCount g = 60) ∨
    (posOrder g = 2 ∧ centralizerCount g = 4) ∨
    (posOrder g = 3 ∧ centralizerCount g = 3) ∨
    (posOrder g = 5 ∧ centralizerCount g = 5) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma blockProfile : ∀ h : block,
    (posOrder h = 1 ∧ centralizerCount h = 6) ∨
    (posOrder h = 2 ∧ centralizerCount h = 2) ∨
    (posOrder h = 3 ∧ centralizerCount h = 3) := by
  decide +kernel

lemma full_gProfile (g : G) :
    (orderOf g = 1 ∧ Nat.card (Subgroup.centralizer ({g} : Set G)) = 60) ∨
    (orderOf g = 2 ∧ Nat.card (Subgroup.centralizer ({g} : Set G)) = 4) ∨
    (orderOf g = 3 ∧ Nat.card (Subgroup.centralizer ({g} : Set G)) = 3) ∨
    (orderOf g = 5 ∧ Nat.card (Subgroup.centralizer ({g} : Set G)) = 5) := by
  have hp := gProfile g
  have hne : posOrder g ≠ 0 := by rcases hp with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [h]
  simpa only [orderOf_posOrder g hne, centralizer_eq_count] using hp

lemma block_fullProfile (h : block) :
    (orderOf h = 1 ∧ Nat.card (Subgroup.centralizer ({h} : Set block)) = 6) ∨
    (orderOf h = 2 ∧ Nat.card (Subgroup.centralizer ({h} : Set block)) = 2) ∨
    (orderOf h = 3 ∧ Nat.card (Subgroup.centralizer ({h} : Set block)) = 3) := by
  have hp := blockProfile h
  have hne : posOrder h ≠ 0 := by rcases hp with (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> simp [h]
  simpa only [orderOf_posOrder h hne, centralizer_eq_count] using hp

lemma full_hProfile (h : H) :
    (orderOf h = 1 ∧ Nat.card (Subgroup.centralizer ({h} : Set H)) = 6) ∨
    (orderOf h = 2 ∧ Nat.card (Subgroup.centralizer ({h} : Set H)) = 2) ∨
    (orderOf h = 3 ∧ Nat.card (Subgroup.centralizer ({h} : Set H)) = 3) := by
  revert h
  rw [H_eq_block]
  exact block_fullProfile


def rhoAt (i : Fin 3) (n : ℕ) : ℤ :=
  let values : Fin 3 → ℤ :=
    match n with
    | 1 => ![1, 1, 2]
    | 2 => ![1, -1, 0]
    | 3 => ![1, 1, -1]
    | _ => 0
  values i

def chiAt (i : Fin 3) (n : ℕ) : ℤ :=
  let values : Fin 3 → ℤ :=
    match n with
    | 1 => ![1, 4, 5]
    | 2 => ![1, 0, 1]
    | 3 => ![1, 1, -1]
    | 5 => ![1, -1, 0]
    | _ => 0
  values i

lemma rho_cast (i : Fin 3) (h : H) : rho i h = (rhoAt i (orderOf h) : ℂ) := by
  rcases full_hProfile h with (⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩) <;>
    fin_cases i <;> simp [rho, rhoAt, ho]

lemma chi_cast (i : Fin 3) (g : G) : chi i g = (chiAt i (orderOf g) : ℂ) := by
  rcases full_gProfile g with (⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩ | ⟨ho, _⟩) <;>
    fin_cases i <;> simp [chi, chiAt, ho]

lemma inner_int_table {K : Type} [Fintype K] (f g : K → ℤ) :
    characterInner (fun x => (f x : ℂ)) (fun x => (g x : ℂ)) =
      ((∑ x, f x * g x : ℤ) : ℂ) / (Fintype.card K : ℂ) := by
  unfold characterInner
  dsimp only
  rw [Subsingleton.elim (Fintype.ofFinite K) (inferInstance : Fintype K)]
  simp [Int.cast_sum, Int.cast_mul]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma chiGramInt : ∀ i j : Fin 3,
    (∑ x : G, chiAt i (posOrder x) * chiAt j (posOrder x)) = if i = j then 60 else 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma rhoGramInt : ∀ i j : Fin 3,
    (∑ x : block, rhoAt i (posOrder x) * rhoAt j (posOrder x)) = if i = j then 6 else 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma gramChi (i j : Fin 3) : characterInner (chi i) (chi j) = if i = j then 1 else 0 := by
  have order_x (x : G) : orderOf x = posOrder x := by
    apply orderOf_posOrder
    rcases gProfile x with (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> simp [hx]
  have tr (i : Fin 3) : chi i = fun x => (chiAt i (posOrder x) : ℂ) :=
    funext fun x => (chi_cast i x).trans (by rw [order_x])
  have hc : Fintype.card G = 60 := by decide +kernel
  rw [tr i, tr j, inner_int_table, chiGramInt, hc]
  split <;> norm_num

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma gramRho (i j : Fin 3) : characterInner (rho i) (rho j) = if i = j then 1 else 0 := by
  have tr (i : Fin 3) : rho i = fun x => (rhoAt i (orderOf x) : ℂ) := funext (rho_cast i)
  rw [tr i, tr j, H_eq_block]
  have order_x (x : block) : orderOf x = posOrder x := by
    apply orderOf_posOrder
    rcases blockProfile x with (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> simp [hx]
  have hc : Fintype.card block = 6 := by decide +kernel
  simp_rw [order_x]
  rw [inner_int_table, rhoGramInt, hc]
  split <;> norm_num


def kernelValue (m n : ℕ) : ℤ :=
  ∑ i : Fin 3, rhoAt i m * chiAt i n

lemma integral_div_of_dvd {v : ℤ} {n : ℕ} (hn : n ≠ 0) (h : (n : ℤ) ∣ v) :
    IsIntegral ℤ ((v : ℂ) / (n : ℂ)) := by
  obtain ⟨a, rfl⟩ := h
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [Int.cast_mul, Int.cast_natCast, mul_comm, mul_div_assoc, div_self hnC, mul_one]
  exact isIntegral_intCast a

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma kernel_conditions (h : H) (g : G) :
    let μ := ∑ i : Fin 3, rho i h * chi i g
    (¬ ((3 ∣ orderOf h) ↔ (3 ∣ orderOf g)) → μ = 0) ∧
    IsIntegral ℤ (μ / (centralizerThreePart h : ℂ)) ∧
    IsIntegral ℤ (μ / (centralizerThreePart g : ℂ)) := by
  let v := kernelValue (orderOf h) (orderOf g)
  have hv : (∑ i : Fin 3, rho i h * chi i g) = (v : ℂ) := by
    simp only [v, kernelValue, rho_cast, chi_cast, Int.cast_sum, Int.cast_mul]
  have ht :
      (¬ ((3 ∣ orderOf h) ↔ (3 ∣ orderOf g)) → v = 0) ∧
      ((centralizerThreePart h : ℤ) ∣ v) ∧ ((centralizerThreePart g : ℤ) ∣ v) := by
    dsimp only [v, centralizerThreePart]
    rcases full_hProfile h with (⟨ho, hc⟩ | ⟨ho, hc⟩ | ⟨ho, hc⟩) <;>
      rcases full_gProfile g with (⟨go, gc⟩ | ⟨go, gc⟩ | ⟨go, gc⟩ | ⟨go, gc⟩) <;>
      rw [ho, go, hc, gc] <;> decide +kernel
  dsimp only
  rw [hv]
  have hn {K : Type} [Group K] (x : K) : centralizerThreePart x ≠ 0 := by
    unfold centralizerThreePart
    exact pow_ne_zero _ (by decide)
  exact ⟨fun hsep => by simp [ht.1 hsep], integral_div_of_dvd (hn h) ht.2.1,
    integral_div_of_dvd (hn g) ht.2.2⟩

noncomputable def pairing (K : Type) [Finite K] :
    (K → ℂ) →ₗ[ℤ] (K → ℂ) →ₗ[ℤ] ℂ :=
  LinearMap.mk₂ ℤ characterInner
    (by intros; simp [characterInner, add_mul, Finset.sum_add_distrib, add_div])
    (by
      intros
      simp only [characterInner, Pi.smul_apply, zsmul_eq_mul, mul_assoc,
        ← Finset.mul_sum, ← mul_div_assoc])
    (by intros; simp [characterInner, mul_add, Finset.sum_add_distrib, add_div])
    (by
      intros
      simp only [characterInner, Pi.smul_apply, star_zsmul, mul_smul_comm,
        ← Finset.smul_sum, smul_div_assoc])

lemma independent_of_gram {K : Type} [Finite K] {r : Fin 3 → K → ℂ}
    (gram : ∀ i j, characterInner (r i) (r j) = if i = j then 1 else 0) :
    LinearIndependent ℤ r := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he := congrArg (fun x => pairing K x (r i)) hc
  have hg (j : Fin 3) : (pairing K).flip (r i) (r j) = if j = i then 1 else 0 := gram j i
  change (pairing K).flip (r i) (∑ j, c j • r j) = (pairing K).flip (r i) 0 at he
  simp only [map_sum, map_smul, hg, map_zero, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true] at he
  simpa using he

lemma pairing_sum {K : Type} [Finite K] (r : Fin 3 → K → ℂ) (c d : Fin 3 → ℤ) :
    characterInner (∑ i, c i • r i) (∑ j, d j • r j) =
      ∑ i, ∑ j, c i • d j • characterInner (r i) (r j) := by
  change (pairing K).flip (∑ j, d j • r j) (∑ i, c i • r i) = _
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.flip_apply, Finset.smul_sum]
  rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
lemma latticeIso_of_gram {K L : Type} [Finite K] [Finite L]
    (r : Fin 3 → K → ℂ) (s : Fin 3 → L → ℂ)
    (hr : ∀ i j, characterInner (r i) (r j) = if i = j then 1 else 0)
    (hs : ∀ i j, characterInner (s i) (s j) = if i = j then 1 else 0) :
    ∃ E : characterLattice r ≃ₗ[ℤ] characterLattice s,
      (∀ i, E (latticeRow r i) = latticeRow s i) ∧
      ∀ a b : characterLattice r,
        characterInner (E a).val (E b).val = characterInner a.val b.val := by
  let br : Basis (Fin 3) ℤ (characterLattice r) := Basis.span (independent_of_gram hr)
  let bs : Basis (Fin 3) ℤ (characterLattice s) := Basis.span (independent_of_gram hs)
  let E : characterLattice r ≃ₗ[ℤ] characterLattice s := br.equiv bs (Equiv.refl _)
  have hb (i : Fin 3) : E (br i) = bs i := Basis.equiv_apply _ _ _ _
  have hbr (i : Fin 3) : br i = latticeRow r i :=
    Basis.span_apply (independent_of_gram hr) i
  have hbs (i : Fin 3) : bs i = latticeRow s i :=
    Basis.span_apply (independent_of_gram hs) i
  refine ⟨E, fun i => (congrArg E (hbr i).symm).trans ((hb i).trans (hbs i)), ?_⟩
  intro a b
  have rep (x : characterLattice r) :
      x.val = ∑ i, br.repr x i • r i := by
    let P := Submodule.subtype (characterLattice r)
    have h := congrArg P (br.sum_repr x)
    have hi (i : Fin 3) : P (br i) = r i := congrArg P (hbr i)
    change P x = _
    simpa only [map_sum, map_smul, hi] using h.symm
  have repE (x : characterLattice r) :
      (E x).val = ∑ i, br.repr x i • s i := by
    let P := Submodule.subtype (characterLattice s)
    have h := congrArg (fun y => P (E y)) (br.sum_repr x)
    change P (E (∑ i, _)) = P (E x) at h
    have hi (i : Fin 3) : P (bs i) = s i := congrArg P (hbs i)
    change P (E x) = _
    simpa only [map_sum, map_smul, hb, hi] using h.symm
  rw [repE a, repE b, rep a, rep b]
  simp only [pairing_sum, hr, hs]

end OMA.S_mo_504364

open OMA.S_mo_504364

theorem OMA.solution : type_of% @OMA.S_mo_504364.main := by
  obtain ⟨I, hI, hinner⟩ := latticeIso_of_gram rho chi gramRho gramChi
  refine ⟨I, hI, hinner, ?_⟩
  intro h g
  simp only [hI]
  exact kernel_conditions h g
