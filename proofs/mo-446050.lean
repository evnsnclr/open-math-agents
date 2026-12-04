import OMAStatements.S_mo_446050

/-
Crux. For every pair of types G and H with group structures, every homomorphism
f : G →* MulAut H satisfying
  ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h,
and every i j : ℕ, the following containment holds in H ⋊[f] G:
  ⁅(lowerCentral G i).map SemidirectProduct.inr,
    (lowerCentral H j).map SemidirectProduct.inl⁆ ≤
    (lowerCentral H (i + j + 1)).map SemidirectProduct.inl.
-/

namespace OMA
open S_mo_446050
open scoped commutatorElement
open Subgroup
open SemidirectProduct

-- Apply the three subgroups lemma in the quotient by the proposed bound.
private theorem rotate {K : Type*} [Group K] {A B C N : Subgroup K} [N.Normal]
    (h₁ : ⁅⁅B, C⁆, A⁆ ≤ N) (h₂ : ⁅⁅C, A⁆, B⁆ ≤ N) :
    ⁅⁅A, B⁆, C⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have zero {P : Subgroup K} : P.map q = ⊥ ↔ P ≤ N := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  apply zero.mp
  simp only [Subgroup.map_commutator]
  apply Subgroup.commutator_commutator_eq_bot_of_rotate
  · simpa only [Subgroup.map_commutator] using zero.mpr h₁
  · simpa only [Subgroup.map_commutator] using zero.mpr h₂

private theorem lcStrong {K : Type*} [Group K] (i j : ℕ) :
    ⁅lowerCentral K i, lowerCentral K j⁆ ≤ lowerCentral K (i + j + 1) := by
  induction i generalizing j with
  | zero =>
    rw [Nat.zero_add, Subgroup.commutator_comm]
    exact le_rfl
  | succ i ih =>
    change ⁅⁅lowerCentral K i, ⊤⁆, lowerCentral K j⁆ ≤ lowerCentral K (i + 1 + j + 1)
    apply rotate
    · rw [Subgroup.commutator_comm (⊤ : Subgroup K), Subgroup.commutator_comm _ (lowerCentral K i)]
      change ⁅lowerCentral K i, lowerCentral K (j + 1)⁆ ≤ _
      simpa only [Nat.add_right_comm i 1 j, Nat.add_succ] using ih (j + 1)
    · rw [Subgroup.commutator_comm (lowerCentral K j)]
      have h := Subgroup.commutator_mono (ih j) (le_refl (⊤ : Subgroup K))
      change _ ≤ lowerCentral K (i + 1 + j + 1)
      rw [Nat.add_right_comm i 1 j]
      exact h

private theorem lcMap {K L : Type*} [Group K] [Group L] (p : K →* L) (n : ℕ) :
    (lowerCentral K n).map p ≤ lowerCentral L n := by
  rw [Subgroup.map_lowerCentralSeries]
  exact Subgroup.lowerCentralSeries_mono n le_top

section
variable {G H : Type*} [Group G] [Group H] (f : G →* MulAut H)

private abbrev leftSeries (n : ℕ) : Subgroup (H ⋊[f] G) :=
  (lowerCentral H n).map SemidirectProduct.inl

private abbrev rightSeries (n : ℕ) : Subgroup (H ⋊[f] G) :=
  (lowerCentral G n).map SemidirectProduct.inr

private theorem leftSucc (n : ℕ) : leftSeries f (n + 1) =
    ⁅leftSeries f n, leftSeries f 0⁆ :=
  Subgroup.map_commutator _ _ _

private theorem rightSucc (n : ℕ) : rightSeries f (n + 1) =
    ⁅rightSeries f n, rightSeries f 0⁆ :=
  Subgroup.map_commutator _ _ _

private instance leftNormal (n : ℕ) : (leftSeries f n).Normal := by
  induction n with
  | zero =>
    change ((⊤ : Subgroup H).map (SemidirectProduct.inl (φ := f))).Normal
    rw [← MonoidHom.range_eq_map, SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  | succ n ih =>
    rw [leftSucc]
    have h₀ : (leftSeries f 0).Normal := by
      change ((⊤ : Subgroup H).map (SemidirectProduct.inl (φ := f))).Normal
      rw [← MonoidHom.range_eq_map, SemidirectProduct.range_inl_eq_ker_rightHom]
      infer_instance
    infer_instance

private theorem leftStrong (i j : ℕ) :
    ⁅leftSeries f i, leftSeries f j⁆ ≤ leftSeries f (i + j + 1) := by
  rw [← Subgroup.map_commutator]
  exact Subgroup.map_mono (lcStrong i j)

private theorem inr_inl_comm (g : G) (h : H) :
    ⁅(SemidirectProduct.inr g : H ⋊[f] G), SemidirectProduct.inl h⁆ =
      (SemidirectProduct.inl (actionCommutator f g h) : H ⋊[f] G) := by
  rw [actionCommutator, map_mul, SemidirectProduct.inl_aut, map_inv, map_inv]
  rfl

private theorem mixed
    (hf : ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h)
    (i j : ℕ) : ⁅rightSeries f i, leftSeries f j⁆ ≤ leftSeries f (i + j + 1) := by
  have base : ⁅rightSeries f 0, leftSeries f 0⁆ ≤ leftSeries f 1 := by
    apply Subgroup.commutator_le.mpr
    rintro _ ⟨g, _, rfl⟩ _ ⟨h, _, rfl⟩
    rw [inr_inl_comm]
    refine ⟨actionCommutator f g h, ?_, rfl⟩
    change actionCommutator f g h ∈ _root_.commutator H
    rw [← Abelianization.ker_of]
    change Abelianization.of (f g h * h⁻¹) = 1
    rw [map_mul, hf, map_inv, mul_inv_cancel]
  -- First vary the degree in H, then induct on the degree in G.
  have allLeft (j : ℕ) : ⁅rightSeries f 0, leftSeries f j⁆ ≤ leftSeries f (j + 1) := by
    induction j with
    | zero => exact base
    | succ j ih =>
      rw [leftSucc f j, Subgroup.commutator_comm (rightSeries f 0)]
      apply rotate
      · rw [Subgroup.commutator_comm (leftSeries f 0)]
        exact (Subgroup.commutator_mono base le_rfl).trans (by
          simpa only [Nat.add_comm 1 j] using leftStrong f 1 j)
      · exact (Subgroup.commutator_mono ih le_rfl).trans (leftStrong f (j + 1) 0)
  induction i generalizing j with
  | zero => simpa only [Nat.zero_add] using allLeft j
  | succ i ih =>
    rw [rightSucc f i]
    apply rotate
    · rw [Subgroup.commutator_comm _ (rightSeries f i)]
      simpa only [Nat.add_right_comm i 1 j, Nat.add_succ] using
        (Subgroup.commutator_mono le_rfl (allLeft j)).trans (ih (j + 1))
    · rw [Subgroup.commutator_comm (leftSeries f j)]
      simpa only [Nat.add_right_comm i 1 j, Nat.add_succ] using
        (Subgroup.commutator_mono (ih j) le_rfl).trans (by
          rw [Subgroup.commutator_comm]
          exact allLeft (i + j + 1))

private theorem quotCommute {K : Type*} [Group K] {N : Subgroup K} [N.Normal]
    {a b : K} (h : ⁅a, b⁆ ∈ N) :
    Commute (QuotientGroup.mk' N a) (QuotientGroup.mk' N b) := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr h

private theorem conjOfCommute {K : Type*} [Group K] {a b : K} (h : Commute a b) :
    a * b * a⁻¹ = b := by rw [h.eq, mul_inv_cancel_right]

private theorem fst_mem_left (n : ℕ) {x : H ⋊[f] G} (hx : x ∈ leftSeries f n) :
    x.left ∈ lowerCentral H n := by
  obtain ⟨h, hh, rfl⟩ := hx
  exact hh

private theorem splitCoords (n : ℕ) (x : H ⋊[f] G) :
    x ∈ leftSeries f n ⊔ rightSeries f n ↔
      x.left ∈ lowerCentral H n ∧ x.right ∈ lowerCentral G n := by
  constructor
  · rintro hx
    obtain ⟨a, ⟨h, hh, rfl⟩, b, ⟨g, hg, rfl⟩, rfl⟩ :=
      Subgroup.mem_sup_of_normal_left.mp hx
    simpa [SemidirectProduct.mul_left, SemidirectProduct.mul_right] using And.intro hh hg
  · rintro ⟨hh, hg⟩
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact Subgroup.mul_mem_sup (Subgroup.mem_map_of_mem _ hh) (Subgroup.mem_map_of_mem _ hg)

private theorem lcSplit
    (hf : ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h) (n : ℕ) :
    lowerCentral (H ⋊[f] G) n = leftSeries f n ⊔ rightSeries f n := by
  apply le_antisymm _ (sup_le (lcMap _ n) (lcMap _ n))
  apply Subgroup.descending_central_series_ge_lower
  constructor
  · apply top_unique
    intro x _
    exact (splitCoords f 0 x).mpr ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩
  · intro x i hx y
    obtain ⟨a, ha, b, hb, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
    have hy : y ∈ leftSeries f 0 ⊔ rightSeries f 0 :=
      (splitCoords f 0 y).mpr ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩
    obtain ⟨c, hc, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hy
    -- Modulo the next term from H, only the commutator of the G factors survives.
    let q := QuotientGroup.mk' (leftSeries f (i + 1))
    have hac : Commute (q a) (q c) :=
      quotCommute (leftSucc f i ▸ Subgroup.commutator_mem_commutator ha hc)
    have had : Commute (q a) (q d) :=
      (quotCommute (N := leftSeries f (i + 1)) (by
        simpa only [Nat.zero_add] using
          mixed f hf 0 i (Subgroup.commutator_mem_commutator hd ha))).symm
    have hbc : Commute (q b) (q c) :=
      quotCommute (by
        simpa only [Nat.add_zero] using
          mixed f hf i 0 (Subgroup.commutator_mem_commutator hb hc))
    have hr : ⁅b, d⁆ ∈ rightSeries f (i + 1) :=
      rightSucc f i ▸ Subgroup.commutator_mem_commutator hb hd
    have hcRight (u : H ⋊[f] G) (hu : u ∈ leftSeries f 0) :
        Commute ⁅q b, q d⁆ (q u) := by
      rw [← map_commutatorElement]
      apply quotCommute
      have hm := mixed f hf (i + 1) 0 (Subgroup.commutator_mem_commutator hr hu)
      exact Subgroup.map_mono ((Subgroup.lowerCentralSeries_antitone _) (Nat.le_succ (i + 1)))
        (by simpa only [Nat.add_zero] using hm)
    have ha₀ : a ∈ leftSeries f 0 :=
      Subgroup.map_mono ((Subgroup.lowerCentralSeries_antitone _) (Nat.zero_le i)) ha
    have hq : q ⁅a * b, c * d⁆ = q ⁅b, d⁆ := by
      simp only [map_commutatorElement, map_mul]
      rw [commutatorElement_mul_left_eq_conj_mul, (hac.mul_right had).commutator_eq,
        mul_one, commutatorElement_mul_right_eq_mul_conj, hbc.commutator_eq, one_mul,
        conjOfCommute (hcRight c hc).symm, conjOfCommute (hcRight a ha₀).symm]
    have hm : ⁅a * b, c * d⁆ * ⁅b, d⁆⁻¹ ∈ leftSeries f (i + 1) := by
      apply (QuotientGroup.eq_one_iff _).mp
      change q (_ * _) = 1
      rw [map_mul, map_inv, hq, mul_inv_cancel]
    exact Subgroup.mem_sup_of_normal_left.mpr
      ⟨⁅a * b, c * d⁆ * ⁅b, d⁆⁻¹, hm, ⁅b, d⁆, hr, by
        rw [mul_assoc, inv_mul_cancel, mul_one]⟩

private theorem lcCoords
    (hf : ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h)
    (n : ℕ) (x : H ⋊[f] G) :
    x ∈ lowerCentral (H ⋊[f] G) n ↔
      x.left ∈ lowerCentral H n ∧ x.right ∈ lowerCentral G n :=
  lcSplit f hf n ▸ splitCoords f n x

private theorem lcCentral {K : Type*} [Group K] (n : ℕ) {a : K}
    (ha : a ∈ lowerCentral K n) (b : K) :
    Commute (QuotientGroup.mk' (lowerCentral K (n + 1)) a)
      (QuotientGroup.mk' (lowerCentral K (n + 1)) b) :=
  quotCommute (Subgroup.commutator_mem_commutator ha (Subgroup.mem_top b))

private abbrev MGrade (K : Type*) [Group K] (n : ℕ) :=
  (lowerCentral K n).map (QuotientGroup.mk' (lowerCentral K (n + 1)))

private def gradeRep {K : Type*} [Group K] (n : ℕ) (a : lowerCentral K n) : MGrade K n :=
  ⟨QuotientGroup.mk' _ a, ⟨a, a.property, rfl⟩⟩

private theorem gradeRep_surj {K : Type*} [Group K] (n : ℕ) :
    Function.Surjective (gradeRep (K := K) n) := by
  rintro ⟨_, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

private def quotMap {K L : Type*} [Group K] [Group L] (p : K →* L) (n : ℕ) :
    K ⧸ lowerCentral K (n + 1) →* L ⧸ lowerCentral L (n + 1) :=
  QuotientGroup.map _ _ p (fun a ha => lcMap p (n + 1) ⟨a, ha, rfl⟩)

private def gradeMap {K L : Type*} [Group K] [Group L] (p : K →* L) (n : ℕ) :
    MGrade K n →* MGrade L n where
  toFun x := ⟨quotMap p n x.val, by
    obtain ⟨a, ha, e⟩ := x.property
    exact ⟨p a, lcMap p n ⟨a, ha, rfl⟩, by rw [← e]; rfl⟩⟩
  map_one' := Subtype.ext (map_one (quotMap p n))
  map_mul' x y := Subtype.ext (map_mul (quotMap p n) x.val y.val)

private def productMap (n : ℕ) :
    MGrade H n × MGrade G n →* MGrade (H ⋊[f] G) n :=
  (gradeMap (SemidirectProduct.inl (φ := f)) n).noncommCoprod (gradeMap SemidirectProduct.inr n)
    (by
      intro x y
      obtain ⟨h, rfl⟩ := gradeRep_surj n x
      obtain ⟨g, rfl⟩ := gradeRep_surj n y
      apply Subtype.ext
      exact lcCentral n (lcMap (SemidirectProduct.inl (φ := f)) n ⟨h, h.property, rfl⟩)
        (SemidirectProduct.inr g))

private theorem productRep (n : ℕ) (h : lowerCentral H n) (g : lowerCentral G n) :
    (productMap f n (gradeRep n h, gradeRep n g)).val =
      QuotientGroup.mk' (lowerCentral (H ⋊[f] G) (n + 1))
        (SemidirectProduct.inl (φ := f) h.val * SemidirectProduct.inr (φ := f) g.val) :=
  (map_mul (QuotientGroup.mk' (lowerCentral (H ⋊[f] G) (n + 1))) _ _).symm

private theorem productBij
    (hf : ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h)
    (n : ℕ) : Function.Bijective (productMap f n) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    rintro ⟨x, y⟩ hxy
    obtain ⟨h, rfl⟩ := gradeRep_surj n x
    obtain ⟨g, rfl⟩ := gradeRep_surj n y
    have he := congrArg Subtype.val hxy
    rw [productRep] at he
    have hm := (lcCoords f hf (n + 1) _).mp ((QuotientGroup.eq_one_iff _).mp he)
    change (inl (φ := f) h.val * inr (φ := f) g.val).left ∈ _ ∧
      (inl (φ := f) h.val * inr (φ := f) g.val).right ∈ _ at hm
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, left_inl, left_inr,
      right_inl, right_inr, map_one, mul_one, one_mul] at hm
    apply Prod.ext <;> apply Subtype.ext
    · exact (QuotientGroup.eq_one_iff _).mpr hm.1
    · exact (QuotientGroup.eq_one_iff _).mpr hm.2
  · intro x
    obtain ⟨a, rfl⟩ := gradeRep_surj n x
    obtain ⟨hh, hg⟩ := (lcCoords f hf n _).mp a.property
    refine ⟨(gradeRep n ⟨a.val.left, hh⟩, gradeRep n ⟨a.val.right, hg⟩), Subtype.ext ?_⟩
    rw [productRep, SemidirectProduct.inl_left_mul_inr_right]
    rfl

private noncomputable def gradeEquiv
    (hf : ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h)
    (n : ℕ) : Grade (H ⋊[f] G) n ≃+ (Grade H n × Grade G n) :=
  MulEquiv.toAdditive (MulEquiv.ofBijective (productMap f n) (productBij f hf n)).symm

private theorem productClasses
    (hf : ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h)
    (n : ℕ) (h : lowerCentral H n) (g : lowerCentral G n) (x : Grade (H ⋊[f] G) n) :
    QuotientGroup.mk (inl (φ := f) h.val * inr (φ := f) g.val) = quotientClass x ↔
      QuotientGroup.mk h.val = quotientClass (gradeEquiv f hf n x).1 ∧
      QuotientGroup.mk g.val = quotientClass (gradeEquiv f hf n x).2 := by
  have he : productMap f n (gradeRep n h, gradeRep n g) = x.toMul ↔
      (gradeRep n h, gradeRep n g) = (gradeEquiv f hf n x : MGrade H n × MGrade G n) := by
    exact (MulEquiv.ofBijective (productMap f n) (productBij f hf n)).toEquiv.eq_symm_apply.symm
  constructor
  · intro hq
    have hp := he.mp (Subtype.ext ((productRep f n h g).trans hq))
    exact ⟨congrArg (fun p : MGrade H n × MGrade G n => p.1.val) hp,
      congrArg (fun p : MGrade H n × MGrade G n => p.2.val) hp⟩
  · rintro ⟨hh, hg⟩
    have hq := he.mpr (Prod.ext (Subtype.ext hh) (Subtype.ext hg))
    exact (productRep f n h g).symm.trans (congrArg Subtype.val hq)

private theorem commMulRight {K : Type*} [Group K] (a b c : K) (h : Commute b ⁅a, c⁆) :
    ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj]
  calc
    _ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by simp only [mul_assoc]
    _ = _ := by rw [conjOfCommute h]

private theorem commProducts {K : Type*} [Group K] (a b c d : K)
    (hac : ∀ z : K, Commute ⁅a, c⁆ z)
    (had : ∀ z : K, Commute ⁅a, d⁆ z)
    (hbc : ∀ z : K, Commute ⁅b, c⁆ z)
    (hbd : ∀ z : K, Commute ⁅b, d⁆ z) :
    ⁅a * b, c * d⁆ = ⁅a, c⁆ * ⁅b, c⁆ * ⁅a, d⁆ * ⁅b, d⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, commMulRight b c d (hbd c).symm,
    commMulRight a c d (had c).symm, conjOfCommute ((hbc a).mul_left (hbd a)).symm]
  calc
    _ = ⁅b, c⁆ * (⁅a, c⁆ * (⁅a, d⁆ * ⁅b, d⁆)) := by
      rw [mul_assoc, (hbd (⁅a, c⁆ * ⁅a, d⁆)).eq]
      simp only [mul_assoc]
    _ = _ := by
      rw [← mul_assoc, (hac ⁅b, c⁆).eq.symm]
      simp only [mul_assoc]

private theorem actionMem
    (hf : ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h)
    {i j : ℕ} (g : lowerCentral G i) (h : lowerCentral H j) :
    actionCommutator f g h ∈ lowerCentral H (i + j + 1) := by
  have hm := mixed f hf i j (Subgroup.commutator_mem_commutator
    (Subgroup.mem_map_of_mem (SemidirectProduct.inr (φ := f)) g.property)
    (Subgroup.mem_map_of_mem (SemidirectProduct.inl (φ := f)) h.property))
  rw [inr_inl_comm] at hm
  exact fst_mem_left f _ hm

private theorem lcCommMem {K : Type*} [Group K] {i j : ℕ}
    (a : lowerCentral K i) (b : lowerCentral K j) :
    ⁅a.val, b.val⁆ ∈ lowerCentral K (i + j + 1) :=
  lcStrong i j (Subgroup.commutator_mem_commutator a.property b.property)

private def bracketLeft
    (hf : ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h)
    {i j : ℕ} (h : lowerCentral H i) (g : lowerCentral G i)
    (k : lowerCentral H j) (l : lowerCentral G j) : lowerCentral H (i + j + 1) :=
  ⟨⁅h.val, k.val⁆ * actionCommutator f g k * (actionCommutator f l h)⁻¹,
    (lowerCentral H _).mul_mem ((lowerCentral H _).mul_mem (lcCommMem h k) (actionMem f hf g k))
      ((lowerCentral H _).inv_mem (by
        simpa only [Nat.add_comm j i] using actionMem f hf l h))⟩

private def bracketRight {i j : ℕ} (g : lowerCentral G i) (l : lowerCentral G j) :
    lowerCentral G (i + j + 1) :=
  ⟨⁅g.val, l.val⁆, lcCommMem g l⟩

private theorem bracketRep
    (hf : ∀ (g : G) (h : H), Abelianization.of (f g h) = Abelianization.of h)
    {i j : ℕ} (h : lowerCentral H i) (g : lowerCentral G i)
    (k : lowerCentral H j) (l : lowerCentral G j) :
    QuotientGroup.mk (⁅inl (φ := f) h.val * (inr (φ := f) g.val : H ⋊[f] G), inl (φ := f) k.val * inr (φ := f) l.val⁆) =
      (QuotientGroup.mk (inl (φ := f) (bracketLeft f hf h g k l).val * inr (φ := f) (bracketRight g l).val) :
        (H ⋊[f] G) ⧸ lowerCentral (H ⋊[f] G) (i + j + 1 + 1)) := by
  let q := QuotientGroup.mk' (lowerCentral (H ⋊[f] G) (i + j + 1 + 1))
  have qCentral {x y : H ⋊[f] G} (hx : x ∈ lowerCentral (H ⋊[f] G) i)
      (hy : y ∈ lowerCentral (H ⋊[f] G) j) (z : (H ⋊[f] G) ⧸ _) :
      Commute ⁅q x, q y⁆ z := by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk'_surjective _ z
    rw [← map_commutatorElement]
    exact lcCentral _ (lcStrong i j (Subgroup.commutator_mem_commutator hx hy)) t
  have hi (v : lowerCentral H i) :
      (inl (φ := f) v.val : H ⋊[f] G) ∈ lowerCentral (H ⋊[f] G) i :=
    lcMap _ i (Subgroup.mem_map_of_mem _ v.property)
  have gi (v : lowerCentral G i) :
      (inr (φ := f) v.val : H ⋊[f] G) ∈ lowerCentral (H ⋊[f] G) i :=
    lcMap _ i (Subgroup.mem_map_of_mem _ v.property)
  have hj (v : lowerCentral H j) :
      (inl (φ := f) v.val : H ⋊[f] G) ∈ lowerCentral (H ⋊[f] G) j :=
    lcMap _ j (Subgroup.mem_map_of_mem _ v.property)
  have gj (v : lowerCentral G j) :
      (inr (φ := f) v.val : H ⋊[f] G) ∈ lowerCentral (H ⋊[f] G) j :=
    lcMap _ j (Subgroup.mem_map_of_mem _ v.property)
  change q ⁅inl (φ := f) h.val * inr (φ := f) g.val, inl (φ := f) k.val * inr (φ := f) l.val⁆ = q (inl _ * inr _)
  calc
    _ = q (⁅inl (φ := f) h.val, inl (φ := f) k.val⁆ * ⁅inr (φ := f) g.val, inl (φ := f) k.val⁆ * ⁅inl (φ := f) h.val, inr (φ := f) l.val⁆ * ⁅inr (φ := f) g.val, inr (φ := f) l.val⁆) := by
      simp only [map_mul, map_commutatorElement]
      exact commProducts _ _ _ _ (qCentral (hi h) (hj k)) (qCentral (hi h) (gj l))
        (qCentral (gi g) (hj k)) (qCentral (gi g) (gj l))
    _ = _ := by
      rw [← map_commutatorElement (SemidirectProduct.inl (φ := f)), inr_inl_comm,
        ← commutatorElement_inv (inr (φ := f) l.val : H ⋊[f] G) (inl (φ := f) h.val), inr_inl_comm, ← map_inv,
        ← map_commutatorElement (SemidirectProduct.inr (φ := f)), ← map_mul, ← map_mul]
      rfl

private def ambientRep {n : ℕ} (h : lowerCentral H n) (g : lowerCentral G n) :
    lowerCentral (H ⋊[f] G) n :=
  ⟨inl (φ := f) h.val * inr (φ := f) g.val,
    (lowerCentral (H ⋊[f] G) n).mul_mem
      (lcMap _ n (Subgroup.mem_map_of_mem _ h.property))
      (lcMap _ n (Subgroup.mem_map_of_mem _ g.property))⟩

end
end OMA

open OMA OMA.S_mo_446050 SemidirectProduct in
open scoped commutatorElement in
theorem OMA.solution : type_of% @OMA.S_mo_446050.main := by
  intro G H _ _ f hf _ _
  refine ⟨gradeEquiv f hf, ?_⟩
  intro i j x y z
  constructor
  · rintro ⟨a, b, hax, hby, habz⟩
    obtain ⟨haH, haG⟩ := (lcCoords f hf i a.val).mp a.property
    obtain ⟨hbH, hbG⟩ := (lcCoords f hf j b.val).mp b.property
    let h : lowerCentral H i := ⟨a.val.left, haH⟩
    let g : lowerCentral G i := ⟨a.val.right, haG⟩
    let k : lowerCentral H j := ⟨b.val.left, hbH⟩
    let l : lowerCentral G j := ⟨b.val.right, hbG⟩
    have ha : (ambientRep f h g).val = a.val := inl_left_mul_inr_right a.val
    have hb : (ambientRep f k l).val = b.val := inl_left_mul_inr_right b.val
    rw [← ha] at hax
    rw [← hb] at hby
    rw [← ha, ← hb] at habz
    obtain ⟨hh, hg⟩ := (productClasses f hf i h g x).mp hax
    obtain ⟨hk, hl⟩ := (productClasses f hf j k l y).mp hby
    have hz := (bracketRep f hf h g k l).symm.trans habz
    obtain ⟨hzH, hzG⟩ :=
      (productClasses f hf (i + j + 1) (bracketLeft f hf h g k l) (bracketRight g l) z).mp hz
    exact ⟨h, g, k, l, hh, hg, hk, hl, hzH, hzG⟩
  · rintro ⟨h, g, k, l, hh, hg, hk, hl, hzH, hzG⟩
    refine ⟨ambientRep f h g, ambientRep f k l,
      (productClasses f hf i h g x).mpr ⟨hh, hg⟩,
      (productClasses f hf j k l y).mpr ⟨hk, hl⟩, ?_⟩
    exact (bracketRep f hf h g k l).trans
      ((productClasses f hf (i + j + 1) (bracketLeft f hf h g k l) (bracketRight g l) z).mpr
        ⟨hzH, hzG⟩)
