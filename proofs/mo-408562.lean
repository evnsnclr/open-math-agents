import OMAStatements.S_mo_408562

/- Crux. For all real a, b, c, d, m, k, j, l with m ≠ j, and every
   p : ℝ × ℝ satisfying a < p.1 < b, c < p.1 < d, p.2 = m*p.1 - k,
   and p.2 = j*p.1 - l, there exists an open partial homeomorphism h
   from ℝ × ℝ to ℝ × ℝ whose source contains p, with h p = (0, 0),
   taking {q | a < q.1 < b and q.2 = m*q.1 - k} intersected with its
   source onto {q ∈ h.target | q.2 = 0}, and taking
   {q | c < q.1 < d and q.2 = j*q.1 - l} intersected with its source
   onto {q ∈ h.target | q.1 = 0}. -/

namespace OMA
open S_mo_408562

private def strip (a b : ℝ) : Set Plane :=
  Prod.fst ⁻¹' Set.Ioo a b

private def linePiece (a b m k : ℝ) : Set Plane :=
  {p | p ∈ strip a b ∧ p.2 = m * p.1 - k}

private noncomputable def axes (m k j l : ℝ) (hm : m ≠ j) : Plane ≃ₜ Plane where
  toFun p := (p.2 - j * p.1 + l, p.2 - m * p.1 + k)
  invFun q :=
    let x := (q.1 - q.2 + k - l) / (m - j)
    (x, q.1 + j * x - l)
  left_inv p := by
    have hx : (p.2 - j * p.1 + l - (p.2 - m * p.1 + k) + k - l) /
        (m - j) = p.1 := by
      apply (div_eq_iff (sub_ne_zero.mpr hm)).2
      ring
    apply Prod.ext
    · exact hx
    · change p.2 - j * p.1 + l + j *
          ((p.2 - j * p.1 + l - (p.2 - m * p.1 + k) + k - l) / (m - j)) - l =
          p.2
      rw [hx]
      ring
  right_inv q := by
    let x := (q.1 - q.2 + k - l) / (m - j)
    have hx : x * (m - j) = q.1 - q.2 + k - l :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hm)
    apply Prod.ext
    · change q.1 + j * x - l - j * x + l = q.1
      ring
    · change q.1 + j * x - l - m * x + k = q.2
      linear_combination -hx
  continuous_toFun := by fun_prop
  continuous_invFun := by
    change Continuous (fun q : Plane =>
      ((q.1 - q.2 + k - l) / (m - j),
        q.1 + j * ((q.1 - q.2 + k - l) / (m - j)) - l))
    fun_prop

private theorem image_inter_source (h : OpenPartialHomeomorph Plane Plane)
    (A B : Set Plane) (hAB : ∀ p ∈ h.source, p ∈ A ↔ h p ∈ B) :
    h '' (A ∩ h.source) = {q ∈ h.target | q ∈ B} := by
  ext q
  constructor
  · rintro ⟨p, ⟨hpA, hp⟩, rfl⟩
    exact ⟨h.map_source hp, (hAB p hp).1 hpA⟩
  · rintro ⟨hq, hqB⟩
    have hp := h.map_target hq
    refine ⟨h.symm q, ⟨(hAB _ hp).2 ?_, hp⟩, h.right_inv hq⟩
    rwa [h.right_inv hq]

private theorem linePiece_properCrossing {a b c d m k j l : ℝ} {p : Plane}
    (hm : m ≠ j) (hp : p ∈ linePiece a b m k ∩ linePiece c d j l) :
    ProperCrossing (linePiece a b m k) (linePiece c d j l) p := by
  let U := strip a b ∩ strip c d
  have hU : IsOpen U :=
    (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_fst)
  let h := (axes m k j l hm).toOpenPartialHomeomorph.restrOpen U hU
  have hs (q : Plane) : q ∈ h.source ↔ q ∈ U := by
    change q ∈ Set.univ ∩ U ↔ q ∈ U
    simp
  refine ⟨h, (hs _).2 ⟨hp.1.1, hp.2.1⟩, ?_, ?_, ?_⟩
  · change (p.2 - j * p.1 + l, p.2 - m * p.1 + k) = (0, 0)
    exact Prod.ext (by linarith [hp.2.2]) (by linarith [hp.1.2])
  · apply image_inter_source h (linePiece a b m k) {q | q.2 = 0}
    intro q hq
    have hx : q ∈ strip a b := ((hs _).1 hq).1
    change (q ∈ strip a b ∧ q.2 = m * q.1 - k) ↔ q.2 - m * q.1 + k = 0
    constructor
    · intro hh
      linarith [hh.2]
    · intro hh
      exact ⟨hx, by linarith⟩
  · apply image_inter_source h (linePiece c d j l) {q | q.1 = 0}
    intro q hq
    have hx : q ∈ strip c d := ((hs _).1 hq).2
    change (q ∈ strip c d ∧ q.2 = j * q.1 - l) ↔ q.2 - j * q.1 + l = 0
    constructor
    · intro hh
      linarith [hh.2]
    · intro hh
      exact ⟨hx, by linarith⟩

open scoped Sym2

private noncomputable def parabola (x : ℝ) : Plane := (x, x * x)

private noncomputable def chord (a b : ℝ) (t : unitInterval) : Plane :=
  let z := a + (b - a) * (t : ℝ)
  (z, (a + b) * z - a * b)

private theorem chord_zero (a b : ℝ) : chord a b 0 = parabola a := by
  change (a + (b - a) * 0, (a + b) * (a + (b - a) * 0) - a * b) = (a, a * a)
  apply Prod.ext <;> ring

private theorem chord_one (a b : ℝ) : chord a b 1 = parabola b := by
  change (a + (b - a) * 1, (a + b) * (a + (b - a) * 1) - a * b) = (b, b * b)
  apply Prod.ext <;> ring

private theorem parabola_on_line {a b x : ℝ}
    (h : x * x = (a + b) * x - a * b) : x = a ∨ x = b := by
  have hz : (x - a) * (x - b) = 0 := by linear_combination h
  simpa only [sub_eq_zero] using mul_eq_zero.mp hz

private theorem chord_image {a b : ℝ} (hab : a < b) :
    chord a b '' Set.Ioo 0 1 = linePiece a b (a + b) (a * b) := by
  have hd : 0 < b - a := sub_pos.mpr hab
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h0 : 0 < (t : ℝ) := ht.1
    have h1 : (t : ℝ) < 1 := ht.2
    have hm0 := mul_pos hd h0
    have hm1 := mul_lt_mul_of_pos_left h1 hd
    rw [mul_one] at hm1
    change (a < a + (b - a) * (t : ℝ) ∧ a + (b - a) * (t : ℝ) < b) ∧ _
    exact ⟨⟨by linarith, by linarith⟩, rfl⟩
  · intro hp
    have hx : a < p.1 ∧ p.1 < b := hp.1
    have hy : p.2 = (a + b) * p.1 - a * b := hp.2
    have h0 : 0 < (p.1 - a) / (b - a) := div_pos (sub_pos.mpr hx.1) hd
    have h1 : (p.1 - a) / (b - a) < 1 := (div_lt_iff₀ hd).2 (by linarith [hx.2])
    let t : unitInterval := ⟨(p.1 - a) / (b - a), h0.le, h1.le⟩
    have ht : a + (b - a) * (t : ℝ) = p.1 := by
      change a + (b - a) * ((p.1 - a) / (b - a)) = p.1
      rw [mul_comm (b - a), div_mul_cancel₀ _ hd.ne']
      ring
    refine ⟨t, ⟨h0, h1⟩, Prod.ext ht ?_⟩
    change (a + b) * (a + (b - a) * (t : ℝ)) - a * b = p.2
    rw [ht, hy]

private structure EdgeEnds {V : Type*} {G : SimpleGraph V}
    (x : V → ℝ) (e : G.edgeSet) where
  left : V
  right : V
  pair_eq : e.val = s(left, right)
  increasing : x left < x right

private theorem EdgeEnds.mem_iff {V : Type*} {G : SimpleGraph V} {x : V → ℝ}
    {e : G.edgeSet} (r : EdgeEnds x e) {v : V} :
    v ∈ e.val ↔ v = r.left ∨ v = r.right := by
  rw [r.pair_eq, Sym2.mem_iff]

private noncomputable def chooseEnds {V : Type*} {G : SimpleGraph V}
    (x : V → ℝ) (hx : Function.Injective x) (e : G.edgeSet) : EdgeEnds x e :=
  Classical.choice (by
    have hpair : ∃ u v : V, e.val = s(u, v) :=
      Sym2.inductionOn (f := fun z => ∃ u v : V, z = s(u, v)) e.val
        (fun u v => ⟨u, v, rfl⟩)
    obtain ⟨u, v, huv⟩ := hpair
    have ha : G.Adj u v := show s(u, v) ∈ G.edgeSet from huv ▸ e.property
    rcases lt_or_gt_of_ne (fun heq => ha.ne (hx heq)) with h | h
    · exact ⟨⟨u, v, huv, h⟩⟩
    · exact ⟨⟨v, u, huv.trans Sym2.eq_swap, h⟩⟩)

private noncomputable def parabolaDrawing {V : Type*} {G : SimpleGraph V}
    (x : V → ℝ) (hx : Function.Injective x) (ends : ∀ e : G.edgeSet, EdgeEnds x e) :
    Drawing G where
  position v := parabola (x v)
  position_injective := fun _ _ h => hx (congrArg Prod.fst h)
  arc e := chord (x (ends e).left) (x (ends e).right)
  arc_continuous e := by
    unfold chord
    fun_prop
  arc_injective e := by
    let a := x (ends e).left
    let b := x (ends e).right
    have hab : a < b := (ends e).increasing
    intro t u htu
    have h : a + (b - a) * (t : ℝ) = a + (b - a) * (u : ℝ) :=
      congrArg Prod.fst htu
    exact Subtype.ext (mul_left_cancel₀ (sub_ne_zero.mpr hab.ne') (add_left_cancel h))
  endpoints e := by
    have hs : {v | v ∈ e.val} = {(ends e).left, (ends e).right} := by
      ext v
      exact (ends e).mem_iff
    change (fun v => parabola (x v)) '' {v | v ∈ e.val} =
      {chord _ _ 0, chord _ _ 1}
    rw [hs, Set.image_pair, chord_zero, chord_one]
  avoids_other_vertices e v hp := by
    obtain ⟨t, ht⟩ := hp
    let a := x (ends e).left
    let b := x (ends e).right
    have hcoord : a + (b - a) * (t : ℝ) = x v := congrArg Prod.fst ht
    have hline : (a + b) * (a + (b - a) * (t : ℝ)) - a * b = x v * x v :=
      congrArg Prod.snd ht
    rw [hcoord] at hline
    exact (ends e).mem_iff.mpr ((parabola_on_line hline.symm).imp
      (fun h => hx h) (fun h => hx h))

private theorem parabolaDrawing_interior {V : Type*} {G : SimpleGraph V}
    {x : V → ℝ} (hx : Function.Injective x) (ends : ∀ e : G.edgeSet, EdgeEnds x e)
    (e : G.edgeSet) :
    edgeInterior (parabolaDrawing x hx ends) e =
      linePiece (x (ends e).left) (x (ends e).right)
        (x (ends e).left + x (ends e).right) (x (ends e).left * x (ends e).right) :=
  chord_image (ends e).increasing

private theorem EdgeEnds.on_line_of_mem {V : Type*} {G : SimpleGraph V} {x : V → ℝ}
    {e : G.edgeSet} (r : EdgeEnds x e) {v : V} (hv : v ∈ e.val) :
    x v * x v = (x r.left + x r.right) * x v - x r.left * x r.right := by
  rcases r.mem_iff.mp hv with rfl | rfl <;> ring

private theorem EdgeEnds.mem_of_on_line {V : Type*} {G : SimpleGraph V} {x : V → ℝ}
    {e : G.edgeSet} (r : EdgeEnds x e) (hx : Function.Injective x) {v : V}
    (hv : x v * x v = (x r.left + x r.right) * x v - x r.left * x r.right) :
    v ∈ e.val :=
  r.mem_iff.mpr ((parabola_on_line hv).imp (fun h => hx h) (fun h => hx h))

private theorem parabolaDrawing_good {V : Type*} {G : SimpleGraph V}
    {x : V → ℝ} (hx : Function.Injective x) (ends : ∀ e : G.edgeSet, EdgeEnds x e) :
    IsGood (parabolaDrawing x hx ends) := by
  intro e f hef
  let a := x (ends e).left
  let b := x (ends e).right
  let c := x (ends f).left
  let d := x (ends f).right
  let A := linePiece a b (a + b) (a * b)
  let B := linePiece c d (c + d) (c * d)
  have hA : edgeInterior (parabolaDrawing x hx ends) e = A :=
    parabolaDrawing_interior hx ends e
  have hB : edgeInterior (parabolaDrawing x hx ends) f = B :=
    parabolaDrawing_interior hx ends f
  dsimp only
  rw [hA, hB]
  have slope_ne {p : Plane} (hp : p ∈ A ∩ B) : a + b ≠ c + d := by
    intro hs
    have hpA : p.2 = (a + b) * p.1 - a * b := hp.1.2
    have hpB : p.2 = (c + d) * p.1 - c * d := hp.2.2
    have hk : a * b = c * d := by
      rw [hs] at hpA
      linarith
    apply hef
    apply Subtype.ext
    apply Sym2.ext
    intro v
    constructor
    · intro hv
      apply (ends f).mem_of_on_line hx
      change x v * x v = (c + d) * x v - c * d
      rw [← hs, ← hk]
      exact (ends e).on_line_of_mem hv
    · intro hv
      apply (ends e).mem_of_on_line hx
      change x v * x v = (a + b) * x v - a * b
      rw [hs, hk]
      exact (ends f).on_line_of_mem hv
  have fst_unique (p : Plane) (hp : p ∈ A ∩ B) {z : ℝ}
      (hz : (a + b) * z - a * b = (c + d) * z - c * d) : p.1 = z := by
    have hEq : (a + b) * p.1 - a * b = (c + d) * p.1 - c * d :=
      hp.1.2.symm.trans hp.2.2
    apply mul_left_cancel₀ (sub_ne_zero.mpr (slope_ne hp))
    linear_combination hEq - hz
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq
    have hqA : q.2 = (a + b) * q.1 - a * b := hq.1.2
    have hqB : q.2 = (c + d) * q.1 - c * d := hq.2.2
    have hxy := fst_unique p hp (hqA.symm.trans hqB)
    have hpA : p.2 = (a + b) * p.1 - a * b := hp.1.2
    exact Prod.ext hxy (by rw [hpA, hqA, hxy])
  · intro p hp
    exact linePiece_properCrossing (slope_ne hp) hp
  · rintro ⟨v, hv, hw⟩
    refine Set.disjoint_left.2 ?_
    intro p hp hq
    have he : x v * x v = (a + b) * x v - a * b := (ends e).on_line_of_mem hv
    have hf : x v * x v = (c + d) * x v - c * d := (ends f).on_line_of_mem hw
    have hz := fst_unique p ⟨hp, hq⟩ (he.symm.trans hf)
    have hpOpen : a < p.1 ∧ p.1 < b := hp.1
    rw [hz] at hpOpen
    rcases (ends e).mem_iff.mp hv with h | h
    · exact hpOpen.1.ne' (congrArg x h)
    · exact hpOpen.2.ne (congrArg x h)

private theorem exists_block_coordinates {V B : Type*} [Finite V] [Finite B]
    (group : V → B) :
    ∃ x : V → ℝ, Function.Injective x ∧
      ∀ u v w z, group u = group v → group w = group z → group u ≠ group w →
        Disjoint (Set.Ioo (x u) (x v)) (Set.Ioo (x w) (x z)) := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype B := Fintype.ofFinite B
  let i := Fintype.equivFin V
  let j := Fintype.equivFin B
  let index (v : V) := (j (group v)).val
  let N : ℝ := Fintype.card V
  let x (v : V) : ℝ := (index v : ℝ) * N + ((i v).val : ℝ)
  have hmono {u v : V} (h : index u < index v) : x u < x v := by
    have hh : index u + 1 ≤ index v := h
    have hR : (index u : ℝ) + 1 ≤ (index v : ℝ) := by exact_mod_cast hh
    have hN : 0 ≤ N := Nat.cast_nonneg _
    have hstep := mul_le_mul_of_nonneg_right hR hN
    have hlow : 0 ≤ ((i v).val : ℝ) := Nat.cast_nonneg _
    have hup : ((i u).val : ℝ) < N := by
      change ((i u).val : ℝ) < (Fintype.card V : ℝ)
      exact_mod_cast (i u).isLt
    change (index u : ℝ) * N + ((i u).val : ℝ) <
      (index v : ℝ) * N + ((i v).val : ℝ)
    linarith
  refine ⟨x, ?_, ?_⟩
  · intro u v heq
    rcases lt_trichotomy (index u) (index v) with h | h | h
    · exact False.elim ((hmono h).ne heq)
    · apply i.injective
      apply Fin.ext
      change (index u : ℝ) * N + ((i u).val : ℝ) =
        (index v : ℝ) * N + ((i v).val : ℝ) at heq
      rw [h] at heq
      have hi : ((i u).val : ℝ) = ((i v).val : ℝ) := by linarith
      exact_mod_cast hi
    · exact False.elim ((hmono h).ne' heq)
  · intro u v w z huv hwz hdiff
    have hUV : index u = index v := congrArg (fun b => (j b).val) huv
    have hWZ : index w = index z := congrArg (fun b => (j b).val) hwz
    have hUW : index u ≠ index w := fun h => hdiff (j.injective (Fin.ext h))
    refine Set.disjoint_left.2 ?_
    intro r hr₁ hr₂
    rcases lt_or_gt_of_ne hUW with h | h
    · have hvw : index v < index w := hUV ▸ h
      exact (lt_irrefl r) (hr₁.2.trans ((hmono hvw).trans hr₂.1))
    · have hzu : index z < index u := hWZ ▸ h
      exact (lt_irrefl r) (hr₂.2.trans ((hmono hzu).trans hr₁.1))

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_408562.main := by
  classical
  intro V _ G S _ _
  let H := OMA.S_mo_408562.deleteVertices G S
  let group (v : V) : Option H.ConnectedComponent :=
    if hv : v ∉ S then some (H.connectedComponentMk ⟨v, hv⟩) else none
  have group_eq {C : H.ConnectedComponent} {v : V}
      (hv : v ∈ Subtype.val '' C.supp) : group v = some C := by
    obtain ⟨⟨w, hw⟩, hC, rfl⟩ := hv
    have hmk : H.connectedComponentMk ⟨w, hw⟩ = C := hC
    simpa only [group, dif_pos hw, Option.some.injEq] using hmk
  obtain ⟨x, hx, hxdisjoint⟩ := exists_block_coordinates group
  let ends (e : G.edgeSet) := chooseEnds x hx e
  refine ⟨parabolaDrawing x hx ends, parabolaDrawing_good hx ends, ?_⟩
  intro C D e f hCD he hf
  have hel := group_eq (he _ ((ends e).mem_iff.mpr (Or.inl rfl)))
  have her := group_eq (he _ ((ends e).mem_iff.mpr (Or.inr rfl)))
  have hfl := group_eq (hf _ ((ends f).mem_iff.mpr (Or.inl rfl)))
  have hfr := group_eq (hf _ ((ends f).mem_iff.mpr (Or.inr rfl)))
  have hd := hxdisjoint _ _ _ _ (hel.trans her.symm) (hfl.trans hfr.symm) (by
    rw [hel, hfl]
    exact fun h => hCD (Option.some.inj h))
  rw [parabolaDrawing_interior, parabolaDrawing_interior]
  exact Set.disjoint_left.2 (fun _ hp hq => Set.disjoint_left.1 hd hp.1 hq.1)
