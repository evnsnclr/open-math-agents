import OMAStatements.S_mo_487128

/-
Crux. Nonempty (SubdividedGraphWitness (ULift (Fin 50 → ℝ))).
There exist finite geometric complexes coarse and fine in the lifted real coordinate space,
a subdivision fine of coarse, a local inner product G on coarse, and a bijection e from
Fin 51 to the vertices of fine. There are 50 coarse vertices and (upOperator G - 1).rank ≤ 1.
There is a SplitGraph g on Fin 51 such that for every local inner product H on fine and
every i j : Fin 51 with i ≠ j and ¬ g.adj i j, both H.gram 0 (e i) (e j) and
edgeLaplacian H (e i) (e j) vanish. For every such H and every adjacent i j,
edgeLaplacian H (e i) (e j) < 0. For every such H and every i : Fin 51,
∑ j : Fin 51, edgeLaplacian H (e i) (e j) = 0.
-/

open OMA.S_mo_487128
open scoped Classical BigOperators Matrix

namespace OMA

private theorem rank_bound_of_split {k l : Type*} [Fintype k] [Fintype l]
    {A : Matrix l l ℝ} {B : Matrix k k ℝ} {I : Matrix l k ℝ} {P : Matrix k l ℝ}
    (hPI : P * I = 1) (hAI : A * I = I * B) :
    A.rank + Fintype.card k ≤ B.rank + Fintype.card l := by
  let f : LinearMap.ker B.mulVecLin →ₗ[ℝ] LinearMap.ker A.mulVecLin :=
    (I.mulVecLin.comp (LinearMap.ker B.mulVecLin).subtype).codRestrict _ (by
      intro v
      change A.mulVec (I.mulVec v.val) = 0
      rw [Matrix.mulVec_mulVec, hAI, ← Matrix.mulVec_mulVec]
      have hv : B.mulVec v.val = 0 := v.property
      simp [hv])
  have hf : Function.Injective f := by
    intro x y h
    have he : I.mulVec x.val = I.mulVec y.val := congrArg Subtype.val h
    apply Subtype.ext
    simpa only [Matrix.mulVec_mulVec, hPI, Matrix.one_mulVec] using congrArg P.mulVec he
  have hi := LinearMap.finrank_le_finrank_of_injective hf
  have hk := B.mulVecLin.finrank_range_add_finrank_ker
  have hl := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hk hl
  unfold Matrix.rank
  omega

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private noncomputable def upOperator {K : FiniteComplex E} (G : LocalInnerProduct K) :
    Matrix (Face K 0) (Face K 0) ℝ :=
  boundary K 0 * (G.gram 1)⁻¹ * (boundary K 0).transpose * G.gram 0

private theorem transpose_gram {K : FiniteComplex E} (G : LocalInnerProduct K) (n : ℕ) :
    (G.gram n).transpose = G.gram n := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (G.positiveDefinite n).isHermitian.eq

private theorem shifted_upOperator_intertwines {K L : FiniteComplex E}
    {G : LocalInnerProduct K} {H : LocalInnerProduct L} {P : ChainMap L K} {I : ChainMap K L}
    (adj : ∀ n, (I.degree n).transpose * H.gram n = G.gram n * P.degree n) :
    (upOperator H - 1) * I.degree 0 = I.degree 0 * (upOperator G - 1) := by
  have hadj (n : ℕ) : H.gram n * I.degree n = (P.degree n).transpose * G.gram n := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_gram] using
      congrArg Matrix.transpose (adj n)
  have invComm : (H.gram 1)⁻¹ * (P.degree 1).transpose = I.degree 1 * (G.gram 1)⁻¹ := by
    have hH := ((Matrix.isUnit_iff_isUnit_det (H.gram 1)).mp (H.positiveDefinite 1).isUnit)
    have hG := ((Matrix.isUnit_iff_isUnit_det (G.gram 1)).mp (G.positiveDefinite 1).isUnit)
    calc
      (H.gram 1)⁻¹ * (P.degree 1).transpose =
          (H.gram 1)⁻¹ * ((P.degree 1).transpose * G.gram 1) * (G.gram 1)⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hG, Matrix.mul_one]
      _ = I.degree 1 * (G.gram 1)⁻¹ := by
        rw [← hadj, ← Matrix.mul_assoc _ (H.gram 1), Matrix.nonsing_inv_mul _ hH, Matrix.one_mul]
  have pComm : (boundary L 0).transpose * (P.degree 0).transpose =
      (P.degree 1).transpose * (boundary K 0).transpose := by
    simpa only [Matrix.transpose_mul] using (congrArg Matrix.transpose (P.commutes 0)).symm
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  congr 1
  unfold upOperator
  simp only [Matrix.mul_assoc]
  rw [hadj, ← Matrix.mul_assoc (boundary L 0).transpose, pComm,
    Matrix.mul_assoc (P.degree 1).transpose, ← Matrix.mul_assoc (H.gram 1)⁻¹,
    invComm, Matrix.mul_assoc (I.degree 1), ← Matrix.mul_assoc (boundary L 0),
    I.commutes, Matrix.mul_assoc]

private theorem row_affine_of_rank_le_two {v : Type*} [Fintype v]
    {M : Matrix v v ℝ} (hr : M.rank ≤ 2) (hs : ∀ i, ∑ j, M i j = -1)
    {r s : v} (hne : M r ≠ M s) (i : v) :
    ∃ t : ℝ, ∀ j, M i j - M r j = t * (M s j - M r j) := by
  classical
  have ⟨z, hz⟩ : ∃ z, M s z - M r z ≠ 0 := by
    by_contra! h
    apply hne
    funext j
    exact (sub_eq_zero.mp (h j)).symm
  refine ⟨(M i z - M r z) / (M s z - M r z), fun j => ?_⟩
  let R : Fin 3 → v := ![r,s,i]
  let C : Matrix v (Fin 3) ℝ := fun k q => ![1, if k = z then 1 else 0, if k = j then 1 else 0] q
  let N : Matrix (Fin 3) (Fin 3) ℝ := M.submatrix R id * C
  have hN : N = !![-1, M r z, M r j; -1, M s z, M s j; -1, M i z, M i j] := by
    ext a b
    change (M.submatrix R id * C) a b = _
    rw [Matrix.mul_apply]
    fin_cases a <;> fin_cases b <;> simp [C, R, hs, mul_ite]
  have hrN : N.rank ≤ 2 :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_submatrix_le _ _ _).trans hr)
  have hd : N.det = 0 := by
    by_contra nh
    have h := Matrix.rank_of_det_ne_zero nh
    simp at h
    omega
  rw [hN, Matrix.det_fin_three] at hd
  simp at hd
  field_simp
  nlinarith [hd]


private def Far {ι : Type*} (adj : ι → ι → Prop) (i j : ι) : Prop :=
  i ≠ j ∧ ¬ adj i j ∧ ∀ k, ¬ (adj i k ∧ adj k j)

private structure SplitGraph (ι : Type*) where
  adj : ι → ι → Prop
  u : ι
  v : ι
  x : ι
  U : Set ι
  V : Set ι
  W : Set ι
  symm : Symmetric adj
  loopless : Irreflexive adj
  triangleFree : ∀ i j k, adj i k → adj k j → ¬ adj i j
  partition : ∀ i, i = u ∨ i = v ∨ i = x ∨ i ∈ U ∨ i ∈ V ∨ i ∈ W
  ux : adj u x
  vx : adj v x
  nonuv : ¬ adj u v
  commonUnique : ∀ i j k l, i ≠ j → adj i k → adj k j → adj i l → adj l j → k = l
  left_adj : ∀ a ∈ U, adj a u
  right_adj : ∀ b ∈ V, adj b v
  left_far : ∀ a ∈ U, Far adj a v
  right_far : ∀ b ∈ V, Far adj b u
  middle_far : ∀ w ∈ W, Far adj w x
  left_pair : ∃ a ∈ U, ∃ a' ∈ U, a ≠ a'
  right_pair : ∃ b ∈ V, ∃ b' ∈ V, b ≠ b'
  middle_edge : ∃ w ∈ W, ∃ w' ∈ W, adj w w'
  left_middle : ∀ w ∈ W, ∃ a ∈ U, adj w a
  right_middle : ∀ w ∈ W, ∃ b ∈ V, adj w b
  middle_neighbors : ∀ k ∈ U ∪ V ∪ W, ∃ w ∈ W, ∃ w' ∈ W, w ≠ w' ∧ adj w k ∧ adj w' k
  third_neighbor : ∀ k ∈ U ∪ V ∪ W, ∀ w w', ∃ j, j ≠ w ∧ j ≠ w' ∧ adj k j
  middle_connected : ∀ i ∈ W, ∀ j ∈ W,
    Relation.ReflTransGen (fun a b => a ∈ W ∧ b ∈ W ∧ adj a b) i j
  left_right_path : ∀ a ∈ U, ∀ b ∈ V, ∃ k ∈ W, a ≠ b ∧ ¬ adj a b ∧ adj a k ∧ adj k b
  left_middle_path : ∀ a ∈ U, ∃ w ∈ W, ∃ a' ∈ U, ∃ k ∈ W,
    a ≠ w ∧ ¬ adj a w ∧ adj a k ∧ adj k w ∧ ¬ adj u w ∧ adj u a' ∧ adj a' w
  non_u_middle : ∀ w ∈ W, ¬ adj u w
  non_v_middle : ∀ w ∈ W, ¬ adj v w

private theorem splitGraph_obstruction {ι : Type*} [Fintype ι] (g : SplitGraph ι)
    (h M w : Matrix ι ι ℝ) (d : ι → ℝ)
    (hSym : ∀ i j, h i j = h j i) (hDiag : ∀ i, 0 < h i i)
    (hw : ∀ i j, g.adj i j → 0 < w i j)
    (hsum : ∀ i, ∑ j, M i j = -1)
    (hfar : ∀ i j, Far g.adj i j → M i j = 0)
    (hedge : ∀ i j, g.adj i j → M i j = h i j * d j - h i i * w i j)
    (htwo : ∀ i j k, i ≠ j → ¬ g.adj i j → g.adj i k → g.adj k j →
      M i j = - h i k * w k j)
    (haff : ∀ r s, M r ≠ M s → ∀ i, ∃ t : ℝ, ∀ j,
      M i j - M r j = t * (M s j - M r j)) : False := by
  classical
  have path (i j k : ι) (hik : g.adj i k) (hkj : g.adj k j)
      (hij : i ≠ j) (hn : ¬ g.adj i j) := htwo i j k hij hn hik hkj
  have near (i j : ι) (he : g.adj i j) := hedge i j he
  have far (i j : ι) (hf : Far g.adj i j) := hfar i j hf
  have distSym {i j : ι} (hf : Far g.adj i j) : Far g.adj j i :=
    ⟨Ne.symm hf.1, fun he => hf.2.1 (g.symm he), fun k hk =>
      hf.2.2 k ⟨g.symm hk.2, g.symm hk.1⟩⟩
  have col_zero_forces {j k l : ι} (hj : ∀ i, M i j = 0)
      (hlj : l ≠ j) (hn : ¬ g.adj l j) (hlk : g.adj l k) (hkj : g.adj k j) :
      h l k = 0 := by
    have he := path l j k hlk hkj hlj hn
    rw [hj] at he
    exact neg_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_right (ne_of_gt (hw k j hkj)))
  obtain ⟨a, ha, a', ha', haa'⟩ := g.left_pair
  obtain ⟨b, hb, b', hb', hbb'⟩ := g.right_pair
  obtain ⟨w₀, hw₀, w₁, hw₁, hw₀₁⟩ := g.middle_edge
  by_cases hxCol : ∀ i, M i g.x = 0
  · have hau (c : ι) (hc : c ∈ g.U) : h c g.u = 0 := by
      apply col_zero_forces hxCol ?_ ?_ (g.left_adj c hc) g.ux
      · intro eq
        subst c
        exact (g.left_far g.x hc).2.1 (g.symm g.vx)
      · intro he
        exact (g.left_far c hc).2.2 g.x ⟨he, g.symm g.vx⟩
    have hbv (c : ι) (hc : c ∈ g.V) : h c g.v = 0 := by
      apply col_zero_forces hxCol ?_ ?_ (g.right_adj c hc) g.vx
      · intro eq
        subst c
        exact (g.right_far g.x hc).2.1 (g.symm g.ux)
      · intro he
        exact (g.right_far c hc).2.2 g.x ⟨he, g.symm g.ux⟩
    have hau' : M a g.u ≠ 0 := by
      rw [near a g.u (g.left_adj a ha), hau a ha, zero_mul, zero_sub]
      exact neg_ne_zero.mpr (ne_of_gt (mul_pos (hDiag a) (hw a g.u (g.left_adj a ha))))
    have hbv' : M b g.v ≠ 0 := by
      rw [near b g.v (g.right_adj b hb), hbv b hb, zero_mul, zero_sub]
      exact neg_ne_zero.mpr (ne_of_gt (mul_pos (hDiag b) (hw b g.v (g.right_adj b hb))))
    have hab : M a ≠ M b := by
      intro eq
      exact hau' ((congrFun eq g.u).trans (far b g.u (g.right_far b hb)))
    have hAa : M a a' = 0 := by
      have hik := g.left_adj a ha
      have hkj := g.symm (g.left_adj a' ha')
      rw [path a a' g.u hik hkj haa' (g.triangleFree _ _ _ hik hkj), hau a ha, neg_zero, zero_mul]
    have hBb : M b b' = 0 := by
      have hik := g.right_adj b hb
      have hkj := g.symm (g.right_adj b' hb')
      rw [path b b' g.v hik hkj hbb' (g.triangleFree _ _ _ hik hkj), hbv b hb, neg_zero, zero_mul]
    have hUa : M g.u a' ≠ 0 := by
      rw [near g.u a' (g.symm (g.left_adj a' ha')), hSym g.u a', hau a' ha', zero_mul, zero_sub]
      exact neg_ne_zero.mpr (ne_of_gt (mul_pos (hDiag g.u) (hw _ _ (g.symm (g.left_adj a' ha')))))
    have hVb : M g.v b' ≠ 0 := by
      rw [near g.v b' (g.symm (g.right_adj b' hb')), hSym g.v b', hbv b' hb', zero_mul, zero_sub]
      exact neg_ne_zero.mpr (ne_of_gt (mul_pos (hDiag g.v) (hw _ _ (g.symm (g.right_adj b' hb')))))
    have hBa : M b a' ≠ 0 := by
      intro he
      obtain ⟨t, ht⟩ := haff a b hab g.u
      exact hUa (by simpa [hAa, he] using ht a')
    have hAb : M a b' ≠ 0 := by
      intro he
      obtain ⟨t, ht⟩ := haff b a (Ne.symm hab) g.v
      exact hVb (by simpa [hBb, he] using ht b')
    have rv : M g.v = M a := by
      obtain ⟨t, ht⟩ := haff a b hab g.v
      have h0 : t = 0 := by
        have hi := ht a'
        rw [hAa, far g.v a' (distSym (g.left_far a' ha')), sub_zero, sub_zero] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_right hBa
      funext j
      simpa [h0, sub_eq_zero] using ht j
    have ru : M g.u = M b := by
      obtain ⟨t, ht⟩ := haff b a (Ne.symm hab) g.u
      have h0 : t = 0 := by
        have hi := ht b'
        rw [hBb, far g.u b' (distSym (g.right_far b' hb')), sub_zero, sub_zero] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_right hAb
      funext j
      simpa [h0, sub_eq_zero] using ht j
    have midZero (j : ι) (hj : j ∈ g.W) (i : ι) : M i j = 0 := by
      obtain ⟨c, hc, hcj⟩ := g.left_middle j hj
      obtain ⟨e, he, hej⟩ := g.right_middle j hj
      have h1 := path g.u j c (g.symm (g.left_adj c hc)) (g.symm hcj)
        (fun eq => (g.middle_far j hj).2.1 (eq ▸ g.ux)) (g.non_u_middle j hj)
      have h2 := path g.v j e (g.symm (g.right_adj e he)) (g.symm hej)
        (fun eq => (g.middle_far j hj).2.1 (eq ▸ g.vx)) (g.non_v_middle j hj)
      rw [hSym g.u c, hau c hc, neg_zero, zero_mul, ru] at h1
      rw [hSym g.v e, hbv e he, neg_zero, zero_mul, rv] at h2
      obtain ⟨t, ht⟩ := haff a b hab i
      simpa [h1, h2] using ht j
    obtain ⟨j, hj, j', hj', hne, hjw, hj'w⟩ := g.middle_neighbors w₀ (by exact Or.inr hw₀)
    have hex : ∃ k ∈ g.W, k ≠ w₁ ∧ g.adj k w₀ := by
      by_cases he : j = w₁
      · exact ⟨j', hj', fun e => hne (he.trans e.symm), hj'w⟩
      · exact ⟨j, hj, he, hjw⟩
    obtain ⟨l, hl, hl₁, hl₀⟩ := hex
    have hn := g.triangleFree l w₁ w₀ hl₀ hw₀₁
    have hz := col_zero_forces (midZero w₁ hw₁) hl₁ hn hl₀ hw₀₁
    have hh := near l w₀ hl₀
    rw [midZero w₀ hw₀, hz, zero_mul, zero_sub] at hh
    linarith [mul_pos (hDiag l) (hw l w₀ hl₀)]
  · push Not at hxCol
    obtain ⟨i₀, hi₀⟩ := hxCol
    let R := M w₀
    have rx : M w₀ g.x = 0 := far _ _ (g.middle_far w₀ hw₀)
    have hri : M w₀ ≠ M i₀ := by
      intro he
      exact hi₀ ((congrFun he g.x).symm.trans rx)
    have midRow (i : ι) (hi : i ∈ g.W) : M i = R := by
      obtain ⟨t, ht⟩ := haff w₀ i₀ hri i
      have ht0 : t = 0 := by
        specialize ht g.x
        rw [far _ _ (g.middle_far i hi), rx, sub_zero, sub_zero] at ht
        exact (mul_eq_zero.mp ht.symm).resolve_right hi₀
      funext j
      simpa [R, ht0, sub_eq_zero] using ht j
    have hntriangle {i j k : ι} (hik : g.adj i k) (hkj : g.adj k j) : ¬ g.adj i j :=
      g.triangleFree _ _ _ hik hkj
    have loc (k : ι) (hk : k ∈ g.U ∪ g.V ∪ g.W) :
        ∃ c : ℝ, (∀ i ∈ g.W, g.adj i k → h i k = c) ∧
          ∀ j, g.adj k j → R j = -c * w k j := by
      obtain ⟨i, hi, i', hi', hii', hik, hi'k⟩ := g.middle_neighbors k hk
      have eq (t : ι) (ht : t ∈ g.W) (htk : g.adj t k) : h t k = h i k := by
        obtain ⟨j, hjt, hji, hkj⟩ := g.third_neighbor k hk t i
        have h1 := path t j k htk hkj (Ne.symm hjt) (hntriangle htk hkj)
        have h2 := path i j k hik hkj (Ne.symm hji) (hntriangle hik hkj)
        rw [midRow t ht] at h1
        rw [midRow i hi] at h2
        exact neg_injective (mul_right_cancel₀ (ne_of_gt (hw k j hkj)) (h1.symm.trans h2))
      refine ⟨h i k, eq, fun j hkj => ?_⟩
      have hex : ∃ t ∈ g.W, t ≠ j ∧ g.adj t k := by
        by_cases he : i = j
        · exact ⟨i', hi', fun e => hii' (he.trans e.symm), hi'k⟩
        · exact ⟨i, hi, he, hik⟩
      obtain ⟨t, ht, htj, htk⟩ := hex
      have h1 := path t j k htk hkj htj (hntriangle htk hkj)
      rwa [midRow t ht, eq t ht htk] at h1
    let c (k : ι) : ℝ := if hk : k ∈ g.U ∪ g.V ∪ g.W then (loc k hk).choose else 0
    have cH {k i : ι} (hk : k ∈ g.U ∪ g.V ∪ g.W) (hi : i ∈ g.W) (hik : g.adj i k) :
        h i k = c k := by
      simpa only [c, dif_pos hk] using (loc k hk).choose_spec.1 i hi hik
    have cR {k j : ι} (hk : k ∈ g.U ∪ g.V ∪ g.W) (hkj : g.adj k j) :
        R j = -c k * w k j := by
      simpa only [c, dif_pos hk] using (loc k hk).choose_spec.2 j hkj
    have cW (k : ι) (hk : k ∈ g.W) : c k = c w₀ := by
      have hcon := g.middle_connected w₀ hw₀ k hk
      clear hk
      induction hcon with
      | refl => rfl
      | @tail t j _ hadj ih =>
        rw [← cH (Or.inr hadj.2.1) hadj.1 hadj.2.2, hSym,
          cH (Or.inr hadj.1) hadj.2.1 (g.symm hadj.2.2), ih]
    have wNeighbor (j : ι) (hj : j ∈ g.U ∪ g.V ∪ g.W) : ∃ k ∈ g.W, g.adj k j := by
      obtain ⟨k, hk, _, _, _, hkj, _⟩ := g.middle_neighbors j hj
      exact ⟨k, hk, hkj⟩
    have c0 : c w₀ ≠ 0 := by
      intro he
      have hMid (j : ι) (hj : j ∈ g.U ∪ g.V ∪ g.W) : R j = 0 := by
        obtain ⟨k, hk, hkj⟩ := wNeighbor j hj
        rw [cR (Or.inr hk) hkj, cW k hk, he, neg_zero, zero_mul]
      have cLeft (k : ι) (hk : k ∈ g.U ∪ g.V) : c k = 0 := by
        obtain ⟨j, hj, hjk⟩ := wNeighbor k (Or.inl hk)
        have h1 := cR (Or.inl hk) (g.symm hjk)
        rw [hMid j (Or.inr hj)] at h1
        exact neg_eq_zero.mp ((mul_eq_zero.mp h1.symm).resolve_right (ne_of_gt (hw _ _ (g.symm hjk))))
      have hU := cR (Or.inl (Or.inl ha)) (g.left_adj a ha)
      have hV := cR (Or.inl (Or.inr hb)) (g.right_adj b hb)
      rw [cLeft a (Or.inl ha), neg_zero, zero_mul] at hU
      rw [cLeft b (Or.inr hb), neg_zero, zero_mul] at hV
      have hall (j : ι) : R j = 0 := by
        rcases g.partition j with heq | heq | heq | h | h | h
        · simpa [heq] using hU
        · simpa [heq] using hV
        · simpa [heq] using rx
        · exact hMid j (Or.inl (Or.inl h))
        · exact hMid j (Or.inl (Or.inr h))
        · exact hMid j (Or.inr h)
      have hsum0 : ∑ j, R j = -1 := hsum w₀
      simp [hall] at hsum0
    have nonzeroMid (j : ι) (hj : j ∈ g.U ∪ g.V ∪ g.W) : R j ≠ 0 := by
      obtain ⟨k, hk, hkj⟩ := wNeighbor j hj
      rw [cR (Or.inr hk) hkj, cW k hk]
      exact mul_ne_zero (neg_ne_zero.mpr c0) (ne_of_gt (hw _ _ hkj))
    have cv0 : c b ≠ 0 := by
      obtain ⟨k, hk, hkb⟩ := wNeighbor b (Or.inl (Or.inr hb))
      have he := cR (Or.inl (Or.inr hb)) (g.symm hkb)
      exact fun hz => nonzeroMid k (Or.inr hk) (by simp [he, hz])
    have rv0 : R g.v ≠ 0 := by
      rw [cR (Or.inl (Or.inr hb)) (g.right_adj b hb)]
      exact mul_ne_zero (neg_ne_zero.mpr cv0) (ne_of_gt (hw _ _ (g.right_adj b hb)))
    have leftUnequal (t : ι) (ht : t ∈ g.U) : M w₀ ≠ M t := by
      intro eq
      exact rv0 ((congrFun eq g.v).trans (far _ _ (g.left_far t ht)))
    obtain ⟨k, hk, hab, hnab, hak, hkb⟩ := g.left_right_path a ha b hb
    obtain ⟨z, hz, a₂, ha₂, k', hk', haz, hnaz, hak', hk'z, hnuz, hua₂, ha₂z⟩ :=
      g.left_middle_path a ha
    have hscale (t : ι) (ht : a ≠ t) (hn : ¬ g.adj a t)
        (m : ι) (hm : m ∈ g.W) (ham : g.adj a m) (hmt : g.adj m t) :
        M a t = (c a / c w₀) * R t := by
      rw [path a t m ham hmt ht hn, hSym a m,
        cH (Or.inl (Or.inl ha)) hm (g.symm ham), cR (Or.inr hm) hmt, cW m hm]
      field_simp
    obtain ⟨t, ht⟩ := haff w₀ a (leftUnequal a ha) g.u
    have heq (j : ι) (hj : M a j = (c a / c w₀) * R j) :
        M g.u j = (1 + t * (c a / c w₀ - 1)) * R j := by
      have htj := ht j
      change M g.u j - R j = t * (M a j - R j) at htj
      rw [hj] at htj
      linear_combination htj
    have ehb := heq b (hscale b hab hnab k hk hak hkb)
    rw [far _ _ (distSym (g.right_far b hb))] at ehb
    have ht0 := (mul_eq_zero.mp ehb.symm).resolve_right (nonzeroMid b (Or.inl (Or.inr hb)))
    have huz := heq z (hscale z haz hnaz k' hk' hak' hk'z)
    rw [ht0, zero_mul] at huz
    have hneuz : g.u ≠ z := fun ee => (g.middle_far z hz).2.1 (ee ▸ g.ux)
    rw [path g.u z a₂ hua₂ ha₂z hneuz hnuz] at huz
    have hu₂ : h g.u a₂ = 0 :=
      neg_eq_zero.mp ((mul_eq_zero.mp huz).resolve_right (ne_of_gt (hw _ _ ha₂z)))
    have hn₂x : ¬ g.adj a₂ g.x := fun he =>
      (g.left_far a₂ ha₂).2.2 g.x ⟨he, g.symm g.vx⟩
    have hne₂x : a₂ ≠ g.x := fun ee => (g.left_far a₂ ha₂).2.1 (ee ▸ g.symm g.vx)
    have ha₂x := path a₂ g.x g.u (g.left_adj a₂ ha₂) g.ux hne₂x hn₂x
    rw [hSym a₂ g.u, hu₂, neg_zero, zero_mul] at ha₂x
    obtain ⟨p, hp⟩ := haff w₀ i₀ hri a₂
    have hp0 : p = 0 := by
      specialize hp g.x
      rw [ha₂x, rx, sub_zero, sub_zero] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_right hi₀
    exact leftUnequal a₂ ha₂ (funext fun j => by
      have hpj := hp j
      simpa [hp0, sub_eq_zero, eq_comm] using hpj)

private theorem splitGraph_rank {ι : Type*} [Fintype ι] (g : SplitGraph ι)
    (H Q : Matrix ι ι ℝ) (hp : H.PosDef)
    (hlocal : ∀ i j, i ≠ j → ¬ g.adj i j → H i j = 0)
    (qzero : ∀ i j, i ≠ j → ¬ g.adj i j → Q i j = 0)
    (qneg : ∀ i j, g.adj i j → Q i j < 0)
    (qsum : ∀ i, ∑ j, Q i j = 0) : 2 < (H * Q - 1).rank := by
  classical
  by_contra! hr
  let M := H * Q - 1
  have hsum (i : ι) : ∑ j, M i j = -1 := by
    have h : ∑ j, (H * Q) i j = 0 := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, qsum]
    simp [M, Matrix.sub_apply, Finset.sum_sub_distrib, h, Matrix.one_apply]
  have elem (i j k : ι) (hik : i ≠ k) (hkj : k ≠ j)
      (hn : ¬ (g.adj i k ∧ g.adj k j)) : H i k * Q k j = 0 := by
    by_cases h1 : g.adj i k
    · rw [qzero k j hkj (fun h2 => hn ⟨h1, h2⟩), mul_zero]
    · rw [hlocal i k hik h1, zero_mul]
  have hfar (i j : ι) (hf : Far g.adj i j) : M i j = 0 := by
    simp only [M, Matrix.sub_apply, Matrix.one_apply, if_neg hf.1, sub_zero, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases eq_or_ne k i with hki | hk₁
    · subst k
      rw [qzero i j hf.1 hf.2.1, mul_zero]
    rcases eq_or_ne k j with hkj | hk₂
    · subst k
      rw [hlocal i j hf.1 hf.2.1, zero_mul]
    exact elem i j k (Ne.symm hk₁) hk₂ (hf.2.2 k)
  have hedge (i j : ι) (he : g.adj i j) : M i j = H i j * Q j j - H i i * (-Q i j) := by
    have hij : i ≠ j := by
      intro eq
      subst j
      exact g.loopless i he
    simp only [M, Matrix.sub_apply, Matrix.one_apply, if_neg hij, sub_zero, Matrix.mul_apply]
    rw [← Finset.sum_subset (s₁ := {i, j}) (s₂ := Finset.univ) (Finset.subset_univ _) (by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact elem i j k (Ne.symm hk.1) hk.2 (fun h => g.triangleFree i j k h.1 h.2 he)),
      Finset.sum_pair hij]
    ring
  have htwo (i j k : ι) (hij : i ≠ j) (hn : ¬ g.adj i j)
      (hik : g.adj i k) (hkj : g.adj k j) : M i j = -H i k * (-Q k j) := by
    simp only [M, Matrix.sub_apply, Matrix.one_apply, if_neg hij, sub_zero, Matrix.mul_apply]
    rw [Finset.sum_eq_single k]
    · ring
    · intro l _ hl
      rcases eq_or_ne l i with hli | hi
      · subst l
        rw [qzero i j hij hn, mul_zero]
      rcases eq_or_ne l j with hlj | hj
      · subst l
        rw [hlocal i j hij hn, zero_mul]
      exact elem i j l (Ne.symm hi) hj (fun hh => hl (g.commonUnique i j l k hij hh.1 hh.2 hik hkj))
    · simp
  exact splitGraph_obstruction g H M (-Q) (fun j => Q j j)
    (fun i j => congrFun (congrFun
      (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hp.isHermitian.eq : H.transpose = H)
      j) i)
    (fun _ => hp.diag_pos) (fun i j he => neg_pos.mpr (qneg i j he)) hsum hfar hedge htwo
    (fun r s hne i => row_affine_of_rank_le_two (show M.rank ≤ 2 from hr) hsum hne i)

private def hsAdj (i j : Nat) : Bool :=
  let sideI := i / 25
  let sideJ := j / 25
  let groupI := i / 5 % 5
  let groupJ := j / 5 % 5
  let labelI := i % 5
  let labelJ := j % 5
  if sideI = sideJ then
    let step := if sideI = 0 then 1 else 2
    groupI == groupJ && ((labelI + step) % 5 == labelJ || (labelJ + step) % 5 == labelI)
  else if sideI = 0 then
    (labelI + groupI * groupJ) % 5 == labelJ
  else
    (labelJ + groupI * groupJ) % 5 == labelI

private def fineAdj (i j : Nat) : Bool :=
  if i = 50 then j == 0 || j == 1
  else if j = 50 then i == 0 || i == 1
  else hsAdj i j && !(i == 0 && j == 1 || i == 1 && j == 0)

private def count50 (p : Nat → Bool) : Nat :=
  ((List.range 50).filter p).length

private def count51 (p : Nat → Bool) : Nat :=
  ((List.range 51).filter p).length

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem hs_regular : ∀ i : Fin 50, count50 (hsAdj i.val) = 7 := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
private theorem hs_common (i j : Fin 50) (hne : i ≠ j) :
    count50 (fun k => hsAdj i.val k && hsAdj j.val k) = if hsAdj i.val j.val then 0 else 1 := by
  have h : ∀ i j : Fin 50, i = j ∨
      count50 (fun k => hsAdj i.val k && hsAdj j.val k) = if hsAdj i.val j.val then 0 else 1 := by decide
  exact (h i j).resolve_left hne

set_option maxRecDepth 10000 in
set_option maxHeartbeats 18000000 in
private theorem fine_triangle_combinatorics : ∀ i j : Fin 51,
    i = j ∨ count51 (fun k => fineAdj i.val k && fineAdj j.val k) ≤
      (if fineAdj i.val j.val then 0 else 1) := by decide

private def fadj (i j : Fin 51) : Prop := fineAdj i.val j.val = true

private def inU (i : Fin 51) : Prop := i ≠ 50 ∧ fadj i 0
private def inV (i : Fin 51) : Prop := i ≠ 50 ∧ fadj i 1
private def inW (i : Fin 51) : Prop :=
  i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 50 ∧ ¬ fadj i 0 ∧ ¬ fadj i 1

private instance (i j : Fin 51) : Decidable (fadj i j) := inferInstanceAs (Decidable (_ = true))
private instance (i : Fin 51) : Decidable (inU i) := by unfold inU; infer_instance
private instance (i : Fin 51) : Decidable (inV i) := by unfold inV; infer_instance
private instance (i : Fin 51) : Decidable (inW i) := by unfold inW; infer_instance

private def parent (i : Fin 51) : Fin 51 :=
  ([3, 3, 3, 3, 3, 43, 38, 33, 28, 48, 48, 33, 43, 28, 38, 33, 48,
    38, 28, 43, 38, 43, 48, 28, 33, 3, 3, 7, 3, 24, 3, 3, 23, 3, 8, 3, 3,
    13, 3, 18, 3, 3, 18, 3, 13, 3, 3, 8, 3, 23, 3] : List (Fin 51))[i.val]?.getD 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem fine_symm : ∀ i j, fadj i j → fadj j i := by decide

set_option maxRecDepth 10000 in
private theorem parent_check : ∀ i, inW i →
    inW (parent i) ∧ (i = parent i ∨ fadj i (parent i)) ∧
      parent (parent (parent i)) = 3 := by decide

private theorem inW_connected (i : Fin 51) (hi : inW i) (j : Fin 51) (hj : inW j) :
    Relation.ReflTransGen (fun a b => inW a ∧ inW b ∧ fadj a b) i j := by
  let r := fun a b => inW a ∧ inW b ∧ fadj a b
  have step (a : Fin 51) (ha : inW a) : Relation.ReflTransGen r a (parent a) := by
    rcases (parent_check a ha).2.1 with e | h
    · rw [← e]
    · exact .single ⟨ha, (parent_check a ha).1, h⟩
  have root (a : Fin 51) (ha : inW a) : Relation.ReflTransGen r a 3 := by
    have hp := (parent_check a ha).1
    have path := (step a ha).trans ((step (parent a) hp).trans
      (step (parent (parent a)) (parent_check (parent a) hp).1))
    rwa [(parent_check a ha).2.2] at path
  have back : Relation.ReflTransGen r 3 j :=
    Relation.ReflTransGen.mono (r := Function.swap r) (p := r)
      (fun _ _ h => ⟨h.2.1, h.1, fine_symm _ _ h.2.2⟩) 3 j
      (Relation.ReflTransGen.swap 3 j (root j hj))
  exact (root i hi).trans back


private def cadj (i j : Fin 50) : Prop := hsAdj i.val j.val = true
private instance (i j : Fin 50) : Decidable (cadj i j) := inferInstanceAs (Decidable (_ = true))

set_option maxRecDepth 10000 in
private theorem coarse_symm : Symmetric cadj := by
  show ∀ i j, cadj i j → cadj j i
  decide

private theorem coarse_loopless : Irreflexive cadj := by
  show ∀ i, ¬ cadj i i
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem coarse_neighbor : ∀ i, ∃ j, cadj i j := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem fine_neighbor : ∀ i, ∃ j, fadj i j := by decide

private theorem card_filter_range (n : ℕ) (p : ℕ → Bool) :
    (Finset.univ.filter (fun i : Fin n => p i.val = true)).card =
      ((List.range n).filter p).length := by
  let s := Finset.univ.filter (fun i : Fin n => p i.val = true)
  have h : s.map Fin.valEmbedding = ((List.range n).filter p).toFinset := by
    ext k
    simp only [s, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, List.mem_range]
    change (∃ i : Fin n, p i.val = true ∧ i.val = k) ↔ k < n ∧ p k = true
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i.isLt, hi⟩
    · rintro ⟨hk, hp⟩
      exact ⟨⟨k, hk⟩, hp, rfl⟩
  change s.card = _
  rw [← Finset.card_map Fin.valEmbedding, h]
  exact List.toFinset_card_of_nodup (List.nodup_range.filter p)

private theorem fine_common_card (i j : Fin 51) (hij : i ≠ j) :
    (Finset.univ.filter (fun k : Fin 51 => fineAdj i.val k.val && fineAdj j.val k.val)).card ≤
      (if fadj i j then 0 else 1) := by
  change (Finset.univ.filter (fun k : Fin 51 =>
    (fun l => fineAdj i.val l && fineAdj j.val l) k.val = true)).card ≤ _
  rw [card_filter_range 51 (fun l => fineAdj i.val l && fineAdj j.val l)]
  exact (fine_triangle_combinatorics i j).resolve_left hij

private theorem fine_loopless : Irreflexive fadj := by
  show ∀ i, ¬ fadj i i
  decide

private theorem fine_triangle (i j k : Fin 51) (hik : fadj i k) (hkj : fadj k j) :
    ¬ fadj i j := by
  intro hij
  have hne : i ≠ j := fun e => fine_loopless i (e ▸ hij)
  have hc := fine_common_card i j hne
  rw [if_pos hij, Nat.le_zero, Finset.card_eq_zero] at hc
  have hm : k ∈ Finset.univ.filter (fun l : Fin 51 => fineAdj i.val l.val && fineAdj j.val l.val) := by
    simp [fadj] at hik ⊢
    exact ⟨hik, fine_symm _ _ hkj⟩
  rw [hc] at hm
  exact Finset.notMem_empty _ hm

private theorem fine_common_unique (i j k l : Fin 51) (hne : i ≠ j)
    (hik : fadj i k) (hkj : fadj k j) (hil : fadj i l) (hlj : fadj l j) : k = l := by
  have hc := fine_common_card i j hne
  have hle : (if fadj i j then 0 else 1) ≤ 1 := by split <;> decide
  apply Finset.card_le_one.mp (hc.trans hle)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    exact ⟨hik, fine_symm _ _ hkj⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
    exact ⟨hil, fine_symm _ _ hlj⟩

private def inRegion (i : Fin 51) : Prop := (inU i ∨ inV i) ∨ inW i
private instance (i : Fin 51) : Decidable (inRegion i) := by unfold inRegion; infer_instance
private instance (i j : Fin 51) : Decidable (Far fadj i j) := by unfold Far; infer_instance

set_option maxRecDepth 10000 in
private theorem fine_partition : ∀ i, i = 0 ∨ i = 1 ∨ i = 50 ∨ inU i ∨ inV i ∨ inW i := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem fine_left_far : ∀ i, inU i → Far fadj i 1 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem fine_right_far : ∀ i, inV i → Far fadj i 0 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem fine_middle_far : ∀ i, inW i → Far fadj i 50 := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem fine_left_middle : ∀ w, inW w → ∃ a, inU a ∧ fadj w a := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem fine_right_middle : ∀ w, inW w → ∃ b, inV b ∧ fadj w b := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem fine_middle_neighbors : ∀ k, inRegion k →
    ∃ w, inW w ∧ ∃ w', inW w' ∧ w ≠ w' ∧ fadj w k ∧ fadj w' k := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem fine_degree : ∀ k : Fin 51, inRegion k → 3 ≤ count51 (fineAdj k.val) := by decide

private theorem fine_third_neighbor (k : Fin 51) (hk : inRegion k) (w w' : Fin 51) :
    ∃ j, j ≠ w ∧ j ≠ w' ∧ fadj k j := by
  let s := Finset.univ.filter (fun j : Fin 51 => fineAdj k.val j.val)
  have hc : 3 ≤ s.card := by
    change 3 ≤ (Finset.univ.filter (fun i : Fin 51 => fineAdj k.val i.val = true)).card
    rw [card_filter_range]
    exact fine_degree k hk
  by_contra! h
  have hsub : s ⊆ {w, w'} := by
    intro j hj
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra! hn
    exact h j hn.1 hn.2 hj
  exact (by omega : ¬ s.card ≤ 2) ((Finset.card_le_card hsub).trans Finset.card_le_two)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem fine_left_right_path : ∀ a, inU a → ∀ b, inV b →
    ∃ k, inW k ∧ a ≠ b ∧ ¬ fadj a b ∧ fadj a k ∧ fadj k b := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem fine_left_middle_path : ∀ a, inU a →
    ∃ w, inW w ∧ ∃ a', inU a' ∧ ∃ k, inW k ∧
      a ≠ w ∧ ¬ fadj a w ∧ fadj a k ∧ fadj k w ∧ ¬ fadj 0 w ∧ fadj 0 a' ∧ fadj a' w := by decide

private def fine_graph : SplitGraph (Fin 51) where
  adj := fadj
  u := 0
  v := 1
  x := 50
  U := inU
  V := inV
  W := inW
  symm := fun {_ _} => fine_symm _ _
  loopless := fine_loopless
  triangleFree := fine_triangle
  partition := fine_partition
  ux := by decide
  vx := by decide
  nonuv := by decide
  commonUnique := fine_common_unique
  left_adj := fun _ h => h.2
  right_adj := fun _ h => h.2
  left_far := fine_left_far
  right_far := fine_right_far
  middle_far := fine_middle_far
  left_pair := ⟨4, by change inU 4; decide, 25, by change inU 25; decide, by decide⟩
  right_pair := ⟨2, by change inV 2; decide, 26, by change inV 26; decide, by decide⟩
  middle_edge := ⟨3, by change inW 3; decide, 28, by change inW 28; decide, by decide⟩
  left_middle := fine_left_middle
  right_middle := fine_right_middle
  middle_neighbors := fine_middle_neighbors
  third_neighbor := fine_third_neighbor
  middle_connected := inW_connected
  left_right_path := fine_left_right_path
  left_middle_path := fine_left_middle_path
  non_u_middle := fun i h hi => h.2.2.2.1 (fine_symm 0 i hi)
  non_v_middle := fun i h hi => h.2.2.2.2 (fine_symm 1 i hi)


private theorem pair_independent {a b : E} (h : a ≠ b) :
    AffineIndependent ℝ (Subtype.val : ({a, b} : Finset E) → E) := by
  exact (affineIndependent_of_ne ℝ h).range.mono (by
    rw [Matrix.range_cons_cons_empty, Finset.coe_insert, Finset.coe_singleton])

private theorem subface_hull_inter
    {a b s t : Finset E} (ha : AffineIndependent ℝ ((↑) : a → E))
    (hb : AffineIndependent ℝ ((↑) : b → E)) (hs : s ⊆ a) (ht : t ⊆ b)
    (hab : convexHull ℝ (a : Set E) ∩ convexHull ℝ (b : Set E) ⊆
      convexHull ℝ (↑(a ∩ b) : Set E)) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ (↑(s ∩ t) : Set E) := by
  intro x hx
  have hx₁ := hab ⟨convexHull_mono (Finset.coe_subset.mpr hs) hx.1,
    convexHull_mono (Finset.coe_subset.mpr ht) hx.2⟩
  have hx₂ : x ∈ convexHull ℝ (↑(s ∩ (a ∩ b)) : Set E) := by
    rw [Finset.coe_inter, ha.convexHull_inter hs (Finset.inter_subset_left : a ∩ b ⊆ a)]
    exact ⟨hx.1, hx₁⟩
  have hx₃ : x ∈ convexHull ℝ (↑((s ∩ (a ∩ b)) ∩ t) : Set E) := by
    rw [Finset.coe_inter, hb.convexHull_inter
      (show s ∩ (a ∩ b) ⊆ b from Finset.inter_subset_right.trans Finset.inter_subset_right) ht]
    exact ⟨hx₂, hx.2⟩
  exact convexHull_mono (Finset.coe_subset.mpr (fun _ h =>
    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp h).1).1, (Finset.mem_inter.mp h).2⟩)) hx₃

private structure EmbeddedGraph (ι E : Type*) [AddCommGroup E] [Module ℝ E] where
  point : ι ↪ E
  adj : ι → ι → Prop
  symm : Symmetric adj
  loopless : Irreflexive adj
  neighbor : ∀ i, ∃ j, adj i j
  intersect : ∀ i j k l, adj i j → adj k l →
    convexHull ℝ (↑({point i, point j} : Finset E) : Set E) ∩
      convexHull ℝ (↑({point k, point l} : Finset E) : Set E) ⊆
      convexHull ℝ (↑(({point i, point j} : Finset E) ∩ {point k, point l}) : Set E)

namespace EmbeddedGraph

variable {ι : Type*} (g : EmbeddedGraph ι E)

private def faces : Set (Finset E) :=
  {s | s.Nonempty ∧ ∃ i j, g.adj i j ∧ s ⊆ {g.point i, g.point j}}

private noncomputable def complex [Finite ι] : FiniteComplex E where
  faces := g.faces
  isRelLowerSet_faces := by
    rintro s ⟨hs, i, j, hij, hsub⟩
    exact ⟨hs, fun t hts ht => ⟨ht, i, j, hij, hts.trans hsub⟩⟩
  indep := by
    rintro s ⟨_, i, j, hij, hs⟩
    have hij' : g.point i ≠ g.point j := fun e => g.loopless i (g.point.injective e ▸ hij)
    exact (pair_independent hij').mono (Finset.coe_subset.mpr hs)
  inter_subset_convexHull := by
    rintro s t ⟨_, i, j, hij, hs⟩ ⟨_, k, l, hkl, ht⟩
    have hn (a b : ι) (h : g.adj a b) : g.point a ≠ g.point b :=
      fun e => g.loopless a (g.point.injective e ▸ h)
    simpa only [Finset.coe_inter] using
      subface_hull_inter (pair_independent (hn _ _ hij)) (pair_independent (hn _ _ hkl))
        hs ht (g.intersect _ _ _ _ hij hkl)
  finite_faces := by
    let S := (Set.finite_range g.point).toFinset
    apply (S.powerset.finite_toSet).subset
    rintro s ⟨_, i, j, _, hsub⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    have h := hsub hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rw [Set.Finite.mem_toFinset]
    rcases h with rfl | rfl
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩

variable [Finite ι]

private theorem card_le_two {s : Finset E} (h : s ∈ g.complex.faces) : s.card ≤ 2 := by
  obtain ⟨_, i, j, _, hs⟩ := h
  exact (Finset.card_le_card hs).trans Finset.card_le_two

private theorem singleton_mem (i : ι) : ({g.point i} : Finset E) ∈ g.complex.faces := by
  obtain ⟨j, hj⟩ := g.neighbor i
  exact ⟨Finset.singleton_nonempty _, i, j, hj, by simp⟩

private noncomputable def vertex (i : ι) : Face g.complex 0 :=
  ⟨{g.point i}, g.singleton_mem i, by simp⟩

private theorem vertex_val (i : ι) : (g.vertex i).val = {g.point i} := rfl

private noncomputable def vertexEquiv : ι ≃ Face g.complex 0 :=
  Equiv.ofBijective g.vertex ⟨by
    intro i j h
    apply g.point.injective
    simpa only [g.vertex_val, Finset.singleton_inj] using congrArg Subtype.val h, by
    intro s
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp s.property.2
    obtain ⟨_, i, j, _, hsub⟩ := s.property.1
    have h : p ∈ ({g.point i, g.point j} : Finset E) := hsub (by simp [hp])
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨i, Subtype.ext ((g.vertex_val i).trans hp.symm)⟩
    · exact ⟨j, Subtype.ext ((g.vertex_val j).trans hp.symm)⟩⟩

private theorem vertexEquiv_val (i : ι) : (g.vertexEquiv i).val = {g.point i} :=
  g.vertex_val i

private theorem edge_mem {i j : ι} (hij : g.adj i j) :
    ({g.point i, g.point j} : Finset E) ∈ g.complex.faces :=
  ⟨Finset.insert_nonempty _ _, i, j, hij, Finset.Subset.refl _⟩

private theorem pair_face_iff {i j : ι} (hij : i ≠ j) :
    ({g.point i, g.point j} : Finset E) ∈ g.complex.faces ↔ g.adj i j := by
  refine ⟨?_, g.edge_mem⟩
  rintro ⟨_, k, l, hkl, hsub⟩
  have hi := hsub (show g.point i ∈ ({g.point i, g.point j} : Finset E) by simp)
  have hj := hsub (show g.point j ∈ ({g.point i, g.point j} : Finset E) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (hij rfl).elim
  · exact hkl
  · exact g.symm hkl
  · exact (hij rfl).elim

private theorem coface_iff (i j : ι) (hij : i ≠ j) :
    (∃ s ∈ g.complex.faces, (g.vertexEquiv i).val ⊆ s ∧ (g.vertexEquiv j).val ⊆ s) ↔
      g.adj i j := by
  simp only [g.vertexEquiv_val]
  constructor
  · rintro ⟨s, hs, hi, hj⟩
    apply (g.pair_face_iff hij).mp
    exact g.complex.down_closed hs (by simpa [Finset.insert_subset_iff] using And.intro hi hj)
      (Finset.insert_nonempty _ _)
  · intro h
    exact ⟨_, g.edge_mem h, by simp, by simp⟩

private theorem edge_value (e : Face g.complex 1) :
    ∃ i j, g.adj i j ∧ e.val = {g.point i, g.point j} := by
  obtain ⟨_, i, j, h, hs⟩ := e.property.1
  exact ⟨i, j, h, Finset.eq_of_subset_of_card_le hs
    (by simpa only [e.property.2] using (Finset.card_le_two : ({g.point i, g.point j} : Finset E).card ≤ 2))⟩

private theorem face_cases {s : Finset E} (hs : s ∈ g.complex.faces) :
    (∃ i, s = {g.point i}) ∨ (∃ i j, g.adj i j ∧ s = {g.point i, g.point j}) := by
  have hle := g.card_le_two hs
  have hpos := Finset.card_pos.mpr (g.complex.nonempty_of_mem_faces hs)
  by_cases h : s.card = 1
  · obtain ⟨i, hi⟩ := g.vertexEquiv.surjective ⟨s, hs, h⟩
    exact Or.inl ⟨i, (congrArg Subtype.val hi).symm.trans (g.vertexEquiv_val i)⟩
  · exact Or.inr (g.edge_value ⟨s, hs, by omega⟩)

end EmbeddedGraph

end OMA

open Set AffineMap

namespace OMA

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem left_half_image (a b : E) :
    segment ℝ a (midpoint ℝ a b) = lineMap a b '' Icc (0 : ℝ) (1 / 2) := by
  let f : ℝ →ᵃ[ℝ] E := lineMap a b
  have h₀ : f 0 = a := lineMap_apply_zero a b
  have hc : f (1 / 2) = midpoint ℝ a b := by
    unfold midpoint f
    congr 1
    norm_num
  change segment ℝ a (midpoint ℝ a b) = f '' Icc (0 : ℝ) (1 / 2)
  rw [← hc, ← h₀, ← image_segment, segment_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private theorem right_half_image (a b : E) :
    segment ℝ (midpoint ℝ a b) b = lineMap a b '' Icc (1 / 2 : ℝ) 1 := by
  let f : ℝ →ᵃ[ℝ] E := lineMap a b
  have h₁ : f 1 = b := lineMap_apply_one a b
  have hc : f (1 / 2) = midpoint ℝ a b := by
    unfold midpoint f
    congr 1
    norm_num
  change segment ℝ (midpoint ℝ a b) b = f '' Icc (1 / 2 : ℝ) 1
  rw [← hc, ← h₁, ← image_segment, segment_eq_Icc (by norm_num : (1 / 2 : ℝ) ≤ 1)]

private theorem split_segment (a b : E) :
    segment ℝ a b =
      segment ℝ a (midpoint ℝ a b) ∪ segment ℝ (midpoint ℝ a b) b := by
  rw [left_half_image, right_half_image, segment_eq_image_lineMap, ← Set.image_union,
    Set.Icc_union_Icc_eq_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]

private theorem split_segment_inter {a b : E} (hab : a ≠ b) :
    segment ℝ a (midpoint ℝ a b) ∩
      segment ℝ (midpoint ℝ a b) b = {midpoint ℝ a b} := by
  rw [left_half_image, right_half_image, ← Set.image_inter (lineMap_injective ℝ hab),
    Set.Icc_inter_Icc_eq_singleton (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1),
    Set.image_singleton]
  unfold midpoint
  congr 2
  norm_num

private theorem right_not_mem_left_half {a b : E} (hab : a ≠ b) :
    b ∉ segment ℝ a (midpoint ℝ a b) := by
  rw [left_half_image]
  rintro ⟨t, ht, htb⟩
  have ht1 := (lineMap_injective ℝ hab) (htb.trans (lineMap_apply_one a b).symm)
  subst t
  norm_num at ht

private theorem half_inter_old {a b : E} {t : Finset E} (hab : a ≠ b)
    (hold : convexHull ℝ ({a, b} : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ (({a, b} : Set E) ∩ t))
    (hne : ¬ (a ∈ t ∧ b ∈ t)) :
    convexHull ℝ ({a, midpoint ℝ a b} : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ (({a, midpoint ℝ a b} : Set E) ∩ t) := by
  have hsub : (({a, b} : Set E) ∩ (t : Set E)).Subsingleton := by
    intro x hx y hy
    rcases hx with ⟨(rfl | rfl), hx⟩ <;> rcases hy with ⟨(rfl | rfl), hy⟩
    · rfl
    · exact (hne ⟨hx, hy⟩).elim
    · exact (hne ⟨hy, hx⟩).elim
    · rfl
  intro x hx
  have hs : x ∈ segment ℝ a (midpoint ℝ a b) := by simpa only [convexHull_pair] using hx.1
  have hfull : x ∈ convexHull ℝ ({a, b} : Set E) := by
    rw [convexHull_pair, split_segment]
    exact Or.inl hs
  have hxold := hold ⟨hfull, hx.2⟩
  rw [(hsub.convex (𝕜 := ℝ)).convexHull_eq] at hxold
  rcases hxold with ⟨(rfl | rfl), ht⟩
  · exact subset_convexHull ℝ _ ⟨by simp, ht⟩
  · exact (right_not_mem_left_half hab hs).elim

universe u

private abbrev Ambient := ULift.{u} (Fin 50 → ℝ)

private noncomputable def oldVec (i : Fin 50) : Ambient :=
  ULift.up (Pi.single i (1 : ℝ))

private theorem old_indep : AffineIndependent ℝ (oldVec : Fin 50 → Ambient.{u}) := by
  apply LinearIndependent.affineIndependent
  exact (Pi.linearIndependent_single_one (Fin 50) ℝ).map'
    (ULift.moduleEquiv (R := ℝ)).symm.toLinearMap
    (LinearMap.ker_eq_bot.mpr (ULift.moduleEquiv (R := ℝ)).symm.injective)

private noncomputable def oldPoint : Fin 50 ↪ Ambient.{u} :=
  ⟨oldVec, old_indep.injective⟩

private noncomputable def midPoint : Ambient.{u} := midpoint ℝ (oldPoint 0) (oldPoint 1)

private theorem mid_ne_old (i : Fin 50) : (midPoint : Ambient.{u}) ≠ oldPoint i := by
  intro h
  have h0 := congrArg (fun p : Ambient.{u} => p.down 0) h
  change (midpoint ℝ (oldVec.{u} 0) (oldVec.{u} 1)).down 0 = (oldVec.{u} i).down 0 at h0
  rw [midpoint_eq_smul_add] at h0
  by_cases hi : i = 0 <;> norm_num [oldVec, Pi.single_apply, hi, invOf_eq_inv] at h0

private noncomputable def finePoint : Fin 51 ↪ Ambient.{u} where
  toFun := Fin.lastCases midPoint oldPoint
  inj' := by
    intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;>
      refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · intro h
      change Fin.lastCases (motive := fun _ => Ambient.{u}) midPoint (fun k => oldPoint k) (Fin.last 50) =
        Fin.lastCases (motive := fun _ => Ambient.{u}) midPoint (fun k => oldPoint k) b.castSucc at h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (mid_ne_old b h).elim
    · intro h
      change Fin.lastCases (motive := fun _ => Ambient.{u}) midPoint (fun k => oldPoint k) a.castSucc =
        Fin.lastCases (motive := fun _ => Ambient.{u}) midPoint (fun k => oldPoint k) (Fin.last 50) at h
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact (mid_ne_old a h.symm).elim
    · intro h
      change Fin.lastCases (motive := fun _ => Ambient.{u}) midPoint (fun k => oldPoint k) a.castSucc =
        Fin.lastCases (motive := fun _ => Ambient.{u}) midPoint (fun k => oldPoint k) b.castSucc at h
      simp only [Fin.lastCases_castSucc] at h
      exact congrArg Fin.castSucc (oldPoint.{u}.injective h)

private theorem finePoint_old (i : Fin 50) :
    (finePoint : Fin 51 ↪ Ambient.{u}) i.castSucc = oldPoint i := by
  change Fin.lastCases (motive := fun _ => Ambient.{u}) midPoint (fun k => oldPoint k) i.castSucc = _
  rw [Fin.lastCases_castSucc]

private theorem finePoint_new :
    (finePoint : Fin 51 ↪ Ambient.{u}) 50 = midPoint := by
  change Fin.lastCases (motive := fun _ => Ambient.{u}) midPoint (fun k => oldPoint k) (Fin.last 50) = _
  rw [Fin.lastCases_last]

private theorem old_hull_inter (i j k l : Fin 50) :
    convexHull ℝ ({oldPoint i, oldPoint j} : Set Ambient.{u}) ∩
      convexHull ℝ ({oldPoint k, oldPoint l} : Set Ambient.{u}) ⊆
      convexHull ℝ (({oldPoint i, oldPoint j} : Set Ambient.{u}) ∩ {oldPoint k, oldPoint l}) := by
  let s : Finset Ambient.{u} := Finset.univ.map oldPoint
  have hs : (s : Set Ambient.{u}) = Set.range oldVec := by
    simp [s, oldPoint]
  have hi : AffineIndependent ℝ (Subtype.val : s → Ambient.{u}) := (old_indep.{u}.range).mono hs.subset
  have hs' (a b : Fin 50) : ({oldPoint a, oldPoint b} : Finset Ambient.{u}) ⊆ s := by
    simp [s, Finset.insert_subset_iff]
  rw [← Finset.coe_singleton, ← Finset.coe_insert, ← Finset.coe_singleton, ← Finset.coe_insert]
  exact (hi.convexHull_inter (hs' i j) (hs' k l)).symm.subset

end OMA

namespace OMA
open Set
universe u

noncomputable section
local instance : DecidableEq Ambient.{u} := fun a b => Classical.propDecidable (a = b)

private def removed (i j : Fin 50) : Prop :=
  (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0)

private instance (i j : Fin 50) : Decidable (removed i j) := by unfold removed; infer_instance

private theorem fine_adj_old_iff (i j : Fin 50) :
    fadj i.castSucc j.castSucc ↔ cadj i j ∧ ¬ removed i j := by
  have hi : i.val ≠ 50 := Nat.ne_of_lt i.isLt
  have hj : j.val ≠ 50 := Nat.ne_of_lt j.isLt
  simp [fadj, cadj, fineAdj, Fin.val_castSucc, hi, hj, removed]
  tauto

private theorem fine_adj_new_iff (i : Fin 50) :
    fadj 50 i.castSucc ↔ i = 0 ∨ i = 1 := by
  change (i.val == 0 || i.val == 1) = true ↔ i = 0 ∨ i = 1
  simp only [Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (h | h)
    · exact Or.inl (Fin.ext (by simpa using h))
    · exact Or.inr (Fin.ext (by simpa using h))
  · rintro (rfl | rfl) <;> decide

private abbrev oldEdge (i j : Fin 50) : Finset Ambient.{u} := {oldPoint i, oldPoint j}
private abbrev leftHalf : Finset Ambient.{u} := {oldPoint 0, midPoint}
private abbrev rightHalf : Finset Ambient.{u} := {midPoint, oldPoint 1}

private theorem fine_edge_cases (i j : Fin 51) (h : fadj i j) :
    (∃ a b, cadj a b ∧ ¬ removed a b ∧
      ({finePoint i, finePoint j} : Finset Ambient.{u}) = oldEdge a b) ∨
    ({finePoint i, finePoint j} : Finset Ambient.{u}) = leftHalf ∨
    ({finePoint i, finePoint j} : Finset Ambient.{u}) = rightHalf := by
  have hnew (a : Fin 50) (ha : fadj 50 a.castSucc) :
      ({finePoint 50, finePoint a.castSucc} : Finset Ambient.{u}) = leftHalf ∨
        ({finePoint 50, finePoint a.castSucc} : Finset Ambient.{u}) = rightHalf := by
    rcases (fine_adj_new_iff a).mp ha with rfl | rfl
    · exact Or.inl (by rw [finePoint_new, finePoint_old, Finset.pair_comm])
    · exact Or.inr (by rw [finePoint_new, finePoint_old])
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact (fine_loopless _ h).elim
    | cast a => exact Or.inr (hnew a h)
  | cast a =>
    induction j using Fin.lastCases with
    | last =>
      rw [Finset.pair_comm (finePoint a.castSucc)]
      exact Or.inr (hnew a (fine_symm _ _ h))
    | cast b =>
      obtain ⟨hab, hrem⟩ := (fine_adj_old_iff a b).mp h
      exact Or.inl ⟨a, b, hab, hrem, by rw [finePoint_old, finePoint_old]⟩

private def HullGlue {E : Type*} [AddCommGroup E] [Module ℝ E] (s t : Finset E) : Prop :=
  convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
    convexHull ℝ (↑(s ∩ t) : Set E)

private theorem HullGlue.symm {E : Type*} [AddCommGroup E] [Module ℝ E] {s t : Finset E}
    (h : HullGlue s t) : HullGlue t s := by
  simpa only [HullGlue, Set.inter_comm, Finset.inter_comm] using h

private theorem hullGlue_self {E : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset E) :
    HullGlue s s := by simp [HullGlue]

private theorem old_glue (i j k l : Fin 50) :
    HullGlue (oldEdge.{u} i j) (oldEdge k l) := by
  simpa only [HullGlue, Finset.coe_inter, Finset.coe_insert, Finset.coe_singleton] using
    old_hull_inter.{u} i j k l

private theorem coarse_endpoint_separation {i j : Fin 50} (hr : ¬ removed i j) :
    ¬ ((oldPoint.{u} 0) ∈ oldEdge i j ∧ oldPoint 1 ∈ oldEdge i j) := by
  simp only [oldEdge, Finset.mem_insert, Finset.mem_singleton, EmbeddingLike.apply_eq_iff_eq]
  rintro ⟨(hi | hj), (hi' | hj')⟩
  · exact (by decide : (0 : Fin 50) ≠ 1) (hi.trans hi'.symm)
  · apply hr
    subst i
    subst j
    decide
  · apply hr
    subst i
    subst j
    decide
  · exact (by decide : (0 : Fin 50) ≠ 1) (hj.trans hj'.symm)

private theorem left_old_glue (i j : Fin 50) (hr : ¬ removed i j) :
    HullGlue leftHalf.{u} (oldEdge i j) := by
  have hne : oldPoint.{u} 0 ≠ oldPoint 1 :=
    fun h => (by decide : (0 : Fin 50) ≠ 1) (oldPoint.injective h)
  have h := half_inter_old (t := oldEdge i j) hne
    (by simpa only [Finset.coe_insert, Finset.coe_singleton] using old_hull_inter.{u} 0 1 i j)
    (coarse_endpoint_separation hr)
  simpa only [HullGlue, Finset.coe_inter, Finset.coe_insert, Finset.coe_singleton, leftHalf, midPoint] using h

private theorem right_old_glue (i j : Fin 50) (hr : ¬ removed i j) :
    HullGlue rightHalf.{u} (oldEdge i j) := by
  have hne : oldPoint.{u} 1 ≠ oldPoint 0 :=
    fun h => (by decide : (1 : Fin 50) ≠ 0) (oldPoint.injective h)
  have h := half_inter_old (t := oldEdge i j) hne
    (by simpa only [Finset.coe_insert, Finset.coe_singleton] using old_hull_inter.{u} 1 0 i j)
    (fun hh => coarse_endpoint_separation hr hh.symm)
  simpa only [HullGlue, Finset.coe_inter, Finset.coe_insert, Finset.coe_singleton, rightHalf, midPoint,
    midpoint_comm (R := ℝ) (oldPoint.{u} 1) (oldPoint 0),
    Set.pair_comm (oldPoint.{u} 1) (midpoint ℝ (oldPoint 0) (oldPoint 1))] using h

private theorem halves_glue : HullGlue leftHalf.{u} rightHalf := by
  have hne : oldPoint.{u} 0 ≠ oldPoint 1 :=
    fun h => (by decide : (0 : Fin 50) ≠ 1) (oldPoint.injective h)
  unfold HullGlue
  rw [Finset.coe_insert, Finset.coe_singleton, Finset.coe_insert, Finset.coe_singleton,
    convexHull_pair, convexHull_pair]
  change segment ℝ (oldPoint 0) (midpoint ℝ (oldPoint 0) (oldPoint 1)) ∩
    segment ℝ (midpoint ℝ (oldPoint 0) (oldPoint 1)) (oldPoint 1) ⊆ _
  rw [split_segment_inter hne]
  exact Set.singleton_subset_iff.mpr (subset_convexHull ℝ _ (by simp [leftHalf, rightHalf, midPoint]))

private noncomputable def coarseEmbedded : EmbeddedGraph (Fin 50) Ambient.{u} where
  point := oldPoint
  adj := cadj
  symm := coarse_symm
  loopless := coarse_loopless
  neighbor := coarse_neighbor
  intersect := fun i j k l _ _ => old_glue i j k l

private noncomputable def fineEmbedded : EmbeddedGraph (Fin 51) Ambient.{u} where
  point := finePoint
  adj := fadj
  symm := fun {_ _} => fine_symm _ _
  loopless := fine_loopless
  neighbor := fine_neighbor
  intersect := by
    intro i j k l hij hkl
    change HullGlue ({finePoint i, finePoint j} : Finset Ambient.{u}) {finePoint k, finePoint l}
    rcases fine_edge_cases i j hij with ⟨a, b, _, hab, ha⟩ | ha | ha <;>
      rcases fine_edge_cases k l hkl with ⟨c, d, _, hcd, hc⟩ | hc | hc <;>
      rw [ha, hc]
    · exact old_glue a b c d
    · exact (left_old_glue a b hab).symm
    · exact (right_old_glue a b hab).symm
    · exact left_old_glue c d hcd
    · exact hullGlue_self _
    · exact halves_glue
    · exact right_old_glue c d hcd
    · exact halves_glue.symm
    · exact hullGlue_self _

private theorem graph_subdivision : IsSubdivision fineEmbedded.{u}.complex coarseEmbedded.{u}.complex := by
  have coarseEdge : oldEdge.{u} 0 1 ∈ coarseEmbedded.complex.faces :=
    coarseEmbedded.edge_mem (i := 0) (j := 1) (by change cadj 0 1; decide)
  have leftFace : leftHalf.{u} ∈ fineEmbedded.complex.faces := by
    have h := fineEmbedded.{u}.edge_mem (i := (0 : Fin 50).castSucc) (j := 50)
      (by change fadj (0 : Fin 50).castSucc 50; decide)
    change ({finePoint (0 : Fin 50).castSucc, finePoint 50} : Finset Ambient.{u}) ∈ _ at h
    rwa [finePoint_old, finePoint_new] at h
  have rightFace : rightHalf.{u} ∈ fineEmbedded.complex.faces := by
    have h := fineEmbedded.{u}.edge_mem (i := 50) (j := (1 : Fin 50).castSucc)
      (by change fadj 50 (1 : Fin 50).castSucc; decide)
    change ({finePoint 50, finePoint (1 : Fin 50).castSucc} : Finset Ambient.{u}) ∈ _ at h
    rwa [finePoint_old, finePoint_new] at h
  have halves : convexHull ℝ (oldEdge.{u} 0 1 : Set Ambient.{u}) =
      convexHull ℝ (leftHalf : Set Ambient.{u}) ∪ convexHull ℝ (rightHalf : Set Ambient.{u}) := by
    simpa only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, oldEdge, leftHalf, rightHalf,
      midPoint] using split_segment (oldPoint.{u} 0) (oldPoint 1)
  constructor
  · rintro s ⟨_, i, j, e, hs⟩
    change s ⊆ ({finePoint i, finePoint j} : Finset Ambient.{u}) at hs
    have hsub := convexHull_mono (Finset.coe_subset.mpr hs) (𝕜 := ℝ)
    rcases fine_edge_cases i j e with ⟨a, b, hab, _, he⟩ | he | he <;> rw [he] at hsub
    · exact ⟨_, coarseEmbedded.edge_mem hab, hsub⟩
    · exact ⟨_, coarseEdge, hsub.trans (halves ▸ Set.subset_union_left)⟩
    · exact ⟨_, coarseEdge, hsub.trans (halves ▸ Set.subset_union_right)⟩
  · intro t ht x hx
    rcases coarseEmbedded.face_cases ht with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
    · have h := fineEmbedded.{u}.singleton_mem i.castSucc
      change ({finePoint i.castSucc} : Finset Ambient.{u}) ∈ _ at h
      rw [finePoint_old] at h
      exact ⟨_, h, Set.Subset.rfl, hx⟩
    · change x ∈ convexHull ℝ (oldEdge.{u} i j : Set Ambient.{u}) at hx
      change ∃ s ∈ fineEmbedded.{u}.complex.faces,
        convexHull ℝ (s : Set Ambient.{u}) ⊆ convexHull ℝ (oldEdge.{u} i j : Set Ambient.{u}) ∧
          x ∈ convexHull ℝ (s : Set Ambient.{u})
      by_cases hr : removed i j
      · have hEdge : oldEdge.{u} i j = oldEdge 0 1 := by
          rcases hr with ⟨hi, hj⟩ | ⟨hi, hj⟩
          · have hi' : i = 0 := Fin.ext hi
            have hj' : j = 1 := Fin.ext hj
            subst i
            subst j
            rfl
          · have hi' : i = 1 := Fin.ext hi
            have hj' : j = 0 := Fin.ext hj
            subst i
            subst j
            exact Finset.pair_comm _ _
        rw [hEdge, halves] at hx ⊢
        rcases hx with hl | hr
        · exact ⟨_, leftFace, Set.subset_union_left, hl⟩
        · exact ⟨_, rightFace, Set.subset_union_right, hr⟩
      · have he := fineEmbedded.{u}.edge_mem ((fine_adj_old_iff i j).mpr ⟨hij, hr⟩)
        change ({finePoint i.castSucc, finePoint j.castSucc} : Finset Ambient.{u}) ∈ _ at he
        rw [finePoint_old, finePoint_old] at he
        exact ⟨_, he, Set.Subset.rfl, hx⟩

end
end OMA

namespace OMA

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private noncomputable def edgeLaplacian {K : FiniteComplex E} (G : LocalInnerProduct K) :
    Matrix (Face K 0) (Face K 0) ℝ :=
  (boundary K 0 * (G.gram 1)⁻¹ * (boundary K 0).transpose).transpose

private theorem boundary_column (K : FiniteComplex E) (e : Face K 1) :
    ∃ a b : Face K 0, a ≠ b ∧ e.val = a.val ∪ b.val ∧
      ∀ i, boundary K 0 i e = if i = a then 1 else if i = b then -1 else 0 := by
  letI : LinearOrder E := linearOrderOfSTO WellOrderingRel
  let orderDecEq : DecidableEq E := inferInstance
  let p := e.val.orderEmbOfFin e.property.2
  have hm (i : Fin 2) : p i ∈ e.val := e.val.orderEmbOfFin_mem _ _
  have hn : p 0 ≠ p 1 := fun h => (by decide : (0 : Fin 2) ≠ 1) (p.injective h)
  have hcard (i : Fin 2) : (e.val.erase (p i)).card = 1 := by
    rw [Finset.card_erase_of_mem (hm i), e.property.2]
  have hf (i : Fin 2) : e.val.erase (p i) ∈ K.faces :=
    K.down_closed e.property.1 (Finset.erase_subset _ _) (Finset.card_pos.mp (by rw [hcard]; decide))
  let a : Face K 0 := ⟨e.val.erase (p 0), hf 0, hcard 0⟩
  let b : Face K 0 := ⟨e.val.erase (p 1), hf 1, hcard 1⟩
  have hne : a ≠ b := by
    intro h
    have h' : p 0 ∈ b.val := Finset.mem_erase.mpr ⟨hn, hm 0⟩
    rw [← h] at h'
    exact Finset.notMem_erase _ _ h'
  refine ⟨a, b, hne, ?_, ?_⟩
  · letI : DecidableEq E := fun a b => Classical.propDecidable (a = b)
    ext z
    rw [Finset.mem_union]
    change z ∈ e.val ↔ z ∈ @Finset.erase E orderDecEq e.val (p 0) ∨
      z ∈ @Finset.erase E orderDecEq e.val (p 1)
    simp only [@Finset.mem_erase E orderDecEq]
    constructor
    · intro h
      by_cases he : z = p 0
      · exact Or.inr ⟨he ▸ hn, h⟩
      · exact Or.inl ⟨he, h⟩
    · rintro (h | h) <;> exact h.2
  · intro i
    unfold boundary
    rw [Fin.sum_univ_two]
    change ((if i.val = a.val then (-1 : ℝ) ^ (0 : ℕ) else 0) +
      (if i.val = b.val then (-1 : ℝ) ^ (1 : ℕ) else 0)) = _
    have hiff (x y : Face K 0) : x.val = y.val ↔ x = y := Subtype.val_injective.eq_iff
    simp only [hiff, pow_zero, pow_one]
    by_cases ha : i = a
    · subst i
      simp only [if_pos rfl, if_neg hne, add_zero]
    · simp only [if_neg ha, zero_add]

private theorem column_sum (K : FiniteComplex E) (e : Face K 1) :
    ∑ i : Face K 0, boundary K 0 i e = 0 := by
  obtain ⟨a, b, hab, _, h⟩ := boundary_column K e
  have he (i : Face K 0) :
      boundary K 0 i e = (if i = a then 1 else 0) - (if i = b then 1 else 0) := by
    rw [h]
    by_cases ha : i = a
    · subst i
      simp [hab]
    · by_cases hb : i = b <;> simp [ha, hb, hab.symm]
  simp_rw [he]
  rw [Finset.sum_sub_distrib]
  simp

private theorem column_product (K : FiniteComplex E) (e : Face K 1) {i j : Face K 0}
    (hne : i ≠ j) : boundary K 0 i e * boundary K 0 j e =
      if i.val ∪ j.val = e.val then -1 else 0 := by
  obtain ⟨a, b, hab, he, h⟩ := boundary_column K e
  have endpoint (k : Face K 0) (hk : k.val ⊆ e.val) : k = a ∨ k = b := by
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp k.property.2
    have hm : v ∈ e.val := hk (by simp [hv])
    rw [he, Finset.mem_union] at hm
    rcases hm with hm | hm
    · left
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le
      · simpa [hv] using hm
      · rw [a.property.2, k.property.2]
    · right
      apply Subtype.ext
      apply Finset.eq_of_subset_of_card_le
      · simpa [hv] using hm
      · rw [b.property.2, k.property.2]
  by_cases hUnion : i.val ∪ j.val = e.val
  · have hi := endpoint i (hUnion ▸ Finset.subset_union_left)
    have hj := endpoint j (hUnion ▸ Finset.subset_union_right)
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact (hne rfl).elim
    · simp [h, hUnion, hab, hab.symm]
    · simp [h, hUnion, hab, hab.symm]
    · exact (hne rfl).elim
  · rw [h i, h j, if_neg hUnion]
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      by_cases hi' : i = b <;> by_cases hj' : j = b <;>
      simp_all [Finset.union_comm]

private noncomputable def weightedLaplacian (K : FiniteComplex E) (w : Face K 1 → ℝ) :
    Matrix (Face K 0) (Face K 0) ℝ :=
  (boundary K 0 * Matrix.diagonal w * (boundary K 0).transpose).transpose

private theorem weighted_apply (K : FiniteComplex E) (w : Face K 1 → ℝ) (i j : Face K 0) :
    weightedLaplacian K w i j = ∑ e, boundary K 0 i e * boundary K 0 j e * w e := by
  simp only [weightedLaplacian, Matrix.transpose_apply]
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

private theorem weighted_sum (K : FiniteComplex E) (w : Face K 1 → ℝ) (i : Face K 0) :
    ∑ j, weightedLaplacian K w i j = 0 := by
  simp_rw [weighted_apply, mul_right_comm (boundary K 0 i _) (boundary K 0 _ _) (w _)]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, column_sum, mul_zero, Finset.sum_const_zero]

private theorem gram_edges_diagonal {ι : Type*} [Finite ι] (g : EmbeddedGraph ι E)
    (H : LocalInnerProduct g.complex) : H.gram 1 = Matrix.diagonal (fun e => H.gram 1 e e) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp
  · rw [Matrix.diagonal_apply_ne _ h]
    apply H.orthogonal
    rintro ⟨t, ht, hi, hj⟩
    have hcard := g.card_le_two ht
    exact h (Subtype.ext ((Finset.eq_of_subset_of_card_le hi (i.property.2.symm ▸ hcard)).trans
      (Finset.eq_of_subset_of_card_le hj (j.property.2.symm ▸ hcard)).symm))

private theorem laplacian_weighted {ι : Type*} [Finite ι] (g : EmbeddedGraph ι E)
    (H : LocalInnerProduct g.complex) : edgeLaplacian H =
      weightedLaplacian g.complex (fun e => (H.gram 1 e e)⁻¹) := by
  have hinv : (H.gram 1)⁻¹ = Matrix.diagonal (fun e => (H.gram 1 e e)⁻¹) := by
    apply Matrix.inv_eq_left_inv
    conv_lhs => arg 2; rw [gram_edges_diagonal g H]
    rw [Matrix.diagonal_mul_diagonal]
    have h (i : Face g.complex 1) := ne_of_gt ((H.positiveDefinite 1).diag_pos (i := i))
    simp only [Pi.mul_apply, inv_mul_cancel₀ (h _), ← Matrix.diagonal_one]
  unfold edgeLaplacian weightedLaplacian
  rw [hinv]

namespace EmbeddedGraph

variable {ι : Type*} [Finite ι] (g : EmbeddedGraph ι E)

private noncomputable def edge {i j : ι} (h : g.adj i j) : Face g.complex 1 :=
  ⟨{g.point i, g.point j}, g.edge_mem h,
    Finset.card_pair (fun he => g.loopless i (g.point.injective he ▸ h))⟩

private theorem weighted_offDiag (w : Face g.complex 1 → ℝ) {i j : ι} (hne : i ≠ j) :
    weightedLaplacian g.complex w (g.vertexEquiv i) (g.vertexEquiv j) =
      if h : g.adj i j then -w (g.edge h) else 0 := by
  have hp : (g.vertexEquiv i).val ∪ (g.vertexEquiv j).val = {g.point i, g.point j} := by
    simp only [g.vertexEquiv_val, Finset.singleton_union]
  rw [weighted_apply]
  simp_rw [column_product _ _ (fun h => hne (g.vertexEquiv.injective h)), hp]
  by_cases h : g.adj i j
  · rw [dif_pos h, Finset.sum_eq_single (g.edge h)]
    · change (if ({g.point i, g.point j} : Finset E) = {g.point i, g.point j} then (-1 : ℝ) else 0) *
        w (g.edge h) = -w (g.edge h)
      simp
    · intro e _ he
      have hn : ({g.point i, g.point j} : Finset E) ≠ e.val :=
        fun hh => he (Subtype.ext hh.symm)
      simp [hn]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro e _
    have hn : ({g.point i, g.point j} : Finset E) ≠ e.val := fun hh =>
      h ((g.pair_face_iff hne).1 (hh ▸ e.property.1))
    simp [hn]

end EmbeddedGraph
end OMA

namespace OMA
universe u

private noncomputable def adjMatrix : Matrix (Fin 50) (Fin 50) ℝ :=
  Matrix.of fun i j => if cadj i j then 1 else 0

private theorem indicator_sum {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    (∑ i, if p i then (1 : ℝ) else 0) = (Finset.univ.filter p).card := by
  rw [← Finset.sum_filter]
  simp

private theorem adj_sum (i : Fin 50) : ∑ j, adjMatrix i j = 7 := by
  change (∑ j, if cadj i j then (1 : ℝ) else 0) = 7
  rw [indicator_sum]
  have h : (Finset.univ.filter (cadj i)).card = 7 := by
    change (Finset.univ.filter (fun j : Fin 50 => hsAdj i.val j.val = true)).card = 7
    rw [card_filter_range]
    exact hs_regular i
  exact_mod_cast h

private theorem adj_square :
    adjMatrix * adjMatrix = (6 : ℝ) • 1 - adjMatrix + Matrix.of (fun _ _ => 1) := by
  apply Matrix.ext
  intro i j
  let p := fun k => hsAdj i.val k && hsAdj j.val k
  have he (k : Fin 50) : adjMatrix i k * adjMatrix k j =
      if p k.val = true then 1 else 0 := by
    have hsym : cadj k j ↔ cadj j k := ⟨fun h => coarse_symm h, fun h => coarse_symm h⟩
    have hp : (p k.val = true) ↔ cadj i k ∧ cadj j k := by
      simp only [p, Bool.and_eq_true, cadj]
    simp only [adjMatrix, Matrix.of_apply]
    by_cases hi : cadj i k
    · by_cases hj : cadj j k
      · rw [if_pos hi, if_pos (hsym.mpr hj), if_pos (hp.mpr ⟨hi, hj⟩), one_mul]
      · rw [if_pos hi, if_neg (fun h => hj (hsym.mp h)),
          if_neg (fun h => hj (hp.mp h).2), mul_zero]
    · rw [if_neg hi, if_neg (fun h => hi (hp.mp h).1), zero_mul]
  have hc : (∑ k, adjMatrix i k * adjMatrix k j) = (count50 p : ℝ) := by
    calc
      _ = ∑ k : Fin 50, if p k.val = true then (1 : ℝ) else 0 :=
        Finset.sum_congr rfl (fun k _ => he k)
      _ = _ := by rw [indicator_sum, card_filter_range]; rfl
  rw [Matrix.mul_apply, hc]
  by_cases hij : i = j
  · subst j
    have hp : p = hsAdj i.val := by funext k; simp [p]
    rw [hp, hs_regular i]
    norm_num [adjMatrix, coarse_loopless i]
  · have hc := hs_common i j hij
    change count50 p = if cadj i j then 0 else 1 at hc
    rw [hc]
    by_cases h : cadj i j <;>
      simp [adjMatrix, Matrix.one_apply, hij, h]

private noncomputable def degreeMatrix : Matrix (Fin 50) (Fin 50) ℝ :=
  (7 : ℝ) • 1 - adjMatrix

private noncomputable def gramMatrix : Matrix (Fin 50) (Fin 50) ℝ :=
  (1 / 50 : ℝ) • ((8 : ℝ) • 1 + adjMatrix)

private theorem coarse_spectral :
    (degreeMatrix * gramMatrix - 1).rank ≤ 1 := by
  have h : degreeMatrix * gramMatrix - 1 =
      Matrix.vecMulVec (fun _ : Fin 50 => -(1 / 50 : ℝ)) (fun _ : Fin 50 => 1) := by
    unfold degreeMatrix gramMatrix
    rw [mul_smul_comm]
    have hmul : ((7 : ℝ) • (1 : Matrix (Fin 50) (Fin 50) ℝ) - adjMatrix) *
        ((8 : ℝ) • 1 + adjMatrix) = (56 : ℝ) • 1 - adjMatrix - adjMatrix * adjMatrix := by
      simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one]
      module
    rw [hmul, adj_square]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  rw [h]
  exact Matrix.rank_vecMulVec_le _ _

private noncomputable def coarseSigned : Matrix (Face coarseEmbedded.{u}.complex 0)
    (Face coarseEmbedded.{u}.complex 1) ℝ := boundary coarseEmbedded.complex 0

private noncomputable def coarseUnsigned : Matrix (Face coarseEmbedded.{u}.complex 0)
    (Face coarseEmbedded.{u}.complex 1) ℝ :=
  Matrix.of fun i e => |coarseSigned i e|

private noncomputable def coarseD : Matrix (Face coarseEmbedded.{u}.complex 0)
    (Face coarseEmbedded.{u}.complex 0) ℝ :=
  weightedLaplacian coarseEmbedded.complex (fun _ => 1)

private theorem coarseD_offdiag (i j : Fin 50) (hne : i ≠ j) :
    coarseD.{u} (coarseEmbedded.vertexEquiv i) (coarseEmbedded.vertexEquiv j) = -adjMatrix i j := by
  unfold coarseD
  rw [coarseEmbedded.weighted_offDiag _ hne]
  by_cases h : cadj i j
  · rw [dif_pos (show coarseEmbedded.{u}.adj i j from h)]
    simp [adjMatrix, h]
  · rw [dif_neg (show ¬ coarseEmbedded.{u}.adj i j from h)]
    simp [adjMatrix, h]

private theorem coarseD_coords :
    coarseD.{u}.submatrix coarseEmbedded.vertexEquiv coarseEmbedded.vertexEquiv = degreeMatrix := by
  let e := coarseEmbedded.{u}.vertexEquiv
  ext i j
  change coarseD.{u} (e i) (e j) = degreeMatrix i j
  by_cases h : i = j
  · subst j
    have hs : ∑ j, coarseD.{u} (e i) (e j) = 0 := by
      rw [e.sum_comp]
      exact weighted_sum _ _ _
    have ht : ∑ j, (coarseD.{u} (e i) (e j) + adjMatrix i j) = coarseD.{u} (e i) (e i) := by
      rw [Finset.sum_eq_single i]
      · simp [adjMatrix, coarse_loopless i]
      · intro j _ hj
        rw [coarseD_offdiag i j hj.symm, neg_add_cancel]
      · simp
    rw [Finset.sum_add_distrib, hs, adj_sum, zero_add] at ht
    simpa [degreeMatrix, adjMatrix, coarse_loopless i] using ht.symm
  · simpa [degreeMatrix, Matrix.one_apply, h] using coarseD_offdiag.{u} i j h

private theorem unsigned_coords :
    (coarseUnsigned.{u} * coarseUnsigned.{u}.transpose).submatrix
      coarseEmbedded.vertexEquiv coarseEmbedded.vertexEquiv = (7 : ℝ) • 1 + adjMatrix := by
  let e := coarseEmbedded.{u}.vertexEquiv
  have hd (i j : Fin 50) : coarseD.{u} (e i) (e j) = degreeMatrix i j :=
    congrArg (fun M : Matrix (Fin 50) (Fin 50) ℝ => M i j) coarseD_coords.{u}
  have hsum (i j : Fin 50) : coarseD.{u} (e i) (e j) =
      ∑ a, coarseSigned.{u} (e i) a * coarseSigned.{u} (e j) a := by
    simpa only [coarseD, weighted_apply, mul_one, coarseSigned]
  ext i j
  change (coarseUnsigned.{u} * coarseUnsigned.{u}.transpose) (e i) (e j) = _
  simp only [Matrix.mul_apply, Matrix.transpose_apply, coarseUnsigned, Matrix.of_apply, ← abs_mul]
  by_cases h : i = j
  · subst j
    calc
      _ = ∑ a, coarseSigned.{u} (e i) a * coarseSigned.{u} (e i) a := by
        apply Finset.sum_congr rfl
        intro a _
        exact abs_of_nonneg (mul_self_nonneg _)
      _ = _ := by
        rw [← hsum, hd]
        simp [degreeMatrix, adjMatrix, coarse_loopless i]
  · have hnonpos (a : Face coarseEmbedded.{u}.complex 1) :
        coarseSigned.{u} (e i) a * coarseSigned.{u} (e j) a ≤ 0 := by
      unfold coarseSigned
      rw [column_product _ _ (fun ha => h (e.injective ha))]
      split <;> norm_num
    calc
      _ = ∑ a, -(coarseSigned.{u} (e i) a * coarseSigned.{u} (e j) a) := by
        apply Finset.sum_congr rfl
        intro a _
        exact abs_of_nonpos (hnonpos a)
      _ = _ := by
        rw [Finset.sum_neg_distrib, ← hsum, hd]
        simp [degreeMatrix, Matrix.one_apply, h]

private noncomputable def coarseGram : Matrix (Face coarseEmbedded.{u}.complex 0)
    (Face coarseEmbedded.{u}.complex 0) ℝ :=
  (1 / 50 : ℝ) • (1 + coarseUnsigned.{u} * coarseUnsigned.{u}.transpose)

private theorem coarseGram_positive : (coarseGram.{u}).PosDef := by
  unfold coarseGram
  apply Matrix.PosDef.smul _ (by norm_num : (0 : ℝ) < 1 / 50)
  apply Matrix.PosDef.one.add_posSemidef
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose coarseUnsigned.{u}

private theorem coarseGram_coords : (coarseGram.{u}).submatrix
    coarseEmbedded.vertexEquiv coarseEmbedded.vertexEquiv = gramMatrix := by
  let e := coarseEmbedded.{u}.vertexEquiv
  have h (i j : Fin 50) : (coarseUnsigned.{u} * coarseUnsigned.{u}.transpose) (e i) (e j) =
      ((7 : ℝ) • 1 + adjMatrix) i j :=
    congrArg (fun M : Matrix (Fin 50) (Fin 50) ℝ => M i j) unsigned_coords.{u}
  ext i j
  change (coarseGram.{u}) (e i) (e j) = _
  simp only [coarseGram, gramMatrix, Matrix.smul_apply, Matrix.add_apply, h, smul_eq_mul]
  by_cases he : i = j
  · subst j
    simp
    ring
  · simp [Matrix.one_apply, he, (fun h => he (e.injective h) : e i ≠ e j)]

private noncomputable def coarseMetric : LocalInnerProduct coarseEmbedded.{u}.complex where
  gram
    | 0 => coarseGram
    | _ + 1 => 1
  positiveDefinite
    | 0 => coarseGram_positive
    | _ + 1 => Matrix.PosDef.one
  orthogonal := by
    intro n i j h
    have hne : i ≠ j := fun he => h ⟨i.val, i.property.1, Finset.Subset.refl _, he ▸ Finset.Subset.refl _⟩
    cases n with
    | succ n =>
      change (1 : Matrix _ _ ℝ) i j = 0
      exact Matrix.one_apply_ne hne
    | zero =>
      let e := coarseEmbedded.{u}.vertexEquiv
      obtain ⟨a, rfl⟩ := e.surjective i
      obtain ⟨b, rfl⟩ := e.surjective j
      have hne' : a ≠ b := fun hab => hne (congrArg e hab)
      have hnot : ¬ cadj a b := fun adj => h ((coarseEmbedded.coface_iff a b hne').mpr adj)
      change (coarseGram.{u}) (e a) (e b) = 0
      have hz := congrArg (fun M : Matrix (Fin 50) (Fin 50) ℝ => M a b) coarseGram_coords.{u}
      change (coarseGram.{u}) (e a) (e b) = gramMatrix a b at hz
      rw [hz]
      simp [gramMatrix, adjMatrix, Matrix.one_apply, hne', hnot]

private theorem coarse_up_rank : (upOperator (coarseMetric.{u}) - 1).rank ≤ 1 := by
  let e := coarseEmbedded.{u}.vertexEquiv
  have hD : coarseSigned.{u} * coarseSigned.{u}.transpose = coarseD.{u} := by
    ext i j
    simp only [coarseSigned, coarseD, weighted_apply, mul_one, Matrix.mul_apply, Matrix.transpose_apply]
  have h : (upOperator (coarseMetric.{u}) - 1).submatrix e e = degreeMatrix * gramMatrix - 1 := by
    change ((coarseSigned.{u} * (1 : Matrix (Face coarseEmbedded.{u}.complex 1)
      (Face coarseEmbedded.{u}.complex 1) ℝ)⁻¹ *
      coarseSigned.{u}.transpose * coarseGram.{u} - 1).submatrix e e) = _
    rw [inv_one, Matrix.mul_one, hD]
    change (coarseD.{u} * coarseGram.{u}).submatrix e e - (1 : Matrix _ _ ℝ).submatrix e e = _
    rw [← Matrix.submatrix_mul_equiv _ _ e e e, Matrix.submatrix_one_equiv,
      coarseD_coords, coarseGram_coords]
  rw [← Matrix.rank_submatrix _ e e, h]
  exact coarse_spectral

end OMA

namespace OMA

private structure SubdividedGraphWitness (E : Type*) [AddCommGroup E] [Module ℝ E] where
  coarse : FiniteComplex E
  fine : FiniteComplex E
  subdivision : IsSubdivision fine coarse
  coarseMetric : LocalInnerProduct coarse
  coarseCount : Fintype.card (Face coarse 0) = 50
  fineVertex : Fin 51 ≃ Face fine 0
  coarseRank : (upOperator coarseMetric - 1).rank ≤ 1
  graph : SplitGraph (Fin 51)
  metricLocal : ∀ H : LocalInnerProduct fine, ∀ i j, i ≠ j → ¬ graph.adj i j →
    H.gram 0 (fineVertex i) (fineVertex j) = 0
  laplacianZero : ∀ H : LocalInnerProduct fine, ∀ i j, i ≠ j → ¬ graph.adj i j →
    edgeLaplacian H (fineVertex i) (fineVertex j) = 0
  laplacianNeg : ∀ H : LocalInnerProduct fine, ∀ i j, graph.adj i j →
    edgeLaplacian H (fineVertex i) (fineVertex j) < 0
  laplacianSum : ∀ H : LocalInnerProduct fine, ∀ i,
    ∑ j, edgeLaplacian H (fineVertex i) (fineVertex j) = 0

universe u

private theorem subdividedGraphWitness :
    Nonempty (SubdividedGraphWitness (ULift.{u} (Fin 50 → ℝ))) := by
  refine ⟨{
    coarse := coarseEmbedded.complex
    fine := fineEmbedded.complex
    subdivision := graph_subdivision
    coarseMetric := coarseMetric
    coarseCount := by simpa only [Fintype.card_fin] using
      (Fintype.card_congr coarseEmbedded.{u}.vertexEquiv).symm
    fineVertex := fineEmbedded.vertexEquiv
    coarseRank := coarse_up_rank
    graph := fine_graph
    metricLocal := ?_
    laplacianZero := ?_
    laplacianNeg := ?_
    laplacianSum := ?_ }⟩
  · intro H i j hne hn
    exact H.orthogonal 0 _ _ (fun h => hn ((fineEmbedded.{u}.coface_iff i j hne).mp h))
  · intro H i j hne hn
    change ¬ fineEmbedded.{u}.adj i j at hn
    rw [laplacian_weighted, fineEmbedded.{u}.weighted_offDiag _ hne, dif_neg hn]
  · intro H i j h
    change fineEmbedded.{u}.adj i j at h
    have hne : i ≠ j := fun e => fineEmbedded.{u}.loopless i (e ▸ h)
    rw [laplacian_weighted, fineEmbedded.{u}.weighted_offDiag _ hne, dif_pos h]
    exact neg_lt_zero.mpr (inv_pos.mpr (H.positiveDefinite 1).diag_pos)
  · intro H i
    rw [laplacian_weighted]
    change ∑ j, weightedLaplacian _ _ (fineEmbedded.{u}.vertexEquiv i)
      (fineEmbedded.{u}.vertexEquiv j) = 0
    rw [fineEmbedded.{u}.vertexEquiv.sum_comp]
    exact weighted_sum _ _ _

end OMA

open OMA OMA.S_mo_487128

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487128.main) := by
  intro main
  obtain ⟨C⟩ := subdividedGraphWitness
  obtain ⟨H, P, I, split, adj⟩ := main C.coarse C.fine C.subdivision C.coarseMetric
  have hr := rank_bound_of_split (split 0) (shifted_upOperator_intertwines adj)
  have hcount : Fintype.card (Face C.fine 0) = 51 := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr C.fineVertex).symm
  rw [C.coarseCount, hcount] at hr
  have hf : (upOperator H - 1).rank ≤ 2 := by
    have hc := C.coarseRank
    omega
  have ht : (upOperator H - 1).transpose = H.gram 0 * edgeLaplacian H - 1 := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, upOperator, Matrix.transpose_mul,
      transpose_gram, edgeLaplacian]
  letI : DecidableEq (Fin 51) := fun i j => Classical.propDecidable (i = j)
  let e := C.fineVertex
  have he : ((upOperator H - 1).transpose).submatrix e e =
      (H.gram 0).submatrix e e * (edgeLaplacian H).submatrix e e - 1 := by
    rw [ht]
    change (H.gram 0 * edgeLaplacian H).submatrix e e - (1 : Matrix _ _ ℝ).submatrix e e = _
    rw [← Matrix.submatrix_mul_equiv _ _ e e e, Matrix.submatrix_one_equiv]
  have hl := splitGraph_rank C.graph ((H.gram 0).submatrix e e) ((edgeLaplacian H).submatrix e e)
    ((H.positiveDefinite 0).submatrix e.injective)
    (C.metricLocal H) (C.laplacianZero H) (C.laplacianNeg H) (C.laplacianSum H)
  have hlow : 2 < ((upOperator H - 1).transpose.submatrix e e).rank :=
    Eq.mpr (congrArg (fun M : Matrix (Fin 51) (Fin 51) ℝ => 2 < M.rank) he) hl
  rw [Matrix.rank_submatrix _ e e, Matrix.rank_transpose] at hlow
  exact (Nat.not_lt_of_ge hf) hlow
