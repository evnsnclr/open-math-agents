import OMAStatements.S_mo_350793
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Topology.TietzeExtension

/-
For every Hausdorff second-countable connected compact complex manifold X of
dimension one, every open simply connected G : Set X, every homeomorphism
frontier G ≃ₜ UnitCircle, and every f : OpenPartialHomeomorph X ℂ with source G
and target UnitDisk, for every p ∈ frontier G and V ∈ 𝓝 p there is W ∈ 𝓝 p
with W ⊆ V and IsPreconnected (G ∩ W).
-/

section
open Set Filter Complex Metric Bornology OMA.S_mo_350793
open Topology
open scoped Topology ContDiff Manifold

namespace OMA.Mo350793

private theorem im_sub_eq_of_exp_eq {Y : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] {f g : Y → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ y, Complex.exp (f y) = Complex.exp (g y)) (x y : Y) :
    (f x - g x).im = (f y - g y).im := by
  let a : Y → ℝ := fun z => (f z - g z).im
  have ha : Continuous a := Complex.continuous_im.comp (hf.sub hg)
  have hae (z : Y) : Circle.exp (a z) = 1 := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hfg z)
    have ha' : a z = (n : ℝ) * (2 * Real.pi) := by
      dsimp [a]
      rw [hn, add_im, add_sub_cancel_left]
      simp [mul_assoc, Complex.mul_I_im, Complex.mul_re]
    rw [ha', Circle.exp_int_mul_two_pi]
  exact Circle.isCoveringMap_exp.const_of_comp ha (fun w z => (hae w).trans (hae z).symm) x y

private theorem no_global_nonzero_with_power_at_infinity {a : ℂ} {r : ℝ} (hr : 0 < r)
    {n : ℤ} (hn : n ≠ 0) {F : ℂ → ℂ} (hc : Continuous F) (hF : ∀ z, F z ≠ 0)
    (hef : ∀ z ∈ sphere a r, F z = (z - a) ^ n) : False := by
  have hsc : IsSimplyConnected (univ : Set ℂ) := by
    letI : ContractibleSpace (univ : Set ℂ) := (convex_univ : Convex ℝ (univ : Set ℂ)).contractibleSpace
      univ_nonempty
    change SimplyConnectedSpace (univ : Set ℂ)
    infer_instance
  obtain ⟨L,hLc,hLe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hc.continuousOn (by rintro ⟨z,_,hz⟩; exact hF z hz)
  let f : ℝ → ℂ := fun t => L (circleMap a r t)
  let g : ℝ → ℂ := fun t => (n : ℂ) * (Complex.log (r : ℂ) + (t : ℂ) * Complex.I)
  have hf : Continuous f := (continuousOn_univ.mp hLc).comp (by unfold circleMap; fun_prop)
  have hg : Continuous g := by unfold g; fun_prop
  have hefg (t : ℝ) : Complex.exp (f t) = Complex.exp (g t) := by
    have he := hLe (mem_univ (circleMap a r t))
    change Complex.exp (L (circleMap a r t)) = F (circleMap a r t) at he
    change Complex.exp (L (circleMap a r t)) = _
    rw [he, hef _ (circleMap_mem_sphere a hr.le t), circleMap_sub_center, circleMap_zero,
      show Complex.exp (g t) = ((r : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) ^ n from by
        unfold g
        rw [Complex.exp_int_mul, Complex.exp_add, Complex.exp_log (ofReal_ne_zero.mpr hr.ne')] ]
  have hconst := im_sub_eq_of_exp_eq hf hg hefg (2 * Real.pi) 0
  have hzero : f (2 * Real.pi) = f 0 := by
    dsimp [f]
    rw [← zero_add (2 * Real.pi), periodic_circleMap a r 0]
  rw [hzero] at hconst
  have hgn (t : ℝ) : (g t).im = (n : ℝ) * ((Complex.log (r : ℂ)).im + t) := by
    unfold g
    rw [mul_im, add_im, mul_I_im]
    simp
  simp only [sub_im, hgn, add_zero] at hconst
  have hmul : (n : ℝ) * (2 * Real.pi) = 0 := by linarith
  exact (mul_ne_zero (by exact_mod_cast hn) (by positivity)) hmul

private theorem frontier_component_subset_closed {K : Set ℂ} (hK : IsClosed K)
    (a : ℂ) : frontier (connectedComponentIn Kᶜ a) ⊆ K := by
  let U := connectedComponentIn Kᶜ a
  have hU : IsOpen U := hK.isOpen_compl.connectedComponentIn
  intro z hz
  by_contra hzK
  let V := connectedComponentIn Kᶜ z
  have hzV : z ∈ V := mem_connectedComponentIn hzK
  have hV : IsOpen V := hK.isOpen_compl.connectedComponentIn
  obtain ⟨w, hwV, hwU⟩ := mem_closure_iff_nhds.mp hz.1 _ (hV.mem_nhds hzV)
  have hEq : U = V := (connectedComponentIn_eq hwU).trans (connectedComponentIn_eq hwV).symm
  exact hz.2 (hU.interior_eq.symm ▸ hEq.symm ▸ hzV)

private theorem no_log_of_separated_puncture {K : Set ℂ} (hK : IsClosed K)
    {a : ℂ} (ha : a ∉ K) {n : ℤ} (hn : n ≠ 0) {P : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (haU : a ∈ U) (hb : IsBounded U)
    (hUK : frontier U ⊆ K) (hPc : ContinuousOn P (closure U)) (hP : ∀ z ∈ closure U, P z ≠ 0)
    {L : K → ℂ} (hL : Continuous L)
    (hLog : ∀ z : K, Complex.exp (L z) * P z = ((z : ℂ) - a) ^ n) : False := by
  classical
  obtain ⟨l, hl⟩ := (show C(K,ℂ) from ⟨L,hL⟩).exists_restrict_eq hK
  let F := U.piecewise (fun z => Complex.exp (l z) * P z) (fun z => (z - a) ^ n)
  have hFcont : Continuous F := by
    apply continuous_piecewise
    · intro z hz
      have hzK := hUK hz
      have hlz := congrArg (fun q : C(K,ℂ) => q ⟨z,hzK⟩) hl
      change l z = L ⟨z,hzK⟩ at hlz
      rw [hlz]
      exact hLog ⟨z,hzK⟩
    · exact l.continuous.continuousOn.cexp.mul hPc
    · exact (continuous_id.sub continuous_const).continuousOn.zpow₀ n
        (fun z hz => Or.inl (sub_ne_zero.mpr fun h => by
          have hw : z ∉ U := by simpa [hU.isClosed_compl.closure_eq] using hz
          have hza : z = a := h
          exact hw (hza.symm ▸ haU)))
  have hF (z : ℂ) : F z ≠ 0 := by
    by_cases hz : z ∈ U
    · rw [show F z = _ from piecewise_eq_of_mem U _ _ hz]
      exact mul_ne_zero (Complex.exp_ne_zero _) (hP _ (subset_closure hz))
    · rw [show F z = _ from piecewise_eq_of_notMem U _ _ hz]
      exact zpow_ne_zero _ (sub_ne_zero.mpr fun h => hz (h.symm ▸ haU))
  obtain ⟨r,hr⟩ := hb.subset_ball a
  let R := max 1 r
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  apply no_global_nonzero_with_power_at_infinity hR hn hFcont hF
  intro z hz
  exact piecewise_eq_of_notMem U _ _ fun hzU =>
    (mem_ball.mp (hr hzU)).not_ge ((mem_sphere.mp hz).symm ▸ le_max_right (1 : ℝ) r)

private theorem ratio_log_along_joinedIn {K : Set ℂ} {a b : ℂ} (h : JoinedIn Kᶜ a b) :
    ∃ L : K → ℂ, Continuous L ∧ ∀ z : K, Complex.exp (L z) = ((z : ℂ) - b) / ((z : ℂ) - a) := by
  obtain ⟨p, hp⟩ := h
  have hne (z : K) (t : unitInterval) : (z : ℂ) - p t ≠ 0 :=
    sub_ne_zero.mpr fun he => hp t (he ▸ z.2)
  let H : C(unitInterval × K, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨((q.2 : ℂ) - p q.1) / ((q.2 : ℂ) - a),
        div_ne_zero (hne q.2 q.1) (by simpa using hne q.2 0)⟩, by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_snd |>.sub (p.continuous.comp continuous_fst)).div
        (continuous_subtype_val.comp continuous_snd |>.sub continuous_const)
        (fun q => by simpa using hne q.2 0)⟩
  let L₀ : C(K,ℂ) := ContinuousMap.const K 0
  have h₀ (z : K) : H (0,z) = ⟨_, Complex.exp_ne_zero (L₀ z)⟩ := by
    apply Subtype.ext
    change ((z : ℂ) - p 0) / ((z : ℂ) - a) = Complex.exp 0
    have hn : (z : ℂ) - a ≠ 0 := by simpa using hne z 0
    simp [hn]
  let L := Complex.isCoveringMap_exp.liftHomotopy H L₀ h₀
  refine ⟨fun z => L (1,z), L.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro z
  have he := congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H L₀ h₀) (1,z)
  have he' := congrArg Subtype.val he
  change Complex.exp (L (1,z)) = ((z : ℂ) - p 1) / ((z : ℂ) - a) at he'
  simpa using he'

private theorem log_on_interval {f : unitInterval → ℂ} (hf : Continuous f)
    (hn : ∀ t, f t ≠ 0) (v : ℂ) (h₀ : Complex.exp v = f 0) :
    ∃ L : unitInterval → ℂ, Continuous L ∧ L 0 = v ∧ ∀ t, Complex.exp (L t) = f t := by
  let p : C(unitInterval, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t, hn t⟩, hf.subtype_mk _⟩
  have hp₀ : p 0 = ⟨Complex.exp v, Complex.exp_ne_zero v⟩ := Subtype.ext h₀.symm
  let L := Complex.isCoveringMap_exp.liftPath p v hp₀
  refine ⟨L, L.continuous, Complex.isCoveringMap_exp.liftPath_zero p v hp₀, ?_⟩
  intro t
  exact congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftPath_lifts p v hp₀) t)


private theorem log_combination_over_arc {F A : Set ℂ} (hF : IsClosed F)
    (e : unitInterval ≃ₜ A) (h₀ : (e 0 : ℂ) ∈ F) (h₁ : (e 1 : ℂ) ∈ F)
    (hends : ∀ t : unitInterval, (e t : ℂ) ∈ F → t = 0 ∨ t = 1)
    {g h : ℂ → ℂ} (hg : ContinuousOn g A) (hh : ContinuousOn h A)
    (hgn : ∀ z ∈ A, g z ≠ 0) (hhn : ∀ z ∈ A, h z ≠ 0)
    {G H : F → ℂ} (hG : Continuous G) (hH : Continuous H)
    (heG : ∀ z : F, Complex.exp (G z) = g z)
    (heH : ∀ z : F, Complex.exp (H z) = h z) :
    ∃ (n m : ℤ), (n ≠ 0 ∨ m ≠ 0) ∧
      ∃ L : (F ∪ A : Set ℂ) → ℂ, Continuous L ∧
        ∀ z : (F ∪ A : Set ℂ), Complex.exp (L z) = g z ^ n * h z ^ m := by
  classical
  have logArc {q : ℂ → ℂ} (hq : ContinuousOn q A) (hqn : ∀ z ∈ A, q z ≠ 0)
      {Q : F → ℂ} (heQ : ∀ z : F, Complex.exp (Q z) = q z) :
      ∃ (L : unitInterval → ℂ) (k : ℤ), Continuous L ∧
        L 0 = Q ⟨e 0,h₀⟩ ∧ L 1 = Q ⟨e 1,h₁⟩ + k * (2 * Real.pi * Complex.I) ∧
        ∀ t, Complex.exp (L t) = q (e t) := by
    have hc : Continuous (fun t : unitInterval => q (e t)) :=
      (continuousOn_iff_continuous_restrict.mp hq).comp e.continuous
    obtain ⟨L,hL,hL0,hLexp⟩ := log_on_interval hc (fun t => hqn _ (e t).2) _
      (heQ ⟨e 0,h₀⟩)
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((hLexp 1).trans (heQ ⟨e 1,h₁⟩).symm)
    exact ⟨L,k,hL,hL0,hk,hLexp⟩
  obtain ⟨gA,k,hAg,hAg0,hAg1,hAge⟩ := logArc hg hgn heG
  obtain ⟨hA,l,hAh,hAh0,hAh1,hAhe⟩ := logArc hh hhn heH
  have hlin : ∃ n m : ℤ, (n ≠ 0 ∨ m ≠ 0) ∧ n * k + m * l = 0 := by
    by_cases h : k = 0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
    · exact ⟨l,-k,Or.inr (neg_ne_zero.mpr h),by ring⟩
  obtain ⟨n,m,hnm,hzero⟩ := hlin
  let LF : F → ℂ := fun z => n * G z + m * H z
  let LA : A → ℂ := fun z => n * gA (e.symm z) + m * hA (e.symm z)
  have hLF : Continuous LF := by unfold LF; fun_prop
  have hLA : Continuous LA := by unfold LA; fun_prop
  have hpaste : ∀ (z : ℂ) (hf : z ∈ F) (ha : z ∈ A), LF ⟨z,hf⟩ = LA ⟨z,ha⟩ := by
    intro z hf ha
    let t := e.symm ⟨z,ha⟩
    have htz : (e t : ℂ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,ha⟩)
    have htf : (e t : ℂ) ∈ F := htz.symm ▸ hf
    have hz : (⟨z,hf⟩ : F) = ⟨e t,htf⟩ := Subtype.ext htz.symm
    change LF ⟨z,hf⟩ = (n : ℂ) * gA t + (m : ℂ) * hA t
    rw [hz]
    rcases hends t htf with ht | ht
    · simp [ht,hAg0,hAh0,LF]
    · have hzero' : (n : ℂ) * (k : ℂ) + (m : ℂ) * (l : ℂ) = 0 := by exact_mod_cast hzero
      simp only [ht,hAg1,hAh1,LF]
      linear_combination -(2 * (Real.pi : ℂ) * Complex.I) * hzero'
  let L (z : ℂ) := if hz : z ∈ F then LF ⟨z,hz⟩
    else if hz' : z ∈ A then LA ⟨z,hz'⟩ else 0
  have hLf (z : F) : L z = LF z := by simp [L,z.2]
  have hLa (z : A) : L z = LA z := by
    by_cases hz : (z : ℂ) ∈ F
    · simpa [L,hz] using hpaste z hz z.2
    · simp [L,hz,z.2]
  have hL : ContinuousOn L (F ∪ A) := by
    have hAc : IsClosed A := by
      haveI : CompactSpace A := e.compactSpace
      exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
    apply ContinuousOn.union_of_isClosed _ _ hF hAc
    · rw [continuousOn_iff_continuous_restrict]
      exact hLF.congr fun z => (hLf z).symm
    · rw [continuousOn_iff_continuous_restrict]
      exact hLA.congr fun z => (hLa z).symm
  refine ⟨n,m,hnm,fun z => L z,continuousOn_iff_continuous_restrict.mp hL,?_⟩
  intro z
  change Complex.exp (L (z : ℂ)) = _
  rcases (show (z : ℂ) ∈ F ∨ (z : ℂ) ∈ A from z.2) with hf | ha
  · rw [show L z = LF ⟨z,hf⟩ from hLf ⟨z,hf⟩]
    simp only [LF,Complex.exp_add,Complex.exp_int_mul,heG,heH]
  · rw [show L z = LA ⟨z,ha⟩ from hLa ⟨z,ha⟩]
    simp only [LA,Complex.exp_add,Complex.exp_int_mul,hAge,hAhe,e.apply_symm_apply]


private theorem closure_component_avoids_other {K : Set ℂ} (hK : IsClosed K) {x z : ℂ}
    (hzK : z ∉ K) (h : z ∉ connectedComponentIn Kᶜ x) :
    z ∉ closure (connectedComponentIn Kᶜ x) := by
  intro hz
  exact hzK (frontier_component_subset_closed hK x
    ⟨hz,fun hi => h (interior_subset hi)⟩)

private theorem no_log_combination_punctures {K : Set ℂ} (hK : IsClosed K)
    {a b c : ℂ} (ha : a ∉ K) (hb : b ∉ K) (hc : c ∉ K)
    {n m : ℤ} (hn : n ≠ 0) (hbound : IsBounded Kᶜ)
    (hab : a ∉ connectedComponentIn Kᶜ b) (hcb : c ∉ connectedComponentIn Kᶜ b)
    {L : K → ℂ} (hL : Continuous L)
    (hlog : ∀ z : K, Complex.exp (L z) =
      (((z : ℂ) - b) / ((z : ℂ) - a)) ^ n *
      (((z : ℂ) - c) / ((z : ℂ) - a)) ^ m) : False := by
  let U := connectedComponentIn Kᶜ b
  let P (z : ℂ) := ((z - a) ^ n * (z - a) ^ m) / (z - c) ^ m
  have han (z : ℂ) (hz : z ∈ closure U) : z - a ≠ 0 := sub_ne_zero.mpr fun he =>
    closure_component_avoids_other hK ha hab (he ▸ hz)
  have hcn (z : ℂ) (hz : z ∈ closure U) : z - c ≠ 0 := sub_ne_zero.mpr fun he =>
    closure_component_avoids_other hK hc hcb (he ▸ hz)
  have hPc : ContinuousOn P (closure U) := by
    have hsub (w : ℂ) : ContinuousOn (fun z : ℂ => z - w) (closure U) :=
      (continuous_id.sub continuous_const).continuousOn
    exact (((hsub a).zpow₀ n (fun z hz => Or.inl (han z hz))).mul
      ((hsub a).zpow₀ m (fun z hz => Or.inl (han z hz)))).div
      ((hsub c).zpow₀ m (fun z hz => Or.inl (hcn z hz)))
      (fun z hz => zpow_ne_zero _ (hcn z hz))
  refine no_log_of_separated_puncture hK hb hn hK.isOpen_compl.connectedComponentIn
    (mem_connectedComponentIn hb) (hbound.subset (connectedComponentIn_subset _ _))
    (frontier_component_subset_closed hK b) hPc
    (fun z hz => div_ne_zero (mul_ne_zero (zpow_ne_zero _ (han z hz))
      (zpow_ne_zero _ (han z hz))) (zpow_ne_zero _ (hcn z hz))) hL ?_
  intro z
  have ha' : (z : ℂ) - a ≠ 0 := sub_ne_zero.mpr fun he => ha (he ▸ z.2)
  have hc' : (z : ℂ) - c ≠ 0 := sub_ne_zero.mpr fun he => hc (he ▸ z.2)
  rw [hlog]
  simp only [P,div_zpow]
  field_simp [zpow_ne_zero n ha',zpow_ne_zero m ha',zpow_ne_zero m hc']
  <;> ring

private theorem arc_cut_at_most_two {W A : Set ℂ} (hW : IsOpen W) (hWc : IsConnected W)
    (hWb : IsBounded W) (e : unitInterval ≃ₜ A)
    (h₀ : (e 0 : ℂ) ∉ W) (h₁ : (e 1 : ℂ) ∉ W)
    (hends : ∀ t : unitInterval, (e t : ℂ) ∉ W → t = 0 ∨ t = 1)
    {a b c : ℂ} (ha : a ∈ W \ A) (hb : b ∈ W \ A) (hc : c ∈ W \ A)
    (hab : a ∉ connectedComponentIn (W \ A) b)
    (hac : a ∉ connectedComponentIn (W \ A) c)
    (hbc : b ∉ connectedComponentIn (W \ A) c) : False := by
  let F := Wᶜ
  let K := F ∪ A
  have hF : IsClosed F := hW.isClosed_compl
  have hA : IsClosed A := by
    haveI : CompactSpace A := e.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hK : IsClosed K := hF.union hA
  have heq : Kᶜ = W \ A := by ext z; simp [K,F,not_or]
  have haK : a ∉ K := (show a ∈ Kᶜ from heq.symm ▸ ha)
  have hbK : b ∉ K := (show b ∈ Kᶜ from heq.symm ▸ hb)
  have hcK : c ∉ K := (show c ∈ Kᶜ from heq.symm ▸ hc)
  have hbound : IsBounded Kᶜ := heq.symm ▸ hWb.subset diff_subset
  have hWpath := hW.isConnected_iff_isPathConnected.mp hWc
  obtain ⟨G,hG,heG⟩ := ratio_log_along_joinedIn (K := F) (by
    simpa only [F,compl_compl] using hWpath.joinedIn a ha.1 b hb.1)
  obtain ⟨H,hH,heH⟩ := ratio_log_along_joinedIn (K := F) (by
    simpa only [F,compl_compl] using hWpath.joinedIn a ha.1 c hc.1)
  have hsub {w : ℂ} (hw : w ∉ A) (z : ℂ) (hz : z ∈ A) : z - w ≠ 0 :=
    sub_ne_zero.mpr fun he => hw (he ▸ hz)
  have hcont {w : ℂ} : ContinuousOn (fun z : ℂ => (z - w) / (z - a)) A :=
    (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn (hsub ha.2)
  obtain ⟨n,m,hnm,L,hL,hlog⟩ := log_combination_over_arc hF e h₀ h₁ hends hcont hcont
    (fun z hz => div_ne_zero (hsub hb.2 z hz) (hsub ha.2 z hz))
    (fun z hz => div_ne_zero (hsub hc.2 z hz) (hsub ha.2 z hz)) hG hH heG heH
  rcases hnm with hn | hm
  · apply no_log_combination_punctures hK haK hbK hcK hn hbound
      (heq.symm ▸ hab) ?_ hL hlog
    rw [heq]
    intro hm
    exact hbc ((connectedComponentIn_eq hm) ▸ mem_connectedComponentIn hb)
  · apply no_log_combination_punctures hK haK hcK hbK hm hbound
      (heq.symm ▸ hac) (heq.symm ▸ hbc) hL
    intro z
    rw [hlog,mul_comm]


private theorem log_glue_at_one_end {F A : Set ℂ} (hF : IsClosed F)
    (e : unitInterval ≃ₜ A) (h₀ : (e 0 : ℂ) ∈ F)
    (hends : ∀ t : unitInterval, (e t : ℂ) ∈ F → t = 0)
    {g : ℂ → ℂ} (hg : ContinuousOn g A) (hgn : ∀ z ∈ A, g z ≠ 0)
    {G : F → ℂ} (hG : Continuous G) (heG : ∀ z : F, Complex.exp (G z) = g z) :
    ∃ L : (F ∪ A : Set ℂ) → ℂ, Continuous L ∧
      ∀ z : (F ∪ A : Set ℂ), Complex.exp (L z) = g z := by
  classical
  have hc : Continuous (fun t : unitInterval => g (e t)) :=
    (continuousOn_iff_continuous_restrict.mp hg).comp e.continuous
  obtain ⟨l,hl,hl₀,hle⟩ := log_on_interval hc (fun t => hgn _ (e t).2) _
    (heG ⟨e 0,h₀⟩)
  let LA : A → ℂ := fun z => l (e.symm z)
  have hLA : Continuous LA := hl.comp e.symm.continuous
  have hpaste (z : ℂ) (hf : z ∈ F) (ha : z ∈ A) : G ⟨z,hf⟩ = LA ⟨z,ha⟩ := by
    let t := e.symm ⟨z,ha⟩
    have htz : (e t : ℂ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,ha⟩)
    have htf : (e t : ℂ) ∈ F := htz.symm ▸ hf
    have hz : (⟨z,hf⟩ : F) = ⟨e t,htf⟩ := Subtype.ext htz.symm
    change G ⟨z,hf⟩ = l t
    rw [hz]
    simp [hends t htf, hl₀]
  let L (z : ℂ) := if hz : z ∈ F then G ⟨z,hz⟩
    else if hz' : z ∈ A then LA ⟨z,hz'⟩ else 0
  have hLf (z : F) : L z = G z := by simp [L,z.2]
  have hLa (z : A) : L z = LA z := by
    by_cases hz : (z : ℂ) ∈ F
    · simpa [L,hz] using hpaste z hz z.2
    · simp [L,hz,z.2]
  have hL : ContinuousOn L (F ∪ A) := by
    have hAc : IsClosed A := by
      haveI : CompactSpace A := e.compactSpace
      exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
    apply ContinuousOn.union_of_isClosed _ _ hF hAc
    · rw [continuousOn_iff_continuous_restrict]
      exact hG.congr fun z => (hLf z).symm
    · rw [continuousOn_iff_continuous_restrict]
      exact hLA.congr fun z => (hLa z).symm
  refine ⟨fun z => L z,continuousOn_iff_continuous_restrict.mp hL,?_⟩
  intro z
  change Complex.exp (L (z : ℂ)) = _
  rcases (show (z : ℂ) ∈ F ∨ (z : ℂ) ∈ A from z.2) with hf | ha
  · rw [show L z = G ⟨z,hf⟩ from hLf ⟨z,hf⟩]
    exact heG ⟨z,hf⟩
  · rw [show L z = LA ⟨z,ha⟩ from hLa ⟨z,ha⟩]
    simp only [LA,hle,e.apply_symm_apply]

private theorem two_disjoint_ended_arcs_do_not_cut {W A B : Set ℂ}
    (hW : IsOpen W) (hWc : IsConnected W) (hWb : IsBounded W)
    (e : unitInterval ≃ₜ A) (f : unitInterval ≃ₜ B) (hAB : Disjoint A B)
    (h₀ : (e 0 : ℂ) ∉ W) (h₀' : (f 0 : ℂ) ∉ W)
    (hAend : ∀ t : unitInterval, (e t : ℂ) ∉ W → t = 0)
    (hBend : ∀ t : unitInterval, (f t : ℂ) ∉ W → t = 0) :
    IsPreconnected (W \ (A ∪ B)) := by
  let F := Wᶜ
  let K := (F ∪ A) ∪ B
  have hF : IsClosed F := hW.isClosed_compl
  have hA : IsClosed A := by
    haveI : CompactSpace A := e.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hB : IsClosed B := by
    haveI : CompactSpace B := f.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hK : IsClosed K := (hF.union hA).union hB
  have heq : Kᶜ = W \ (A ∪ B) := by ext z; simp [K,F,not_or,and_assoc]
  rw [← heq]
  by_cases hne : (Kᶜ).Nonempty
  · obtain ⟨b,hb⟩ := hne
    suffices h : Kᶜ ⊆ connectedComponentIn Kᶜ b by
      rw [← Subset.antisymm (connectedComponentIn_subset _ _) h]
      exact isPreconnected_connectedComponentIn
    intro a ha
    by_contra hab
    have hw := hW.isConnected_iff_isPathConnected.mp hWc
    obtain ⟨G,hG,heG⟩ := ratio_log_along_joinedIn (K := F) (by
      have haW := (show a ∈ W \ (A ∪ B) from heq ▸ ha).1
      have hbW := (show b ∈ W \ (A ∪ B) from heq ▸ hb).1
      simpa only [F,compl_compl] using hw.joinedIn a haW b hbW)
    let g (z : ℂ) := (z - b) / (z - a)
    have han (z : ℂ) (hz : z ∈ K) : z - a ≠ 0 := sub_ne_zero.mpr fun he => ha (he ▸ hz)
    have hbn (z : ℂ) (hz : z ∈ K) : z - b ≠ 0 := sub_ne_zero.mpr fun he => hb (he ▸ hz)
    have hg : ContinuousOn g K := (continuous_id.sub continuous_const).continuousOn.div
      (continuous_id.sub continuous_const).continuousOn han
    have hgn (z : ℂ) (hz : z ∈ K) : g z ≠ 0 := div_ne_zero (hbn z hz) (han z hz)
    obtain ⟨L,hL,heL⟩ := log_glue_at_one_end hF e h₀ hAend
      (hg.mono fun _ hz => Or.inl (Or.inr hz)) (fun z hz => hgn z (Or.inl (Or.inr hz)))
      hG heG
    obtain ⟨M,hM,heM⟩ := log_glue_at_one_end (hF.union hA) f (Or.inl h₀')
      (fun t ht => hBend t (ht.resolve_right fun h => disjoint_left.mp hAB h (f t).2))
      (hg.mono fun _ hz => Or.inr hz) (fun z hz => hgn z (Or.inr hz)) hL heL
    let U := connectedComponentIn Kᶜ b
    have hbound : IsBounded U := hWb.subset (fun _ hz =>
      (show _ ∈ W \ (A ∪ B) from heq ▸ connectedComponentIn_subset _ _ hz).1)
    have hP (z : ℂ) (hz : z ∈ closure U) : z - a ≠ 0 := sub_ne_zero.mpr fun he =>
      closure_component_avoids_other hK ha hab (he ▸ hz)
    refine no_log_of_separated_puncture hK hb (one_ne_zero : (1 : ℤ) ≠ 0)
      hK.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hb) hbound
      (frontier_component_subset_closed hK b) (P := fun z => z - a)
      (continuous_id.sub continuous_const).continuousOn hP hM ?_
    intro z
    rw [heM]
    simp [g, div_mul_cancel₀ _ (han z z.2)]
  · rw [not_nonempty_iff_eq_empty.mp hne]
    exact isPreconnected_empty


private def subintervalPoint {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1)
    (t : Set.Icc l r) : unitInterval :=
  ⟨t, hl.trans t.2.1, t.2.2.trans hr⟩

private noncomputable def subarc {A : Set ℂ} (e : unitInterval ≃ₜ A) {l r : ℝ}
    (hl : 0 ≤ l) (hr : r ≤ 1) : Set ℂ :=
  Set.range (fun t : Set.Icc l r => (e (subintervalPoint hl hr t) : ℂ))

private noncomputable def subarcHomeomorph {A : Set ℂ} (e : unitInterval ≃ₜ A)
    {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) :
    unitInterval ≃ₜ subarc e hl hr := by
  let f (t : Set.Icc l r) := (e (subintervalPoint hl hr t) : ℂ)
  have hf : Continuous f := continuous_subtype_val.comp
    (e.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hfi : Function.Injective f := fun _ _ h =>
    Subtype.ext (congrArg (fun t : unitInterval => (t : ℝ)) (e.injective (Subtype.ext h)))
  haveI : CompactSpace (Set.Icc l r) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hfc : IsClosedMap f := fun s hs => (hs.isCompact.image hf).isClosed
  have hemb : IsClosedEmbedding f := IsClosedEmbedding.of_continuous_injective_isClosedMap hf hfi hfc
  exact (iccHomeoI l r hlr).symm.trans hemb.isEmbedding.toHomeomorph

private theorem subarcHomeomorph_coe {A : Set ℂ} (e : unitInterval ≃ₜ A)
    {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (t : unitInterval) :
    (subarcHomeomorph e hl hr hlr t : ℂ) =
      e (subintervalPoint hl hr ((iccHomeoI l r hlr).symm t)) := rfl

private theorem arc_cut_components_accumulate {W A : Set ℂ}
    (hW : IsOpen W) (hWc : IsConnected W) (hWb : IsBounded W) (e : unitInterval ≃ₜ A)
    (h₀ : (e 0 : ℂ) ∉ W) (h₁ : (e 1 : ℂ) ∉ W)
    (hends : ∀ t : unitInterval, (e t : ℂ) ∉ W → t = 0 ∨ t = 1)
    {x : ℂ} (hx : x ∈ W \ A) {t : unitInterval} (ht : (e t : ℂ) ∈ W) :
    (e t : ℂ) ∈ closure (connectedComponentIn (W \ A) x) := by
  let U := connectedComponentIn (W \ A) x
  have hA : IsClosed A := by
    haveI : CompactSpace A := e.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have ho : IsOpen U := (hW.sdiff hA).connectedComponentIn
  have hfront : frontier U ⊆ (W \ A)ᶜ := by
    simpa only [compl_compl] using (frontier_component_subset_closed
      (isClosed_compl_iff.mpr (hW.sdiff hA)) x)
  by_contra htU
  have ht0 : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun he => h₀ ((show t = 0 from Subtype.ext he.symm) ▸ ht))
  have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun he => h₁ ((show t = 1 from Subtype.ext he) ▸ ht))
  let q : unitInterval → ℂ := fun u => e u
  have hc : Continuous q := continuous_subtype_val.comp e.continuous
  have hnb : q ⁻¹' (closure U)ᶜ ∈ 𝓝 t := hc.continuousAt (isClosed_closure.isOpen_compl.mem_nhds htU)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hnb
  let d := min (δ / 2) (min ((t : ℝ) / 2) ((1 - (t : ℝ)) / 2))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hdδ : d < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let l := (t : ℝ) - d
  let r := (t : ℝ) + d
  have hl : 0 < l := by
    have h := (min_le_right (δ / 2) _).trans (min_le_left ((t : ℝ) / 2) ((1 - t) / 2))
    dsimp [l,d] at *
    linarith
  have hr : r < 1 := by
    have h := (min_le_right (δ / 2) _).trans (min_le_right ((t : ℝ) / 2) ((1 - t) / 2))
    dsimp [r,d] at *
    linarith
  have hlr : l < r := by dsimp [l,r]; linarith
  let A₁ := subarc e (le_refl (0 : ℝ)) (show l ≤ 1 from hlr.le.trans hr.le)
  let A₂ := subarc e (show 0 ≤ r from hl.le.trans hlr.le) (le_refl (1 : ℝ))
  let e₁ : unitInterval ≃ₜ A₁ := subarcHomeomorph e le_rfl (hlr.le.trans hr.le) hl
  let e₂ : unitInterval ≃ₜ A₂ := unitInterval.symmHomeomorph.trans
    (subarcHomeomorph e (hl.le.trans hlr.le) le_rfl hr)
  have he₁ (v : unitInterval) : ∃ u : unitInterval, (e₁ v : ℂ) = e u ∧
      (u : ℝ) = l * (v : ℝ) := by
    refine ⟨_,subarcHomeomorph_coe _ _ _ _ _,?_⟩
    simp [subintervalPoint,iccHomeoI_symm_apply_coe]
  have he₂ (v : unitInterval) : ∃ u : unitInterval, (e₂ v : ℂ) = e u ∧
      (u : ℝ) = (1-r) * (1-(v : ℝ)) + r := by
    refine ⟨_,subarcHomeomorph_coe _ _ _ _ _,?_⟩
    simp [subintervalPoint,iccHomeoI_symm_apply_coe,unitInterval.symmHomeomorph,unitInterval.symm]
  have hl1 : l < 1 := hlr.trans hr
  have hr0 : 0 < r := hl.trans hlr
  have h0₁ : (e₁ 0 : ℂ) ∉ W := by
    obtain ⟨u,hu,hu0⟩ := he₁ 0
    have heq : u = 0 := Subtype.ext (by simpa using hu0)
    simpa [hu,heq] using h₀
  have h0₂ : (e₂ 0 : ℂ) ∉ W := by
    obtain ⟨u,hu,hu0⟩ := he₂ 0
    have heq : u = 1 := Subtype.ext (by
      change (u : ℝ) = 1
      change (u : ℝ) = (1-r) * (1-0) + r at hu0
      linarith)
    simpa [hu,heq] using h₁
  have hend₁ (v : unitInterval) (hv : (e₁ v : ℂ) ∉ W) : v = 0 := by
    obtain ⟨u,hu,huv⟩ := he₁ v
    rw [hu] at hv
    rcases hends u hv with h | h
    · apply Subtype.ext
      have hv0 : l * (v : ℝ) = 0 := by simpa [h] using huv.symm
      exact (mul_eq_zero.mp hv0).resolve_left hl.ne'
    · have hmul : l * (v : ℝ) ≤ l := mul_le_of_le_one_right hl.le v.2.2
      simp [h] at huv
      linarith
  have hend₂ (v : unitInterval) (hv : (e₂ v : ℂ) ∉ W) : v = 0 := by
    obtain ⟨u,hu,huv⟩ := he₂ v
    rw [hu] at hv
    have hp : 0 < 1-r := by linarith
    rcases hends u hv with h | h
    · have hmul := mul_nonneg hp.le (sub_nonneg.mpr v.2.2)
      simp [h] at huv
      linarith
    · apply Subtype.ext
      have hv0 : (1-r) * (v : ℝ) = 0 := by
        rw [h] at huv
        change (1 : ℝ) = (1-r) * (1-(v : ℝ)) + r at huv
        nlinarith
      exact (mul_eq_zero.mp hv0).resolve_left hp.ne'
  have hdisj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]
    rintro z ⟨u,rfl⟩ ⟨v,hv⟩
    have heq : (v : ℝ) = (u : ℝ) :=
      congrArg Subtype.val (e.injective (Subtype.ext hv))
    exact (not_le_of_gt hlr) (v.2.1.trans (heq ▸ u.2.2))
  let V := W \ (A₁ ∪ A₂)
  have hVc : IsPreconnected V := two_disjoint_ended_arcs_do_not_cut hW hWc hWb
    e₁ e₂ hdisj h0₁ h0₂ hend₁ hend₂
  have hs₁ : A₁ ⊆ A := fun _ ⟨_,hp⟩ => hp ▸ (e _).2
  have hs₂ : A₂ ⊆ A := fun _ ⟨_,hp⟩ => hp ▸ (e _).2
  have hUV : U ⊆ V := fun z hz =>
    ⟨(connectedComponentIn_subset _ _ hz).1,fun hz' =>
      (connectedComponentIn_subset _ _ hz).2 (hz'.elim (fun h => hs₁ h) (fun h => hs₂ h))⟩
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have htV : (e t : ℂ) ∈ V := by
    refine ⟨ht,?_⟩
    rintro (⟨u,hu⟩ | ⟨u,hu⟩)
    · have heq : (u : ℝ) = (t : ℝ) := congrArg Subtype.val (e.injective (Subtype.ext hu))
      have := u.2.2
      dsimp [l] at *
      linarith
    · have heq : (u : ℝ) = (t : ℝ) := congrArg Subtype.val (e.injective (Subtype.ext hu))
      have := u.2.1
      dsimp [r] at *
      linarith
  have hfUV (z : ℂ) (hz : z ∈ V) : z ∉ frontier U := by
    intro hf
    have hzA : z ∈ A := by
      by_contra h
      exact hfront hf ⟨hz.1,h⟩
    let u := e.symm ⟨z,hzA⟩
    have heq : (e u : ℂ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hzA⟩)
    have hlu : l < (u : ℝ) := lt_of_not_ge fun h =>
      hz.2 (Or.inl ⟨⟨u,u.2.1,h⟩,heq⟩)
    have hur : (u : ℝ) < r := lt_of_not_ge fun h =>
      hz.2 (Or.inr ⟨⟨u,h,u.2.2⟩,heq⟩)
    have hu : u ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      dsimp [l,r] at hlu hur
      constructor <;> linarith
    apply hball hu
    change (e u : ℂ) ∈ closure U
    rw [heq]
    exact hf.1
  have hcover : V ⊆ U ∪ (closure U)ᶜ := by
    intro z hz
    by_cases h : z ∈ closure U
    · exact Or.inl (ho.interior_eq ▸ (show z ∈ interior U from
        not_not.mp fun hi => hfUV z hz ⟨h,hi⟩))
    · exact Or.inr h
  rcases isPreconnected_iff_subset_of_disjoint.mp hVc U (closure U)ᶜ ho
    isClosed_closure.isOpen_compl hcover (by
      refine eq_empty_iff_forall_notMem.mpr ?_
      exact fun z hz => hz.2.2 (subset_closure hz.2.1)) with H | H
  · exact htU (subset_closure (H htV))
  · exact H (hUV hxU) (subset_closure hxU)


private theorem arc_cut_split_or_connected {W A : Set ℂ}
    (hW : IsOpen W) (hWc : IsConnected W) (hWb : IsBounded W) (e : unitInterval ≃ₜ A)
    (h₀ : (e 0 : ℂ) ∉ W) (h₁ : (e 1 : ℂ) ∉ W)
    (hends : ∀ t : unitInterval, (e t : ℂ) ∉ W → t = 0 ∨ t = 1) :
    IsPreconnected (W \ A) ∨
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ IsConnected U ∧ IsConnected V ∧ Disjoint U V ∧
      U ∪ V = W \ A ∧ W ∩ A ⊆ closure U ∩ closure V := by
  classical
  by_cases hp : IsPreconnected (W \ A)
  · exact Or.inl hp
  right
  have hA : IsClosed A := by
    haveI : CompactSpace A := e.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hD := hW.sdiff hA
  have hne : (W \ A).Nonempty := by
    by_contra h
    exact hp ((not_nonempty_iff_eq_empty.mp h).symm ▸ isPreconnected_empty)
  obtain ⟨x,hx⟩ := hne
  let U := connectedComponentIn (W \ A) x
  have hU : U ⊆ W \ A := connectedComponentIn_subset _ _
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.mpr hx
  have hyex : ∃ y ∈ W \ A, y ∉ U := by
    by_contra! h
    exact hp ((Subset.antisymm hU h) ▸ hUc.isPreconnected)
  obtain ⟨y,hy,hyU⟩ := hyex
  let V := connectedComponentIn (W \ A) y
  have hV : V ⊆ W \ A := connectedComponentIn_subset _ _
  have hyV : y ∈ V := mem_connectedComponentIn hy
  have hVc : IsConnected V := isConnected_connectedComponentIn_iff.mpr hy
  have huv : Disjoint U V := by
    rw [Set.disjoint_left]
    intro z hzU hzV
    have heq : U = V := (connectedComponentIn_eq hzU).trans (connectedComponentIn_eq hzV).symm
    exact hyU (heq.symm ▸ hyV)
  have hxy : x ∉ V := fun h => Set.disjoint_left.mp huv hxU h
  refine ⟨U,V,hD.connectedComponentIn,hD.connectedComponentIn,hUc,hVc,huv,
    Subset.antisymm (union_subset hU hV) ?_,?_⟩
  · intro z hz
    by_contra h
    have hn : z ∉ U ∧ z ∉ V := not_or.mp (show ¬ (z ∈ U ∨ z ∈ V) from h)
    have hxz : x ∉ connectedComponentIn (W \ A) z := by
      intro hxz
      apply hn.1
      change z ∈ connectedComponentIn (W \ A) x
      rw [← connectedComponentIn_eq hxz]
      exact mem_connectedComponentIn hz
    have hyz : y ∉ connectedComponentIn (W \ A) z := by
      intro hyz
      apply hn.2
      change z ∈ connectedComponentIn (W \ A) y
      rw [← connectedComponentIn_eq hyz]
      exact mem_connectedComponentIn hz
    exact arc_cut_at_most_two hW hWc hWb e h₀ h₁ hends hx hy hz hxy hxz hyz
  · intro z hz
    let t := e.symm ⟨z,hz.2⟩
    have heq : (e t : ℂ) = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hz.2⟩)
    have ht : (e t : ℂ) ∈ W := heq.symm ▸ hz.1
    exact ⟨heq ▸ arc_cut_components_accumulate hW hWc hWb e h₀ h₁ hends hx ht,
      heq ▸ arc_cut_components_accumulate hW hWc hWb e h₀ h₁ hends hy ht⟩


private theorem isolate_open_arc_in_chart
    {B K J A : Set ℂ} (hB : IsOpen B) (hBb : IsBounded B)
    (hK : IsClosed K) (e : unitInterval ≃ₜ A)
    (htrace : ∀ z ∈ B, z ∈ J ↔ z ∈ K ∨ z ∈ A)
    (hA : A ⊆ B) (h₀ : (e 0 : ℂ) ∈ K) (h₁ : (e 1 : ℂ) ∈ K)
    (hends : ∀ t : unitInterval, (e t : ℂ) ∈ K → t = 0 ∨ t = 1)
    {t : unitInterval} (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) :
    ∃ W : Set ℂ, IsOpen W ∧ IsConnected W ∧ IsBounded W ∧
      (e t : ℂ) ∈ W ∧ W ⊆ B \ K ∧ W ∩ J = W ∩ A ∧
      (e 0 : ℂ) ∉ W ∧ (e 1 : ℂ) ∉ W ∧
      ∀ s : unitInterval, (e s : ℂ) ∉ W → s = 0 ∨ s = 1 := by
  let D := B \ K
  let W := connectedComponentIn D (e t : ℂ)
  have hD : IsOpen D := hB.sdiff hK
  have htD : (e t : ℂ) ∈ D := ⟨hA (e t).2, fun h => (hends t h).elim ht₀ ht₁⟩
  have hWD : W ⊆ D := connectedComponentIn_subset _ _
  have hWB : W ⊆ B := hWD.trans diff_subset
  refine ⟨W,hD.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr htD,
    hBb.subset hWB,mem_connectedComponentIn htD,hWD,?_,
    fun h => (hWD h).2 h₀,fun h => (hWD h).2 h₁,?_⟩
  · ext z
    constructor
    · intro hz
      exact ⟨hz.1,((htrace _ (hWB hz.1)).mp hz.2).resolve_left (hWD hz.1).2⟩
    · intro hz
      exact ⟨hz.1,(htrace _ (hWB hz.1)).mpr (Or.inr hz.2)⟩
  · intro s hs
    by_contra! h
    let U : Set unitInterval := Subtype.val ⁻¹' Ioo (0 : ℝ) 1
    have hUc : IsPreconnected U := by
      have himage : Subtype.val '' U = Ioo (0 : ℝ) 1 := by
        ext z
        constructor
        · rintro ⟨u,hu,rfl⟩
          exact hu
        · intro hz
          exact ⟨⟨z,Ioo_subset_Icc_self hz⟩,hz,rfl⟩
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      rw [himage]
      exact (convex_Ioo (0 : ℝ) 1).isPreconnected
    have hmem (u : unitInterval) (hu₀ : u ≠ 0) (hu₁ : u ≠ 1) : u ∈ U :=
      ⟨lt_of_le_of_ne u.2.1 (fun he => hu₀ (Subtype.ext he.symm)),
        lt_of_le_of_ne u.2.2 (fun he => hu₁ (Subtype.ext he))⟩
    have himg : (fun u => (e u : ℂ)) '' U ⊆ D := by
      rintro _ ⟨u,hu,rfl⟩
      refine ⟨hA (e u).2,fun hk => ?_⟩
      change 0 < (u : ℝ) ∧ (u : ℝ) < 1 at hu
      rcases hends u hk with he | he
      · exact (lt_irrefl (0 : ℝ)) (by simpa [he] using hu.1)
      · exact (lt_irrefl (1 : ℝ)) (by simpa [he] using hu.2)
    have hi := hUc.image (fun u => (e u : ℂ))
      (continuous_subtype_val.comp e.continuous).continuousOn
    exact hs (hi.subset_connectedComponentIn ⟨t,hmem t ht₀ ht₁,rfl⟩ himg
      ⟨s,hmem s h.1 h.2,rfl⟩)

private noncomputable def arcParam {X : Type*} [TopologicalSpace X] {J : Set X}
    (j : J ≃ₜ UnitCircle) (t : ℝ) : J := j.symm (Circle.exp t)

private theorem continuous_arcParam {X : Type*} [TopologicalSpace X] {J : Set X}
    (j : J ≃ₜ UnitCircle) : Continuous (arcParam j) :=
  j.symm.continuous.comp Circle.exp.continuous

private structure SurfaceCut {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {J : Set X} (j : J ≃ₜ UnitCircle) (p : X) where
  l : ℝ
  u : ℝ
  a : ℝ
  b : ℝ
  hla : l < a
  hab : a < b
  hbu : b < u
  r : ℝ
  hr : 0 < r
  N : Set ℂ
  A : Set ℂ
  e : unitInterval ≃ₜ A
  hopen : IsOpen N
  hconn : IsConnected N
  hNB : N ⊆ ball (chartAt ℂ p p) r
  hBt : ball (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target
  hpN : chartAt ℂ p p ∈ N
  htrace : N ∩ (chartAt ℂ p).symm ⁻¹' J = N ∩ A
  hN0 : (e 0 : ℂ) ∉ N
  hN1 : (e 1 : ℂ) ∉ N
  hNe : ∀ s : unitInterval, (e s : ℂ) ∉ N → s = 0 ∨ s = 1
  hsrc : ∀ t : Icc l u, (arcParam j t : X) ∈ (chartAt ℂ p).source
  hinj : Function.Injective (fun t : Icc l u => (arcParam j t : X))
  hlB : chartAt ℂ p (arcParam j l : X) ∉ ball (chartAt ℂ p p) r
  huB : chartAt ℂ p (arcParam j u : X) ∉ ball (chartAt ℂ p p) r
  he : ∀ t : unitInterval, (e t : ℂ) = chartAt ℂ p (arcParam j ((iccHomeoI a b hab).symm t) : X)
  htail : ∀ t : Icc l u, (t : ℝ) ∉ Ioo a b → chartAt ℂ p (arcParam j t : X) ∉ N

private def cCut {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {J : Set X} {j : J ≃ₜ UnitCircle} {p : X} (C : SurfaceCut j p) : Set X :=
  (chartAt ℂ p).symm '' C.N


private theorem exists_surfaceCut {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {J : Set X} (hJ : IsClosed J) (j : J ≃ₜ UnitCircle)
    {p : X} (hp : p ∈ J) {V : Set X} (hV : V ∈ 𝓝 p) :
    ∃ C : SurfaceCut j p, cCut C ⊆ V := by
  classical
  let c := chartAt ℂ p
  have hpc : p ∈ c.source := mem_chart_source ℂ p
  let pJ : J := ⟨p,hp⟩
  obtain ⟨t₀, ht₀⟩ := Circle.exp_surjective (j pJ : Circle)
  let E := arcParam j
  have hE₀ : E t₀ = pJ := by
    change j.symm (Circle.exp t₀) = _
    rw [show (Circle.exp t₀ : UnitCircle) = j pJ from ht₀, j.symm_apply_apply]
  have hElocal : IsLocalHomeomorph E :=
    j.symm.isLocalHomeomorph.comp Circle.isCoveringMap_exp.isLocalHomeomorph
  obtain ⟨d, hd, hEd⟩ := hElocal t₀
  have hd₀ : d t₀ = pJ := hEd ▸ hE₀
  let ι : J → X := Subtype.val
  have hι : Continuous ι := continuous_subtype_val
  have hdC' : d.source ∩ (ι ∘ d) ⁻¹' c.source ∈ 𝓝 t₀ := by
    apply ((hι.comp_continuousOn d.continuousOn).isOpen_inter_preimage d.open_source
      c.open_source).mem_nhds
    exact ⟨hd,by change ι (d t₀) ∈ c.source; rw [hd₀]; exact hpc⟩
  obtain ⟨δ,hδ,hδs⟩ := Metric.mem_nhds_iff.mp hdC'
  let l := t₀ - δ / 2
  let u' := t₀ + δ / 2
  have hl : l < t₀ := by dsimp [l]; linarith
  have hu' : t₀ < u' := by dsimp [u']; linarith
  have hpar' : Icc l u' ⊆ d.source ∩ (ι ∘ d) ⁻¹' c.source := by
    intro t ht
    apply hδs
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨ht₁,ht₂⟩ := ht
    dsimp [l,u'] at ht₁ ht₂
    constructor <;> linarith
  have hqne (t : ℝ) (ht : t ∈ Icc l u') (htn : t ≠ t₀) : p ≠ ι (d t) := by
    intro he
    apply htn (d.injOn (hpar' ht).1 hd (Subtype.ext (he.symm.trans (congrArg ι hd₀).symm)))
  have hpne : p ∉ ({ι (d l), ι (d u')} : Set X) := by
    simpa using (And.intro (hqne l ⟨le_rfl,(hl.trans hu').le⟩ hl.ne)
      (hqne u' ⟨(hl.trans hu').le,le_rfl⟩ hu'.ne'))
  have hV' : V ∩ (c.source ∩ ({ι (d l), ι (d u')} : Set X)ᶜ) ∈ 𝓝 p :=
    inter_mem hV ((c.open_source.inter
      ((Set.finite_singleton _ |>.insert _).isClosed.isOpen_compl)).mem_nhds
      ⟨hpc,hpne⟩)
  obtain ⟨U, hUV, hU, hpU⟩ := mem_nhds_iff.mp hV'
  have hUc : U ⊆ c.source := hUV.trans (inter_subset_right.trans inter_subset_left)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp
    ((c.isOpen_image_of_subset_source hU hUc).mem_nhds (mem_image_of_mem c hpU))
  let B := Metric.ball (c p) r
  have hBt : B ⊆ c.target := hrU.trans (c.mapsTo.mono_left hUc).image_subset
  have hind : ∀ t ∈ Icc l u', E t = d t := fun t _ => congrFun hEd t
  have hendB (t : ℝ) (ht : t ∈ Icc l u') (hte : t = l ∨ t = u') :
      c (ι (d t)) ∉ B := by
    intro hb
    obtain ⟨x,hx,he⟩ := hrU hb
    have hxt : x = ι (d t) := c.injOn (hUc hx) (hpar' ht).2 he
    apply (hUV hx).2.2
    rw [hxt]
    rcases hte with rfl | rfl <;> simp
  let C := c.source ∩ c ⁻¹' B
  have hC : IsOpen C := c.isOpen_inter_preimage Metric.isOpen_ball
  have hpC : p ∈ C := ⟨hpc,Metric.mem_ball_self hr⟩
  have hdC : d.source ∩ (ι ∘ d) ⁻¹' C ∈ 𝓝 t₀ := by
    apply ((hι.comp_continuousOn d.continuousOn).isOpen_inter_preimage d.open_source hC).mem_nhds
    refine ⟨hd, ?_⟩
    change ι (d t₀) ∈ C
    rw [hd₀]
    exact hpC
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem hdC (Ioo_mem_nhds hl hu'))
  let a := t₀ - ε / 2
  let b := t₀ + ε / 2
  have ha : a < t₀ := by dsimp [a]; linarith
  have hb : t₀ < b := by dsimp [b]; linarith
  have hab : a < b := ha.trans hb
  have hparall : Icc a b ⊆ (d.source ∩ (ι ∘ d) ⁻¹' C) ∩ Ioo l u' := by
    intro t ht
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    obtain ⟨ht₁,ht₂⟩ := ht
    dsimp [a,b] at ht₁ ht₂
    constructor <;> linarith
  have hpar := hparall.trans inter_subset_left
  have hla : l < a := (hparall ⟨le_rfl,hab.le⟩).2.1
  have hbu : b < u' := (hparall ⟨hab.le,le_rfl⟩).2.2
  have hi : Ioo a b ⊆ d.source := Ioo_subset_Icc_self.trans (hpar.trans inter_subset_left)
  let T : Set J := d '' Ioo a b
  let KX : Set X := ι '' Tᶜ
  have hT : IsOpen T := d.isOpen_image_of_subset_source isOpen_Ioo hi
  have hKX : IsClosed KX := hJ.isClosedMap_subtype_val _ hT.isClosed_compl
  let K := (c.target ∩ c.symm ⁻¹' KXᶜ)ᶜ
  have hK : IsClosed K := (c.symm.isOpen_inter_preimage hKX.isOpen_compl).isClosed_compl
  let u := (iccHomeoI a b hab).symm
  let P : unitInterval → ℂ := fun t => c (ι (d (u t)))
  have hPsrc (t : unitInterval) : ι (d (u t)) ∈ C := (hpar (u t).2).2
  have hDsrc (t : unitInterval) : (u t : ℝ) ∈ d.source := (hpar (u t).2).1
  have hPB (t : unitInterval) : P t ∈ B := (hPsrc t).2
  have hP : Continuous P :=
    c.continuousOn.comp_continuous
      (hι.comp (d.continuousOn.comp_continuous (continuous_subtype_val.comp u.continuous) hDsrc))
      (fun t => (hPsrc t).1)
  have hPi : Function.Injective P := by
    intro s t he
    apply u.injective
    apply Subtype.ext
    apply d.injOn (hDsrc s) (hDsrc t)
    apply Subtype.ext
    exact c.injOn (hPsrc s).1 (hPsrc t).1 he
  let A := range P
  let e : unitInterval ≃ₜ A :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofInjective P hPi) (hP.subtype_mk _)
  have he (t : unitInterval) : (e t : ℂ) = P t := rfl
  have hA : A ⊆ B := by
    rintro _ ⟨t,rfl⟩
    exact hPB t
  have hKm {z : ℂ} (hz : z ∈ B) : z ∈ K ↔ c.symm z ∈ KX := by
    change ¬ (z ∈ c.target ∧ c.symm z ∉ KX) ↔ _
    simp [hBt hz]
  have hPback (t : unitInterval) : c.symm (P t) = ι (d (u t)) := c.left_inv (hPsrc t).1
  have hPin (t : unitInterval) : P t ∈ K ↔ (u t : ℝ) ∉ Ioo a b := by
    rw [hKm (hPB t), hPback]
    constructor
    · rintro ⟨x,hx,hxd⟩ ht
      exact hx (show x ∈ T from (Subtype.ext hxd).symm ▸ mem_image_of_mem d ht)
    · intro ht
      refine ⟨d (u t),?_,rfl⟩
      rintro ⟨s,hs,hsd⟩
      exact ht ((d.injOn (hi hs) (hDsrc t) hsd) ▸ hs)
  have hends (t : unitInterval) (ht : (e t : ℂ) ∈ K) : t = 0 ∨ t = 1 := by
    have h := (hPin t).mp (he t ▸ ht)
    have hu : (u t : ℝ) = a ∨ (u t : ℝ) = b := by
      by_contra! hn
      exact h ⟨lt_of_le_of_ne (u t).2.1 hn.1.symm, lt_of_le_of_ne (u t).2.2 hn.2⟩
    have h0 : (u 0 : ℝ) = a := by simp [u, iccHomeoI_symm_apply_coe]
    have h1 : (u 1 : ℝ) = b := by simp [u, iccHomeoI_symm_apply_coe]
    exact hu.imp (fun hh => u.injective (Subtype.ext (hh.trans h0.symm)))
      (fun hh => u.injective (Subtype.ext (hh.trans h1.symm)))
  have h0 : (e 0 : ℂ) ∈ K := by
    rw [he, hPin]
    simp [u, iccHomeoI_symm_apply_coe]
  have h1 : (e 1 : ℂ) ∈ K := by
    rw [he, hPin]
    simp [u, iccHomeoI_symm_apply_coe]
  let s : unitInterval := u.symm ⟨t₀,ha.le,hb.le⟩
  have hus : (u s : ℝ) = t₀ := congrArg Subtype.val (u.apply_symm_apply _)
  have hs : (e s : ℂ) = c p := by simp only [he,P,hus,hd₀,ι,pJ]
  have hsk : (e s : ℂ) ∉ K := by
    rw [he]
    exact fun h => (hPin s).mp h (hus.symm ▸ ⟨ha,hb⟩)
  let J' := c.symm ⁻¹' J
  have htrace (z : ℂ) (hz : z ∈ B) : z ∈ J' ↔ z ∈ K ∨ z ∈ A := by
    rw [hKm hz]
    constructor
    · intro hzJ
      let x : J := ⟨c.symm z,hzJ⟩
      by_cases hx : x ∈ T
      · obtain ⟨t,ht,htx⟩ := hx
        right
        let w : Icc a b := ⟨t,Ioo_subset_Icc_self ht⟩
        refine ⟨u.symm w,?_⟩
        have hu' : (u (u.symm w) : ℝ) = t := congrArg Subtype.val (u.apply_symm_apply w)
        rw [show P (u.symm w) = c (ι (d (u (u.symm w)))) from rfl, hu', htx]
        exact c.right_inv (hBt hz)
      · exact Or.inl ⟨x,hx,rfl⟩
    · rintro (⟨x,_,h⟩ | ⟨t,rfl⟩)
      · change c.symm z ∈ J
        rw [← h]
        exact x.2
      · change c.symm (P t) ∈ J
        rw [hPback]
        exact (d (u t)).2
  obtain ⟨N,hNo,hNc,hNb,hsN,hND,hNJ,hN0,hN1,hNe⟩ :=
    isolate_open_arc_in_chart Metric.isOpen_ball Metric.isBounded_ball hK e htrace hA h0 h1 hends
      (fun (h : s = 0) => hsk (h ▸ h0)) (fun (h : s = 1) => hsk (h ▸ h1))
  have hNB : N ⊆ B := hND.trans diff_subset
  have hcN : c p ∈ N := hs ▸ hsN
  have hshort (t : unitInterval) : (e t : ℂ) = c (E (u t) : X) := by
    rw [hind _ ((Icc_subset_Icc hla.le hbu.le) (u t).2)]
    rfl
  have htail (t : Icc l u') (ht : (t : ℝ) ∉ Ioo a b) : c (E t : X) ∉ N := by
    rw [hind _ t.2]
    intro hn
    apply (hND hn).2
    apply (hKm (hNB hn)).mpr
    rw [c.left_inv (show ι (d t) ∈ c.source from (hpar' t.2).2)]
    refine ⟨d t,?_,rfl⟩
    rintro ⟨v,hv,heq⟩
    exact ht ((d.injOn (hi hv) (hpar' t.2).1 heq) ▸ hv)
  have hparam (t : Icc l u') : (E t : X) ∈ c.source := by
    rw [hind _ t.2]
    exact (hpar' t.2).2
  refine ⟨⟨l,u',a,b,hla,hab,hbu,r,hr,N,A,e,hNo,hNc,hNB,hBt,hcN,hNJ,hN0,hN1,hNe,
    hparam,?_,?_,?_,hshort,htail⟩,?_⟩
  · intro v w hvw
    apply Subtype.ext
    apply d.injOn (hpar' v.2).1 (hpar' w.2).1
    rw [← hind _ v.2, ← hind _ w.2]
    exact Subtype.ext hvw
  · change c (E l : X) ∉ B
    rw [hind _ ⟨le_rfl,(hl.trans hu').le⟩]
    exact hendB l ⟨le_rfl,(hl.trans hu').le⟩ (Or.inl rfl)
  · change c (E u' : X) ∉ B
    rw [hind _ ⟨(hl.trans hu').le,le_rfl⟩]
    exact hendB u' ⟨(hl.trans hu').le,le_rfl⟩ (Or.inr rfl)
  · rintro x ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hrU (hNB hz)
    rw [c.left_inv (hUc hy)]
    exact (hUV hy).1


private theorem surface_arc_components {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] {J : Set X} (hJ : IsClosed J) (j : J ≃ₜ UnitCircle)
    {p : X} (hp : p ∈ J) {V : Set X} (hV : V ∈ 𝓝 p) :
    ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
      (IsPreconnected (W \ J) ∨
       ∃ L R : Set X, IsOpen L ∧ IsOpen R ∧ IsConnected L ∧ IsConnected R ∧
         Disjoint L R ∧ L ∪ R = W \ J ∧ W ∩ J ⊆ closure L ∩ closure R) := by
  obtain ⟨C,hWV⟩ := exists_surfaceCut hJ j hp hV
  let c := chartAt ℂ p
  let N := C.N
  let A := C.A
  let e := C.e
  let W := cCut C
  let J' := c.symm ⁻¹' J
  have hNt : N ⊆ c.target := C.hNB.trans C.hBt
  have hNo := C.hopen
  have hNc := C.hconn
  have hNb := Metric.isBounded_ball.subset C.hNB
  have hNJ := C.htrace
  have hN0 := C.hN0
  have hN1 := C.hN1
  have hNe := C.hNe
  have himage {D : Set ℂ} (hD : D ⊆ N) : c.symm '' (D \ A) = (c.symm '' D) \ J := by
    have hJiff {z : ℂ} (hz : z ∈ N) : c.symm z ∈ J ↔ z ∈ A :=
      ⟨fun h => (show z ∈ N ∩ A from hNJ ▸ ⟨hz,h⟩).2,
       fun h => (show z ∈ N ∩ J' from hNJ.symm ▸ ⟨hz,h⟩).2⟩
    ext x
    constructor
    · rintro ⟨z,⟨hz,hzA⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,fun h => hzA ((hJiff (hD hz)).mp h)⟩
    · rintro ⟨⟨z,hz,rfl⟩,hxJ⟩
      exact ⟨z,⟨hz,fun h => hxJ ((hJiff (hD hz)).mpr h)⟩,rfl⟩
  refine ⟨W,c.isOpen_image_symm_of_subset_target hNo hNt,
    ⟨c p,C.hpN,c.left_inv (mem_chart_source ℂ p)⟩,hWV,?_⟩
  · rcases arc_cut_split_or_connected hNo hNc hNb e hN0 hN1 hNe with h | ⟨L,R,hLo,hRo,hLc,hRc,hd,hLR,hfront⟩
    · left
      change IsPreconnected ((c.symm '' N) \ J)
      rw [← himage (Subset.rfl (s := N))]
      exact h.image _ (c.symm.continuousOn.mono (diff_subset.trans hNt))
    · right
      have hL : L ⊆ N := (hLR ▸ subset_union_left).trans diff_subset
      have hR : R ⊆ N := (hLR ▸ subset_union_right).trans diff_subset
      refine ⟨c.symm '' L,c.symm '' R,
        c.isOpen_image_symm_of_subset_target hLo (hL.trans hNt),
        c.isOpen_image_symm_of_subset_target hRo (hR.trans hNt),
        hLc.image _ (c.symm.continuousOn.mono (hL.trans hNt)),
        hRc.image _ (c.symm.continuousOn.mono (hR.trans hNt)),?_,?_,?_⟩
      · rw [Set.disjoint_left]
        rintro x ⟨z,hz,rfl⟩ ⟨w,hw,hwz⟩
        exact Set.disjoint_left.mp hd ((c.symm.injOn (hNt (hR hw)) (hNt (hL hz)) hwz).symm ▸ hz) hw
      · change c.symm '' L ∪ c.symm '' R = (c.symm '' N) \ J
        rw [← image_union,hLR,himage (Subset.rfl (s := N))]
      · rintro x ⟨⟨z,hz,rfl⟩,hx⟩
        obtain ⟨hzL,hzR⟩ := hfront (hNJ ▸ (show z ∈ N ∩ J' from ⟨hz,hx⟩))
        have hc := c.symm.continuousOn.continuousAt (c.open_target.mem_nhds (hNt hz))
        exact ⟨hc.continuousWithinAt.mem_closure_image hzL,
          hc.continuousWithinAt.mem_closure_image hzR⟩


private noncomputable def logIncrement {Y : Type*} [TopologicalSpace Y]
    (f : Y → ℂ) (x y : Y) : ℝ := by
  classical
  exact if h : ∃ L : Y → ℂ, Continuous L ∧ ∀ v, Complex.exp (L v) = f v then
    (h.choose y).im - (h.choose x).im
  else 0

private theorem logIncrement_eq {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f L : Y → ℂ} (hL : Continuous L) (he : ∀ v, Complex.exp (L v) = f v) (x y : Y) :
    logIncrement f x y = (L y).im - (L x).im := by
  have h : ∃ l : Y → ℂ, Continuous l ∧ ∀ v, Complex.exp (l v) = f v := ⟨L,hL,he⟩
  have H := im_sub_eq_of_exp_eq h.choose_spec.1 hL
    (fun v => (h.choose_spec.2 v).trans (he v).symm) x y
  rw [logIncrement, dif_pos h]
  simp only [Complex.sub_im] at H
  linarith

private theorem logIncrement_mul {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {f g L M : Y → ℂ} (hL : Continuous L) (hM : Continuous M)
    (hf : ∀ v, Complex.exp (L v) = f v) (hg : ∀ v, Complex.exp (M v) = g v) (x y : Y) :
    logIncrement (fun v => f v * g v) x y = logIncrement f x y + logIncrement g x y := by
  rw [logIncrement_eq hL hf, logIncrement_eq hM hg,
    logIncrement_eq (hL.add hM) (fun v => by simp [Complex.exp_add,hf v,hg v])]
  simp only [Pi.add_apply, Complex.add_im]
  ring

private theorem exists_log_on_Icc {a b : ℝ} (hab : a < b) {f : Icc a b → ℂ}
    (hf : Continuous f) (hn : ∀ t, f t ≠ 0) :
    ∃ L : Icc a b → ℂ, Continuous L ∧ ∀ t, Complex.exp (L t) = f t := by
  let e := iccHomeoI a b hab
  obtain ⟨L,hL,_,h⟩ := log_on_interval (hf.comp e.symm.continuous)
    (fun t => hn (e.symm t)) (Complex.log (f (e.symm 0))) (Complex.exp_log (hn _))
  exact ⟨L ∘ e,hL.comp e.continuous,fun t => by simpa [Function.comp_def] using h (e t)⟩

private theorem preconnected_Icc_type (a b : ℝ) : PreconnectedSpace (Icc a b) :=
  isPreconnected_iff_preconnectedSpace.mp (convex_Icc a b).isPreconnected

private theorem exists_log_on_square {Y : Type*} [TopologicalSpace Y] {f : unitInterval × Y → ℂ}
    (hf : Continuous f) (hn : ∀ t, f t ≠ 0)
    {L : Y → ℂ} (hL : Continuous L) (he : ∀ t, Complex.exp (L t) = f (0,t)) :
    ∃ M : unitInterval × Y → ℂ, Continuous M ∧ ∀ t, Complex.exp (M t) = f t := by
  let F : C(unitInterval × Y, {z : ℂ // z ≠ 0}) := ⟨fun t => ⟨f t, hn t⟩,hf.subtype_mk _⟩
  let L₀ : C(Y,ℂ) := ⟨L,hL⟩
  have h₀ (t : Y) : F (0,t) = ⟨_,Complex.exp_ne_zero (L₀ t)⟩ := Subtype.ext (he t).symm
  let M := Complex.isCoveringMap_exp.liftHomotopy F L₀ h₀
  exact ⟨M,M.continuous,fun t => congrArg Subtype.val
    (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts F L₀ h₀) t)⟩

private noncomputable def logRectangle {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (F : Y → Z → ℂ) (a b : Y) (u v : Z) : ℝ :=
  logIncrement (F b) u v - logIncrement (F a) u v
  - (logIncrement (fun t => F t v) a b - logIncrement (fun t => F t u) a b)

private theorem logRectangle_eq_of_edge_logs {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [PreconnectedSpace Y] [PreconnectedSpace Z]
    {F : Y → Z → ℂ} {a b : Y} {u v : Z}
    {A B : Z → ℂ} {U V : Y → ℂ}
    (hA : Continuous A) (hB : Continuous B) (hU : Continuous U) (hV : Continuous V)
    (heA : ∀ s, Complex.exp (A s) = F a s) (heB : ∀ s, Complex.exp (B s) = F b s)
    (heU : ∀ t, Complex.exp (U t) = F t u) (heV : ∀ t, Complex.exp (V t) = F t v) :
    logRectangle F a b u v =
      ((B v).im - (B u).im) - ((A v).im - (A u).im)
        - (((V b).im - (V a).im) - ((U b).im - (U a).im)) := by
  rw [logRectangle, logIncrement_eq hA heA, logIncrement_eq hB heB,
    logIncrement_eq hU heU, logIncrement_eq hV heV]

private theorem logRectangle_zero_of_log {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [PreconnectedSpace Y] [PreconnectedSpace Z]
    {F : Y → Z → ℂ} {a b : Y} {u v : Z} {L : Y × Z → ℂ}
    (hL : Continuous L) (he : ∀ t s, Complex.exp (L (t,s)) = F t s) :
    logRectangle F a b u v = 0 := by
  rw [logRectangle_eq_of_edge_logs
    (hL.comp (continuous_const.prodMk continuous_id))
    (hL.comp (continuous_const.prodMk continuous_id))
    (hL.comp (continuous_id.prodMk continuous_const))
    (hL.comp (continuous_id.prodMk continuous_const)) (he a) (he b)
    (fun t => he t u) (fun t => he t v)]
  simp only [Function.comp_apply, id_eq]
  ring

private theorem logRectangle_congr_mul {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [PreconnectedSpace Y] [PreconnectedSpace Z]
    {F G : Y → Z → ℂ} {a b : Y} {u v : Z}
    {A B : Z → ℂ} {U V : Y → ℂ} {M : Y → Z → ℂ}
    (hA : Continuous A) (hB : Continuous B) (hU : Continuous U) (hV : Continuous V)
    (heA : ∀ s, Complex.exp (A s) = F a s) (heB : ∀ s, Complex.exp (B s) = F b s)
    (heU : ∀ t, Complex.exp (U t) = F t u) (heV : ∀ t, Complex.exp (V t) = F t v)
    (hmA : Continuous (M a)) (hmB : Continuous (M b))
    (hmU : Continuous (fun t => M t u)) (hmV : Continuous (fun t => M t v))
    (hgA : ∀ s, G a s = F a s * Complex.exp (M a s))
    (hgB : ∀ s, G b s = F b s * Complex.exp (M b s))
    (hgU : ∀ t, G t u = F t u * Complex.exp (M t u))
    (hgV : ∀ t, G t v = F t v * Complex.exp (M t v)) :
    logRectangle G a b u v = logRectangle F a b u v := by
  rw [logRectangle_eq_of_edge_logs
    (hA.add hmA) (hB.add hmB) (hU.add hmU) (hV.add hmV)
    (fun s => by rw [hgA s, ← heA s, ← Complex.exp_add]; rfl)
    (fun s => by rw [hgB s, ← heB s, ← Complex.exp_add]; rfl)
    (fun t => by rw [hgU t, ← heU t, ← Complex.exp_add]; rfl)
    (fun t => by rw [hgV t, ← heV t, ← Complex.exp_add]; rfl),
      logRectangle_eq_of_edge_logs hA hB hU hV heA heB heU heV]
  simp only [Pi.add_apply,Complex.add_im]
  ring


private theorem disk_tail_preconnected {r : ℝ} (hr : 0 ≤ r) :
    IsPreconnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  have hc : IsPreconnected (UnitCircle : Set ℂ) :=
    (isConnected_sphere (by simpa [Complex.rank_real_complex] using (show (1 : Cardinal) < 2 by norm_num))
      (0 : ℂ) (show (0 : ℝ) ≤ 1 by norm_num)).isPreconnected
  have he : (fun p : ℂ × ℝ => p.2 • p.1) '' (UnitCircle ×ˢ Ioo r 1) =
      {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
    ext z
    constructor
    · rintro ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
      have ha' : ‖a‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using ha
      simpa [norm_smul, ha', abs_of_pos (hr.trans_lt ht.1)] using ht
    · intro hz
      have hn : 0 < ‖z‖ := hr.trans_lt hz.1
      let a : ℂ := (‖z‖⁻¹ : ℝ) • z
      have ha : a ∈ UnitCircle := by
        simp [a, Metric.mem_sphere, dist_zero_right, norm_smul, abs_of_pos hn, hn.ne']
      refine ⟨(a, ‖z‖), ⟨ha, hz⟩, ?_⟩
      simp [a, smul_smul, hn.ne']
  rw [← he]
  exact (hc.prod (convex_Ioo r 1).isPreconnected).image _
    (continuous_snd.smul continuous_fst).continuousOn

private theorem tails_in_frontier_nhd {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : OpenPartialHomeomorph X ℂ) (ht : f.target = UnitDisk)
    {U : Set X} (hU : IsOpen U) (hJ : frontier f.source ⊆ U) :
    ∃ r ∈ Ico (0 : ℝ) 1, ∀ x ∈ f.source, r < ‖f x‖ → x ∈ U := by
  let K := closure f.source \ U
  have hK : IsCompact K := (isClosed_closure.sdiff hU).isCompact
  have hKs : K ⊆ f.source := by
    intro x hx
    by_contra hx'
    exact hx.2 (hJ (by rw [frontier, f.open_source.interior_eq]; exact ⟨hx.1, hx'⟩))
  by_cases he : K.Nonempty
  · obtain ⟨x, hxK, hx⟩ := hK.exists_isMaxOn he
      ((continuous_norm.comp_continuousOn f.continuousOn).mono hKs)
    have hxf : f x ∈ UnitDisk := by rw [← ht]; exact f.mapsTo (hKs hxK)
    exact ⟨‖f x‖, ⟨norm_nonneg _, by simpa [Metric.mem_ball, dist_zero_right] using hxf⟩,
      fun y hy hyn => by
        by_contra hyU
        exact (not_lt_of_ge (hx (show y ∈ K from ⟨subset_closure hy, hyU⟩))) hyn⟩
  · exact ⟨0, ⟨le_rfl, zero_lt_one⟩, fun x hx _ => by
      by_contra hxU
      exact he ⟨x, subset_closure hx, hxU⟩⟩

private theorem open_side_in_source {X : Type*} [TopologicalSpace X] (S A : Set X)
    (hS : IsOpen S) (hA : IsPreconnected A)
    (h : Disjoint A (frontier S)) (hAS : (A ∩ S).Nonempty) :
    A ⊆ S := by
  have hu : A ⊆ S ∪ (closure S)ᶜ := by
    intro x hx
    by_cases hxS : x ∈ S
    · exact Or.inl hxS
    · exact Or.inr fun hxC => Set.disjoint_left.mp h hx
        (by rw [frontier, hS.interior_eq]; exact ⟨hxC, hxS⟩)
  have he : A ∩ (S ∩ (closure S)ᶜ) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    exact fun x hx => hx.2.2 (subset_closure hx.2.1)
  rcases isPreconnected_iff_subset_of_disjoint.mp hA _ _ hS isClosed_closure.isOpen_compl hu he with ha | ha
  · exact ha
  · obtain ⟨x, hx⟩ := hAS
    exact False.elim (ha hx.1 (subset_closure hx.2))

private theorem dense_or_frontier_source_connected {X : Type*}
    [TopologicalSpace X] [T2Space X] [ConnectedSpace X] [ChartedSpace ℂ X]
    {G : Set X} (hG : IsOpen G) (j : frontier G ≃ₜ UnitCircle) :
    closure G = univ ∨
      ∀ p ∈ frontier G, ∀ V ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ V ∧ IsPreconnected (G ∩ W) := by
  let J := frontier G
  let D := interior (closure G)
  letI : PathConnectedSpace J := (j.symm.surjective.comp Circle.exp_surjective).pathConnectedSpace
    (j.symm.continuous.comp Circle.exp.continuous) 
  have hJ : J = closure G \ G := by dsimp [J]; rw [frontier, hG.interior_eq]
  have hGJ : Disjoint G J := by
    rw [hJ, Set.disjoint_left]
    exact fun _ hx hy => hy.2 hx
  have hDT {W : Set X} (hW : IsOpen W) (h : W \ J ⊆ G) : W ∩ J ⊆ D := by
    apply inter_subset_left.trans
    apply interior_maximal _ hW
    intro x hx
    by_cases hj : x ∈ J
    · exact frontier_subset_closure hj
    · exact subset_closure (h ⟨hx,hj⟩)
  have hcase {W S : Set X} (hS : S ⊆ W \ J) (ho : IsOpen S) (hc : IsPreconnected S) :
      S ⊆ G ∨ ¬ (S ∩ G).Nonempty ∧ closure S ⊆ Dᶜ := by
    by_cases he : (S ∩ G).Nonempty
    · exact Or.inl (open_side_in_source G S hG hc (Set.disjoint_left.mpr
        (fun _ hx hj => (hS hx).2 hj)) he)
    · refine Or.inr ⟨he, closure_minimal ?_ isOpen_interior.isClosed_compl⟩
      intro x hx hxD
      obtain ⟨y,hyS,hyG⟩ := mem_closure_iff_nhds.mp (interior_subset hxD) _
        (ho.mem_nhds hx)
      exact he ⟨y,hyS,hyG⟩
  have hloc (p : X) (hp : p ∈ J) (V : Set X) (hV : V ∈ 𝓝 p) :
      ∃ W : Set X, IsOpen W ∧ p ∈ W ∧ W ⊆ V ∧
        (W ∩ J ⊆ D ∨ W ∩ J ⊆ Dᶜ ∧ IsPreconnected (G ∩ W)) := by
    obtain ⟨W,ho,hpW,hWV,h⟩ := surface_arc_components (show IsClosed J from isClosed_frontier) (show J ≃ₜ UnitCircle from j) hp hV
    obtain ⟨x,hxW,hxG⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hp) _
      (ho.mem_nhds hpW)
    have hx : x ∈ W \ J := ⟨hxW,fun hj => Set.disjoint_left.mp hGJ hxG hj⟩
    refine ⟨W,ho,hpW,hWV,?_⟩
    rcases h with hc | ⟨L,R,hLo,hRo,hLc,hRc,_,he,hfr⟩
    · have hnoj : Disjoint (W \ J) J := Set.disjoint_left.mpr fun _ hy hj => hy.2 hj
      exact Or.inl (hDT ho (open_side_in_source G (W \ J) hG hc hnoj (show ((W \ J) ∩ G).Nonempty from ⟨x,hx,hxG⟩)))
    · have hL : L ⊆ W \ J := he ▸ subset_union_left
      have hR : R ⊆ W \ J := he ▸ subset_union_right
      have hsing {S T : Set X} (hs : S ⊆ W \ J) (ht : S ∪ T = W \ J)
          (hsg : S ⊆ G) (htg : ¬ (T ∩ G).Nonempty) :
          G ∩ W = S := by
        refine Subset.antisymm ?_ (fun y hy => (show y ∈ G ∩ W from ⟨hsg hy,(hs hy).1⟩))
        intro y hy
        have hy' : y ∈ S ∪ T := ht.symm ▸ (show y ∈ W \ J from
          ⟨hy.2,fun hj => Set.disjoint_left.mp hGJ hy.1 hj⟩)
        exact hy'.resolve_right fun hyT => htg ⟨y,hyT,hy.1⟩
      rcases hcase hL hLo hLc.isPreconnected with hLg | ⟨hLg,hLd⟩ <;>
        rcases hcase hR hRo hRc.isPreconnected with hRg | ⟨hRg,hRd⟩
      · exact Or.inl (hDT ho (he ▸ (show L ∪ R ⊆ G from union_subset hLg hRg)))
      · exact Or.inr ⟨fun y hy => hRd (hfr hy).2,
          hsing hL he hLg hRg ▸ hLc.isPreconnected⟩
      · exact Or.inr ⟨fun y hy => hLd (hfr hy).1,
          hsing hR ((union_comm R L).trans he) hRg hLg ▸ hRc.isPreconnected⟩
      · exact False.elim ((show x ∈ L ∪ R from he.symm ▸ hx).elim
          (fun hxl => hLg ⟨x,hxl,hxG⟩) (fun hxr => hRg ⟨x,hxr,hxG⟩))
  have hcl : IsClopen (Subtype.val ⁻¹' D : Set J) := by
    refine ⟨?_,isOpen_interior.preimage continuous_subtype_val⟩
    rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨W,ho,hxW,_,h | ⟨h,_⟩⟩ := hloc x x.2 univ univ_mem
    · exact (hx (h ⟨hxW,x.2⟩)).elim
    · exact mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (ho.mem_nhds hxW))
        (fun y hy => h ⟨hy,y.2⟩)
  rcases isClopen_iff.mp hcl with h | h
  · right
    intro p hp V hV
    obtain ⟨W,ho,hpW,hWV,hWD | ⟨_,hc⟩⟩ := hloc p hp V hV
    · have hpD : (⟨p,hp⟩ : J) ∈ Subtype.val ⁻¹' D := hWD ⟨hpW,hp⟩
      rw [h] at hpD
      exact hpD.elim
    · exact ⟨W,ho.mem_nhds hpW,hWV,hc⟩
  · left
    have hJD : J ⊆ D := fun x hx => (show (⟨x,hx⟩ : J) ∈ Subtype.val ⁻¹' D from
      h.symm ▸ (show (⟨x,hx⟩ : J) ∈ (univ : Set J) from mem_univ _))
    have hgD : G ⊆ D := interior_maximal subset_closure hG
    have hcD : closure G ⊆ D := fun x hx => by
      by_cases hg : x ∈ G
      · exact hgD hg
      · exact hJD (hJ.symm ▸ (show x ∈ closure G \ G from ⟨hx,hg⟩))
    exact (show IsClopen (closure G) from ⟨isClosed_closure,
      (Subset.antisymm interior_subset hcD : D = closure G) ▸ isOpen_interior⟩).eq_univ
      ⟨(j.symm (1 : Circle) : X),frontier_subset_closure (j.symm (1 : Circle)).2⟩


private theorem exists_log_over_crossing {F : Set ℂ} {p : unitInterval → ℂ}
    (hp : Continuous p) (hpf : ∀ s, p s ∉ F) :
    ∃ L : unitInterval × F → ℂ, Continuous L ∧
      (∀ q, Complex.exp (L q) = ((q.2 : ℂ) - p q.1) / ((q.2 : ℂ) - p 0)) ∧
      ∀ z : F, L (0,z) = 0 := by
  have hne (z : F) (t : unitInterval) : (z : ℂ) - p t ≠ 0 :=
    sub_ne_zero.mpr fun h => hpf t (h ▸ z.2)
  let H : C(unitInterval × F, {z : ℂ // z ≠ 0}) :=
    ⟨fun q => ⟨((q.2 : ℂ) - p q.1) / ((q.2 : ℂ) - p 0),
      div_ne_zero (hne q.2 _) (hne q.2 _)⟩, by
      apply Continuous.subtype_mk
      exact ((continuous_subtype_val.comp continuous_snd).sub (hp.comp continuous_fst)).div
        ((continuous_subtype_val.comp continuous_snd).sub continuous_const) (fun q => hne q.2 _)⟩
  let L₀ : C(F,ℂ) := ContinuousMap.const F 0
  have h₀ (z : F) : H (0,z) = ⟨_, Complex.exp_ne_zero (L₀ z)⟩ := by
    apply Subtype.ext
    change ((z : ℂ) - p 0) / ((z : ℂ) - p 0) = Complex.exp 0
    rw [Complex.exp_zero, div_self (hne z _)]
  let L := Complex.isCoveringMap_exp.liftHomotopy H L₀ h₀
  exact ⟨L,L.continuous,fun q => congrArg Subtype.val
      (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H L₀ h₀) q),
    Complex.isCoveringMap_exp.liftHomotopy_zero H L₀ h₀⟩

private theorem paste_closed_arc_logs {F A : Set ℂ} (hF : IsClosed F)
    (e : unitInterval ≃ₜ A) (h₀ : (e 0 : ℂ) ∈ F) (h₁ : (e 1 : ℂ) ∈ F)
    (hend : ∀ t : unitInterval, (e t : ℂ) ∈ F → t = 0 ∨ t = 1)
    {L : F → ℂ} {M : unitInterval → ℂ} (hL : Continuous L) (hM : Continuous M)
    (hm₀ : M 0 = L ⟨e 0,h₀⟩) (hm₁ : M 1 = L ⟨e 1,h₁⟩) :
    ∃ N : (F ∪ A : Set ℂ) → ℂ, Continuous N ∧
      (∀ z : F, N ⟨z,Or.inl z.2⟩ = L z) ∧ ∀ t : unitInterval, N ⟨e t,Or.inr (e t).2⟩ = M t := by
  classical
  let N (z : ℂ) := if hz : z ∈ F then L ⟨z,hz⟩
    else if hz' : z ∈ A then M (e.symm ⟨z,hz'⟩) else 0
  have hNF (z : F) : N z = L z := by simp [N,z.2]
  have hNA (z : A) : N z = M (e.symm z) := by
    by_cases h : (z : ℂ) ∈ F
    · obtain ⟨t,rfl⟩ := e.surjective z
      rcases hend t h with rfl | rfl
      · simpa [N,h₀] using hm₀.symm
      · simpa [N,h₁] using hm₁.symm
    · simp [N,h,z.2]
  have hAc : IsClosed A := by
    letI : CompactSpace A := e.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hN : ContinuousOn N (F ∪ A) := by
    apply ContinuousOn.union_of_isClosed _ _ hF hAc
    · exact continuousOn_iff_continuous_restrict.mpr (hL.congr (fun z => (hNF z).symm))
    · exact continuousOn_iff_continuous_restrict.mpr
        ((hM.comp e.symm.continuous).congr (fun z => (hNA z).symm))
  exact ⟨fun z => N z,hN.restrict,hNF,fun t => by change N (e t) = M t; rw [hNA (e t), e.symm_apply_apply]⟩

private theorem proper_arc_rect_ne_zero {W A : Set ℂ} (hW : IsOpen W) (hWb : IsBounded W)
    (e : unitInterval ≃ₜ A)
    (h₀ : (e 0 : ℂ) ∉ W) (h₁ : (e 1 : ℂ) ∉ W)
    (hend : ∀ t : unitInterval, (e t : ℂ) ∉ W → t = 0 ∨ t = 1)
    {p : unitInterval → ℂ} (hp : Continuous p) (hpW : ∀ t, p t ∈ W)
    (ha : p 0 ∉ A) (hb : p 1 ∉ A)
    (hab : p 0 ∉ connectedComponentIn (W \ A) (p 1)) :
    logRectangle (fun t s => (e t : ℂ) - p s) 0 1 0 1 ≠ 0 := by
  let F := Wᶜ
  let K := F ∪ A
  have hA : IsClosed A := by
    letI : CompactSpace A := e.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  have hK : IsClosed K := hW.isClosed_compl.union hA
  have hKc : Kᶜ = W \ A := by ext z; simp [K,F,not_or]
  let x : F := ⟨e 0,h₀⟩
  let y : F := ⟨e 1,h₁⟩
  let E : unitInterval → ℂ := fun t => e t
  have hE : Continuous E := continuous_subtype_val.comp e.continuous
  obtain ⟨D,hD,hDe,hD0⟩ := exists_log_over_crossing hp (fun t h => h (hpW t))
    (F := F)
  let A₀ (s : unitInterval) := D (s,x) + Complex.log ((x : ℂ) - p 0)
  let A₁ (s : unitInterval) := D (s,y) + Complex.log ((y : ℂ) - p 0)
  have hA₀ : Continuous A₀ := (hD.comp (continuous_id.prodMk continuous_const)).add continuous_const
  have hA₁ : Continuous A₁ := (hD.comp (continuous_id.prodMk continuous_const)).add continuous_const
  have hv (z : F) (s : unitInterval) :
      Complex.exp (D (s,z) + Complex.log ((z : ℂ) - p 0)) = (z : ℂ) - p s := by
    have hne : (z : ℂ) - p 0 ≠ 0 := sub_ne_zero.mpr fun h => z.2 (h.symm ▸ hpW 0)
    rw [Complex.exp_add,hDe,Complex.exp_log hne,div_mul_cancel₀ _ hne]
  have heA₀ (s : unitInterval) : Complex.exp (A₀ s) = E 0 - p s := hv x s
  have heA₁ (s : unitInterval) : Complex.exp (A₁ s) = E 1 - p s := hv y s
  have hna (t : unitInterval) : E t - p 0 ≠ 0 := sub_ne_zero.mpr fun h => ha (h ▸ (e t).2)
  have hnb (t : unitInterval) : E t - p 1 ≠ 0 := sub_ne_zero.mpr fun h => hb (h ▸ (e t).2)
  obtain ⟨U,hU,_,heU⟩ := log_on_interval (hE.sub continuous_const) hna _ (Complex.exp_log (hna 0))
  obtain ⟨V,hV,_,heV⟩ := log_on_interval (hE.sub continuous_const) hnb _ (Complex.exp_log (hnb 0))
  let L (z : F) := D (1,z)
  let M (t : unitInterval) := V t - U t - (V 0 - U 0 - L x)
  have hL : Continuous L := hD.comp (continuous_const.prodMk continuous_id)
  have hM : Continuous M := (hV.sub hU).sub continuous_const
  have hm₀ : M 0 = L x := sub_sub_cancel _ _
  have hLexp (z : F) : Complex.exp (L z) = ((z : ℂ) - p 1) / ((z : ℂ) - p 0) := hDe (1,z)
  have hMe (t : unitInterval) : Complex.exp (M t) = (E t - p 1) / (E t - p 0) := by
    have hC : Complex.exp (V 0 - U 0 - L x) = 1 := by
      rw [Complex.exp_sub,Complex.exp_sub,heV,heU,hLexp]
      change (E 0 - p 1) / (E 0 - p 0) / ((E 0 - p 1) / (E 0 - p 0)) = 1
      exact div_self (div_ne_zero (hnb 0) (hna 0))
    change Complex.exp (V t - U t - (V 0 - U 0 - L x)) = _
    rw [Complex.exp_sub,hC,div_one,Complex.exp_sub,heV,heU]
    rfl
  intro hzero
  rw [logRectangle_eq_of_edge_logs hA₀ hA₁ hU hV heA₀ heA₁ heU heV] at hzero
  have hdim (z : F) : (D (0,z)).im = 0 := by rw [hD0]; rfl
  have hmi : (M 1).im = (L y).im := by
    simp only [A₀,A₁,Complex.add_im,hdim,zero_add] at hzero
    simp only [M,L,Complex.sub_im]
    linarith
  have hm₁ : M 1 = L y := by
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp ((hMe 1).trans (hLexp y).symm)
    have hn' := congrArg Complex.im hn
    rw [hmi,Complex.add_im] at hn'
    have hn'' : (n : ℝ) * (2 * Real.pi) = 0 := by
      simpa [Complex.mul_I_im,Complex.mul_re,mul_assoc] using (add_eq_left.mp hn'.symm)
    have hz : n = 0 := by
      exact_mod_cast (mul_eq_zero.mp hn'').resolve_right (show 2 * Real.pi ≠ 0 by positivity)
    simpa [hz] using hn
  obtain ⟨N,hN,hNF,hNA⟩ := paste_closed_arc_logs hW.isClosed_compl e h₀ h₁ hend hL hM hm₀ hm₁
  have hpa : p 0 ∉ K := not_or.mpr ⟨fun h => h (hpW 0),ha⟩
  have hpb : p 1 ∉ K := not_or.mpr ⟨fun h => h (hpW 1),hb⟩
  refine no_log_combination_punctures hK hpa hpb hpa (n := 1) (m := 0) one_ne_zero
    (hKc.symm ▸ hWb.subset (diff_subset : W \ A ⊆ W)) (hKc.symm ▸ hab)
    (hKc.symm ▸ hab) hN ?_
  rintro ⟨z,hz⟩
  simp only [zpow_one,zpow_zero,mul_one]
  rcases (show z ∈ F ∨ z ∈ A from hz) with hzF | hzA
  · exact (congrArg Complex.exp (hNF ⟨z,hzF⟩)).trans (hLexp ⟨z,hzF⟩)
  · obtain ⟨t,ht⟩ := e.surjective ⟨z,hzA⟩
    have ht' : (e t : ℂ) = z := congrArg Subtype.val ht
    subst z
    exact (congrArg Complex.exp (hNA t)).trans (hMe t)


private theorem chart_change_has_strict_deriv {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    {x y q : X} (hx : q ∈ (chartAt ℂ x).source) (hy : q ∈ (chartAt ℂ y).source) :
    ∃ d : ℂ, d ≠ 0 ∧ HasStrictDerivAt
      ((chartAt ℂ y) ∘ (chartAt ℂ x).symm) d (chartAt ℂ x q) := by
  let e := chartAt ℂ x
  let f := chartAt ℂ y
  let g : ℂ → ℂ := f ∘ e.symm
  let k : ℂ → ℂ := e ∘ f.symm
  have hge : ContDiffAt ℂ ω g (e q) := by
    apply ContMDiffAt.contDiffAt
    have hs := (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := x)).contMDiffAt
      (e.open_target.mem_nhds (e.mapsTo hx))
    have ht := (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := y)).contMDiffAt
      (f.open_source.mem_nhds hy)
    exact (by simpa only [e.left_inv hx] using ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f (e.symm (e q)))
      |>.comp _ hs
  have hke : ContDiffAt ℂ ω k (f q) := by
    apply ContMDiffAt.contDiffAt
    have hs := (contMDiffOn_chart_symm (I := 𝓘(ℂ)) (n := ω) (x := y)).contMDiffAt
      (f.open_target.mem_nhds (f.mapsTo hy))
    have ht := (contMDiffOn_chart (I := 𝓘(ℂ)) (n := ω) (x := x)).contMDiffAt
      (e.open_source.mem_nhds hx)
    exact (by simpa only [f.left_inv hy] using ht : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω e (f.symm (f q)))
      |>.comp _ hs
  have hg := hge.hasStrictDerivAt (by simp : (ω : WithTop ℕ∞) ≠ 0)
  refine ⟨deriv g (e q), ?_,hg⟩
  have hk : HasDerivAt k (deriv k (f q)) (g (e q)) := by
    simpa only [g, Function.comp_apply,e.left_inv hx] using
      (hke.differentiableAt (by simp : (ω : WithTop ℕ∞) ≠ 0)).hasDerivAt
  have hid : k ∘ g =ᶠ[𝓝 (e q)] id := by
    have hF := (e.symm.isOpen_inter_preimage f.open_source).mem_nhds
      (show e q ∈ e.target ∩ e.symm ⁻¹' f.source from ⟨e.mapsTo hx,by
        change e.symm (e q) ∈ f.source
        rw [e.left_inv hx]
        exact hy⟩)
    filter_upwards [hF] with z hz
    simp [g,k,f.left_inv hz.2,e.right_inv hz.1]
  have heq := ((hk.comp (e q) hg.hasDerivAt).congr_of_eventuallyEq hid.symm).unique (hasDerivAt_id (e q))
  intro hd
  simp [hd] at heq

private theorem strict_deriv_quotient_slit {g : ℂ → ℂ} {d c : ℂ} (hd : d ≠ 0)
    (hg : HasStrictDerivAt g d c) :
    ∃ r > 0, ∀ x ∈ ball c r, ∀ y ∈ ball c r, x ≠ y →
      (g x - g y) / (x - y) / d ∈ slitPlane := by
  have h := (Asymptotics.isLittleO_iff.mp hg.hasStrictFDerivAt.isLittleO)
    (show 0 < ‖d‖ / 2 by positivity)
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hV)
  refine ⟨r,hr,?_⟩
  intro x hx y hy hxy
  have hm := hUV (show (x,y) ∈ U ×ˢ V from ⟨(hsub hx).1,(hsub hy).2⟩)
  change ‖g x - g y - ContinuousLinearMap.toSpanSingleton ℂ d (x-y)‖ ≤ ‖d‖ / 2 * ‖x-y‖ at hm
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul] at hm
  have hsubn : x-y ≠ 0 := sub_ne_zero.mpr hxy
  have hnd : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hnx : 0 < ‖x-y‖ := norm_pos_iff.mpr hsubn
  apply ball_one_subset_slitPlane
  rw [Metric.mem_ball,dist_eq_norm]
  have he : (g x - g y) / (x - y) / d - 1 =
      (g x - g y - (x-y)*d) / (x-y) / d := by field_simp
  rw [he,norm_div,norm_div]
  apply (div_lt_iff₀ hnd).mpr
  apply (div_lt_iff₀ hnx).mpr
  rw [one_mul]
  exact hm.trans_lt (mul_lt_mul_of_pos_right (by linarith) hnx)

private theorem continuous_log_divided_difference {Z : Type*} [TopologicalSpace Z]
    {P Q : Z → ℂ} {g : ℂ → ℂ} {c d : ℂ} {r : ℝ}
    (hslit : ∀ x ∈ ball c r, ∀ y ∈ ball c r, x ≠ y → (g x - g y) / (x-y) / d ∈ slitPlane)
      (hP : Continuous P) (hQ : Continuous Q)
      (hgP : Continuous (g ∘ P)) (hgQ : Continuous (g ∘ Q))
      (hp : ∀ z, P z ∈ ball c r) (hq : ∀ z, Q z ∈ ball c r)
      (hne : ∀ z, P z ≠ Q z) :
      Continuous (fun z => Complex.log ((g (P z) - g (Q z)) / (P z-Q z) / d) + Complex.log d) := by
  apply Continuous.add _ continuous_const
  apply Continuous.clog
  · exact ((hgP.sub hgQ).div
        (hP.sub hQ) (fun z => sub_ne_zero.mpr (hne z))).div_const d
  · exact fun z => hslit _ (hp z) _ (hq z) (hne z)

private theorem logRectangle_holomorphic_change {Y : Type*} [TopologicalSpace Y]
    [PreconnectedSpace Y] {P : Y → ℂ} {Q : unitInterval → ℂ}
    {a b : Y} {g : ℂ → ℂ} {d c : ℂ} {r : ℝ}
    (hd : d ≠ 0) (hP : Continuous P) (hQ : Continuous Q)
    (hgP : Continuous (g ∘ P)) (hgQ : Continuous (g ∘ Q))
    (hPB : ∀ t, P t ∈ ball c r) (hQB : ∀ s, Q s ∈ ball c r)
    (hslit : ∀ x ∈ ball c r, ∀ y ∈ ball c r, x ≠ y → (g x - g y) / (x-y) / d ∈ slitPlane)
    (hneA : ∀ s, P a ≠ Q s) (hneB : ∀ s, P b ≠ Q s)
    {L U : Y → ℂ} (hL : Continuous L) (hU : Continuous U)
    (heL : ∀ t, Complex.exp (L t) = P t - Q 0)
    (heU : ∀ t, Complex.exp (U t) = P t - Q 1) :
    logRectangle (fun t s => g (P t) - g (Q s)) a b 0 1 =
      logRectangle (fun t s => P t - Q s) a b 0 1 := by
  let M t s := Complex.log ((g (P t) - g (Q s)) / (P t-Q s) / d) + Complex.log d
  have hneL (t : Y) : P t ≠ Q 0 := sub_ne_zero.mp (heL t ▸ Complex.exp_ne_zero (L t))
  have hneU (t : Y) : P t ≠ Q 1 := sub_ne_zero.mp (heU t ▸ Complex.exp_ne_zero (U t))
  have he (t : Y) (s : unitInterval) (hne : P t ≠ Q s) :
      g (P t) - g (Q s) = (P t - Q s) * Complex.exp (M t s) := by
    have hs := hslit (P t) (hPB t) (Q s) (hQB s) hne
    rw [show M t s = _ from rfl,Complex.exp_add,Complex.exp_log
      (fun h => zero_notMem_slitPlane (h ▸ hs)),Complex.exp_log hd,div_mul_cancel₀ _ hd,
      mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
  obtain ⟨A,hA,_,heA⟩ := log_on_interval (continuous_const.sub hQ)
    (fun s => sub_ne_zero.mpr (hneA s)) _ (Complex.exp_log (sub_ne_zero.mpr (hneA 0)))
  obtain ⟨B,hB,_,heB⟩ := log_on_interval (continuous_const.sub hQ)
    (fun s => sub_ne_zero.mpr (hneB s)) _ (Complex.exp_log (sub_ne_zero.mpr (hneB 0)))
  exact logRectangle_congr_mul (M := M) hA hB hL hU heA heB heL heU
    (continuous_log_divided_difference hslit continuous_const hQ continuous_const hgQ (fun _ => hPB a) hQB hneA)
    (continuous_log_divided_difference hslit continuous_const hQ continuous_const hgQ (fun _ => hPB b) hQB hneB)
    (continuous_log_divided_difference hslit hP continuous_const hgP continuous_const hPB (fun _ => hQB 0) hneL)
    (continuous_log_divided_difference hslit hP continuous_const hgP continuous_const hPB (fun _ => hQB 1) hneU)
    (fun s => he a s (hneA s)) (fun s => he b s (hneB s))
    (fun t => he t 0 (hneL t)) (fun t => he t 1 (hneU t))


private theorem logRectangle_holomorphic_change_edges
    {P Q : unitInterval → ℂ} {g : ℂ → ℂ} {d c : ℂ} {r : ℝ}
    (hd : d ≠ 0) (hP : Continuous P) (hQ : Continuous Q)
    (hPB : ∀ t, P t ∈ ball c r) (hQB : ∀ s, Q s ∈ ball c r)
    (hslit : ∀ x ∈ ball c r, ∀ y ∈ ball c r, x ≠ y → (g x - g y) / (x-y) / d ∈ slitPlane)
    (hgP : Continuous (g ∘ P)) (hgQ : Continuous (g ∘ Q))
    (hneA : ∀ s, P 0 ≠ Q s) (hneB : ∀ s, P 1 ≠ Q s)
    (hneL : ∀ t, P t ≠ Q 0) (hneU : ∀ t, P t ≠ Q 1) :
    logRectangle (fun t s => g (P t) - g (Q s)) 0 1 0 1 =
      logRectangle (fun t s => P t - Q s) 0 1 0 1 := by
  obtain ⟨L,hL,_,eL⟩ := log_on_interval (hP.sub continuous_const)
    (fun s => sub_ne_zero.mpr (hneL s)) _ (Complex.exp_log (sub_ne_zero.mpr (hneL 0)))
  obtain ⟨U,hU,_,eU⟩ := log_on_interval (hP.sub continuous_const)
    (fun s => sub_ne_zero.mpr (hneU s)) _ (Complex.exp_log (sub_ne_zero.mpr (hneU 0)))
  exact logRectangle_holomorphic_change hd hP hQ hgP hgQ hPB hQB hslit hneA hneB hL hU eL eU

private def lo {a b : ℝ} (h : a ≤ b) : Icc a b := ⟨a,le_rfl,h⟩

private def hi {a b : ℝ} (h : a ≤ b) : Icc a b := ⟨b,h,le_rfl⟩

private noncomputable def arcDefect (P : ℝ → ℂ) (Q : unitInterval → ℂ)
    {a b : ℝ} (h : a ≤ b) : ℝ :=
  logRectangle (fun (t : Icc a b) s => P t - Q s) (lo h) (hi h) 0 1

private theorem arcDefect_formula {a b : ℝ} (h : a ≤ b)
    {P : ℝ → ℂ} {Q : unitInterval → ℂ}
    {U V : Icc a b → ℂ} (hU : Continuous U) (hV : Continuous V)
    (heU : ∀ t, Complex.exp (U t) = P t - Q 0)
    (heV : ∀ t, Complex.exp (V t) = P t - Q 1) :
    arcDefect P Q h = logIncrement (fun s => P b - Q s) 0 1 -
      logIncrement (fun s => P a - Q s) 0 1 -
      (((V (hi h)).im - (V (lo h)).im) - ((U (hi h)).im - (U (lo h)).im)) := by
  letI := preconnected_Icc_type a b
  rw [arcDefect,logRectangle,logIncrement_eq hU heU,logIncrement_eq hV heV]
  rfl

private theorem arcDefect_zero {a b : ℝ} (hab : a < b) {P : ℝ → ℂ} {Q : unitInterval → ℂ}
    (hP : ContinuousOn P (Icc a b)) (hQ : Continuous Q)
    (h : ∀ t ∈ Icc a b, ∀ s, P t ≠ Q s) :
    arcDefect P Q hab.le = 0 := by
  letI := preconnected_Icc_type a b
  have he : Continuous (fun t : Icc a b => P t) := continuousOn_iff_continuous_restrict.mp hP
  obtain ⟨U,hU,hEU⟩ := exists_log_on_Icc hab (he.sub continuous_const)
    (fun t : Icc a b => sub_ne_zero.mpr (h t t.2 0))
  obtain ⟨L,hL,heL⟩ := exists_log_on_square (continuous_iff_continuousAt.mpr (fun ts =>
    (he.comp continuous_snd).continuousAt.sub (hQ.comp continuous_fst).continuousAt))
    (fun (ts : unitInterval × Icc a b) => sub_ne_zero.mpr (h ts.2 ts.2.2 ts.1)) hU hEU
  exact logRectangle_zero_of_log (hL.comp continuous_swap) (fun t s => heL (s,t))

private theorem arcDefect_trim {l a b u : ℝ} (hla : l < a) (hab : a < b) (hbu : b < u)
    {P : ℝ → ℂ} {Q : unitInterval → ℂ}
    (hP : ContinuousOn P (Icc l u)) (hQ : Continuous Q)
    (he : ∀ t ∈ Icc l u, P t ≠ Q 0 ∧ P t ≠ Q 1)
    (hout : ∀ t ∈ Icc l u, t ∉ Ioo a b → ∀ s, P t ≠ Q s) :
    arcDefect P Q (hla.trans (hab.trans hbu)).le = arcDefect P Q hab.le := by
  have hlu := hla.trans (hab.trans hbu)
  have hp : Continuous (fun t : Icc l u => P t) := continuousOn_iff_continuous_restrict.mp hP
  obtain ⟨U,hU,eU⟩ := exists_log_on_Icc hlu (hp.sub continuous_const)
    (fun t : Icc l u => sub_ne_zero.mpr (he t t.2).1)
  obtain ⟨V,hV,eV⟩ := exists_log_on_Icc hlu (hp.sub continuous_const)
    (fun t : Icc l u => sub_ne_zero.mpr (he t t.2).2)
  have hsub {m n : ℝ} (hm : l ≤ m) (hn : n ≤ u) (hmn : m ≤ n) :
      arcDefect P Q hmn = logIncrement (fun s => P n - Q s) 0 1 -
        logIncrement (fun s => P m - Q s) 0 1 -
        (((V ⟨n,hm.trans hmn,hn⟩).im - (V ⟨m,hm,hmn.trans hn⟩).im) -
          ((U ⟨n,hm.trans hmn,hn⟩).im - (U ⟨m,hm,hmn.trans hn⟩).im)) := by
    let i : Icc m n → Icc l u := fun t => ⟨t, Icc_subset_Icc hm hn t.2⟩
    have hc : Continuous i := continuous_subtype_val.subtype_mk _
    exact arcDefect_formula hmn (hU.comp hc) (hV.comp hc) (fun t => eU (i t)) (fun t => eV (i t))
  have hleft := arcDefect_zero hla (hP.mono (Icc_subset_Icc le_rfl (hab.trans hbu).le)) hQ
    (fun t ht => hout t ⟨ht.1,ht.2.trans (hab.trans hbu).le⟩ (fun h => (not_lt_of_ge ht.2) h.1))
  have hright := arcDefect_zero hbu (hP.mono (Icc_subset_Icc (hla.trans hab).le le_rfl)) hQ
    (fun t ht => hout t ⟨(hla.trans hab).le.trans ht.1,ht.2⟩ (fun h => (not_lt_of_ge ht.1) h.2))
  rw [hsub le_rfl (hab.trans hbu).le] at hleft
  rw [hsub (hla.trans hab).le le_rfl] at hright
  rw [hsub le_rfl le_rfl, hsub hla.le hbu.le]
  linarith

private theorem logIncrement_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [PreconnectedSpace Y] [PreconnectedSpace Z] {F L : Y → ℂ} (hL : Continuous L)
    (hF : ∀ t, Complex.exp (L t) = F t) {i : Z → Y} (hi : Continuous i) (x y : Z) :
    logIncrement (F ∘ i) x y = logIncrement F (i x) (i y) := by
  calc
    _ = ((L ∘ i) y).im - ((L ∘ i) x).im := logIncrement_eq (hL.comp hi) (fun t => hF (i t)) _ _
    _ = _ := (logIncrement_eq hL hF _ _).symm

private theorem arcDefect_reparam {a b : ℝ} (hab : a < b) {P : ℝ → ℂ} {Q : unitInterval → ℂ}
    (hP : ContinuousOn P (Icc a b))
    (he : ∀ t ∈ Icc a b, P t ≠ Q 0 ∧ P t ≠ Q 1) :
    arcDefect P Q hab.le =
      logRectangle (fun t s => P ((iccHomeoI a b hab).symm t) - Q s) 0 1 0 1 := by
  letI := preconnected_Icc_type a b
  let i := (iccHomeoI a b hab).symm
  have h₀ : i 0 = lo hab.le := Subtype.ext (by simp [i, lo, iccHomeoI_symm_apply_coe])
  have h₁ : i 1 = hi hab.le := Subtype.ext (by simp [i, hi, iccHomeoI_symm_apply_coe])
  have hp : Continuous (fun t : Icc a b => P t) := continuousOn_iff_continuous_restrict.mp hP
  obtain ⟨U,hU,eU⟩ := exists_log_on_Icc hab (hp.sub continuous_const)
    (fun t : Icc a b => sub_ne_zero.mpr (he t t.2).1)
  obtain ⟨V,hV,eV⟩ := exists_log_on_Icc hab (hp.sub continuous_const)
    (fun t : Icc a b => sub_ne_zero.mpr (he t t.2).2)
  change arcDefect P Q hab.le = logRectangle (fun t s => P (i t) - Q s) 0 1 0 1
  rw [arcDefect,logRectangle,logRectangle]
  rw [show (fun t : unitInterval => P (i t) - Q 0) = (fun t : Icc a b => P t - Q 0) ∘ i from rfl,
    show (fun t : unitInterval => P (i t) - Q 1) = (fun t : Icc a b => P t - Q 1) ∘ i from rfl,
    logIncrement_comp hU (show ∀ t, Complex.exp (U t) = P t - Q 0 from eU) i.continuous,
    logIncrement_comp hV (show ∀ t, Complex.exp (V t) = P t - Q 1 from eV) i.continuous,h₀,h₁]

section
variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  {J : Set X} {j : J ≃ₜ UnitCircle} {p : X}

private theorem cut_target (C : SurfaceCut j p) : C.N ⊆ (chartAt ℂ p).target :=
  C.hNB.trans C.hBt

private theorem cut_open (C : SurfaceCut j p) : IsOpen (cCut C) :=
  (chartAt ℂ p).isOpen_image_symm_of_subset_target C.hopen (cut_target C)

private theorem cut_mem (C : SurfaceCut j p) : p ∈ cCut C :=
  ⟨chartAt ℂ p p,C.hpN,(chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩

private theorem cut_source (C : SurfaceCut j p) : cCut C ⊆ (chartAt ℂ p).source := by
  rintro _ ⟨z,hz,rfl⟩
  exact (chartAt ℂ p).symm.mapsTo (cut_target C hz)

private theorem cut_coord (C : SurfaceCut j p) {x : X} (hx : x ∈ cCut C) :
    chartAt ℂ p x ∈ C.N := by
  obtain ⟨z,hz,rfl⟩ := hx
  rw [(chartAt ℂ p).right_inv (cut_target C hz)]
  exact hz

private theorem cut_trace (C : SurfaceCut j p) {z : ℂ} (hz : z ∈ C.N) :
    (chartAt ℂ p).symm z ∈ J ↔ z ∈ C.A :=
  ⟨fun h => (show z ∈ C.N ∩ C.A from C.htrace ▸ ⟨hz,h⟩).2,
    fun h => (show z ∈ C.N ∩ (chartAt ℂ p).symm ⁻¹' J from C.htrace.symm ▸ ⟨hz,h⟩).2⟩

private noncomputable def cutArc (C : SurfaceCut j p) (t : ℝ) : ℂ :=
  chartAt ℂ p (arcParam j t : X)

private theorem cutArc_cont (C : SurfaceCut j p) : ContinuousOn (cutArc C) (Icc C.l C.u) :=
  (chartAt ℂ p).continuousOn.comp
    (continuous_subtype_val.comp (continuous_arcParam j)).continuousOn
    (fun t ht => C.hsrc ⟨t,ht⟩)

private theorem cutArc_lt (C : SurfaceCut j p) : C.l < C.u :=
  C.hla.trans (C.hab.trans C.hbu)

private theorem cutArc_avoids (C : SurfaceCut j p) {z : ℂ} (hz : z ∈ C.N \ C.A) :
    ∀ t ∈ Icc C.l C.u, cutArc C t ≠ z := by
  intro t ht he
  by_cases hi : t ∈ Ioo C.a C.b
  · let v : Icc C.a C.b := ⟨t,Ioo_subset_Icc_self hi⟩
    let h := iccHomeoI C.a C.b C.hab
    have H := C.he (h v)
    rw [h.symm_apply_apply] at H
    exact hz.2 ((H.trans he).symm ▸ (C.e (h v)).2)
  · apply C.htail ⟨t,ht⟩ hi
    change cutArc C t ∈ C.N
    rw [he]
    exact hz.1

private theorem cut_lift_parameter (C : SurfaceCut j p) {x : X} (hx : x ∈ cCut C)
    (hj : x ∈ J) : ∃ t ∈ Ioo C.a C.b, (arcParam j t : X) = x := by
  let c := chartAt ℂ p
  have hs := cut_source C hx
  have hz := cut_coord C hx
  have hA := (cut_trace C hz).mp (by change c.symm (c x) ∈ J; rwa [c.left_inv hs])
  obtain ⟨s,he⟩ := C.e.surjective ⟨c x,hA⟩
  have he' := C.he s
  rw [he] at he'
  let t := (iccHomeoI C.a C.b C.hab).symm s
  have hl : (t : ℝ) ∈ Icc C.l C.u := Icc_subset_Icc C.hla.le C.hbu.le t.2
  have hh : cutArc C t = c x := he'.symm
  exact ⟨t,by
      by_contra hn
      apply C.htail ⟨t,hl⟩ hn
      change cutArc C t ∈ C.N
      rwa [hh],
    c.injOn (C.hsrc ⟨t,hl⟩) hs hh⟩

private theorem cut_defect_ne (C : SurfaceCut j p) {L R : Set ℂ}
    (hL : IsOpen L) (hR : IsOpen R) (hd : Disjoint L R)
    (hLR : L ∪ R = C.N \ C.A)
    {Q : unitInterval → ℂ} (hQ : Continuous Q) (hQN : ∀ s, Q s ∈ C.N)
    (h₀ : Q 0 ∈ L) (h₁ : Q 1 ∈ R) :
    arcDefect (cutArc C) Q (cutArc_lt C).le ≠ 0 := by
  have h0A : Q 0 ∈ C.N \ C.A := hLR ▸ (show Q 0 ∈ L ∪ R from Or.inl h₀)
  have h1A : Q 1 ∈ C.N \ C.A := hLR ▸ (show Q 1 ∈ L ∪ R from Or.inr h₁)
  have havoid (t : ℝ) (ht : t ∈ Icc C.l C.u) : cutArc C t ≠ Q 0 ∧ cutArc C t ≠ Q 1 := ⟨cutArc_avoids C h0A t ht,cutArc_avoids C h1A t ht⟩
  rw [arcDefect_trim C.hla C.hab C.hbu (cutArc_cont C) hQ havoid
    (fun t ht hh s he => C.htail ⟨t,ht⟩ hh (show cutArc C t ∈ C.N from he.symm ▸ hQN s)),
    arcDefect_reparam C.hab ((cutArc_cont C).mono (Icc_subset_Icc C.hla.le C.hbu.le))
      (fun t ht => havoid t (Icc_subset_Icc C.hla.le C.hbu.le ht))]
  simp only [cutArc, ← C.he]
  have hcomp : Q 0 ∉ connectedComponentIn (C.N \ C.A) (Q 1) := by
    let S := connectedComponentIn (C.N \ C.A) (Q 1)
    have hS : S ⊆ L ∪ R := hLR.symm ▸ connectedComponentIn_subset _ _
    have hc : IsPreconnected S := isPreconnected_connectedComponentIn
    have hse : S ∩ (L ∩ R) = ∅ := by rw [hd.inter_eq, inter_empty]
    rcases isPreconnected_iff_subset_of_disjoint.mp hc L R hL hR hS hse with h | h
    · exact fun _ => Set.disjoint_left.mp hd (h (mem_connectedComponentIn h1A)) h₁
    · exact fun hs => Set.disjoint_left.mp hd h₀ (h hs)
  exact proper_arc_rect_ne_zero C.hopen (Metric.isBounded_ball.subset C.hNB) C.e
    C.hN0 C.hN1 C.hNe hQ hQN h0A.2 h1A.2 hcomp

private theorem cut_has_index (C : SurfaceCut j p) :
    ∃ I : ℂ → ℝ,
      ∀ Q : unitInterval → ℂ, Continuous Q → (∀ s, Q s ∈ C.N) →
        Q 0 ∉ C.A → Q 1 ∉ C.A →
          I (Q 1) - I (Q 0) = arcDefect (cutArc C) Q (cutArc_lt C).le := by
  let B := ball (chartAt ℂ p p) C.r
  have hB : IsSimplyConnected B := by
    letI : ContractibleSpace B := (convex_ball _ _).contractibleSpace (Metric.nonempty_ball.mpr C.hr)
    change SimplyConnectedSpace B
    infer_instance
  obtain ⟨A,hA,eA⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := B) hB Metric.isOpen_ball
    ((continuous_const.sub continuous_id : Continuous (fun z => cutArc C C.l - z)).continuousOn)
    (by rintro ⟨z,hz,he⟩; apply C.hlB; change cutArc C C.l ∈ B; exact (sub_eq_zero.mp (show cutArc C C.l - z = 0 from he)).symm ▸ hz)
  obtain ⟨D,hD,eD⟩ := Complex.exists_continuousOn_eqOn_exp_comp (U := B) hB Metric.isOpen_ball
    ((continuous_const.sub continuous_id : Continuous (fun z => cutArc C C.u - z)).continuousOn)
    (by rintro ⟨z,hz,he⟩; apply C.huB; change cutArc C C.u ∈ B; exact (sub_eq_zero.mp (show cutArc C C.u - z = 0 from he)).symm ▸ hz)
  let h := (cutArc_lt C).le
  refine ⟨fun z => (D z).im - (A z).im -
    logIncrement (fun t : Icc C.l C.u => cutArc C t - z) (lo h) (hi h),?_⟩
  intro Q hQ hQN _ _
  simp only [arcDefect,logRectangle,lo,hi]
  have ea (s : unitInterval) : Complex.exp (A (Q s)) = cutArc C C.l - Q s := eA (C.hNB (hQN s))
  have ed (s : unitInterval) : Complex.exp (D (Q s)) = cutArc C C.u - Q s := eD (C.hNB (hQN s))
  rw [logIncrement_eq (hA.comp_continuous hQ (fun s => C.hNB (hQN s)))
      ea,
    logIncrement_eq (hD.comp_continuous hQ (fun s => C.hNB (hQN s)))
      ed]
  simp only [Function.comp_apply]
  ring

private theorem cut_index_sides (C : SurfaceCut j p) {I : ℂ → ℝ}
    (hI : ∀ Q : unitInterval → ℂ, Continuous Q → (∀ s, Q s ∈ C.N) →
      Q 0 ∉ C.A → Q 1 ∉ C.A → I (Q 1) - I (Q 0) = arcDefect (cutArc C) Q (cutArc_lt C).le) :
    IsPreconnected (C.N \ C.A) ∧ Set.Subsingleton (I '' (C.N \ C.A)) ∨
    ∃ L R : Set ℂ, IsOpen L ∧ IsOpen R ∧ IsConnected L ∧ IsConnected R ∧
      Disjoint L R ∧ L ∪ R = C.N \ C.A ∧ C.N ∩ C.A ⊆ closure L ∩ closure R ∧
      (Set.Subsingleton (I '' L) ∧ Set.Subsingleton (I '' R)) ∧
      (∀ x ∈ L, ∀ y ∈ R, I x < I y) := by
  have const {S : Set ℂ} (hSo : IsOpen S) (hSc : IsPreconnected S) (hS : S ⊆ C.N \ C.A) :
      Set.Subsingleton (I '' S) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨Q,hQ⟩ := (hSo.isConnected_iff_isPathConnected.mp ⟨⟨x,hx⟩,hSc⟩).joinedIn x hx y hy
    have H := hI Q Q.continuous (fun s => (hS (hQ s)).1)
      (fun hz => (hS (hQ 0)).2 hz) (fun hz => (hS (hQ 1)).2 hz)
    rw [arcDefect_zero (cutArc_lt C) (cutArc_cont C) Q.continuous
      (fun t ht s => cutArc_avoids C (hS (hQ s)) t ht),Q.source,Q.target,sub_eq_zero] at H
    exact H.symm
  have hAo : IsClosed C.A := by
    letI : CompactSpace C.A := C.e.compactSpace
    exact (isCompact_iff_compactSpace.mpr inferInstance).isClosed
  rcases arc_cut_split_or_connected C.hopen C.hconn (Metric.isBounded_ball.subset C.hNB)
    C.e C.hN0 C.hN1 C.hNe with hc | ⟨L,R,hLo,hRo,hLc,hRc,hdis,hLR,hfront⟩
  · exact Or.inl ⟨hc,const (C.hopen.sdiff hAo) hc Subset.rfl⟩
  · have hL : L ⊆ C.N \ C.A := hLR ▸ subset_union_left
    have hR : R ⊆ C.N \ C.A := hLR ▸ subset_union_right
    have hLC := const hLo hLc.isPreconnected hL
    have hRC := const hRo hRc.isPreconnected hR
    obtain ⟨x,hx⟩ := hLc.nonempty
    obtain ⟨y,hy⟩ := hRc.nonempty
    obtain ⟨Q,hQ⟩ := (C.hopen.isConnected_iff_isPathConnected.mp C.hconn).joinedIn x (hL hx).1 y (hR hy).1
    have hx' : Q 0 ∈ L := Q.source.symm ▸ hx
    have hy' : Q 1 ∈ R := Q.target.symm ▸ hy
    have hne := cut_defect_ne C hLo hRo hdis hLR Q.continuous hQ hx' hy'
    rw [← hI Q Q.continuous hQ (hL hx').2 (hR hy').2,Q.source,Q.target,sub_ne_zero] at hne
    have hval (v : ℂ) (hv : v ∈ L) (w : ℂ) (hw : w ∈ R) :
        I v = I x ∧ I w = I y :=
      ⟨hLC (mem_image_of_mem I hv) (mem_image_of_mem I hx),
       hRC (mem_image_of_mem I hw) (mem_image_of_mem I hy)⟩
    rcases lt_or_gt_of_ne hne with hl | hr
    · exact Or.inr ⟨R,L,hRo,hLo,hRc,hLc,hdis.symm,(union_comm R L).trans hLR,
        fun z hz => ⟨(hfront hz).2,(hfront hz).1⟩,⟨hRC,hLC⟩,fun w hw v hv => by
          rw [(hval v hv w hw).1,(hval v hv w hw).2]; exact hl⟩
    · exact Or.inr ⟨L,R,hLo,hRo,hLc,hRc,hdis,hLR,hfront,⟨hLC,hRC⟩,fun v hv w hw => by
        rw [(hval v hv w hw).1,(hval v hv w hw).2]; exact hr⟩
end

private theorem arcParam_shift {X : Type*} [TopologicalSpace X]
    {J : Set X} (j : J ≃ₜ UnitCircle) {t v : ℝ}
    (he : (arcParam j t : X) = arcParam j v) :
    ∃ k : ℝ, t + k = v ∧ ∀ s, arcParam j (s + k) = arcParam j s := by
  have h : Circle.exp v = Circle.exp t :=
    j.symm.injective (Subtype.ext he.symm)
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp h
  exact ⟨n * (2 * Real.pi),hn.symm,fun s => congrArg j.symm
    (Circle.exp_eq_exp.mpr ⟨n,rfl⟩)⟩

section
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X] {J : Set X} {j : J ≃ₜ UnitCircle}

private theorem cut_indices_agree {p p' q : X} (C : SurfaceCut j p) (D : SurfaceCut j p')
    {I K : ℂ → ℝ}
    (hI : ∀ Q : unitInterval → ℂ, Continuous Q → (∀ s, Q s ∈ C.N) →
      Q 0 ∉ C.A → Q 1 ∉ C.A → I (Q 1) - I (Q 0) = arcDefect (cutArc C) Q (cutArc_lt C).le)
    (hK : ∀ Q : unitInterval → ℂ, Continuous Q → (∀ s, Q s ∈ D.N) →
      Q 0 ∉ D.A → Q 1 ∉ D.A → K (Q 1) - K (Q 0) = arcDefect (cutArc D) Q (cutArc_lt D).le)
    (hqC : q ∈ cCut C) (hqD : q ∈ cCut D) (hqJ : q ∈ J) :
    ∃ U : Set X, IsOpen U ∧ q ∈ U ∧ U ⊆ cCut C ∩ cCut D ∧
      ∀ x ∈ U \ J, ∀ y ∈ U \ J,
        I (chartAt ℂ p y) - I (chartAt ℂ p x) =
          K (chartAt ℂ p' y) - K (chartAt ℂ p' x) := by
  let c := chartAt ℂ p
  let d := chartAt ℂ p'
  let g := d ∘ c.symm
  have hqc := cut_source C hqC
  have hqd := cut_source D hqD
  have hqct := c.mapsTo hqc
  obtain ⟨v,hv,hder⟩ := chart_change_has_strict_deriv hqc hqd
  obtain ⟨r,hr,hslit⟩ := strict_deriv_quotient_slit hv hder
  let B := ball (c q) r
  have hg : ContinuousOn g (c.target ∩ c.symm ⁻¹' d.source) :=
    d.continuousOn.comp (c.symm.continuousOn.mono inter_subset_left) inter_subset_right
  obtain ⟨t,ht,htq⟩ := cut_lift_parameter C hqC hqJ
  obtain ⟨t',ht',htq'⟩ := cut_lift_parameter D hqD hqJ
  obtain ⟨k,hk,hperiod⟩ := arcParam_shift j (htq.trans htq'.symm)
  have hQa : IsOpen (c.source ∩ c ⁻¹' B) := c.isOpen_inter_preimage Metric.isOpen_ball
  let O := cCut C ∩ cCut D ∩ (c.source ∩ c ⁻¹' B)
  have hO : IsOpen O := ((cut_open C).inter (cut_open D)).inter hQa
  have hqO : q ∈ O := ⟨⟨hqC,hqD⟩,hqc,Metric.mem_ball_self hr⟩
  let E : ℝ → X := fun s => arcParam j s
  have hE : Continuous E := continuous_subtype_val.comp (continuous_arcParam j)
  have htset : t ∈ Ioo C.l C.u ∩ (fun s : ℝ => s+k) ⁻¹' Ioo D.l D.u ∩ E ⁻¹' O := by
    refine ⟨⟨⟨C.hla.trans ht.1,ht.2.trans C.hbu⟩,?_⟩,?_⟩
    · change t+k ∈ Ioo D.l D.u
      rw [hk]
      exact ⟨D.hla.trans ht'.1,ht'.2.trans D.hbu⟩
    · change (arcParam j t : X) ∈ O
      rwa [htq]
  have hos : IsOpen (Ioo C.l C.u ∩ (fun s : ℝ => s+k) ⁻¹' Ioo D.l D.u ∩ E ⁻¹' O) :=
    (isOpen_Ioo.inter (isOpen_Ioo.preimage (continuous_id.add continuous_const))).inter
      (hO.preimage hE)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hos.mem_nhds htset)
  let a := t - ε / 2
  let b := t + ε / 2
  have hat : a < t := by dsimp [a]; linarith
  have htb : t < b := by dsimp [b]; linarith
  have hab := hat.trans htb
  have hsmall (s : ℝ) (hs : s ∈ Icc a b) :
      s ∈ Ioo C.l C.u ∧ s+k ∈ Ioo D.l D.u ∧ E s ∈ O := by
    have h := hsub (show s ∈ ball t ε from by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      obtain ⟨h₁,h₂⟩ := hs
      dsimp [a,b] at h₁ h₂
      constructor <;> linarith)
    exact ⟨h.1.1,h.1.2,h.2⟩
  have hla := (hsmall a ⟨le_rfl,hab.le⟩).1.1
  have hbu := (hsmall b ⟨hab.le,le_rfl⟩).1.2
  have hla' := (hsmall a ⟨le_rfl,hab.le⟩).2.1.1
  have hbu' := (hsmall b ⟨hab.le,le_rfl⟩).2.1.2
  have hab' : a+k < b+k := add_lt_add_left hab k
  let F₁ := E '' (Icc C.l C.u \ Ioo a b)
  let F₂ := E '' (Icc D.l D.u \ Ioo (a+k) (b+k))
  have hF {m M α β : ℝ} : IsClosed (E '' (Icc m M \ Ioo α β)) :=
    ((isCompact_Icc.diff isOpen_Ioo).image hE).isClosed
  have hqF {S : X} (A : SurfaceCut j S) {s α β : ℝ} (hs : s ∈ Icc A.l A.u)
      (hsv : s ∈ Ioo α β) (hsq : E s = q) : q ∉ E '' (Icc A.l A.u \ Ioo α β) := by
    rintro ⟨u,hu,he⟩
    have heq := A.hinj (a₁ := ⟨u,hu.1⟩) (a₂ := ⟨s,hs⟩) (he.trans hsq.symm)
    apply hu.2
    have he : u = s := congrArg Subtype.val heq
    rwa [he]
  have hqF₁ : q ∉ F₁ := hqF C ⟨C.hla.le.trans ht.1.le,ht.2.le.trans C.hbu.le⟩ ⟨hat,htb⟩ htq
  have hqF₂ : q ∉ F₂ := hqF D
    (show t+k ∈ Icc D.l D.u from hk.symm ▸ ⟨D.hla.le.trans ht'.1.le,ht'.2.le.trans D.hbu.le⟩)
    ⟨add_lt_add_left hat k,add_lt_add_left htb k⟩
    (congrArg Subtype.val (hperiod t) |>.trans htq)
  let T := O \ (F₁ ∪ F₂)
  have hT : IsOpen T := hO.sdiff (hF.union hF)
  have hqT : q ∈ T := ⟨hqO,fun h => h.elim hqF₁ hqF₂⟩
  have hTc : T ⊆ c.source := fun z hz => hz.1.2.1
  obtain ⟨ρ,hρ,hρsub⟩ := Metric.mem_nhds_iff.mp
    ((c.isOpen_image_of_subset_source hT hTc).mem_nhds (mem_image_of_mem c hqT))
  let U := c.symm '' ball (c q) ρ
  have hUt : ball (c q) ρ ⊆ c.target := hρsub.trans (c.mapsTo.mono_left hTc).image_subset
  have hUT : U ⊆ T := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨w,hw,rfl⟩ := hρsub hz
    simpa only [c.left_inv (hTc hw)] using hw
  refine ⟨U,c.isOpen_image_symm_of_subset_target Metric.isOpen_ball hUt,
    ⟨c q,Metric.mem_ball_self hρ,c.left_inv hqc⟩,fun z hz => (hUT hz).1.1,?_⟩
  intro x hx y hy
  have hxC := (hUT hx.1).1.1.1
  have hyC := (hUT hy.1).1.1.1
  have hxD := (hUT hx.1).1.1.2
  have hyD := (hUT hy.1).1.1.2
  have hUx {w : X} (hw : w ∈ U) : c w ∈ ball (c q) ρ := by
    obtain ⟨z,hz,rfl⟩ := hw
    simpa only [c.right_inv (hUt hz)] using hz
  obtain ⟨Q,hQ⟩ := ((convex_ball (c q) ρ).isPathConnected ⟨c q,Metric.mem_ball_self hρ⟩).joinedIn
    (c x) (hUx hx.1) (c y) (hUx hy.1)
  let R := g ∘ Q
  have hQT (s : unitInterval) : c.symm (Q s) ∈ T := hUT ⟨Q s,hQ s,rfl⟩
  have hQg (s : unitInterval) : Q s ∈ c.target ∩ c.symm ⁻¹' d.source :=
    ⟨hUt (hQ s), cut_source D (hQT s).1.1.2⟩
  have hRc : Continuous R := hg.comp_continuous Q.continuous hQg
  have hQC (s : unitInterval) : Q s ∈ C.N := by
    have H := cut_coord C (hQT s).1.1.1
    change c (c.symm (Q s)) ∈ C.N at H
    rwa [c.right_inv (hUt (hQ s))] at H
  have hRD (s : unitInterval) : R s ∈ D.N := cut_coord D (hQT s).1.1.2
  have hQ₀ : c.symm (Q 0) = x := by rw [Q.source,c.left_inv (cut_source C hxC)]
  have hQ₁ : c.symm (Q 1) = y := by rw [Q.target,c.left_inv (cut_source C hyC)]
  have hR₀ : R 0 = d x := congrArg d hQ₀
  have hR₁ : R 1 = d y := congrArg d hQ₁
  have hnQ₀ : Q 0 ∉ C.A := fun hz => hx.2 (hQ₀ ▸ (cut_trace C (hQC 0)).mpr hz)
  have hnQ₁ : Q 1 ∉ C.A := fun hz => hy.2 (hQ₁ ▸ (cut_trace C (hQC 1)).mpr hz)
  have hnR₀ : R 0 ∉ D.A := by
    rw [hR₀]
    intro hz
    apply hx.2
    have H := (cut_trace D (cut_coord D hxD)).mpr hz
    change d.symm (d x) ∈ J at H
    rwa [d.left_inv (cut_source D hxD)] at H
  have hnR₁ : R 1 ∉ D.A := by
    rw [hR₁]
    intro hz
    apply hy.2
    have H := (cut_trace D (cut_coord D hyD)).mpr hz
    change d.symm (d y) ∈ J at H
    rwa [d.left_inv (cut_source D hyD)] at H
  have htQ (s : ℝ) (hs : s ∈ Icc C.l C.u) (hsi : s ∉ Ioo a b) (v : unitInterval) :
      cutArc C s ≠ Q v := by
    intro he
    have hh : c.symm (Q v) = E s := by rw [← he]; exact c.left_inv (C.hsrc ⟨s,hs⟩)
    exact (hQT v).2 (Or.inl ⟨s,⟨hs,hsi⟩,hh.symm⟩)
  have htR (s : ℝ) (hs : s ∈ Icc D.l D.u) (hsi : s ∉ Ioo (a+k) (b+k)) (v : unitInterval) :
      cutArc D s ≠ R v := by
    intro he
    have hh : c.symm (Q v) = E s :=
      d.injOn (hQg v).2 (D.hsrc ⟨s,hs⟩) he.symm
    exact (hQT v).2 (Or.inr ⟨s,⟨hs,hsi⟩,hh.symm⟩)
  have hnQ (s : ℝ) (hs : s ∈ Icc C.l C.u) : cutArc C s ≠ Q 0 ∧ cutArc C s ≠ Q 1 :=
    ⟨cutArc_avoids C ⟨hQC 0,hnQ₀⟩ s hs,cutArc_avoids C ⟨hQC 1,hnQ₁⟩ s hs⟩
  have hnR (s : ℝ) (hs : s ∈ Icc D.l D.u) : cutArc D s ≠ R 0 ∧ cutArc D s ≠ R 1 :=
    ⟨cutArc_avoids D ⟨hRD 0,hnR₀⟩ s hs,cutArc_avoids D ⟨hRD 1,hnR₁⟩ s hs⟩
  have HI := hI Q Q.continuous hQC hnQ₀ hnQ₁
  have HK := hK R hRc hRD hnR₀ hnR₁
  rw [Q.source,Q.target,arcDefect_trim hla hab hbu (cutArc_cont C) Q.continuous hnQ htQ,
    arcDefect_reparam hab ((cutArc_cont C).mono (Icc_subset_Icc hla.le hbu.le))
      (fun s hs => hnQ s (Icc_subset_Icc hla.le hbu.le hs))] at HI
  rw [hR₀,hR₁,arcDefect_trim hla' hab' hbu' (cutArc_cont D) hRc hnR htR,
    arcDefect_reparam hab' ((cutArc_cont D).mono (Icc_subset_Icc hla'.le hbu'.le))
      (fun s hs => hnR s (Icc_subset_Icc hla'.le hbu'.le hs))] at HK
  let i := (iccHomeoI a b hab).symm
  let i' := (iccHomeoI (a+k) (b+k) hab').symm
  let P : unitInterval → ℂ := fun v => cutArc C (i v)
  have hP : Continuous P :=
    (continuousOn_iff_continuous_restrict.mp
      ((cutArc_cont C).mono (Icc_subset_Icc hla.le hbu.le))).comp i.continuous
  have hP₀ : P 0 = cutArc C a := by simp [P,i,iccHomeoI_symm_apply_coe]
  have hP₁ : P 1 = cutArc C b := by simp [P,i,iccHomeoI_symm_apply_coe]
  have hPN (v : unitInterval) : P v ∈ B := (hsmall (i v) (i v).2).2.2.2.2
  have hQB (v : unitInterval) : Q v ∈ B := by
    have H := (hQT v).1.2.2
    change c (c.symm (Q v)) ∈ B at H
    simpa only [c.right_inv (hUt (hQ v))] using H
  have hPQ (v : unitInterval) : cutArc D (i' v) = g (P v) := by
    have hi : (i' v : ℝ) = (i v : ℝ) + k := by
      simp only [i,i',iccHomeoI_symm_apply_coe]
      ring
    have hs : E (i v) ∈ c.source := (hsmall _ (i v).2).2.2.2.1
    change d (E (i' v)) = d (c.symm (c (E (i v))))
    rw [c.left_inv hs,hi]
    exact congrArg (fun z : J => d z) (hperiod (i v))
  have hPg (s : unitInterval) : P s ∈ c.target ∩ c.symm ⁻¹' d.source := by
    have H := (hsmall _ (i s).2).2.2
    have hsrc := H.2.1
    exact ⟨c.mapsTo hsrc,by
      change c.symm (c (E (i s))) ∈ d.source
      rw [c.left_inv hsrc]
      exact cut_source D H.1.2⟩
  have h₀ (s : unitInterval) : P 0 ≠ Q s := by
    rw [hP₀]
    exact htQ a ⟨hla.le,(hab.trans hbu).le⟩ (fun h => (lt_irrefl a) h.1) s
  have h₁ (s : unitInterval) : P 1 ≠ Q s := by
    rw [hP₁]
    exact htQ b ⟨(hla.trans hab).le,hbu.le⟩ (fun h => (lt_irrefl b) h.2) s
  have h₂ (s : unitInterval) : P s ≠ Q 0 :=
    (hnQ _ (Icc_subset_Icc hla.le hbu.le (i s).2)).1
  have h₃ (s : unitInterval) : P s ≠ Q 1 :=
    (hnQ _ (Icc_subset_Icc hla.le hbu.le (i s).2)).2
  rw [HI,HK]
  change logRectangle (fun t s => P t - Q s) 0 1 0 1 =
    logRectangle (fun t s => cutArc D (i' t) - R s) 0 1 0 1
  simp only [hPQ]
  symm
  exact logRectangle_holomorphic_change_edges hv hP Q.continuous hPN hQB hslit
    (hg.comp_continuous hP hPg) hRc h₀ h₁ h₂ h₃
end

section
variable {X : Type*} [TopologicalSpace X] [T2Space X]
  {J : Set X}

private def SideSplit (W : Set X) (I : X → ℝ) (L R : Set X) : Prop :=
  IsOpen L ∧ IsOpen R ∧ Disjoint L R ∧ L ∪ R = W \ J ∧
  W ∩ J ⊆ closure L ∩ closure R ∧
  (Set.Subsingleton (I '' L) ∧ Set.Subsingleton (I '' R)) ∧
  (∀ x ∈ L, ∀ y ∈ R, I x < I y)

private theorem split_compare {W V U : Set X} {I K : X → ℝ} {L R A B : Set X} {q : X}
    (hU : IsOpen U) (hq : q ∈ U) (hqJ : q ∈ J) (hUV : U ⊆ W ∩ V)
    (h : ∀ x ∈ U \ J, ∀ y ∈ U \ J, I y - I x = K y - K x)
    (hS : SideSplit (J := J) W I L R)
    (hT : SideSplit (J := J) V K A B) :
    Disjoint U (L ∩ B) ∧ Disjoint U (R ∩ A) := by
  obtain ⟨_,_,hlr,hW,hw,hIC,hi⟩ := hS
  obtain ⟨_,_,hab,hV,hv,hKC,hk⟩ := hT
  have hL : L ⊆ W \ J := hW ▸ subset_union_left
  have hR : R ⊆ W \ J := hW ▸ subset_union_right
  have hA : A ⊆ V \ J := hV ▸ subset_union_left
  have hB : B ⊆ V \ J := hV ▸ subset_union_right
  constructor
  · rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,hyR⟩ := mem_closure_iff_nhds.mp (hw ⟨(hUV hq).1,hqJ⟩).2 U (hU.mem_nhds hq)
    have H := h x ⟨hx,(hL hx'.1).2⟩ y ⟨hy,(hR hyR).2⟩
    have hya : y ∈ A ∪ B := hV.symm ▸ (show y ∈ V \ J from ⟨(hUV hy).2,(hR hyR).2⟩)
    have H₁ := hi x hx'.1 y hyR
    rcases hya with hyA | hyB
    · have H₂ := hk y hyA x hx'.2
      linarith
    · have H₂ := hKC.2 (mem_image_of_mem K hyB) (mem_image_of_mem K hx'.2)
      linarith
  · rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,hyL⟩ := mem_closure_iff_nhds.mp (hw ⟨(hUV hq).1,hqJ⟩).1 U (hU.mem_nhds hq)
    have H := h y ⟨hy,(hL hyL).2⟩ x ⟨hx,(hR hx'.1).2⟩
    have hyb : y ∈ A ∪ B := hV.symm ▸ (show y ∈ V \ J from ⟨(hUV hy).2,(hL hyL).2⟩)
    have H₁ := hi y hyL x hx'.1
    rcases hyb with hyA | hyB
    · have H₂ := hKC.1 (mem_image_of_mem K hyA) (mem_image_of_mem K hx'.2)
      linarith
    · have H₂ := hk x hx'.2 y hyB
      linarith

private theorem split_not_const {W U : Set X} {I : X → ℝ} {L R : Set X} {q : X}
    (hU : IsOpen U) (hq : q ∈ U) (hqJ : q ∈ J) (hUW : U ⊆ W)
    (hS : SideSplit (J := J) W I L R) :
    ¬ Set.Subsingleton (I '' (U \ J)) := by
  obtain ⟨_,_,_,hW,hw,_,hi⟩ := hS
  obtain ⟨x,hx,hxL⟩ := mem_closure_iff_nhds.mp (hw ⟨hUW hq,hqJ⟩).1 U (hU.mem_nhds hq)
  obtain ⟨y,hy,hyR⟩ := mem_closure_iff_nhds.mp (hw ⟨hUW hq,hqJ⟩).2 U (hU.mem_nhds hq)
  have hL : L ⊆ W \ J := hW ▸ subset_union_left
  have hR : R ⊆ W \ J := hW ▸ subset_union_right
  exact fun h => (hi x hxL y hyR).ne (h
    (mem_image_of_mem I (show x ∈ U \ J from ⟨hx,(hL hxL).2⟩))
    (mem_image_of_mem I (show y ∈ U \ J from ⟨hy,(hR hyR).2⟩)))

private theorem glue_side_splits [CompactSpace X] (hJ : IsClosed J)
    {W L R : J → Set X} {I : J → X → ℝ}
    (hW : ∀ p : J, IsOpen (W p) ∧ (p : X) ∈ W p)
    (hS : ∀ p : J, SideSplit (J := J) (W p) (I p) (L p) (R p))
    (hcompat : ∀ p s : J, ∀ q ∈ J ∩ (W p ∩ W s),
      ∃ U, IsOpen U ∧ q ∈ U ∧ Disjoint U (L p ∩ R s)) :
    ∃ A B : Set X, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
      Disjoint (A ∪ B) J ∧ J ⊆ closure A ∩ closure B ∧ IsOpen (A ∪ B ∪ J) := by
  classical
  have hshrink (p : J) : ∃ V, IsOpen V ∧ (p : X) ∈ V ∧ closure V ⊆ W p := by
    obtain ⟨V,hpV,hcV⟩ := (hasBasis_opens_closure (p : X)).mem_iff.mp
      ((hW p).1.mem_nhds (hW p).2)
    exact ⟨V,hpV.2,hpV.1,hcV⟩
  choose V hVo hpV hcV using hshrink
  have hcV' (p : J) : V p ⊆ W p := subset_closure.trans (hcV p)
  obtain ⟨t,ht⟩ := hJ.isCompact.elim_finite_subcover V hVo
    (fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,hpV ⟨q,hq⟩⟩)
  let A₀ := ⋃ (p : ↥t), V p ∩ L p
  let B₀ := ⋃ (p : ↥t), V p ∩ R p
  let F := ⋃ (p : ↥t) (s : ↥t), closure ((V p ∩ L p) ∩ (V s ∩ R s))
  have hF : IsClosed F := isClosed_iUnion_of_finite (fun p => isClosed_iUnion_of_finite
    (fun s => isClosed_closure))
  have hJF {q : X} (hq : q ∈ J) : q ∉ F := by
    intro hqF
    obtain ⟨p,hqF⟩ := mem_iUnion.mp hqF
    obtain ⟨s,hs⟩ := mem_iUnion.mp hqF
    have hpcl := closure_mono (s := (V p ∩ L p) ∩ (V s ∩ R s))
      (t := V p) (fun _ h => h.1.1) hs
    have hscl := closure_mono (s := (V p ∩ L p) ∩ (V s ∩ R s))
      (t := V s) (fun _ h => h.2.1) hs
    obtain ⟨U,hU,hqU,hdis⟩ := hcompat p s q ⟨hq,hcV p hpcl,hcV s hscl⟩
    obtain ⟨x,hx,hx'⟩ := mem_closure_iff_nhds.mp hs U (hU.mem_nhds hqU)
    exact Set.disjoint_left.mp hdis hx ⟨hx'.1.2,hx'.2.2⟩
  let A := A₀ \ F
  let B := B₀ \ F
  have hAo : IsOpen A := (isOpen_iUnion (fun p : ↥t => (hVo p).inter (hS p).1)).sdiff hF
  have hBo : IsOpen B := (isOpen_iUnion (fun p : ↥t => (hVo p).inter (hS p).2.1)).sdiff hF
  have hLR (p : J) : L p ∪ R p = W p \ J := (hS p).2.2.2.1
  have hnotJ {q : X} (hq : q ∈ A₀ ∪ B₀) : q ∉ J := by
    rcases hq with hq | hq
    · obtain ⟨p,hp⟩ := mem_iUnion.mp hq
      exact (show q ∈ W p \ J from hLR p ▸ (show q ∈ L p ∪ R p from Or.inl hp.2)).2
    · obtain ⟨p,hp⟩ := mem_iUnion.mp hq
      exact (show q ∈ W p \ J from hLR p ▸ (show q ∈ L p ∪ R p from Or.inr hp.2)).2
  have he : A ∪ B ∪ J = (⋃ p : ↥t, V p) \ F := by
    ext q
    constructor
    · rintro ((ha | hb) | hq)
      · obtain ⟨p,hp⟩ := mem_iUnion.mp ha.1
        exact ⟨mem_iUnion.mpr ⟨p,hp.1⟩,ha.2⟩
      · obtain ⟨p,hp⟩ := mem_iUnion.mp hb.1
        exact ⟨mem_iUnion.mpr ⟨p,hp.1⟩,hb.2⟩
      · obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hq)
        obtain ⟨hp',hp⟩ := mem_iUnion.mp hp
        exact ⟨mem_iUnion.mpr ⟨⟨p,hp'⟩,hp⟩,hJF hq⟩
    · intro hq
      by_cases hqj : q ∈ J
      · exact Or.inr hqj
      · obtain ⟨p,hp⟩ := mem_iUnion.mp hq.1
        have hs : q ∈ L p ∪ R p := (hLR p).symm ▸ (show q ∈ W p \ J from ⟨hcV' p hp,hqj⟩)
        exact Or.inl (hs.elim
          (fun h => Or.inl (show q ∈ A from ⟨mem_iUnion.mpr ⟨p,hp,h⟩,hq.2⟩))
          (fun h => Or.inr (show q ∈ B from ⟨mem_iUnion.mpr ⟨p,hp,h⟩,hq.2⟩)))
  refine ⟨A,B,hAo,hBo,?_,?_,?_,he.symm ▸ (isOpen_iUnion (fun p : ↥t => hVo p)).sdiff hF⟩
  · rw [Set.disjoint_left]
    intro q hqA hqB
    obtain ⟨p,hp⟩ := mem_iUnion.mp hqA.1
    obtain ⟨s,hs⟩ := mem_iUnion.mp hqB.1
    exact hqA.2 (mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨s,subset_closure ⟨hp,hs⟩⟩⟩)
  · exact Set.disjoint_left.mpr fun q hq hj => hnotJ (hq.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) hj
  · intro q hq
    obtain ⟨p,hp⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hm,hp⟩ := mem_iUnion.mp hp
    let s : ↥t := ⟨p,hm⟩
    have H := (hS p).2.2.2.2.1 (show q ∈ W p ∩ J from ⟨hcV' p hp,hq⟩)
    have hn : V p \ F ∈ 𝓝 q := ((hVo p).sdiff hF).mem_nhds ⟨hp,hJF hq⟩
    constructor <;> apply mem_closure_iff_nhds.mpr <;> intro U hU
    · obtain ⟨w,hw,hl⟩ := mem_closure_iff_nhds.mp H.1 _ (inter_mem hU hn)
      exact ⟨w,hw.1,mem_iUnion.mpr ⟨s,hw.2.1,hl⟩,hw.2.2⟩
    · obtain ⟨w,hw,hr⟩ := mem_closure_iff_nhds.mp H.2 _ (inter_mem hU hn)
      exact ⟨w,hw.1,mem_iUnion.mpr ⟨s,hw.2.1,hr⟩,hw.2.2⟩
end

section
variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  {J : Set X} {j : J ≃ₜ UnitCircle} {p : X}

private theorem cut_side_data (C : SurfaceCut j p) {I : ℂ → ℝ}
    (hI : ∀ Q : unitInterval → ℂ, Continuous Q → (∀ s, Q s ∈ C.N) →
      Q 0 ∉ C.A → Q 1 ∉ C.A → I (Q 1) - I (Q 0) = arcDefect (cutArc C) Q (cutArc_lt C).le) :
    IsPreconnected (cCut C \ J) ∧ Set.Subsingleton ((I ∘ chartAt ℂ p) '' (cCut C \ J)) ∨
    ∃ L R, SideSplit (J := J) (cCut C) (I ∘ chartAt ℂ p) L R := by
  let c := chartAt ℂ p
  have himage {S : Set ℂ} (hS : S ⊆ C.N) :
      c.symm '' (S \ C.A) = (c.symm '' S) \ J := by
    ext x
    constructor
    · rintro ⟨z,⟨hz,hza⟩,rfl⟩
      exact ⟨⟨z,hz,rfl⟩,fun h => hza ((cut_trace C (hS hz)).mp h)⟩
    · rintro ⟨⟨z,hz,rfl⟩,hx⟩
      exact ⟨z,⟨hz,fun ha => hx ((cut_trace C (hS hz)).mpr ha)⟩,rfl⟩
  have hconst {S : Set ℂ} (hS : S ⊆ C.N) (h : Set.Subsingleton (I '' S)) :
      Set.Subsingleton ((I ∘ c) '' (c.symm '' S)) := by
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simpa only [Function.comp_apply,c.right_inv (cut_target C (hS hx)),
      c.right_inv (cut_target C (hS hy))] using h (mem_image_of_mem I hx) (mem_image_of_mem I hy)
  rcases cut_index_sides C hI with ⟨h,hc⟩ | ⟨L,R,hL,hR,_,_,hdis,he,hf,hh,hl⟩
  · left
    change IsPreconnected ((c.symm '' C.N) \ J) ∧
      Set.Subsingleton ((I ∘ c) '' ((c.symm '' C.N) \ J))
    rw [← himage Subset.rfl]
    exact ⟨h.image _ (c.symm.continuousOn.mono (diff_subset.trans (cut_target C))),hconst diff_subset hc⟩
  · right
    have hLN : L ⊆ C.N := (he ▸ subset_union_left).trans diff_subset
    have hRN : R ⊆ C.N := (he ▸ subset_union_right).trans diff_subset
    refine ⟨c.symm '' L,c.symm '' R,
      c.isOpen_image_symm_of_subset_target hL (hLN.trans (cut_target C)),
      c.isOpen_image_symm_of_subset_target hR (hRN.trans (cut_target C)),?_,?_,?_,
      ⟨hconst hLN hh.1,hconst hRN hh.2⟩,?_⟩
    · rw [Set.disjoint_left]
      rintro x ⟨z,hz,rfl⟩ ⟨w,hw,heq⟩
      exact Set.disjoint_left.mp hdis hz
        (c.symm.injOn (cut_target C (hRN hw)) (cut_target C (hLN hz)) heq ▸ hw)
    · change c.symm '' L ∪ c.symm '' R = (c.symm '' C.N) \ J
      rw [← image_union,he,himage Subset.rfl]
    · rintro _ ⟨⟨z,hz,rfl⟩,hj⟩
      obtain ⟨h₁,h₂⟩ := hf ⟨hz,(cut_trace C hz).mp hj⟩
      have hc := c.symm.continuousOn.continuousAt (c.open_target.mem_nhds (cut_target C hz))
      exact ⟨hc.continuousWithinAt.mem_closure_image h₁,hc.continuousWithinAt.mem_closure_image h₂⟩
    · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
      change I (c (c.symm z)) < I (c (c.symm w))
      rw [c.right_inv (cut_target C (hLN hz)),c.right_inv (cut_target C (hRN hw))]
      exact hl z hz w hw

private theorem disk_dense_no_sides [CompactSpace X]
    (f : OpenPartialHomeomorph X ℂ) (ht : f.target = UnitDisk)
    (hd : closure f.source = univ) (hJ : frontier f.source = J) (hJn : J.Nonempty)
    {A B : Set X} (hAo : IsOpen A) (hBo : IsOpen B) (hAB : Disjoint A B)
    (hdis : Disjoint (A ∪ B) J) (hclos : J ⊆ closure A ∩ closure B)
    (hopen : IsOpen (A ∪ B ∪ J)) : False := by
  have hG : f.source = Jᶜ := by
    rw [← hJ,frontier,f.open_source.interior_eq,hd]
    ext x
    simp
  obtain ⟨r,hr,htrap⟩ := tails_in_frontier_nhd f ht hopen (hJ.symm ▸ subset_union_right)
  let D := {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1}
  let T := f.symm '' D
  have hDt : D ⊆ f.target := by
    rw [ht]
    exact fun z hz => by simpa [Metric.mem_ball,dist_zero_right] using hz.2
  have hpT : IsPreconnected T :=
    (disk_tail_preconnected hr.1).image _ (f.symm.continuousOn.mono hDt)
  have hTab : T ⊆ A ∪ B := by
    rintro _ ⟨z,hz,rfl⟩
    have hs := f.symm.mapsTo (hDt hz)
    exact (htrap _ hs (by simpa only [f.right_inv (hDt hz)] using hz.1)).resolve_right
      (fun hj => (show f.symm z ∈ Jᶜ from hG ▸ hs) hj)
  let K := f.symm '' closedBall (0 : ℂ) r
  have hKt : closedBall (0 : ℂ) r ⊆ f.target := by rw [ht]; exact closedBall_subset_ball hr.2
  have hcK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    (f.symm.continuousOn.mono hKt)).isClosed
  have hKs : K ⊆ f.source := image_subset_iff.mpr (fun _ hz => f.symm.mapsTo (hKt hz))
  have hSTK : f.source ⊆ T ∪ K := by
    intro x hx
    by_cases hn : r < ‖f x‖
    · have hxd : f x ∈ UnitDisk := ht ▸ f.mapsTo hx
      exact Or.inl ⟨f x,⟨hn,by simpa [Metric.mem_ball,dist_zero_right] using hxd⟩,f.left_inv hx⟩
    · exact Or.inr ⟨f x,by simpa [Metric.mem_closedBall,dist_zero_right] using (le_of_not_gt hn),f.left_inv hx⟩
  obtain ⟨x,hx⟩ := hJn
  have hxK : x ∉ K := fun h => (show x ∈ Jᶜ from hG ▸ hKs h) hx
  have he : T ∩ (A ∩ B) = ∅ := by rw [hAB.inter_eq,inter_empty]
  have hGAB : A ∪ B ⊆ f.source := hG.symm ▸ hdis.subset_compl_right
  rcases isPreconnected_iff_subset_of_disjoint.mp hpT A B hAo hBo hTab he with ha | hb
  · suffices B ⊆ K from hxK (closure_minimal this hcK (hclos hx).2)
    exact fun y hy => (hSTK (hGAB (Or.inr hy))).resolve_left (fun hh => Set.disjoint_left.mp hAB (ha hh) hy)
  · suffices A ⊆ K from hxK (closure_minimal this hcK (hclos hx).1)
    exact fun y hy => (hSTK (hGAB (Or.inl hy))).resolve_left (fun hh => Set.disjoint_left.mp hAB hy (hb hh))

private theorem dense_cut_basis [CompactSpace X] [IsManifold 𝓘(ℂ) ω X]
    (f : OpenPartialHomeomorph X ℂ) (ht : f.target = UnitDisk) (hd : closure f.source = univ)
    (hJ : frontier f.source = J) (j : J ≃ₜ UnitCircle) :
    ∀ p ∈ J, ∀ V ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ V ∧ IsPreconnected (f.source ∩ W) := by
  classical
  have hJc : IsClosed J := hJ ▸ isClosed_frontier
  letI : PathConnectedSpace J := (j.symm.surjective.comp Circle.exp_surjective).pathConnectedSpace
    (j.symm.continuous.comp Circle.exp.continuous)
  have hex (p : J) : ∃ C : SurfaceCut j p, cCut C ⊆ univ := exists_surfaceCut hJc j p.2 univ_mem
  choose C hC using hex
  choose I hI using fun p : J => cut_has_index (C p)
  let W (p : J) := cCut (C p)
  let F (p : J) : X → ℝ := I p ∘ chartAt ℂ (p : X)
  let S : Set J := {p | ∃ L R, SideSplit (J := J) (W p) (F p) L R}
  have hcase (p : J) : (IsPreconnected (W p \ J) ∧ Set.Subsingleton (F p '' (W p \ J))) ∨ p ∈ S :=
    cut_side_data (C p) (hI p)
  have hcomp (p s : J) {q : X} (hq : q ∈ J) (hqp : q ∈ W p) (hqs : q ∈ W s) :
      ∃ U, IsOpen U ∧ q ∈ U ∧ U ⊆ W p ∩ W s ∧
        ∀ x ∈ U \ J, ∀ y ∈ U \ J, F p y - F p x = F s y - F s x :=
    cut_indices_agree (C p) (C s) (hI p) (hI s) hqp hqs hq
  have htrans (p s : J) (h : (s : X) ∈ W p) (hp : p ∈ S) : s ∈ S := by
    rcases hcase s with ⟨_,hc⟩ | hs
    · obtain ⟨U,hU,hs,hu,he⟩ := hcomp p s s.2 h (cut_mem (C s))
      obtain ⟨L,R,hL⟩ := hp
      exfalso
      apply split_not_const hU hs s.2 (fun _ h => (hu h).1) hL
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have H := hc (mem_image_of_mem _ (show x ∈ W s \ J from ⟨(hu hx.1).2,hx.2⟩))
        (mem_image_of_mem _ (show y ∈ W s \ J from ⟨(hu hy.1).2,hy.2⟩))
      linarith [he x hx y hy]
    · exact hs
  have htrans' (p s : J) (h : (s : X) ∈ W p) (hs : s ∈ S) : p ∈ S := by
    rcases hcase p with ⟨_,hc⟩ | hp
    · obtain ⟨U,hU,hsU,hu,he⟩ := hcomp p s s.2 h (cut_mem (C s))
      obtain ⟨L,R,hL⟩ := hs
      exfalso
      apply split_not_const hU hsU s.2 (fun _ h => (hu h).2) hL
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have H := hc (mem_image_of_mem _ (show x ∈ W p \ J from ⟨(hu hx.1).1,hx.2⟩))
        (mem_image_of_mem _ (show y ∈ W p \ J from ⟨(hu hy.1).1,hy.2⟩))
      linarith [he x hx y hy]
    · exact hp
  have hcl : IsClopen S := by
    constructor
    · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      intro p hp
      exact mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((cut_open (C p)).mem_nhds (cut_mem (C p)))) (fun s hs h => hp (htrans' p s hs h))
    · rw [isOpen_iff_mem_nhds]
      intro p hp
      exact mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        ((cut_open (C p)).mem_nhds (cut_mem (C p)))) (fun s hs => htrans p s hs hp)
  have hnone : S = ∅ := by
    rcases isClopen_iff.mp hcl with h | h
    · exact h
    · have H (p : J) : ∃ L R, SideSplit (J := J) (W p) (F p) L R :=
        show p ∈ S from h.symm ▸ mem_univ p
      choose L R hs using H
      obtain ⟨A,B,ha,hb,hab,habj,hclos,hu⟩ := glue_side_splits hJc
        (fun p => ⟨cut_open (C p),cut_mem (C p)⟩) hs (fun p s q hq => by
          obtain ⟨U,ho,hqU,hU,he⟩ := hcomp p s hq.1 hq.2.1 hq.2.2
          exact ⟨U,ho,hqU,(split_compare ho hqU hq.1 hU he (hs p) (hs s)).1⟩)
      exact False.elim (disk_dense_no_sides f ht hd hJ
        ⟨j.symm 1,(j.symm 1).2⟩ ha hb hab habj hclos hu)
  intro p hp V hV
  let q : J := ⟨p,hp⟩
  have hc : Set.Subsingleton (F q '' (W q \ J)) :=
    (hcase q).elim And.right (fun h => by rw [hnone] at h; exact h.elim)
  obtain ⟨D,hDV⟩ := exists_surfaceCut hJc j hp hV
  obtain ⟨K,hK⟩ := cut_has_index D
  have hG : f.source = Jᶜ := by
    rw [← hJ,frontier,f.open_source.interior_eq,hd]
    ext x
    simp
  rcases cut_side_data D hK with ⟨h,_⟩ | ⟨A,B,h⟩
  · refine ⟨cCut D,(cut_open D).mem_nhds (cut_mem D),hDV,?_⟩
    rw [hG,inter_comm]
    exact h
  · obtain ⟨U,ho,hpU,hu,he⟩ :=
      cut_indices_agree (C q) D (hI q) hK (cut_mem (C q)) (cut_mem D) hp
    exfalso
    apply split_not_const ho hpU hp (fun _ h => (hu h).2) h
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have H := hc (mem_image_of_mem _ (show x ∈ W q \ J from ⟨(hu hx.1).1,hx.2⟩))
      (mem_image_of_mem _ (show y ∈ W q \ J from ⟨(hu hy.1).1,hy.2⟩))
    have HH : F q y - F q x = (K ∘ chartAt ℂ p) y - (K ∘ chartAt ℂ p) x := he x hx y hy
    linarith
end

end OMA.Mo350793

end

open Set Filter Complex MeasureTheory OMA.S_mo_350793
open scoped Topology ContDiff Manifold ENNReal Interval

namespace OMA.Mo350793

private theorem inverse_tendsto_of_small_sections
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (f : OpenPartialHomeomorph X ℂ) {z : ℂ} (hz : z ∉ f.target)
    (hlocal : ∀ q ∈ closure f.source, ∀ V ∈ 𝓝 q,
      ∃ W ∈ 𝓝 q, W ⊆ V ∧ IsPreconnected (f.source ∩ W))
    {p : X}
    (hsection : ∀ U ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε →
      ∃ r ∈ Ioo 0 ε, MapsTo f.symm (f.target ∩ Metric.sphere z r) U) :
    Tendsto f.symm (𝓝[f.target] z) (𝓝 p) := by
  have hsource : ∀ᶠ w in 𝓝[f.target] z, f.symm w ∈ f.source :=
    mem_of_superset self_mem_nhdsWithin f.symm.mapsTo
  apply tendsto_nhds_of_unique_mapClusterPt
  intro q hq
  by_contra hqp
  have hqc : q ∈ closure f.source :=
    isClosed_closure.mem_of_mapClusterPt hq (hsource.mono fun _ hw => subset_closure hw)
  obtain ⟨U, V, hU, hV, hUV⟩ := t2_separation_nhds (Ne.symm hqp)
  obtain ⟨W, hW, hWV, hconn⟩ := hlocal q hqc V hV
  obtain ⟨w₀, hw₀t, hw₀W⟩ : ∃ w ∈ f.target, f.symm w ∈ W :=
    ((hq.frequently hW).and_eventually self_mem_nhdsWithin).exists.imp
      fun w hw => ⟨hw.2, hw.1⟩
  have hdz : 0 < dist w₀ z := dist_pos.mpr fun h => hz (h ▸ hw₀t)
  obtain ⟨r, hr, hcut⟩ := hsection U hU _ hdz
  have hout : ∀ w ∈ f.target, f.symm w ∈ W → r < dist w z := by
    intro w hwt hwW
    by_contra! hwr
    have himg : IsPreconnected ((fun x => dist (f x) z) '' (f.source ∩ W)) :=
      hconn.image _
        (((continuous_id.dist continuous_const).comp_continuousOn f.continuousOn).mono
          inter_subset_left)
    have hin : r ∈ (fun x => dist (f x) z) '' (f.source ∩ W) :=
      himg.Icc_subset
        ⟨f.symm w, ⟨f.symm.mapsTo hwt, hwW⟩, congrArg (dist · z) (f.right_inv hwt)⟩
        ⟨f.symm w₀, ⟨f.symm.mapsTo hw₀t, hw₀W⟩, congrArg (dist · z) (f.right_inv hw₀t)⟩
        ⟨hwr, hr.2.le⟩
    obtain ⟨x, ⟨hxs, hxW⟩, hxd⟩ := hin
    have hxU : x ∈ U := by
      rw [← f.left_inv hxs]
      exact hcut ⟨f.mapsTo hxs, Metric.mem_sphere.mpr hxd⟩
    exact Set.disjoint_left.mp hUV hxU (hWV hxW)
  have hball : ∀ᶠ w in 𝓝[f.target] z, dist w z < r :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z hr.1)
  have ht : ∀ᶠ w in 𝓝[f.target] z, w ∈ f.target := self_mem_nhdsWithin
  obtain ⟨w, hwW, hwt, hwr⟩ :=
    ((hq.frequently hW).and_eventually (ht.and hball)).exists
  exact (not_lt_of_gt (hout w hwt hwW)) hwr

private theorem inverse_frontier_mapsTo
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : OpenPartialHomeomorph X ℂ) {g : ℂ → X}
    (hg : ContinuousOn g (closure f.target)) (he : EqOn g f.symm f.target) :
    MapsTo g (frontier f.target) (frontier f.source) := by
  intro z hz
  rw [frontier, f.open_source.interior_eq]
  have hgc : ContinuousWithinAt g f.target z :=
    (hg z (frontier_subset_closure hz)).mono subset_closure
  have hne : NeBot (𝓝[f.target] z) := mem_closure_iff_nhdsWithin_neBot.mp
    (frontier_subset_closure hz)
  have htarget : ∀ᶠ w in 𝓝[f.target] z, w ∈ f.target := self_mem_nhdsWithin
  refine ⟨?_, fun hzs => ?_⟩
  · apply isClosed_closure.mem_of_tendsto hgc
    exact htarget.mono fun w hw => subset_closure ((he hw).symm ▸ f.symm.mapsTo hw)
  · have hfc : ContinuousAt f (g z) := f.continuousOn.continuousAt
      (f.open_source.mem_nhds hzs)
    have ht : Tendsto (f ∘ g) (𝓝[f.target] z) (𝓝 (f (g z))) := hfc.tendsto.comp hgc
    have hid : f ∘ g =ᶠ[𝓝[f.target] z] id := htarget.mono fun w hw => by
      simp only [Function.comp_apply, id_eq, he hw, f.right_inv hw]
    have hzz := tendsto_nhds_unique (ht.congr' hid) nhdsWithin_le_nhds
    exact hz.2 (f.open_target.interior_eq.symm ▸ hzz ▸ f.mapsTo hzs)

private theorem extension_of_inverse
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : OpenPartialHomeomorph X ℂ) (ht : f.target = UnitDisk) {g : ℂ → X}
    (hg : ContinuousOn g (closure f.target))
    (he : EqOn g f.symm f.target) (hi : InjOn g (frontier f.target)) :
    ExtendsToBoundary f.source f := by
  classical
  have hcom : IsCompact (closure f.target) := by
    rw [ht, closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  have hb := inverse_frontier_mapsTo f hg he
  have hball : g '' f.target = f.source := by
    rw [he.image_eq, f.symm_image_target_eq_source]
  have hgc : MapsTo g (closure f.target) (closure f.source) := by
    intro z hz
    rw [← hball]
    exact ((hg z hz).mono subset_closure).mem_closure_image hz
  have hsur : SurjOn g (closure f.target) (closure f.source) := by
    change closure f.source ⊆ g '' closure f.target
    apply closure_minimal _ (hcom.image_of_continuousOn hg).isClosed
    rw [← hball]
    exact image_mono subset_closure
  have hnot (z : ℂ) (hz : z ∈ frontier f.target) : g z ∉ f.source := by
    have h := hb hz
    rw [frontier, f.open_source.interior_eq, mem_diff] at h
    exact h.2
  have hfront_or_in {z : ℂ} (hz : z ∈ closure f.target) :
      z ∈ frontier f.target ∨ z ∈ f.target := by
    rw [frontier, f.open_target.interior_eq]
    exact or_iff_not_imp_right.mpr (fun h => ⟨hz, h⟩)
  have hgi : InjOn g (closure f.target) := by
    intro z hz w hw hzw
    rcases hfront_or_in hz with hz | hz <;> rcases hfront_or_in hw with hw | hw
    · exact hi hz hw hzw
    · exact False.elim (hnot z hz (hzw ▸ ((he hw).symm ▸ f.symm.mapsTo hw)))
    · exact False.elim (hnot w hw (hzw ▸ ((he hz).symm ▸ f.symm.mapsTo hz)))
    · exact f.symm.injOn hz hw ((he hz).symm.trans (hzw.trans (he hw)))
  have hbs : SurjOn g (frontier f.target) (frontier f.source) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hsur (frontier_subset_closure hx)
    refine ⟨z, (hfront_or_in hz).resolve_right (fun hzt => hx.2 ?_), rfl⟩
    rw [f.open_source.interior_eq, he hzt]
    exact f.symm.mapsTo hzt
  let eFun : closure f.target → closure f.source :=
    fun z => ⟨g z, hgc z.2⟩
  have heFun : Function.Bijective eFun := by
    constructor
    · intro z w h
      exact Subtype.ext (hgi z.2 w.2 (congrArg Subtype.val h))
    · intro x
      obtain ⟨z, hz, hzx⟩ := hsur x.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  letI : CompactSpace (closure f.target) := isCompact_iff_compactSpace.mp hcom
  let e : closure f.target ≃ₜ closure f.source :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective eFun heFun)
      (hg.restrict.subtype_mk _)
  let bFun : frontier f.target → frontier f.source := fun z => ⟨g z, hb z.2⟩
  have hbFun : Function.Bijective bFun := by
    constructor
    · intro z w h
      exact Subtype.ext (hi z.2 w.2 (congrArg Subtype.val h))
    · intro x
      obtain ⟨z, hz, hzx⟩ := hbs x.2
      exact ⟨⟨z, hz⟩, Subtype.ext hzx⟩
  letI : CompactSpace (frontier f.target) := isCompact_iff_compactSpace.mp
    (hcom.of_isClosed_subset isClosed_frontier frontier_subset_closure)
  let b : frontier f.target ≃ₜ frontier f.source :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective bFun hbFun)
      ((hg.mono frontier_subset_closure).restrict.subtype_mk _)
  have hcircle : frontier f.target = UnitCircle := by
    rw [ht, frontier_ball _ one_ne_zero]
  refine ⟨⟨fun x => e.symm x, continuous_subtype_val.comp e.symm.continuous⟩,
    b.symm.trans (Homeomorph.setCongr hcircle), ?_, ?_⟩
  · intro x
    let z : closure f.target := ⟨f x, subset_closure (f.mapsTo x.2)⟩
    have hx : e z = Set.inclusion subset_closure x := by
      apply Subtype.ext
      change g (f x) = x
      rw [he (f.mapsTo x.2), f.left_inv x.2]
    change ((e.symm (Set.inclusion subset_closure x) : closure f.target) : ℂ) = f x
    rw [← hx, e.symm_apply_apply]
  · intro x
    change ((e.symm (Set.inclusion frontier_subset_closure x) : closure f.target) : ℂ) =
      (b.symm x : ℂ)
    have hx : e (Set.inclusion frontier_subset_closure (b.symm x)) =
        Set.inclusion frontier_subset_closure x := by
      apply Subtype.ext
      change (b (b.symm x) : X) = x
      rw [b.apply_symm_apply]
    rw [← hx, e.symm_apply_apply]

private theorem preconnected_inverse_fiber
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : OpenPartialHomeomorph X ℂ) (hcom : IsCompact (closure f.target))
    {g : ℂ → X} (hg : ContinuousOn g (closure f.target))
    (he : EqOn g f.symm f.target) {p : X}
    (hlocal : ∀ V ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ V ∧ IsPreconnected (f.source ∩ W)) :
    IsPreconnected (closure f.target ∩ g ⁻¹' {p}) := by
  let g' : closure f.target → X := (closure f.target).domRestrict g
  have hg' : Continuous g' := hg.restrict
  letI : CompactSpace (closure f.target) := isCompact_iff_compactSpace.mp hcom
  let K := closure f.target ∩ g ⁻¹' {p}
  have hK : IsClosed K := by
    have hc := isClosed_closure.isClosedMap_subtype_val (g' ⁻¹' {p})
      (isClosed_singleton.preimage hg')
    convert hc using 1
    ext z
    constructor
    · rintro ⟨hz, hzp⟩
      exact ⟨⟨z, hz⟩, hzp, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzp, rfl⟩
      exact ⟨hz, hzp⟩
  change IsPreconnected K
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hK]
  intro A B hA hB hKAB hAB
  obtain ⟨U, V, hU, hV, hAU, hBV, hUV⟩ := normal_separation hA hB hAB
  have hKUV : K ⊆ U ∪ V := hKAB.trans (union_subset_union hAU hBV)
  have hN : ∀ᶠ y in 𝓝 p, ∀ z ∈ g' ⁻¹' {y}, (z : ℂ) ∈ U ∪ V :=
    hg'.isClosedMap.eventually_nhds_fiber p fun z hz =>
      ((hU.union hV).preimage continuous_subtype_val).mem_nhds
        (hKUV ⟨z.2, hz⟩)
  obtain ⟨N, hNn, hNV, hNc⟩ := hlocal _ hN
  let S := f '' (f.source ∩ N)
  have hS : IsPreconnected S := hNc.image f (f.continuousOn.mono inter_subset_left)
  have hSUV : S ⊆ U ∪ V := by
    rintro _ ⟨x, ⟨hx, hxN⟩, rfl⟩
    have hxt := f.mapsTo hx
    have heq : g' ⟨f x, subset_closure hxt⟩ = x := (he hxt).trans (f.left_inv hx)
    exact hNV hxN ⟨f x, subset_closure hxt⟩ heq
  have hKS : K ⊆ closure S := by
    rintro z ⟨hz, hzp⟩
    have hgc : ContinuousWithinAt g f.target z := (hg z hz).mono subset_closure
    letI : NeBot (𝓝[f.target] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
    apply mem_closure_of_tendsto (f := id) (b := 𝓝[f.target] z) (tendsto_id.mono_left nhdsWithin_le_nhds)
    change ∀ᶠ w in 𝓝[f.target] z, w ∈ S
    have hGN : ∀ᶠ w in 𝓝[f.target] z, g w ∈ N := hgc (show N ∈ 𝓝 (g z) by
      rw [show g z = p from hzp]
      exact hNn)
    filter_upwards [hGN, self_mem_nhdsWithin] with w hwN hw
    exact ⟨g w, ⟨(he hw).symm ▸ f.symm.mapsTo hw, hwN⟩, (congrArg f (he hw)).trans
      (f.right_inv hw)⟩
  have hSe : S ∩ (U ∩ V) = ∅ := by rw [hUV.inter_eq, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp hS U V hU hV hSUV hSe with hSU | hSV
  · left
    intro z hz
    have hzV : z ∉ V := closure_minimal (fun _ hw => disjoint_left.mp hUV (hSU hw))
      hV.isClosed_compl (hKS hz)
    exact (hKAB hz).resolve_right fun h => hzV (hBV h)
  · right
    intro z hz
    have hzU : z ∉ U := closure_minimal (fun _ hw => disjoint_left.mp hUV.symm (hSV hw))
      hU.isClosed_compl (hKS hz)
    exact (hKAB hz).resolve_left fun h => hzU (hAU h)

private theorem frontier_source_connected
    {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ConnectedSpace X] [CompactSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (G : Set X) (hG : IsOpen G) [SimplyConnectedSpace G]
    (hJ : Nonempty (frontier G ≃ₜ UnitCircle))
    (f : OpenPartialHomeomorph X ℂ) (hs : f.source = G) (ht : f.target = UnitDisk) :
    ∀ p ∈ frontier G, ∀ V ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ V ∧ IsPreconnected (G ∩ W) := by
  rcases dense_or_frontier_source_connected hG hJ.some with hdense | hlocal
  · have hd : closure f.source = univ := hs.symm ▸ hdense
    have hj : frontier f.source = frontier G := congrArg frontier hs
    simpa only [hs] using dense_cut_basis f ht hd hj hJ.some
  · exact hlocal

private theorem source_connected_of_frontier
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {G : Set X} (hG : IsOpen G)
    (hJ : ∀ p ∈ frontier G, ∀ V ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ V ∧ IsPreconnected (G ∩ W)) :
    ∀ p ∈ closure G, ∀ V ∈ 𝓝 p, ∃ W ∈ 𝓝 p, W ⊆ V ∧ IsPreconnected (G ∩ W) := by
  intro p hp V hV
  by_cases hpG : p ∈ G
  · letI := ChartedSpace.locallyPathConnectedSpace ℂ X
    obtain ⟨W, ⟨hW, hconn⟩, hWVG⟩ :=
      (path_connected_basis p).mem_iff.mp (inter_mem hV (hG.mem_nhds hpG))
    have hWG : W ⊆ G := hWVG.trans inter_subset_right
    exact ⟨W, hW, hWVG.trans inter_subset_left, by
      rw [inter_eq_right.mpr hWG]
      exact (IsPathConnected.isConnected (show IsPathConnected W from hconn)).isPreconnected⟩
  · exact hJ p ⟨hp, hG.interior_eq.symm ▸ hpG⟩ V hV

private theorem lintegral_complex_affine_isometry (z u : ℂ) (hu : ‖u‖ = 1)
    (e : ℂ → ℝ≥0∞) : (∫⁻ w, e (z + u * w)) = ∫⁻ w, e w := by
  let A (w : ℂ) := z + u * w
  let D : ℂ →L[ℝ] ℂ := (ContinuousLinearMap.toSpanSingleton ℂ u).restrictScalars ℝ
  have hu0 : u ≠ 0 := by intro h; simp [h] at hu
  have hd (w : ℂ) : HasFDerivWithinAt A D univ w := by
    have h : HasDerivAt A u w := by
      change HasDerivAt (fun w : ℂ => z + u * w) u w
      simpa only [id_eq, mul_one] using ((hasDerivAt_id w).const_mul u).const_add z
    exact (h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hA : Function.Bijective A := by
    constructor
    · intro x y h
      exact mul_left_cancel₀ hu0 (add_left_cancel h)
    · intro w
      refine ⟨u⁻¹ * (w - z), ?_⟩
      simp [A, ← mul_assoc, hu0]
  have hdet : ENNReal.ofReal |D.det| = 1 := by
    simp [D, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
      Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq, hu]
  have hc := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ (fun w _ => hd w) hA.1.injOn e
  rw [image_univ, hA.2.range_eq] at hc
  simp only [Measure.restrict_univ, hdet, one_mul] at hc
  exact hc.symm

private theorem area_eq_deriv_energy {s : Set ℂ} (hs : IsOpen s) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g s) (hi : InjOn g s) :
    (∫⁻ z in s, ENNReal.ofReal (‖deriv g z‖ ^ 2)) = volume (g '' s) := by
  let D (z : ℂ) : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv g z)).restrictScalars ℝ
  have hD (z : ℂ) (hz : z ∈ s) : HasFDerivWithinAt g (D z) s z :=
    (((hg.differentiableAt (hs.mem_nhds hz)).hasDerivAt.hasFDerivAt).restrictScalars ℝ).hasFDerivWithinAt
  rw [← MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image volume hs.measurableSet hD hi]
  apply setLIntegral_congr_fun hs.measurableSet
  intro z hz
  simp [D, ContinuousLinearMap.det, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]

private theorem chart_inverse_deriv_energy_finite {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (f : OpenPartialHomeomorph X ℂ)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
    (p : X) {r : ℝ} :
    (∫⁻ z in f.target ∩ f.symm ⁻¹' ((chartAt ℂ p).source ∩
        (chartAt ℂ p) ⁻¹' Metric.ball (chartAt ℂ p p) r),
      ENNReal.ofReal (‖deriv ((chartAt ℂ p) ∘ f.symm) z‖ ^ 2)) < (⊤ : ℝ≥0∞) := by
  letI : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (le_top : (1 : WithTop ℕ∞) ≤ ω)
  let e := chartAt ℂ p
  let s := f.target ∩ f.symm ⁻¹' (e.source ∩ e ⁻¹' Metric.ball (e p) r)
  have hs : IsOpen s := f.symm.isOpen_inter_preimage
    (e.isOpen_inter_preimage Metric.isOpen_ball)
  have hgs : MapsTo f.symm s e.source := fun _ hz => hz.2.1
  have hdiff : DifferentiableOn ℂ (e ∘ f.symm) s :=
    ((mdifferentiable_chart (I := 𝓘(ℂ)) p).1.comp (hf.mono inter_subset_left) hgs)
      |>.differentiableOn
  have hgi : InjOn (e ∘ f.symm) s :=
    e.injOn.comp (f.symm.injOn.mono inter_subset_left) hgs
  change (∫⁻ z in s, ENNReal.ofReal (‖deriv (e ∘ f.symm) z‖ ^ 2)) < (⊤ : ℝ≥0∞)
  rw [area_eq_deriv_energy hs hdiff hgi]
  apply lt_of_le_of_lt (measure_mono (show (e ∘ f.symm) '' s ⊆ Metric.ball (e p) r from ?_))
    (measure_ball_lt_top (μ := volume))
  rintro _ ⟨z, hz, rfl⟩
  exact hz.2.2




private noncomputable def chartEnergyDomain {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (f : OpenPartialHomeomorph X ℂ) (p : X) (r : ℝ) : Set ℂ :=
  f.target ∩ f.symm ⁻¹' ((chartAt ℂ p).source ∩
    (chartAt ℂ p) ⁻¹' Metric.ball (chartAt ℂ p p) r)

private theorem exists_finite_chart_energy {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (f : OpenPartialHomeomorph X ℂ)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
    (R : X → ℝ) (hR : ∀ p, 0 < R p) :
    ∃ P : Finset X, ∃ E : ℂ → ℝ≥0∞, Measurable E ∧ (∫⁻ w, E w) < (⊤ : ℝ≥0∞) ∧
      (∀ x : X, ∃ p ∈ P, x ∈ (chartAt ℂ p).source ∧
        chartAt ℂ p x ∈ Metric.ball (chartAt ℂ p p) (R p / 2)) ∧
      ∀ p ∈ P, ∀ w ∈ chartEnergyDomain f p (R p),
        ENNReal.ofReal (‖deriv ((chartAt ℂ p) ∘ f.symm) w‖ ^ 2) ≤ E w := by
  classical
  let V (p : X) := (chartAt ℂ p).source ∩
    (chartAt ℂ p) ⁻¹' Metric.ball (chartAt ℂ p p) (R p / 2)
  have hV (p : X) : IsOpen (V p) := (chartAt ℂ p).isOpen_inter_preimage Metric.isOpen_ball
  have hPV (p : X) : p ∈ V p :=
    ⟨mem_chart_source ℂ p, Metric.mem_ball_self (half_pos (hR p))⟩
  have hun : (univ : Set X) ⊆ ⋃ p : X, V p := fun p _ => mem_iUnion.mpr ⟨p, hPV p⟩
  obtain ⟨P, hP⟩ := isCompact_univ.elim_finite_subcover V hV hun
  let D (p : X) := chartEnergyDomain f p (R p)
  let e (p : X) := (D p).indicator (fun w =>
    ENNReal.ofReal (‖deriv ((chartAt ℂ p) ∘ f.symm) w‖ ^ 2))
  have hD (p : X) : IsOpen (D p) := f.symm.isOpen_inter_preimage
    ((chartAt ℂ p).isOpen_inter_preimage Metric.isOpen_ball)
  have he (p : X) : Measurable (e p) :=
    (((measurable_deriv _).norm.pow_const _).ennreal_ofReal).indicator (hD p).measurableSet
  have hfin (p : X) : (∫⁻ w, e p w) < (⊤ : ℝ≥0∞) := by
    unfold e
    rw [lintegral_indicator (hD p).measurableSet]
    exact chart_inverse_deriv_energy_finite f hf p
  let E (w : ℂ) := ∑ p ∈ P, e p w
  refine ⟨P, E, Finset.measurable_sum _ (fun p _ => he p), ?_, ?_, ?_⟩
  · rw [lintegral_finsetSum _ (fun p _ => he p)]
    exact ENNReal.sum_lt_top.mpr fun p _ => hfin p
  · intro x
    have hx := hP (mem_univ x)
    obtain ⟨p, hp, hxp⟩ := mem_iUnion.mp hx |>.imp (fun _ h => mem_iUnion.mp h)
    exact ⟨p, hp, hxp.1, hxp.2⟩
  · intro p hp w hw
    have hle : e p w ≤ E w := Finset.single_le_sum (f := fun q => e q w) (fun _ _ => bot_le) hp
    change (chartEnergyDomain f p (R p)).indicator
      (fun w => ENNReal.ofReal (‖deriv ((chartAt ℂ p) ∘ f.symm) w‖ ^ 2)) w ≤ E w at hle
    rwa [indicator_of_mem hw] at hle



private theorem short_radial_energy {e : ℂ → ℝ≥0∞} (he : Measurable e)
    (hfin : (∫⁻ w, e w) < ⊤) (z : ℂ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r ∈ Ioo 0 ε, ENNReal.ofReal r ^ 2 *
      (∫⁻ t in Ioo (-Real.pi) Real.pi, e (z + Complex.polarCoord.symm (r, t))) <
        ENNReal.ofReal δ := by
  let E (p : ℝ × ℝ) := e (z + Complex.polarCoord.symm p)
  have hE : Measurable E := he.comp (by
    change Measurable (fun p : ℝ × ℝ => z + Complex.polarCoord.symm p)
    simp only [Complex.polarCoord_symm_apply]
    fun_prop)
  let A := Ioo (-Real.pi) Real.pi
  let J (r : ℝ) := ∫⁻ t in A, E (r, t)
  have hf : (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 * E p) < ⊤ := by
    change (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 •
      (fun w => e (z + w)) (Complex.polarCoord.symm p)) < ⊤
    refine lt_of_eq_of_lt (Complex.lintegral_comp_polarCoord_symm (fun w => e (z + w))) ?_
    rw [lintegral_add_left_eq_self]
    exact hfin
  have hm : (∫⁻ r in Ioi 0, ENNReal.ofReal r * J r) < ⊤ := by
    rw [Complex.polarCoord_target, Measure.volume_eq_prod] at hf
    have hmeas : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * E p) :=
      measurable_fst.ennreal_ofReal.mul hE
    rw [setLIntegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * E p) hmeas.aemeasurable] at hf
    refine lt_of_eq_of_lt (setLIntegral_congr_fun measurableSet_Ioi fun r _ => ?_) hf
    change ENNReal.ofReal r * J r = ∫⁻ t in A, ENNReal.ofReal r * E (r, t)
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  by_contra! h
  have hsmall : (∫⁻ r in Ioo 0 ε, ENNReal.ofReal r * J r) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono_set Ioo_subset_Ioi_self) hm
  have hbound (r : ℝ) (hr : r ∈ Ioo 0 ε) :
      ENNReal.ofReal δ * (ENNReal.ofReal r)⁻¹ ≤ ENNReal.ofReal r * J r := by
    have hr₀ : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr.1).ne'
    have hh : (ENNReal.ofReal r)⁻¹ * ENNReal.ofReal δ ≤
        (ENNReal.ofReal r)⁻¹ * (ENNReal.ofReal r ^ 2 * J r) :=
      mul_le_mul_of_nonneg_left (h r hr) bot_le
    rw [pow_two, mul_assoc, ← mul_assoc (ENNReal.ofReal r)⁻¹,
      ENNReal.inv_mul_cancel hr₀ ENNReal.ofReal_ne_top, one_mul] at hh
    simpa [mul_comm] using hh
  have hl : (∫⁻ r in Ioo 0 ε, ENNReal.ofReal δ * (ENNReal.ofReal r)⁻¹) < ⊤ :=
    lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioo hbound) hsmall
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hl
  have hinv : (∫⁻ r in Ioo 0 ε, (ENNReal.ofReal r)⁻¹) < ⊤ :=
    lt_top_iff_ne_top.mpr fun htop => hl.ne (ENNReal.mul_eq_top.mpr
      (Or.inl ⟨(ENNReal.ofReal_pos.mpr hδ).ne', htop⟩))
  have hpow : IntegrableOn (fun r : ℝ => r ^ (-1 : ℝ)) (Ioo 0 ε) := by
    refine ⟨(by fun_prop : Measurable (fun r : ℝ => r ^ (-1 : ℝ))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    convert hinv using 1
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro r hr
    change ‖r ^ (-1 : ℝ)‖ₑ = (ENNReal.ofReal r)⁻¹
    rw [Real.rpow_neg_one, Real.enorm_of_nonneg (inv_nonneg.mpr hr.1.le), ENNReal.ofReal_inv_of_pos hr.1]
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hε).mp hpow)



private noncomputable def capParam (z : ℂ) (r t : ℝ) : ℂ :=
  z * (1 - (r : ℂ) * Complex.exp ((t : ℂ) * I))

private theorem capParam_eq_polar (z : ℂ) (r t : ℝ) :
    capParam z r t = z + (-z) * Complex.polarCoord.symm (r, t) := by
  simp only [capParam, Complex.polarCoord_symm_apply, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]
  ring

private theorem capParam_mem_disk {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    capParam z r t ∈ UnitDisk ↔ r / 2 < Real.cos t := by
  rw [mem_ball_zero_iff, capParam, norm_mul, hz, one_mul,
    ← sq_lt_sq₀ (norm_nonneg _) (by positivity : 0 ≤ (1 : ℝ)), ← Complex.normSq_eq_norm_sq]
  let a : ℂ := (r : ℂ) * exp ((t : ℂ) * I)
  have ha : ‖a‖ = r := by
    simp [a, norm_mul, abs_of_pos hr, Complex.norm_exp, Complex.mul_re]
  have har : a.re = r * Real.cos t := by simp [a, Complex.mul_re, Complex.exp_mul_I, Complex.cos_ofReal_re]
  change Complex.normSq (1 - a) < (1 : ℝ) ^ 2 ↔ r / 2 < Real.cos t
  rw [Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq a, ha]
  simp only [one_mul, Complex.conj_re, har, one_pow]
  constructor
  · intro h
    by_contra! hx
    have h' := mul_nonneg hr.le (sub_nonneg.mpr hx)
    nlinarith
  · intro h
    have h' := mul_pos hr (sub_pos.mpr h)
    nlinarith

private theorem capParam_covers {z w : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 < r)
    (hw : w ∈ UnitDisk ∩ Metric.sphere z r) :
    ∃ t ∈ Ioo (-Real.pi) Real.pi, capParam z r t = w := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  let q := 1 - z⁻¹ * w
  have hq : q = z⁻¹ * (z - w) := by
    dsimp [q]
    rw [mul_sub, inv_mul_cancel₀ hz0]
  have hqn : ‖q‖ = r := by
    rw [hq, norm_mul, norm_inv, hz, inv_one, one_mul, ← dist_eq_norm, dist_comm]
    exact hw.2
  have hw' : ‖z⁻¹ * w‖ < 1 := by
    rw [norm_mul, norm_inv, hz, inv_one, one_mul]
    exact mem_ball_zero_iff.mp hw.1
  have hqr : 0 < q.re := by
    have hle := Complex.re_le_norm (z⁻¹ * w)
    simp only [q, Complex.sub_re, Complex.one_re]
    linarith
  refine ⟨arg q, ⟨neg_pi_lt_arg q, arg_lt_pi_iff.mpr (Or.inl hqr.le)⟩, ?_⟩
  rw [capParam, ← hqn, norm_mul_exp_arg_mul_I]
  dsimp [q]
  rw [sub_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hz0, one_mul]

private theorem capParam_mem_segment {z : ℂ} (hz : ‖z‖ = 1) {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Ioo (-Real.pi) Real.pi) (hwt : capParam z r t ∈ UnitDisk) :
    MapsTo (capParam z r) [[0, t]] UnitDisk := by
  intro s hs
  have habs : |s| ≤ |t| := by
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h] at hs
      rw [abs_of_nonneg hs.1, abs_of_nonneg h]
      exact hs.2
    · rw [uIcc_comm, uIcc_of_le h] at hs
      rw [abs_of_nonpos hs.2, abs_of_nonpos h]
      exact neg_le_neg hs.1
  have htp : |t| < Real.pi := abs_lt.mpr ht
  have hcos := Real.antitoneOn_cos ⟨abs_nonneg s, (habs.trans htp.le)⟩ ⟨abs_nonneg t, htp.le⟩ habs
  rw [Real.cos_abs, Real.cos_abs] at hcos
  exact (capParam_mem_disk hz hr s).mpr (((capParam_mem_disk hz hr t).mp hwt).trans_le hcos)

private theorem capParam_speed {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ∃ d : ℂ, HasDerivAt (capParam z r) d t ∧ ‖d‖ = r := by
  have hder := (Complex.hasDerivAt_exp ((t : ℂ) * I)).comp (t : ℂ)
    ((hasDerivAt_id (t : ℂ)).mul_const I)
  have hsub := (hder.const_mul (r : ℂ)).const_sub 1
  refine ⟨_, (hsub.const_mul z).comp_ofReal, ?_⟩
  simp [norm_mul, hz, abs_of_nonneg hr, Complex.norm_exp, Complex.mul_re]



private theorem dist_le_sqrt_deriv_energy {F : ℝ → ℂ} {a b : ℝ}
    (hd : ∀ t ∈ [[a, b]], DifferentiableAt ℝ F t)
    (hc : ContinuousOn (deriv F) [[a, b]]) :
    ENNReal.ofReal (dist (F b) (F a)) ≤
      (∫⁻ t in [[a, b]], ENNReal.ofReal (‖deriv F t‖ ^ 2)) ^ (1 / 2 : ℝ) *
        (volume [[a, b]]) ^ (1 / 2 : ℝ) := by
  wlog hab : a ≤ b generalizing a b
  · rw [dist_comm, uIcc_comm]
    exact this (by simpa [uIcc_comm b a] using hd) (by simpa [uIcc_comm b a] using hc)
      (le_of_not_ge hab)
  rw [dist_eq_norm, ← intervalIntegral.integral_deriv_eq_sub hd hc.intervalIntegrable,
    intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc, ← uIcc_of_le hab]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal
    (hc.norm.integrableOn_compact isCompact_uIcc) (Eventually.of_forall fun _ => norm_nonneg _)]
  let D (t : ℝ) := ENNReal.ofReal ‖deriv F t‖
  let μ : Measure ℝ := volume.restrict [[a, b]]
  have hD : AEMeasurable D μ := ((measurable_deriv _).norm.ennreal_ofReal).aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hD (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, Pi.one_apply, mul_one, ENNReal.one_rpow, lintegral_const,
    one_mul, μ, Measure.restrict_apply_univ, ENNReal.rpow_two] at h
  simpa only [D, ← ENNReal.ofReal_pow (norm_nonneg _) _, one_pow, one_mul] using h


private theorem cap_chart_distance {z : ℂ} (hz : ‖z‖ = 1) {r t : ℝ} (hr : 0 < r)
    (ht : t ∈ Ioo (-Real.pi) Real.pi)
    {D : Set ℂ} (hD : IsOpen D) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g D)
    (hseg : MapsTo (capParam z r) [[0, t]] D)
    {E : ℂ → ℝ≥0∞}
    (hE : ∀ w ∈ D, ENNReal.ofReal (‖deriv g w‖ ^ 2) ≤ E w) :
    ENNReal.ofReal (dist (g (capParam z r t)) (g (capParam z r 0))) ≤
      ((ENNReal.ofReal r ^ 2 *
        (∫⁻ s in Ioo (-Real.pi) Real.pi, E (capParam z r s))) * ENNReal.ofReal Real.pi)
      ^ (1 / 2 : ℝ) := by
  let c := capParam z r
  have hcd : ∀ s : ℝ, HasDerivAt c (deriv c s) s := by
    intro s
    obtain ⟨d, hd, _⟩ := capParam_speed hz hr.le s
    rwa [hd.deriv]
  have hcn : ∀ s : ℝ, ‖deriv c s‖ = r := by
    intro s
    obtain ⟨d, hd, hn⟩ := capParam_speed hz hr.le s
    rwa [hd.deriv]
  have hc : ContDiff ℝ 1 c := by
    let k : ℂ := r
    have hF : ContDiff ℂ 1 (fun w : ℂ => z * (1 - k * Complex.exp (w * I))) := by fun_prop
    exact (hF.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  have hcc : Continuous (deriv c) := hc.continuous_deriv le_rfl
  have hgd : ∀ s ∈ [[0, t]], HasDerivAt (g ∘ c) (deriv c s * deriv g (c s)) s :=
    fun s hs => ((hg.differentiableAt (hD.mem_nhds (hseg hs))).hasDerivAt.scomp s (hcd s))
  have hgc : ContinuousOn (deriv g) D :=
    ContDiffOn.continuousOn_deriv_of_isOpen
      ((hg.analyticOnNhd hD).contDiffOn_of_completeSpace (n := 1)) hD le_rfl
  have hcont : ContinuousOn (deriv (g ∘ c)) [[0, t]] := by
    refine (hcc.continuousOn.mul (hgc.comp hc.continuous.continuousOn hseg)).congr ?_
    exact fun s hs => (hgd s hs).deriv
  have hlen := dist_le_sqrt_deriv_energy (fun s hs => (hgd s hs).differentiableAt) hcont
  refine hlen.trans ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ (1 / 2 : ℝ))]
  apply ENNReal.rpow_le_rpow _ (by positivity)
  have h0 : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi :=
    ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩
  have hsub : [[(0 : ℝ), t]] ⊆ Ioo (-Real.pi) Real.pi :=
    ordConnected_Ioo.uIcc_subset h0 ht
  have hcv : volume [[(0 : ℝ), t]] ≤ ENNReal.ofReal Real.pi := by
    rcases le_total 0 t with h | h
    · rw [uIcc_of_le h, Real.volume_Icc, sub_zero]
      exact ENNReal.ofReal_le_ofReal ht.2.le
    · rw [uIcc_of_ge h, Real.volume_Icc, zero_sub]
      exact ENNReal.ofReal_le_ofReal (by linarith [ht.1])
  apply mul_le_mul' _ hcv
  refine (setLIntegral_mono' measurableSet_uIcc (g := fun s =>
    ENNReal.ofReal r ^ 2 * E (c s)) (fun s hs => ?_)).trans ?_
  · rw [(hgd s hs).deriv, norm_mul, hcn s, mul_pow,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr.le]
    exact mul_le_mul' le_rfl (hE (c s) (hseg hs))
  · rw [lintegral_const_mul' _ _ (by finiteness)]
    exact mul_le_mul' le_rfl (lintegral_mono_set hsub)

private theorem short_cap_energy {E : ℂ → ℝ≥0∞} (hE : Measurable E)
    (hfin : (∫⁻ w, E w) < ⊤) {z : ℂ} (hz : ‖z‖ = 1)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ r ∈ Ioo 0 ε, ENNReal.ofReal r ^ 2 *
      (∫⁻ t in Ioo (-Real.pi) Real.pi, E (capParam z r t)) < ENNReal.ofReal δ := by
  let e (w : ℂ) := E (z + (-z) * w)
  have he : Measurable e := hE.comp (by fun_prop)
  have hef : (∫⁻ w, e w) < ⊤ := by
    unfold e
    rw [lintegral_complex_affine_isometry _ _ (by simpa only [norm_neg] using hz)]
    exact hfin
  simpa only [e, zero_add, capParam_eq_polar] using short_radial_energy he hef 0 hε hδ


private theorem first_exit {X : Type*} [TopologicalSpace X] {q : ℝ → X}
    {a b : ℝ} (hc : ContinuousOn q [[a, b]]) {U : Set X} (hU : IsOpen U)
    (ha : q a ∈ U) (hb : q b ∉ U) :
    ∃ s ∈ [[a, b]], q s ∉ U ∧ MapsTo q [[a, s]] (closure U) := by
  let B := [[a, b]] ∩ q ⁻¹' Uᶜ
  have hB : IsCompact B := isCompact_uIcc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed (by unfold uIcc; exact isClosed_Icc) hU.isClosed_compl) inter_subset_left
  have hbB : b ∈ B := ⟨right_mem_uIcc, hb⟩
  rcases le_total a b with hab | hba
  · obtain ⟨s, hs, hmin⟩ := hB.exists_isMinOn ⟨b, hbB⟩ continuous_id.continuousOn
    refine ⟨s, hs.1, hs.2, ?_⟩
    have hsab : s ∈ Icc a b := uIcc_of_le hab ▸ hs.1
    have has : a < s := lt_of_le_of_ne hsab.1 (fun h => hs.2 (h ▸ ha))
    have heq : closure (Ico a s) = [[a, s]] := by rw [closure_Ico has.ne, uIcc_of_le has.le]
    rw [← heq]
    apply MapsTo.closure_of_continuousOn _ (hc.mono (heq ▸ uIcc_subset_uIcc_left hs.1))
    intro t ht
    by_contra hn
    have htB : t ∈ B := ⟨uIcc_of_le hab ▸ ⟨ht.1, ht.2.le.trans hsab.2⟩, hn⟩
    exact ht.2.not_ge (hmin htB)
  · obtain ⟨s, hs, hmax⟩ := hB.exists_isMaxOn ⟨b, hbB⟩ continuous_id.continuousOn
    refine ⟨s, hs.1, hs.2, ?_⟩
    have hsba : s ∈ Icc b a := uIcc_of_ge hba ▸ hs.1
    have hsa : s < a := lt_of_le_of_ne hsba.2 (fun h => hs.2 (h.symm ▸ ha))
    have heq : closure (Ioc s a) = [[a, s]] := by rw [closure_Ioc hsa.ne, uIcc_of_ge hsa.le]
    rw [← heq]
    apply MapsTo.closure_of_continuousOn _ (hc.mono (heq ▸ uIcc_subset_uIcc_left hs.1))
    intro t ht
    by_contra hn
    have htB : t ∈ B := ⟨uIcc_of_ge hba ▸ ⟨hsba.1.trans ht.1.le, ht.2⟩, hn⟩
    exact ht.1.not_ge (hmax htB)

private theorem small_inverse_sections
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [FirstCountableTopology X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
    (f : OpenPartialHomeomorph X ℂ) (ht : f.target = UnitDisk)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
    {z : ℂ} (hz : z ∈ frontier f.target) :
    ∃ p : X, ∀ U ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε →
      ∃ r ∈ Ioo 0 ε, MapsTo f.symm (f.target ∩ Metric.sphere z r) U := by
  classical
  letI : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (le_top : (1 : WithTop ℕ∞) ≤ ω)
  have hzn : ‖z‖ = 1 := by
    rw [ht] at hz
    simpa [Metric.mem_sphere, dist_zero_right] using Metric.frontier_ball_subset_sphere hz
  obtain ⟨P, E, hE, hEfin, hP, hPE⟩ := exists_finite_chart_energy f hf (fun _ => 1)
    (fun _ => zero_lt_one)
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  choose r hr hm using fun n : ℕ => short_cap_energy hE hEfin hzn (hd n) (hd n)
  let a (n : ℕ) := f.symm (capParam z (r n) 0)
  obtain ⟨p, m, hmm, hlim⟩ := CompactSpace.tendsto_subseq a
  obtain ⟨j, hj, hpj, hjp⟩ := hP p
  let e := chartAt ℂ j
  let D := chartEnergyDomain f j 1
  have hD : IsOpen D := f.symm.isOpen_inter_preimage
    (e.isOpen_inter_preimage Metric.isOpen_ball)
  have hdiff : DifferentiableOn ℂ (e ∘ f.symm) D :=
    (((mdifferentiable_chart (I := 𝓘(ℂ)) j).1.comp (hf.mono inter_subset_left)
      (fun _ hw => hw.2.1))).differentiableOn
  have hdt : Tendsto (d ∘ m) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hmm.tendsto_atTop
  refine ⟨p, ?_⟩
  intro U hU ε hε
  have het : e p ∈ e.target := e.mapsTo hpj
  have hU' : e.symm ⁻¹' U ∈ 𝓝 (e p) := by
    have he := (e.symm.continuousAt het).tendsto
    rw [e.left_inv hpj] at he
    exact he hU
  have hball : Metric.ball (e j) 1 ∈ 𝓝 (e p) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr ((Metric.mem_ball.mp hjp).trans (by norm_num)))
  obtain ⟨R, hR, hRB⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (inter_mem (e.open_target.mem_nhds het) hball) hU')
  let ρ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hKcoord : Metric.closedBall (e p) ρ ⊆ (e.target ∩ Metric.ball (e j) 1) ∩ e.symm ⁻¹' U := by
    intro w hw
    exact hRB (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hR)))
  let V := e.source ∩ e ⁻¹' Metric.ball (e p) ρ
  let K := e.symm '' Metric.closedBall (e p) ρ
  have hV : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  have hKU : K ⊆ U := by rintro _ ⟨w, hw, rfl⟩; exact (hKcoord hw).2
  have hK : IsClosed K := ((isCompact_closedBall (e p) ρ).image_of_continuousOn
    (e.symm.continuousOn.mono fun _ hw => (hKcoord hw).1.1)).isClosed
  have hKv : closure V ⊆ K := by
    apply closure_minimal _ hK
    intro x hx
    exact ⟨e x, Metric.ball_subset_closedBall hx.2, e.left_inv hx.1⟩
  have hKchart (x : X) (hx : x ∈ K) :
      x ∈ e.source ∧ e x ∈ Metric.ball (e j) 1 := by
    obtain ⟨w, hw, rfl⟩ := hx
    exact ⟨e.symm.mapsTo (hKcoord hw).1.1, by
      rw [e.right_inv (hKcoord hw).1.1]
      exact (hKcoord hw).1.2⟩
  let B := e.source ∩ e ⁻¹' Metric.ball (e p) (ρ / 2)
  have hB : B ∈ 𝓝 p := (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
    ⟨hpj, Metric.mem_ball_self (half_pos hρ)⟩
  let δ := (ρ / 2) ^ 2 / Real.pi
  have hδ : 0 < δ := div_pos (sq_pos_of_pos (half_pos hρ)) Real.pi_pos
  obtain ⟨n, hnB, hnε, hnδ⟩ :=
    ((hlim.eventually_mem hB).and
      ((hdt.eventually_lt_const hε).and (hdt.eventually_lt_const hδ))).exists
  let n' := m n
  have hanchor : f.symm (capParam z (r n') 0) ∈ B := hnB
  let A := ENNReal.ofReal (r n') ^ 2 *
    (∫⁻ u in Ioo (-Real.pi) Real.pi, E (capParam z (r n') u))
  have hA : (A * ENNReal.ofReal Real.pi) ^ (1 / 2 : ℝ) < ENNReal.ofReal (ρ / 2) := by
    have ha : A < ENNReal.ofReal δ :=
      (hm n').trans ((ENNReal.ofReal_lt_ofReal_iff hδ).mpr hnδ)
    have hmul : A * ENNReal.ofReal Real.pi < ENNReal.ofReal ((ρ / 2) ^ 2) := by
      have h := ENNReal.mul_lt_mul_left (ENNReal.ofReal_ne_zero_iff.mpr Real.pi_pos)
        ENNReal.ofReal_ne_top ha
      rwa [← ENNReal.ofReal_mul hδ.le, show δ * Real.pi = (ρ / 2)^2 from
        div_mul_cancel₀ _ Real.pi_pos.ne'] at h
    have h := ENNReal.rpow_lt_rpow hmul (by positivity : 0 < (1 / 2 : ℝ))
    rwa [ENNReal.ofReal_pow (half_pos hρ).le, ← ENNReal.rpow_natCast_mul,
      Nat.cast_ofNat, show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h
  refine ⟨r n', ⟨(hr n').1, (hr n').2.trans hnε⟩, ?_⟩
  intro w hw
  obtain ⟨t, ht', rfl⟩ := capParam_covers hzn (hr n').1 (ht ▸ hw)
  let q := f.symm ∘ capParam z (r n')
  have hseg : MapsTo (capParam z (r n')) [[0, t]] f.target := by
    rw [ht]
    exact capParam_mem_segment hzn (hr n').1 ht' (ht ▸ hw.1)
  have hq : ContinuousOn q [[0, t]] := f.symm.continuousOn.comp (by
    unfold capParam; fun_prop) hseg
  have h0 : q 0 ∈ V := ⟨hanchor.1, Metric.mem_ball.mpr
    ((Metric.mem_ball.mp hanchor.2).trans (half_lt_self hρ))⟩
  have hqt : q t ∈ V := by
    by_contra hbad
    obtain ⟨s, hs, hsn, hsV⟩ := first_exit hq hV h0 hbad
    have hss : s ∈ Ioo (-Real.pi) Real.pi := by
      have h0pi : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨neg_neg_of_pos Real.pi_pos, Real.pi_pos⟩
      exact (ordConnected_Ioo.uIcc_subset h0pi ht') hs
    have hsD : MapsTo (capParam z (r n')) [[0,s]] D := by
      intro u hu
      exact ⟨hseg (uIcc_subset_uIcc_left hs hu), hKchart _ (hKv (hsV hu))⟩
    have hdist := cap_chart_distance hzn (hr n').1 hss hD hdiff hsD (hPE j hj)
    have hlt : dist (e (q s)) (e (q 0)) < ρ / 2 :=
      (ENNReal.ofReal_lt_ofReal_iff (half_pos hρ)).mp (hdist.trans_lt hA)
    apply hsn
    refine ⟨(hKchart _ (hKv (hsV right_mem_uIcc))).1, Metric.mem_ball.mpr ?_⟩
    have htri := dist_triangle (e (q s)) (e (q 0)) (e p)
    have h0lt := Metric.mem_ball.mp hanchor.2
    change dist (e (q 0)) (e p) < ρ / 2 at h0lt
    linarith
  exact hKU (hKv (subset_closure hqt))


private theorem differentiableOn_of_zero_below {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hc : ContinuousOn f U) (hz : ∀ z ∈ U, z.im ≤ 0 → f z = 0)
    (hd : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im})) :
    DifferentiableOn ℂ f U := by
  apply (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
  refine ⟨?_, hc⟩
  have forward (z w : ℂ) (hzw : Complex.Rectangle z w ⊆ U) (him : z.im ≤ w.im) :
      Complex.wedgeIntegral z w f = - Complex.wedgeIntegral w z f := by
    rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
    have hrect (x y : ℝ) (hx : x ∈ [[z.re, w.re]]) (hy : y ∈ Icc z.im w.im) :
        (x : ℂ) + (y : ℂ) * I ∈ U := by
      apply hzw
      change ((x : ℂ) + (y : ℂ) * I).re ∈ [[z.re, w.re]] ∧
        ((x : ℂ) + (y : ℂ) * I).im ∈ [[z.im, w.im]]
      simpa [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, uIcc_of_le him]
        using And.intro hx hy
    have hhor (y : ℝ) (hy : y ∈ Icc z.im w.im) (hy0 : y ≤ 0) :
        (∫ x : ℝ in z.re..w.re, f (x + y * I)) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro x hx
      exact hz _ (hrect x y hx hy) (by simpa using hy0)
    have hver (x : ℝ) (hx : x ∈ [[z.re, w.re]]) {a b : ℝ}
        (ha : z.im ≤ a) (hab : a ≤ b) (hb : b ≤ w.im) (hb0 : b ≤ 0) :
        (∫ y : ℝ in a..b, f (x + y * I)) = 0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro y hy
      rw [uIcc_of_le hab] at hy
      exact hz _ (hrect x y hx ⟨ha.trans hy.1, hy.2.trans hb⟩)
        (by simpa using hy.2.trans hb0)
    have hInt (x : ℝ) (hx : x ∈ [[z.re, w.re]]) {a b : ℝ}
        (ha : z.im ≤ a) (hab : a ≤ b) (hb : b ≤ w.im) :
        IntervalIntegrable (fun y : ℝ => f (x + y * I)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      apply hc.comp (by fun_prop)
      intro y hy
      rw [uIcc_of_le hab] at hy
      exact hrect x y hx ⟨ha.trans hy.1, hy.2.trans hb⟩
    by_cases hw : w.im ≤ 0
    · rw [hhor _ ⟨le_rfl, him⟩ (him.trans hw), hhor _ ⟨him, le_rfl⟩ hw,
        hver _ right_mem_uIcc le_rfl him le_rfl hw,
        hver _ left_mem_uIcc le_rfl him le_rfl hw]
      simp
    by_cases hz0 : 0 ≤ z.im
    · apply Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z w
      · exact hc.mono hzw
      · apply hd.mono
        intro u hu
        have hu' : u ∈ Complex.Rectangle z w := ⟨Ioo_subset_Icc_self hu.1,
          Ioo_subset_Icc_self hu.2⟩
        refine ⟨hzw hu', hz0.trans_lt ?_⟩
        simpa [min_eq_left him] using hu.2.1
    have hz0' : z.im ≤ 0 := le_of_not_ge hz0
    have hw0 : 0 ≤ w.im := le_of_not_ge hw
    let z₀ : ℂ := z.re
    have hzr : z₀.re = z.re := Complex.ofReal_re _
    have hzi : z₀.im = 0 := Complex.ofReal_im _
    have hrect₀ : Complex.Rectangle z₀ w ⊆ U := by
      intro u hu
      apply hzw
      refine ⟨?_, ?_⟩
      · simpa only [hzr] using hu.1
      · have h := hu.2
        change u.im ∈ [[z₀.im, w.im]] at h
        rw [hzi, uIcc_of_le hw0] at h
        change u.im ∈ [[z.im, w.im]]
        rw [uIcc_of_le him]
        exact ⟨hz0'.trans h.1, h.2⟩
    have hu := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f z₀ w
      (hc.mono hrect₀) (hd.mono (by
        intro u hu
        refine ⟨hrect₀ ⟨Ioo_subset_Icc_self hu.1, Ioo_subset_Icc_self hu.2⟩, ?_⟩
        simpa [hzi, min_eq_left hw0] using hu.2.1))
    rw [hzr, hzi, hhor _ ⟨hz0', hw0⟩ le_rfl] at hu
    have hsplit (x : ℝ) (hx : x ∈ [[z.re, w.re]]) :
        (∫ y : ℝ in z.im..w.im, f (x + y * I)) = ∫ y : ℝ in 0..w.im, f (x + y * I) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hInt x hx le_rfl hz0' hw0) (hInt x hx hz0' hw0 le_rfl),
        hver x hx le_rfl hz0' hw0 le_rfl, zero_add]
    rw [hhor _ ⟨le_rfl, him⟩ hz0', hsplit _ right_mem_uIcc, hsplit _ left_mem_uIcc]
    exact hu
  intro z w hzw
  by_cases h : z.im ≤ w.im
  · exact forward z w hzw h
  · have hr : Complex.Rectangle w z ⊆ U := by
      simpa [Complex.Rectangle, uIcc_comm w.re z.re, uIcc_comm w.im z.im] using hzw
    have heq := forward w z hr (le_of_not_ge h)
    simpa only [neg_neg] using (congrArg Neg.neg heq).symm


private theorem preconnected_circle_contains_arc {K : Set ℂ} (hK : IsPreconnected K)
    (hsub : K ⊆ UnitCircle) (hn : ¬ K.Subsingleton) :
    ∃ v : ℂ, ‖v‖ = 1 ∧ ∃ a b : ℝ, a < b ∧ ∀ t ∈ Ioo a b, v * exp ((t : ℂ) * I) ∈ K := by
  classical
  by_cases hfull : UnitCircle ⊆ K
  · refine ⟨1, norm_one, 0, 1, zero_lt_one, fun t _ => hfull ?_⟩
    simp [UnitCircle, mem_sphere_iff_norm, Complex.norm_exp, Complex.mul_re]
  obtain ⟨w, hw, hwK⟩ := not_subset.mp hfull
  let v := -w
  have hv : ‖v‖ = 1 := by simpa [v, mem_sphere_iff_norm] using hw
  have hv0 : v ≠ 0 := by intro hh; simp [hh] at hv
  let R (z : ℂ) := v⁻¹ * z
  have hnorm (z : ℂ) (hz : z ∈ K) : ‖R z‖ = 1 := by
    have : ‖z‖ = 1 := by simpa using mem_sphere_iff_norm.mp (hsub hz)
    simp [R, norm_mul, norm_inv, hv, this]
  have hrecon (z : ℂ) (hz : z ∈ K) : v * exp ((arg (R z) : ℂ) * I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I (R z)
    rw [hnorm z hz, Complex.ofReal_one, one_mul] at h
    rw [h]
    simp [R, ← mul_assoc, hv0]
  have hslit : MapsTo R K slitPlane := by
    intro z hz
    apply Complex.mem_slitPlane_iff_arg.mpr
    constructor
    · intro h
      have hz' := hrecon z hz
      rw [h, Complex.exp_pi_mul_I] at hz'
      have : z = w := by simpa [v] using hz'.symm
      exact hwK (this ▸ hz)
    · intro h
      simpa [h] using hnorm z hz
  let A : Set ℝ := (arg ∘ R) '' K
  have hA : IsPreconnected A := hK.image _
    (continuousOn_arg.comp (by fun_prop) hslit)
  obtain ⟨x, hx, y, hy, hxy⟩ := not_subsingleton_iff.mp hn
  have hax : arg (R x) ∈ A := ⟨x, hx, rfl⟩
  have hay : arg (R y) ∈ A := ⟨y, hy, rfl⟩
  have hne : arg (R x) ≠ arg (R y) := by
    intro h
    apply hxy
    rw [← hrecon x hx, ← hrecon y hy, h]
  refine ⟨v, hv, min (arg (R x)) (arg (R y)), max (arg (R x)) (arg (R y)), ?_, ?_⟩
  · exact min_lt_max.mpr hne
  · intro t ht
    have ha : min (arg (R x)) (arg (R y)) ∈ A := by rw [min_def]; split <;> assumption
    have hb : max (arg (R x)) (arg (R y)) ∈ A := by rw [max_def]; split <;> assumption
    obtain ⟨z, hz, hz'⟩ := hA.Icc_subset ha hb (Ioo_subset_Icc_self ht)
    change arg (R z) = t at hz'
    rw [← hz', hrecon z hz]
    exact hz


private theorem inverse_cannot_collapse_arc
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    (f : OpenPartialHomeomorph X ℂ) (ht : f.target = UnitDisk)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
    {g : ℂ → X} (hg : ContinuousOn g (closure f.target))
    (he : EqOn g f.symm f.target) {p : X} (hp : p ∉ f.source)
    {v : ℂ} (hv : ‖v‖ = 1) {a b : ℝ} (hab : a < b)
    (hArc : ∀ t ∈ Ioo a b, g (v * Complex.exp ((t : ℂ) * I)) = p) : False := by
  classical
  letI : IsManifold 𝓘(ℂ) 1 X := IsManifold.of_le (le_top : (1 : WithTop ℕ∞) ≤ ω)
  let φ (z : ℂ) := v * Complex.exp (z * I)
  have hφd : Differentiable ℂ φ := by fun_prop
  have hφc : Continuous φ := hφd.continuous
  have hnorm (z : ℂ) : ‖φ z‖ = Real.exp (-z.im) := by
    simp [φ, norm_mul, hv, Complex.norm_exp, Complex.mul_re]
  let P : Set ℂ := {z | 0 ≤ z.im}
  have hP : IsClosed P := isClosed_le continuous_const Complex.continuous_im
  have hmap : MapsTo φ P (closure f.target) := by
    intro z hz
    rw [ht, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, hnorm, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hz
  have hmap' : MapsTo φ {z | 0 < z.im} f.target := by
    intro z hz
    rw [ht, mem_ball_zero_iff, hnorm, Real.exp_lt_one_iff]
    exact neg_neg_of_pos hz
  let c : ℝ := (a + b) / 2
  have hc : c ∈ Ioo a b := ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
  have hcP : (c : ℂ) ∈ P := by simp [P]
  let e := chartAt ℂ p
  have hep : p ∈ e.source := mem_chart_source ℂ p
  have hcont : ContinuousOn (g ∘ φ) P := hg.comp hφc.continuousOn hmap
  have hcenter : (g ∘ φ) (c : ℂ) = p := hArc c hc
  have hN : (g ∘ φ) ⁻¹' e.source ∈ 𝓝[P] (c : ℂ) :=
    hcont _ hcP (hcenter.symm ▸ e.open_source.mem_nhds hep)
  obtain ⟨V, hV, hVP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hN
  have hI : Complex.re ⁻¹' Ioo a b ∈ 𝓝 (c : ℂ) :=
    (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by simpa using hc)
  obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hI)
  let B := Metric.ball (c : ℂ) r
  have hB : IsOpen B := Metric.isOpen_ball
  have hsrc : MapsTo (g ∘ φ) (B ∩ P) e.source := fun z hz =>
    hVP ⟨(hrsub hz.1).1, hz.2⟩
  let F (z : ℂ) := e (g (φ z)) - e p
  let H : ℂ → ℂ := P.piecewise F 0
  have hzero (z : ℂ) (hz : z ∈ B) (hzi : z.im = 0) : F z = 0 := by
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hzi)
    have hn : g (φ z) = p := by
      conv_lhs => rw [hz']
      exact hArc z.re (hrsub hz).2
    simp [F, hn]
  have hHc : ContinuousOn H B := by
    apply ContinuousOn.piecewise
    · rintro z ⟨hz, hzP⟩
      apply hzero z hz
      have hnneg : 0 ≤ z.im := (hP.closure_eq ▸ hzP.1 : z ∈ P)
      have hnpos : z.im ≤ 0 := by
        by_contra! hh
        apply hzP.2
        exact interior_maximal (show {w : ℂ | 0 < w.im} ⊆ P from fun w hw => (le_of_lt (show 0 < w.im from hw) : 0 ≤ w.im))
          (isOpen_lt continuous_const Complex.continuous_im) hh
      exact le_antisymm hnpos hnneg
    · rw [hP.closure_eq]
      exact (e.continuousOn.comp (hcont.mono inter_subset_right) hsrc).sub continuousOn_const
    · exact continuousOn_const
  have hHz (z : ℂ) (hz : z ∈ B) (hzi : z.im ≤ 0) : H z = 0 := by
    by_cases hPz : z ∈ P
    · change P.piecewise F 0 z = 0
      rw [piecewise_eq_of_mem P F 0 hPz]
      exact hzero z hz (le_antisymm hzi hPz)
    · exact piecewise_eq_of_notMem P F 0 hPz
  let D : Set ℂ := B ∩ {z | 0 < z.im}
  have hdt : MapsTo φ D f.target := fun z hz => hmap' hz.2
  have hds : MapsTo (f.symm ∘ φ) D e.source := by
    intro z hz
    rw [Function.comp_apply, ← he (hdt hz)]
    have hzP : z ∈ P := show 0 ≤ z.im from le_of_lt (show 0 < z.im from hz.2)
    exact hsrc ⟨hz.1, hzP⟩
  have hdH : DifferentiableOn ℂ H D := by
    have hh : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f.symm ∘ φ) D :=
      hf.comp hφd.differentiableOn.mdifferentiableOn hdt
    have hF := ((mdifferentiable_chart (I := 𝓘(ℂ)) p).1.comp hh hds).differentiableOn
    apply ((hF.sub_const (e p))).congr
    intro z hz
    have hzP : z ∈ P := show 0 ≤ z.im from le_of_lt (show 0 < z.im from hz.2)
    have hHz : H z = F z := piecewise_eq_of_mem P F 0 hzP
    rw [hHz]
    change e (g (φ z)) - e p = e (f.symm (φ z)) - e p
    rw [he (hdt hz)]
  have hd := differentiableOn_of_zero_below hB hHc hHz hdH
  let zMinus : ℂ := (c : ℂ) - (r / 2 : ℝ) * I
  let zPlus : ℂ := (c : ℂ) + (r / 2 : ℝ) * I
  have hm : zMinus ∈ B := by
    change dist zMinus (c : ℂ) < r
    rw [dist_eq_norm]
    have h : zMinus - (c : ℂ) = -((r / 2 : ℝ) * I) := by dsimp [zMinus]; ring
    rw [h]
    simp only [norm_neg, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
    rw [abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hplus : zPlus ∈ D := by
    constructor
    · change dist zPlus (c : ℂ) < r
      rw [dist_eq_norm]
      have h : zPlus - (c : ℂ) = (r / 2 : ℝ) * I := by dsimp [zPlus]; ring
      rw [h]
      simp only [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
      rw [abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · change 0 < zPlus.im
      simpa [zPlus, Complex.add_im, Complex.mul_im] using (show 0 < r / 2 by linarith)
  have hbneg : {z : ℂ | z.im < 0} ∈ 𝓝 zMinus :=
    (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by
      change zMinus.im < 0
      simpa [zMinus, Complex.sub_im, Complex.mul_im] using (show 0 < r / 2 by linarith))
  have hevent : H =ᶠ[𝓝 zMinus] 0 := by
    filter_upwards [hB.mem_nhds hm, hbneg] with z hz hz'
    exact hHz z hz (le_of_lt hz')
  have hzeroAll := (hd.analyticOnNhd hB).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    ((convex_ball (c : ℂ) r).isPreconnected) hm hevent
  have hh := hzeroAll hplus.1
  have hPplus : zPlus ∈ P := show 0 ≤ zPlus.im from le_of_lt (show 0 < zPlus.im from hplus.2)
  have hchart : e (g (φ zPlus)) = e p := by
    have hHP : H zPlus = F zPlus := piecewise_eq_of_mem P F 0 hPplus
    rw [hHP] at hh
    exact sub_eq_zero.mp hh
  have hgp : g (φ zPlus) = p := e.injOn (hsrc ⟨hplus.1, hPplus⟩) hep hchart
  exact hp (hgp ▸ (he (hdt hplus)).symm ▸ f.symm.mapsTo (hdt hplus))

private theorem subsingleton_preconnected_boundary_fiber
    {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X]
    (f : OpenPartialHomeomorph X ℂ) (ht : f.target = UnitDisk)
    (hf : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target)
    {g : ℂ → X} (hg : ContinuousOn g (closure f.target))
    (he : EqOn g f.symm f.target) {p : X} (hp : p ∈ frontier f.source)
    (hK : IsPreconnected (closure f.target ∩ g ⁻¹' {p})) :
    (closure f.target ∩ g ⁻¹' {p}).Subsingleton := by
  have hps : p ∉ f.source := f.open_source.interior_eq ▸ hp.2
  have hsub : closure f.target ∩ g ⁻¹' {p} ⊆ UnitCircle := by
    intro z hz
    change z ∈ Metric.sphere (0 : ℂ) 1
    have hcircle : frontier f.target = Metric.sphere (0 : ℂ) 1 := by
      rw [ht, frontier_ball _ one_ne_zero]
    rw [← hcircle, frontier, f.open_target.interior_eq]
    refine ⟨hz.1, fun h => hps ?_⟩
    have hzp : g z = p := hz.2
    rw [← hzp, he h]
    exact f.symm.mapsTo h
  by_contra h
  obtain ⟨v, hv, a, b, hab, hArc⟩ := preconnected_circle_contains_arc hK hsub h
  exact inverse_cannot_collapse_arc f ht hf hg he hps hv hab
    (fun t ht' => (hArc t ht').2)


end OMA.Mo350793

open OMA.Mo350793

theorem OMA.solution : type_of% @OMA.S_mo_350793.main := by
  intro X _ _ _ _ _ _ _ G hG _ hJ f hf
  rcases hf with ⟨hs, ht, _, hd⟩
  have ha : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f.symm f.target := by simpa only [ht] using hd
  have hlocal : ∀ q ∈ closure f.source, ∀ V ∈ 𝓝 q,
      ∃ W ∈ 𝓝 q, W ⊆ V ∧ IsPreconnected (f.source ∩ W) := by
    rw [hs]
    exact source_connected_of_frontier hG (frontier_source_connected G hG hJ f hs ht)
  have hlim : ∀ z ∈ closure f.target, ∃ p, Tendsto f.symm (𝓝[f.target] z) (𝓝 p) := by
    intro z hz
    by_cases hzt : z ∈ f.target
    · exact ⟨_, f.symm.continuousOn z hzt⟩
    · have hzfr : z ∈ frontier f.target := by
        rw [frontier, f.open_target.interior_eq]
        exact ⟨hz, hzt⟩
      obtain ⟨p, hp⟩ := small_inverse_sections f ht ha hzfr
      exact ⟨p, inverse_tendsto_of_small_sections f hzt hlocal hp⟩
  let g := extendFrom f.target (⇑f.symm)
  have hgc : ContinuousOn g (closure f.target) := continuousOn_extendFrom Subset.rfl hlim
  have hge : EqOn g f.symm f.target := extendFrom_extends f.symm.continuousOn
  have hcom : IsCompact (closure f.target) := by
    rw [ht, closure_ball _ one_ne_zero]
    exact isCompact_closedBall _ _
  have hgi : InjOn g (frontier f.target) := by
    intro z hz w hw hzw
    have hp := inverse_frontier_mapsTo f hgc hge hz
    have hK := preconnected_inverse_fiber f hcom hgc hge
      (p := g z) (hlocal (g z) (frontier_subset_closure hp))
    exact (subsingleton_preconnected_boundary_fiber f ht ha hgc hge hp hK)
      ⟨frontier_subset_closure hz, rfl⟩ ⟨frontier_subset_closure hw, hzw.symm⟩
  rw [← hs]
  exact extension_of_inverse f ht hgc hge hgi
