import OMAStatements.S_mo_383039

/- Crux. For every n : ℕ, every prime ideal P of MvPolynomial (Fin n) ℂ,
   every p : MvPolynomial (Fin n) ℂ outside P, and every x : Fin n → ℂ
   in MvPolynomial.zeroLocus ℂ P, x is in the Euclidean closure of
   { y : Fin n → ℂ | y ∈ MvPolynomial.zeroLocus ℂ P ∧ MvPolynomial.eval y p ≠ 0 }. -/

open Filter
open scoped Topology Polynomial nonZeroDivisors NNReal

private theorem eval_continuous {n : ℕ} {V : Set (Fin n → ℂ)}
    (f : OMA.S_mo_383039.CoordinateRing V) :
    Continuous fun x : V => OMA.S_mo_383039.evalAt x f := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective f
  exact (MvPolynomial.continuous_eval p).comp continuous_subtype_val

private theorem polynomial_basicOpen_dense {n : ℕ} {p : MvPolynomial (Fin n) ℂ}
    (hp : p ≠ 0) : Dense {x : Fin n → ℂ | MvPolynomial.eval x p ≠ 0} := by
  intro x
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun i => Metric.ball (x i) ε)
  · intro i
    exact infinite_of_mem_nhds (x i) (Metric.ball_mem_nhds _ hε)
  · intro y hy
    simp only [map_zero]
    by_contra hn
    apply not_le_of_gt _ (h y hn)
    rw [dist_comm]
    exact (dist_pi_lt_iff hε).2 (fun i => hy i (Set.mem_univ i))

private theorem continuous_specialization {X R : Type*} [TopologicalSpace X] [CommRing R]
    (φ : X → R →+* ℂ) (hφ : ∀ r, Continuous fun x => φ x r) (p : R[X]) :
    Continuous fun x : X × ℂ => p.eval₂ (φ x.1) x.2 := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((hφ _).comp continuous_fst).mul (continuous_snd.pow i)

private theorem continuous_monic_bound {X R : Type*} [TopologicalSpace X] [CommRing R]
    (φ : X → R →+* ℂ) (hφ : ∀ r, Continuous fun x => φ x r)
    {p : R[X]} (hp : p.Monic) :
    Continuous fun x : X => (p.map (φ x)).cauchyBound := by
  simp only [Polynomial.cauchyBound, hp.natDegree_map, (hp.map _).leadingCoeff,
    nnnorm_one, div_one, Polynomial.coeff_map]
  refine Continuous.add ?_ continuous_const
  exact Continuous.finset_sup_apply fun i _ => (hφ _).nnnorm

private theorem exists_near_root {X R : Type*} [TopologicalSpace X] [CommRing R]
    (φ : X → R →+* ℂ) (hφ : ∀ r, Continuous fun x => φ x r)
    {p : R[X]} (hp : p.Monic) {x : X} {z : ℂ} (hz : p.eval₂ (φ x) z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∃ w : ℂ, p.eval₂ (φ y) w = 0 ∧ dist z w < ε := by
  have hc : Continuous fun y => p.eval₂ (φ y) z :=
    (continuous_specialization φ hφ p).comp (continuous_id.prodMk continuous_const)
  have he : ∀ᶠ y in 𝓝 x, ‖p.eval₂ (φ y) z‖ < ε ^ p.natDegree :=
    Filter.Tendsto.eventually_lt_const
      (by change ‖p.eval₂ (φ x) z‖ < _; rw [hz, norm_zero]; positivity)
      (hc.norm.continuousAt (x := x))
  filter_upwards [he] with y hy
  by_contra! h
  let q := p.map (φ y)
  have hq : q.Monic := hp.map _
  have hs : q.Splits := IsAlgClosed.splits q
  let m := q.roots.map fun w => ‖z - w‖₊
  have hb : (⟨ε, hε.le⟩ : ℝ≥0) ^ m.card ≤ m.prod := by
    apply Multiset.pow_card_le_prod
    intro b hb
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hb
    change ε ≤ ‖z - w‖
    rw [← dist_eq_norm]
    exact h w (by
      rw [← Polynomial.eval_map]
      exact (Polynomial.mem_roots hq.ne_zero).mp hw)
  have hcard : m.card = p.natDegree := by
    rw [Multiset.card_map, ← hs.natDegree_eq_card_roots, hp.natDegree_map]
  have heq : m.prod = ‖q.eval z‖₊ := by
    rw [hs.eval_eq_prod_roots_of_monic hq]
    change m.prod = (nnnormHom : ℂ →*₀ ℝ≥0) _
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [hcard, heq] at hb
  exact (not_lt_of_ge (show ε ^ p.natDegree ≤ ‖q.eval z‖ from hb))
    (by simpa only [q, Polynomial.eval_map] using hy)

private noncomputable def quotientEval {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    (x : MvPolynomial.zeroLocus ℂ P) : (MvPolynomial (Fin n) ℂ ⧸ P) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ P (MvPolynomial.aeval x.val) x.property

private theorem continuous_quotientEval {n : ℕ} {P : Ideal (MvPolynomial (Fin n) ℂ)}
    (a : MvPolynomial (Fin n) ℂ ⧸ P) : Continuous fun x => quotientEval P x a := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact (MvPolynomial.continuous_eval p).comp continuous_subtype_val

private theorem isClosed_zeroLocus {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ)) :
    IsClosed (MvPolynomial.zeroLocus ℂ P) := by
  convert isClosed_iInter (fun p : P => isClosed_eq (MvPolynomial.continuous_eval p.val)
    (continuous_const : Continuous fun _ : Fin n → ℂ => (0 : ℂ))) using 1
  ext x
  simp [MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]

private theorem finite_projection_closed {n m : ℕ} {V : Set (Fin n → ℂ)} (hV : IsClosed V)
    (π : V → Fin m → ℂ) (hπ : Continuous π)
    (e : V → ℂ) (he : Continuous e)
    (p : Fin n → (MvPolynomial (Fin m) ℂ)[X])
    (hp : ∀ i, (p i).Monic)
    (hroot : ∀ x : V, ∀ i, (p i).eval₂ (MvPolynomial.eval (π x)) (x.val i) = 0) :
    IsClosedMap (fun x => (π x, e x)) := by
  apply IsProperMap.isClosedMap
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hπ.prodMk he, ?_⟩
  intro K hK
  let b : (Fin m → ℂ) × ℂ → ℝ≥0 := fun y =>
    Finset.univ.sup fun i => ((p i).map (MvPolynomial.eval y.1)).cauchyBound
  have hb : Continuous b := Continuous.finset_sup_apply fun i _ =>
    (continuous_monic_bound MvPolynomial.eval (fun r => MvPolynomial.continuous_eval r)
      (hp i)).comp continuous_fst
  obtain ⟨B, hB⟩ := (hK.image hb).bddAbove
  apply hV.isClosedEmbedding_subtypeVal.isCompact_iff.mpr
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · exact hV.isClosedMap_subtype_val _ (hK.isClosed.preimage (hπ.prodMk he))
  · apply (Metric.isBounded_closedBall (x := (0 : Fin n → ℂ)) (r := (B : ℝ))).subset
    rintro a ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg B.coe_nonneg]
    intro i
    have hr : ((p i).map (MvPolynomial.eval (π x))).IsRoot (x.val i) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map]
      exact hroot x i
    have hb₀ := hr.norm_lt_cauchyBound ((hp i).map (MvPolynomial.eval (π x))).ne_zero
    have hbi : ((p i).map (MvPolynomial.eval (π x))).cauchyBound ≤ b (π x, e x) :=
      Finset.le_sup (f := fun j : Fin n => ((p j).map (MvPolynomial.eval (π x))).cauchyBound)
        (Finset.mem_univ i)
    exact (hb₀.le.trans hbi).trans (hB ⟨_, hx, rfl⟩)

private theorem extend_quotientEval {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    (B : Subalgebra ℂ (MvPolynomial (Fin n) ℂ ⧸ P))
    [Algebra.IsIntegral B (MvPolynomial (Fin n) ℂ ⧸ P)]
    (ψ : B →ₐ[ℂ] ℂ) :
    ∃ x : MvPolynomial.zeroLocus ℂ P, (quotientEval P x).comp B.val = ψ := by
  let m := RingHom.ker ψ.toRingHom
  let : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ψ.toRingHom
    (fun z => ⟨algebraMap ℂ B z, ψ.commutes z⟩)
  obtain ⟨M, hM, hL⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := MvPolynomial (Fin n) ℂ ⧸ P) m (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (show Function.Injective (algebraMap B (MvPolynomial (Fin n) ℂ ⧸ P)) from Subtype.val_injective)]
      exact bot_le)
  let Q := Ideal.comap (Ideal.Quotient.mk P) M
  have hQ : Q.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal ℂ hQ
  have hxP : x ∈ MvPolynomial.zeroLocus ℂ P := by
    intro p hp
    apply (MvPolynomial.mem_vanishingIdeal_singleton_iff x p).mp
    rw [← hx]
    change Ideal.Quotient.mk P p ∈ M
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
    exact M.zero_mem
  have heval : ∀ a, quotientEval P ⟨x, hxP⟩ a = 0 ↔ a ∈ M := by
    intro a
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    change MvPolynomial.aeval x p = 0 ↔ p ∈ Q
    rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  refine ⟨⟨x, hxP⟩, ?_⟩
  ext b
  let c := b - algebraMap ℂ B (ψ b)
  have hc : c ∈ m := by change ψ c = 0; simp [c]
  have hcM : B.val c ∈ M := by
    change c ∈ M.comap (algebraMap B (MvPolynomial (Fin n) ℂ ⧸ P))
    rwa [hL]
  have hz := (heval (B.val c)).mpr hcM
  simpa [c, sub_eq_zero] using hz

private theorem eval_minpoly_lift {n : ℕ} (P : Ideal (MvPolynomial (Fin n) ℂ))
    [P.IsPrime] {A : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    [Algebra ℂ A] [Algebra A (MvPolynomial (Fin n) ℂ ⧸ P)]
    [IsScalarTower ℂ A (MvPolynomial (Fin n) ℂ ⧸ P)]
    [Module.IsTorsionFree A (MvPolynomial (Fin n) ℂ ⧸ P)]
    [Algebra.IsIntegral A (MvPolynomial (Fin n) ℂ ⧸ P)]
    (a : MvPolynomial (Fin n) ℂ ⧸ P) (ψ : A →ₐ[ℂ] ℂ) (z : ℂ)
    (hz : (minpoly A a).eval₂ ψ.toRingHom z = 0) :
    ∃ x : MvPolynomial.zeroLocus ℂ P,
      (∀ b : A, quotientEval P x (algebraMap A _ b) = ψ b) ∧ quotientEval P x a = z := by
  let f := (Polynomial.aeval (R := A) a).restrictScalars ℂ
  let e : A[X] →ₐ[ℂ] ℂ :=
    { toRingHom := Polynomial.eval₂RingHom ψ.toRingHom z
      commutes' := fun c => by simp }
  have hk : RingHom.ker f.rangeRestrict.toRingHom ≤ RingHom.ker e.toRingHom := by
    intro r hr
    have hr' : Polynomial.aeval (R := A) a r = 0 := congrArg Subtype.val hr
    exact Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero _ _
      (minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := A) a) hr') hz
  let e' := AlgHom.liftOfSurjective f.rangeRestrict f.rangeRestrict_surjective e hk
  let j : A →+* f.range := f.rangeRestrict.toRingHom.comp Polynomial.C
  let : Algebra.IsIntegral f.range (MvPolynomial (Fin n) ℂ ⧸ P) := ⟨fun u => by
    obtain ⟨p, hp, hu⟩ := Algebra.IsIntegral.isIntegral (R := A) u
    refine ⟨p.map j, hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hj : (algebraMap f.range _).comp j = algebraMap A (MvPolynomial (Fin n) ℂ ⧸ P) := by
      ext b
      change Polynomial.aeval (R := A) a (Polynomial.C b) = _
      exact Polynomial.aeval_C _ _
    rwa [hj]⟩
  obtain ⟨x, hx⟩ := extend_quotientEval P f.range e'
  have h (r : A[X]) : quotientEval P x (Polynomial.aeval (R := A) a r) = e r := by
    change ((quotientEval P x).comp f.range.val) (f.rangeRestrict r) = _
    rw [hx, AlgHom.liftOfSurjective_apply]
  refine ⟨x, fun b => ?_, ?_⟩
  · simpa [e] using h (Polynomial.C b)
  · simpa [e] using h Polynomial.X

private theorem prime_locus_basicOpen_dense {n : ℕ}
    (P : Ideal (MvPolynomial (Fin n) ℂ)) [P.IsPrime]
    (q : MvPolynomial (Fin n) ℂ) (hq : q ∉ P) :
    Dense {x : MvPolynomial.zeroLocus ℂ P | MvPolynomial.eval x.val q ≠ 0} := by
  classical
  let A := MvPolynomial (Fin n) ℂ ⧸ P
  let V := MvPolynomial.zeroLocus ℂ P
  let c : Fin n → A := fun i => Ideal.Quotient.mk P (MvPolynomial.X i)
  obtain ⟨m, g, hg, hi⟩ := exists_integral_inj_algHom_of_fg ℂ A
  letI : Algebra (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin n) ℂ ⧸ P) := g.toRingHom.toAlgebra
  letI : Module (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin n) ℂ ⧸ P) := Algebra.toModule
  let R := MvPolynomial (Fin m) ℂ
  let : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin n) ℂ ⧸ P) :=
    IsScalarTower.of_algHom g
  let : Module.IsTorsionFree (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin n) ℂ ⧸ P) :=
    (Module.isTorsionFree_iff_algebraMap_injective (R := MvPolynomial (Fin m) ℂ)
      (A := MvPolynomial (Fin n) ℂ ⧸ P)).mpr hg
  let : Algebra.IsIntegral (MvPolynomial (Fin m) ℂ) (MvPolynomial (Fin n) ℂ ⧸ P) := ⟨hi⟩
  let : IsIntegrallyClosed (MvPolynomial (Fin m) ℂ) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  let π : V → Fin m → ℂ := fun x i => quotientEval P x (g (MvPolynomial.X i))
  have hπ : Continuous π := continuous_pi fun i => continuous_quotientEval _
  have hcomp (x : V) :
      (quotientEval P x).toRingHom.comp (algebraMap R A) = MvPolynomial.eval (π x) := by
    have h : (quotientEval P x).comp g = MvPolynomial.aeval (π x) := by ext i; simp [π]
    exact congrArg AlgHom.toRingHom h
  have hspecialize (x : V) (a : A) (p : R[X]) :
      p.eval₂ (MvPolynomial.eval (π x)) (quotientEval P x a) =
        quotientEval P x (p.aeval a) := by
    rw [← hcomp x, Polynomial.aeval_def]
    change _ = (quotientEval P x).toRingHom (p.eval₂ (algebraMap R A) a)
    rw [Polynomial.hom_eval₂]
    rfl
  let p : Fin n → R[X] := fun i => minpoly R (c i)
  have hp (i) : (p i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (c i))
  have hc (x : V) (i : Fin n) : quotientEval P x (c i) = x.val i := by
    change MvPolynomial.aeval x.val (MvPolynomial.X i) = _
    simp
  have hr (x : V) (i) : (p i).eval₂ (MvPolynomial.eval (π x)) (x.val i) = 0 := by
    rw [← hc, hspecialize]
    simpa only [map_zero] using congrArg (quotientEval P x) (minpoly.aeval R (c i))
  let a : A := Ideal.Quotient.mk P q
  have ha : a ≠ 0 := fun h => hq (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hJ := Ideal.comap_ne_bot_of_integral_mem
    (I := Ideal.span ({a} : Set A)) ha (Ideal.subset_span (by simp))
    (Algebra.IsIntegral.isIntegral (R := R) a)
  obtain ⟨b, hb, hb₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp hb
  have avoid (x : V) (hx : MvPolynomial.eval (π x) b ≠ 0) :
      MvPolynomial.eval x.val q ≠ 0 := by
    intro hz
    apply hx
    have hz' : quotientEval P x a = 0 := hz
    have hz'' := DFunLike.congr_fun (hcomp x) b
    change quotientEval P x (algebraMap R A b) = _ at hz''
    rw [← hz'', hd, map_mul, hz', zero_mul]
  intro v
  let roots (i : Fin n) :=
    ((p i).map (MvPolynomial.eval (π v))).roots.toFinset.filter fun r => r ≠ v.val i
  let t : A :=
    ∏ i : Fin n, ∏ r ∈ roots i, (c i - algebraMap ℂ A r)
  have ht (x : V) : quotientEval P x t =
      ∏ i : Fin n, ∏ r ∈ roots i, (x.val i - r) := by
    have hconst (r : ℂ) : quotientEval P x (algebraMap ℂ A r) = r := (quotientEval P x).commutes r
    simp only [t, map_prod, map_sub, hconst, hc]
  have ht₀ : quotientEval P v t ≠ 0 := by
    rw [ht]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun r hr =>
      sub_ne_zero.mpr (Finset.mem_filter.mp hr).2.symm
  have sep (x : V) (hπx : π x = π v) (htx : quotientEval P x t = quotientEval P v t) :
      x = v := by
    apply Subtype.ext
    funext i
    by_contra! hne
    have hi : x.val i ∈ roots i := by
      simp only [roots, Finset.mem_filter, Multiset.mem_toFinset]
      refine ⟨?_, hne⟩
      apply (Polynomial.mem_roots ((hp i).map _).ne_zero).mpr
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← hπx]
      exact hr x i
    have hz : quotientEval P x t = 0 := by
      rw [ht]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero hi (sub_self _))
    exact ht₀ (htx.symm.trans hz)
  let F : V → (Fin m → ℂ) × ℂ := fun x => (π x, quotientEval P x t)
  have hF : IsClosedMap F :=
    finite_projection_closed (isClosed_zeroLocus P) π hπ _ (continuous_quotientEval t) p hp hr
  let S : Set V := {x | MvPolynomial.eval x.val q ≠ 0}
  suffices hmem : F v ∈ closure (F '' S) by
    obtain ⟨x, hx, he⟩ := hF.closure_image_subset S hmem
    have hxv := sep x (congrArg Prod.fst he) (congrArg Prod.snd he)
    simpa only [hxv] using hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  let P₀ := minpoly R t
  have hroot : P₀.eval₂ (MvPolynomial.eval (π v)) (quotientEval P v t) = 0 := by
    rw [hspecialize, minpoly.aeval, map_zero]
  have hnear := exists_near_root MvPolynomial.eval (fun r => MvPolynomial.continuous_eval r)
    (minpoly.monic (Algebra.IsIntegral.isIntegral t)) hroot hε
  have hdense := polynomial_basicOpen_dense hb₀ (π v)
  have hfreq := mem_closure_iff_frequently.mp hdense
  have hball : ∀ᶠ y in 𝓝 (π v), y ∈ Metric.ball (π v) ε := Metric.ball_mem_nhds (π v) hε
  obtain ⟨y, hby, hdist, z, hz, hzdist⟩ :=
    (hfreq.and_eventually (hball.and hnear)).exists
  obtain ⟨x, hx, hxt⟩ :=
    eval_minpoly_lift P t (MvPolynomial.aeval y) z hz
  have hxy : π x = y := funext fun i => by
    have h := hx (MvPolynomial.X i)
    change ((quotientEval P x).toRingHom.comp (algebraMap R A)) (MvPolynomial.X i) =
      MvPolynomial.aeval y (MvPolynomial.X i) at h
    rwa [hcomp, MvPolynomial.eval_X, MvPolynomial.aeval_X] at h
  have hxS : x ∈ S := avoid x (hxy.symm ▸ hby)
  refine ⟨F x, ⟨x, hxS, rfl⟩, ?_⟩
  change max (dist (π v) (π x)) (dist (quotientEval P v t) (quotientEval P x t)) < ε
  rw [hxy, hxt, max_lt_iff]
  exact ⟨by simpa only [Metric.mem_ball, dist_comm] using hdist, hzdist⟩

open OMA.S_mo_383039

private theorem basicOpen_of_vanishingIdeal_closure {n : ℕ} {S : Set (Fin n → ℂ)}
    {p : MvPolynomial (Fin n) ℂ}
    (hS : S = {x ∈ MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ S) |
      MvPolynomial.eval x p ≠ 0}) :
    MvPolynomial.zeroLocus ℂ (MvPolynomial.vanishingIdeal ℂ S) ⊆ closure S := by
  intro x hx
  let J := MvPolynomial.vanishingIdeal ℂ S
  have hle : J ≤ MvPolynomial.vanishingIdeal ℂ {x} :=
    fun f hf => (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).mpr (hx f hf)
  let : (MvPolynomial.vanishingIdeal ℂ {x}).IsMaximal :=
    MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mpr ⟨x, rfl⟩
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le hle
  let : P.IsPrime := hP.isPrime
  have hp : p ∉ P := by
    intro hpP
    obtain ⟨q, hq, hpq⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hP hpP
    apply hq
    intro y hy
    have hpy : MvPolynomial.eval y p ≠ 0 := (hS ▸ hy).2
    have he := hpq y hy
    change MvPolynomial.eval y (p * q) = 0 at he
    change MvPolynomial.eval y q = 0
    exact (mul_eq_zero.mp (by simpa only [map_mul] using he)).resolve_left hpy
  have hxP : x ∈ MvPolynomial.zeroLocus ℂ P := fun f hf =>
    (MvPolynomial.mem_vanishingIdeal_singleton_iff x f).mp (hPx hf)
  have hd := prime_locus_basicOpen_dense P p hp (⟨x, hxP⟩ : MvPolynomial.zeroLocus ℂ P)
  refine closure_mono ?_ (mem_closure_image continuous_subtype_val.continuousAt hd)
  rintro y ⟨z, hz, rfl⟩
  rw [hS]
  exact ⟨fun f hf => z.property f (hP.le hf), hz⟩

private theorem reciprocal_relation {n : ℕ} {V : Set (Fin n → ℂ)}
    {I : Ideal (MvPolynomial (Fin n) ℂ)} (hV : V = MvPolynomial.zeroLocus ℂ I)
    (v : V) (g h : CoordinateRing V) (M : ℝ)
    (hM : ∀ᶠ w in 𝓝 v, evalAt w h ≠ 0 → ‖evalAt w g / evalAt w h‖ ≤ M) :
    ∃ p : (CoordinateRing V)[X], evalAt v p.leadingCoeff ≠ 0 ∧
      ∀ w : V, evalAt w h ≠ 0 →
        p.eval₂ (evalAt w) (evalAt w g / evalAt w h) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective g
  obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective h
  let G' := Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V) G
  let H' := Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ V) H
  let S : Set (Fin (n + 1) → ℂ) :=
    {x | ∃ w : V, evalAt w G' ≠ 0 ∧ evalAt w H' ≠ 0 ∧
      Fin.cons (evalAt w H' / evalAt w G') w.val = x}
  let J := MvPolynomial.vanishingIdeal ℂ S
  have hre (x : Fin (n + 1) → ℂ) (Q : MvPolynomial (Fin n) ℂ) :
      MvPolynomial.eval x (MvPolynomial.rename Fin.succ Q) = MvPolynomial.eval (x ∘ Fin.succ) Q :=
    MvPolynomial.eval_rename Fin.succ x Q
  have hS : S = {x ∈ MvPolynomial.zeroLocus ℂ J |
      MvPolynomial.eval x (MvPolynomial.rename Fin.succ (G * H)) ≠ 0} := by
    ext x
    constructor
    · rintro ⟨w, hg, hh, rfl⟩
      refine ⟨fun Q hQ => hQ _ ⟨w, hg, hh, rfl⟩, ?_⟩
      rw [hre, map_mul]
      exact mul_ne_zero hg hh
    · rintro ⟨hx, hxy⟩
      have hy : x ∘ Fin.succ ∈ V := by
        rw [hV]
        intro Q hQ
        change MvPolynomial.eval (x ∘ Fin.succ) Q = 0
        rw [← hre x Q]
        apply hx
        rintro _ ⟨w, _, _, rfl⟩
        change MvPolynomial.eval _ (MvPolynomial.rename Fin.succ Q) = 0
        rw [hre]
        exact ((Set.ext_iff.mp hV w.val).mp w.property) Q hQ
      let w : V := ⟨x ∘ Fin.succ, hy⟩
      rw [hre, map_mul] at hxy
      have hg : evalAt w G' ≠ 0 := left_ne_zero_of_mul hxy
      have hh : evalAt w H' ≠ 0 := right_ne_zero_of_mul hxy
      have hr : MvPolynomial.X 0 * MvPolynomial.rename Fin.succ G -
          MvPolynomial.rename Fin.succ H ∈ J := by
        rintro _ ⟨u, hgu, _, rfl⟩
        change MvPolynomial.eval _ (_ - _) = 0
        simp only [map_sub, map_mul, MvPolynomial.eval_X, hre, Fin.cons_zero]
        change evalAt u H' / evalAt u G' * evalAt u G' - evalAt u H' = 0
        rw [div_mul_cancel₀ _ hgu, sub_self]
      have hz := hx _ hr
      change MvPolynomial.eval x (_ - _) = 0 at hz
      simp only [map_sub, map_mul, MvPolynomial.eval_X, hre, sub_eq_zero] at hz
      refine ⟨w, hg, hh, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact (div_eq_iff hg).mpr hz.symm
      · rfl
  let x₀ : Fin (n + 1) → ℂ := Fin.cons 0 v.val
  have hcl : x₀ ∉ closure S := by
    intro hx
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hM
    let C := max M 0 + 1
    have hC : 0 < C := by dsimp [C]; positivity
    let ε := min δ (1 / C)
    have hε : 0 < ε := lt_min hδ (one_div_pos.mpr hC)
    obtain ⟨_, ⟨w, hg, hh, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hx ε hε
    have hδw : w ∈ Metric.ball v δ := by
      rw [Metric.mem_ball, dist_comm]
      change dist v.val w.val < δ
      apply (dist_pi_lt_iff hδ).mpr
      intro i
      exact (dist_le_pi_dist _ _ i.succ).trans_lt (hdist.trans_le (min_le_left _ _))
    have hbound := hball hδw hh
    have hsmall : ‖evalAt w H' / evalAt w G'‖ < 1 / C := by
      have h := (dist_le_pi_dist _ _ (0 : Fin (n + 1))).trans_lt (hdist.trans_le (min_le_right _ _))
      simpa only [x₀, Fin.cons_zero, dist_zero_left] using h
    have hprod : ‖evalAt w H' / evalAt w G'‖ * ‖evalAt w G' / evalAt w H'‖ = 1 := by
      have he : (evalAt w H' * evalAt w G') / (evalAt w G' * evalAt w H') = 1 :=
        (div_eq_one_iff_eq (mul_ne_zero hg hh)).mpr (mul_comm _ _)
      rw [← norm_mul, div_mul_div_comm, he, norm_one]
    have hMC : ‖evalAt w G' / evalAt w H'‖ ≤ C :=
      hbound.trans ((le_max_left _ _).trans (by dsimp [C]; linarith))
    have ht := mul_le_mul_of_nonneg_left hMC (norm_nonneg (evalAt w H' / evalAt w G'))
    rw [hprod] at ht
    exact (not_lt_of_ge ht) ((lt_div_iff₀ hC).mp hsmall)
  have hnot : x₀ ∉ MvPolynomial.zeroLocus ℂ J :=
    fun hx => hcl (basicOpen_of_vanishingIdeal_closure hS hx)
  obtain ⟨Q, hQ, hQv⟩ : ∃ Q ∈ J, MvPolynomial.eval x₀ Q ≠ 0 := by
    by_contra! h
    exact hnot h
  let p : (CoordinateRing V)[X] :=
    (MvPolynomial.finSuccEquiv ℂ n Q).map (Ideal.Quotient.mk _)
  have he (w : V) (z : ℂ) :
      p.eval₂ (evalAt w) z = MvPolynomial.eval (Fin.cons z w.val) Q := by
    rw [Polynomial.eval₂_map]
    change (MvPolynomial.finSuccEquiv ℂ n Q).eval₂ (MvPolynomial.eval w.val) z = _
    have he' := MvPolynomial.eval_polynomial_eval_finSuccEquiv (x := w.val) Q (MvPolynomial.C z)
    rw [Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, MvPolynomial.eval_C] at he'
    exact he'
  have hc : evalAt v (p.coeff 0) ≠ 0 := by
    have h := he v 0
    rw [Polynomial.eval₂_at_zero] at h
    exact h.trans_ne hQv
  refine ⟨p.reverse * Polynomial.X, ?_, ?_⟩
  · have hc' : p.coeff 0 ≠ 0 := fun h => hc ((congrArg (evalAt v) h).trans (map_zero _))
    rwa [Polynomial.leadingCoeff_mul_X, Polynomial.reverse_leadingCoeff,
      Polynomial.trailingCoeff_eq_coeff_zero hc']
  · intro w hh
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X]
    by_cases hg : evalAt w G' = 0
    · rw [hg, zero_div, mul_zero]
    have hz := hQ _ (show Fin.cons (evalAt w H' / evalAt w G') w.val ∈ S from
      ⟨w, hg, hh, rfl⟩)
    change MvPolynomial.eval (Fin.cons (evalAt w H' / evalAt w G') w.val) Q = 0 at hz
    rw [← he] at hz
    let := invertibleOfNonzero (div_ne_zero hh hg)
    have hr := (Polynomial.eval₂_reverse_eq_zero_iff (evalAt w)
      (evalAt w H' / evalAt w G') p).mpr hz
    rw [invOf_eq_inv, inv_div] at hr
    rw [hr, zero_mul]


open scoped nonZeroDivisors

private theorem eq_zero_of_minimal_primes {R : Type*} [CommRing R] [IsReduced R]
    {x : R} (hx : ∀ P ∈ minimalPrimes R, x ∈ P) : x = 0 := by
  have h : x ∈ sInf (⊥ : Ideal R).minimalPrimes := Ideal.mem_sInf.mpr (fun _ h => hx _ h)
  rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at h
  exact h

private theorem regular_of_avoids_minimal {R : Type*} [CommRing R] [IsReduced R]
    {x : R} (hx : ∀ P ∈ minimalPrimes R, x ∉ P) : x ∈ R⁰ := by
  rw [mem_nonZeroDivisors_iff_left]
  intro y hy
  apply eq_zero_of_minimal_primes
  intro P hP
  exact (hP.isPrime.mem_or_mem (hy ▸ P.zero_mem)).resolve_left (hx P hP)

private theorem component_separation {R : Type*} [CommRing R] [IsNoetherianRing R]
    (m : Ideal R) [m.IsPrime] :
    ∃ s e : R, s ∉ m ∧ e ∈ m ∧
      (∀ P ∈ minimalPrimes R, P ≤ m → e ∈ P) ∧
      (∀ P ∈ minimalPrimes R, ¬ P ≤ m → s ∈ P ∧ e ∉ P) := by
  classical
  let keep : Set (Ideal R) := {P ∈ minimalPrimes R | P ≤ m}
  let drop : Set (Ideal R) := {P ∈ minimalPrimes R | ¬ P ≤ m}
  have hfin := minimalPrimes.finite_of_isNoetherianRing (R := R)
  have hd : drop.Finite := hfin.subset fun _ hp => hp.1
  have hk : keep.Finite := hfin.subset fun _ hp => hp.1
  have choose_s (P : Ideal R) (hP : P ∈ drop) : ∃ s ∈ P, s ∉ m := by
    by_contra! h
    exact hP.2 h
  let factor (P : Ideal R) := if hP : P ∈ drop then (choose_s P hP).choose else 1
  let s := ∏ P ∈ hd.toFinset, factor P
  have hs : s ∉ m := by
    intro h
    obtain ⟨P, hP, hf⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    have hPd := hd.mem_toFinset.mp hP
    apply (choose_s P hPd).choose_spec.2
    simpa [factor, hPd] using hf
  have hsP (P : Ideal R) (hP : P ∈ drop) : s ∈ P := by
    let : P.IsPrime := hP.1.isPrime
    exact Ideal.IsPrime.prod_mem_iff.mpr ⟨P, hd.mem_toFinset.mpr hP, by
      simpa [factor, hP] using (choose_s P hP).choose_spec.1⟩
  let K := sInf keep
  have avoid_one (P : Ideal R) (hP : P ∈ drop) : ¬ K ≤ P := by
    let : P.IsPrime := hP.1.isPrime
    have choose_e (Q : Ideal R) (hQ : Q ∈ keep) : ∃ e ∈ Q, e ∉ P := by
      by_contra! h
      have eq : Q = P := le_antisymm h (hP.1.2 hQ.1.1 h)
      exact hP.2 (eq ▸ hQ.2)
    let factor_e (Q : Ideal R) := if hQ : Q ∈ keep then (choose_e Q hQ).choose else 1
    let e := ∏ Q ∈ hk.toFinset, factor_e Q
    have heK : e ∈ K := by
      refine Ideal.mem_sInf.mpr fun Q hQ => ?_
      let : Q.IsPrime := hQ.1.isPrime
      exact Ideal.IsPrime.prod_mem_iff.mpr ⟨Q, hk.mem_toFinset.mpr hQ, by
        simpa [factor_e, hQ] using (choose_e Q hQ).choose_spec.1⟩
    intro h
    obtain ⟨Q, hQ, hf⟩ := Ideal.IsPrime.prod_mem_iff.mp (h heK)
    have hQk := hk.mem_toFinset.mp hQ
    exact (choose_e Q hQk).choose_spec.2 (by simpa [factor_e, hQk] using hf)
  have hK : ¬ (K : Set R) ⊆ ⋃ P ∈ drop, (P : Set R) := by
    intro h
    obtain ⟨P, hP, hKP⟩ :=
      (Ideal.subset_union_prime_finite hd (f := id) ⊥ ⊥ (fun P hP _ _ => hP.1.isPrime)).mp h
    exact avoid_one P hP hKP
  obtain ⟨e, heK, he⟩ := Set.not_subset.mp hK
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le (J := m) (show (⊥ : Ideal R) ≤ m from bot_le)
  have heP (Q : Ideal R) (hQ : Q ∈ keep) : e ∈ Q :=
    (Ideal.mem_sInf (s := keep)).mp heK hQ
  refine ⟨s, e, hs, hPm (heP P ⟨hP, hPm⟩),
    fun Q hQ hQm => heP Q ⟨hQ, hQm⟩, fun Q hQ hQm => ⟨hsP Q ⟨hQ, hQm⟩, ?_⟩⟩
  intro heQ
  exact he (Set.mem_iUnion₂.mpr ⟨Q, ⟨hQ, hQm⟩, heQ⟩)

section

variable {R : Type*} [CommRing R] (m : Ideal R) [m.IsPrime]

private abbrev RL := Localization.AtPrime m
private abbrev RT := FractionRing (RL m)

private noncomputable def localFractionMap : FractionRing R →+* RT m :=
  IsLocalization.lift (M := R⁰)
    (g := (algebraMap (RL m) (RT m)).comp (algebraMap R (RL m)))
    (fun h => IsLocalization.map_units (RT m) (M := (RL m)⁰)
      ⟨_, IsLocalization.nonZeroDivisors_le_comap m.primeCompl (S := RL m) h.property⟩)

private theorem localFractionMap_on_base (r : R) :
    localFractionMap m (algebraMap R (FractionRing R) r) =
      algebraMap (RL m) (RT m) (algebraMap R (RL m) r) := by
  exact IsLocalization.lift_eq _ r

private theorem localFractionMap_spec (g : R) (h : R⁰) :
    localFractionMap m (IsLocalization.mk' (FractionRing R) g h) *
      algebraMap (RL m) (RT m) (algebraMap R (RL m) h) =
      algebraMap (RL m) (RT m) (algebraMap R (RL m) g) := by
  simpa only [map_mul, localFractionMap_on_base] using
    congrArg (localFractionMap m) (IsLocalization.mk'_spec (FractionRing R) g h)

private theorem local_avoids_minimal {P : Ideal R} (hP : P ∈ minimalPrimes R) (hm : P ≤ m)
    {t : R} (ht : algebraMap R (RL m) t ∈ (RL m)⁰) : t ∉ P := by
  have hD : Disjoint (m.primeCompl : Set R) (P : Set R) :=
    Set.disjoint_left.mpr fun _ hs hP' => hs (hm hP')
  have hmap := IsLocalization.under_map_of_isPrime_disjoint m.primeCompl (RL m) hP.isPrime hD
  have hP' : P.map (algebraMap R (RL m)) ∈ minimalPrimes (RL m) := by
    change P.map (algebraMap R (RL m)) ∈ (⊥ : Ideal (RL m)).minimalPrimes
    rw [← Ideal.map_bot (f := algebraMap R (RL m)),
      IsLocalization.minimalPrimes_map m.primeCompl, Set.mem_preimage, hmap]
    exact hP
  intro he
  exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (Ideal.mem_map_of_mem _ he) hP' ht

variable [IsReduced R] [IsNoetherianRing R]

private theorem localFractionMap_surjective : Function.Surjective (localFractionMap m) := by
  intro x
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (M := (RL m)⁰) (S := RT m) x
  obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective (M := m.primeCompl) (S := RL m) a
  obtain ⟨⟨t, w⟩, hw⟩ := IsLocalization.mk'_surjective (M := m.primeCompl) (S := RL m) b.val
  change IsLocalization.mk' (RL m) t w = b.val at hw
  let l := algebraMap R (RL m)
  let i := algebraMap (RL m) (RT m)
  have ht : l t ∈ (RL m)⁰ := by
    rw [← IsLocalization.mk'_spec (RL m) t w, hw]
    exact mul_mem b.property (IsUnit.mem_nonZeroDivisors (IsLocalization.map_units (RL m) w))
  obtain ⟨s, e, hs, he, hkeep, hdrop⟩ := component_separation m
  have hse : s * e = 0 := eq_zero_of_minimal_primes fun P hP => by
    by_cases hm : P ≤ m
    · exact P.mul_mem_left _ (hkeep P hP hm)
    · exact P.mul_mem_right _ (hdrop P hP hm).1
  have hel : l e = 0 :=
    (IsLocalization.map_eq_zero_iff m.primeCompl (RL m) e).mpr ⟨⟨s, hs⟩, hse⟩
  let d := s * (t * (u : R)) + e
  have hd : d ∈ R⁰ := regular_of_avoids_minimal fun P hP => by
    by_cases hm : P ≤ m
    · intro h
      have h' : s * (t * (u : R)) ∈ P := (P.add_mem_iff_left (hkeep P hP hm)).mp h
      exact (hP.isPrime.mem_or_mem h').elim (fun h => hs (hm h)) fun h =>
        (hP.isPrime.mem_or_mem h).elim (local_avoids_minimal m hP hm ht)
          (fun h => u.property (hm h))
    · obtain ⟨hsP, heP⟩ := hdrop P hP hm
      exact fun h => heP ((P.add_mem_iff_right (P.mul_mem_right _ hsP)).mp h)
  have hld : l d = l s * (l t * l u) := by
    change l (s * (t * (u : R)) + e) = _
    rw [map_add, map_mul, map_mul, hel, add_zero]
  let x := IsLocalization.mk' (RT m) (IsLocalization.mk' (RL m) r u) b
  refine ⟨IsLocalization.mk' (FractionRing R) (s * (r * (w : R))) ⟨d, hd⟩, ?_⟩
  have ht' : l t = b.val * l w := (IsLocalization.mk'_spec (RL m) t w).symm.trans (by rw [hw])
  have hr' : IsLocalization.mk' (RL m) r u * l u = l r := IsLocalization.mk'_spec (RL m) r u
  have hx : x * i b.val = i (IsLocalization.mk' (RL m) r u) := IsLocalization.mk'_spec (RT m) _ b
  have hd' : x * i (l d) = i (l (s * (r * (w : R)))) := by
    rw [hld, ht']
    simp only [map_mul]
    calc
      x * (i (l s) * (i b.val * i (l w) * i (l u))) =
        i (l s) * ((x * i b.val * i (l u)) * i (l w)) := by ring
      _ = i (l s) * (i (l r) * i (l w)) := by rw [hx, ← map_mul i, hr']
  have hunit : IsUnit (i (l d)) := IsLocalization.map_units (RT m) (M := (RL m)⁰)
      ⟨_, IsLocalization.nonZeroDivisors_le_comap m.primeCompl (S := RL m) hd⟩
  exact hunit.mul_right_cancel ((localFractionMap_spec m _ ⟨d, hd⟩).trans hd'.symm)

private theorem localFractionMap_regular_iff (f : FractionRing R) :
    (∃ (g : R) (h : R⁰), IsLocalization.mk' (FractionRing R) g h = f ∧ h.val ∉ m) ↔
      ∃ a : RL m, algebraMap (RL m) (RT m) a = localFractionMap m f := by
  let l := algebraMap R (RL m)
  let i := algebraMap (RL m) (RT m)
  constructor
  · rintro ⟨g, h, rfl, hm⟩
    let h' : m.primeCompl := ⟨h.val, hm⟩
    refine ⟨IsLocalization.mk' (RL m) g h', ?_⟩
    have hu : IsUnit (i (l h)) :=
      (IsLocalization.map_units (RL m) h').map i
    apply hu.mul_right_cancel
    have hspec : i (IsLocalization.mk' (RL m) g h') * i (l h) = i (l g) := by
      simpa only [map_mul] using congrArg i (IsLocalization.mk'_spec (RL m) g h')
    exact hspec.trans (localFractionMap_spec m g h).symm
  · rintro ⟨a, ha⟩
    obtain ⟨⟨g, h⟩, rfl⟩ := IsLocalization.mk'_surjective (M := R⁰) (S := FractionRing R) f
    obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective (M := m.primeCompl) (S := RL m) a
    have hgl : IsLocalization.mk' (RL m) r u * l h = l g := by
      apply IsFractionRing.injective (RL m) (RT m)
      rw [map_mul, ha]
      exact localFractionMap_spec m g h
    have hrl : IsLocalization.mk' (RL m) r u * l u = l r :=
      IsLocalization.mk'_spec (RL m) r u
    have hu : l ((u : R) * g - (h : R) * r) = 0 := by
      rw [map_sub, map_mul, map_mul, ← hgl, ← hrl]
      ring
    obtain ⟨k, hk⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl (RL m) _).mp hu
    have hk' : (k : R) * ((u : R) * g) = (k : R) * ((h : R) * r) := by
      simpa only [mul_sub, sub_eq_zero] using hk
    obtain ⟨s, e, hs, he, hkeep, hdrop⟩ := component_separation m
    let d := s * ((k : R) * (u : R)) + e * (h : R)
    have hdm : d ∉ m := by
      intro hd
      have hp : s * ((k : R) * (u : R)) ∈ m :=
        (m.add_mem_iff_left (m.mul_mem_right _ he)).mp hd
      exact (‹m.IsPrime›.mem_or_mem hp).elim hs fun hku =>
        (‹m.IsPrime›.mem_or_mem hku).elim k.property u.property
    have hd : d ∈ R⁰ := regular_of_avoids_minimal fun P hP => by
      by_cases hm : P ≤ m
      · exact fun hd => hdm (hm hd)
      · obtain ⟨hsP, heP⟩ := hdrop P hP hm
        intro hd
        have hp : e * (h : R) ∈ P := (P.add_mem_iff_right (P.mul_mem_right _ hsP)).mp hd
        exact (hP.isPrime.mem_or_mem hp).elim heP
          (fun h' => notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h' hP h.property)
    let b := s * ((k : R) * r) + e * g
    refine ⟨b, ⟨d, hd⟩, IsLocalization.mk'_eq_iff_eq'.mpr ?_, hdm⟩
    apply congrArg (algebraMap R (FractionRing R))
    change b * (h : R) = g * d
    calc
      b * (h : R) = s * ((k : R) * ((h : R) * r)) + (e * (h : R)) * g := by dsimp [b]; ring
      _ = g * d := by rw [← hk']; dsimp [d]; ring

end

private theorem integral_of_unit_leading {L T : Type*} [CommRing L] [CommRing T] [Algebra L T]
    (p : L[X]) (x : T) (hu : IsUnit p.leadingCoeff)
    (hz : p.aeval x = 0) : IsIntegral L x := by
  have hi := isIntegral_leadingCoeff_smul p x hz
  rw [Algebra.smul_def] at hi
  obtain ⟨u, hu⟩ := hu
  have hh : IsIntegral L (algebraMap L T (↑u⁻¹ : L) * (algebraMap L T p.leadingCoeff * x)) :=
    isIntegral_algebraMap.mul hi
  rwa [← hu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at hh

private theorem monic_local_relation {R L T : Type*} [CommRing R] [CommRing L] [CommRing T]
    [Algebra R L] [Algebra L T] [Algebra R T] [IsScalarTower R L T]
    (S : Submonoid R) [IsLocalization S L] (x : T) (hx : IsIntegral L x) :
    ∃ s : S, ∃ p : R[X], p.Monic ∧
      p.eval₂ ((algebraMap L T).comp (algebraMap R L))
        (algebraMap L T (algebraMap R L s.val) * x) = 0 := by
  obtain ⟨s, p, hp, he⟩ := hx.exists_multiple_integral_of_isLocalization S x
  refine ⟨s, p, hp, ?_⟩
  simpa only [Polynomial.aeval_def, Submonoid.smul_def, Algebra.smul_def,
    IsScalarTower.algebraMap_eq R L T, RingHom.comp_apply] using he

section

variable {n : ℕ} {V : Set (Fin n → ℂ)}

private theorem coord_eq_zero {r : CoordinateRing V} (hr : ∀ w : V, evalAt w r = 0) :
    r = 0 := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro w hw
  exact hr ⟨w, hw⟩

private theorem coord_isReduced : IsReduced (CoordinateRing V) := by
  rw [isReduced_iff]
  intro r hr
  exact coord_eq_zero fun w => isNilpotent_iff_eq_zero.mp (hr.map (evalAt w))

private noncomputable def evalAway (h : CoordinateRing V) (w : V) (hw : evalAt w h ≠ 0) :
    Localization.Away h →+* ℂ :=
  IsLocalization.Away.lift h (g := evalAt w) (isUnit_iff_ne_zero.mpr hw)

private theorem evalAway_base (h : CoordinateRing V) (w : V) (hw : evalAt w h ≠ 0)
    (r : CoordinateRing V) : evalAway h w hw (algebraMap _ _ r) = evalAt w r :=
  IsLocalization.Away.lift_eq h _ r

private theorem evalAway_comp (h : CoordinateRing V) (w : V) (hw : evalAt w h ≠ 0) :
    (evalAway h w hw).comp (algebraMap _ _) = evalAt w :=
  IsLocalization.Away.lift_comp h _

private noncomputable def awayFraction (g h : CoordinateRing V) : Localization.Away h :=
  IsLocalization.mk' _ g ⟨h, Submonoid.mem_powers h⟩

private theorem evalAway_fraction (g h : CoordinateRing V) (w : V) (hw : evalAt w h ≠ 0) :
    evalAway h w hw (awayFraction g h) = evalAt w g / evalAt w h := by
  apply (eq_div_iff hw).mpr
  simpa only [awayFraction, map_mul, evalAway_base] using congrArg (evalAway h w hw)
    (IsLocalization.mk'_spec (Localization.Away h) g ⟨h, Submonoid.mem_powers h⟩)

private theorem away_eq_zero {h : CoordinateRing V} (hn : h ∈ (CoordinateRing V)⁰)
    (x : Localization.Away h) (hx : ∀ (w : V) (hw : evalAt w h ≠ 0), evalAway h w hw x = 0) :
    x = 0 := by
  obtain ⟨⟨r, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (M := Submonoid.powers h) (S := Localization.Away h) x
  change IsLocalization.mk' (Localization.Away h) r s = 0
  have hhr : h * r = 0 := coord_eq_zero fun w => by
    rw [map_mul]
    by_cases hw : evalAt w h = 0
    · rw [hw, zero_mul]
    · have he := congrArg (evalAway h w hw) (IsLocalization.mk'_spec (Localization.Away h) r s)
      have hzero : evalAway h w hw (IsLocalization.mk' (Localization.Away h) r s) = 0 := hx w hw
      rw [map_mul, hzero, zero_mul, evalAway_base] at he
      rw [← he, mul_zero]
  have hr := mem_nonZeroDivisors_iff_left.mp hn r hhr
  rw [hr, IsLocalization.mk'_zero]

private noncomputable def awayToLocalTotal (v : V) (h : (CoordinateRing V)⁰) :
    Localization.Away h.val →+* FractionRing (LocalRingAt v) :=
  IsLocalization.Away.lift h.val
    (g := (algebraMap (LocalRingAt v) (FractionRing (LocalRingAt v))).comp
      (algebraMap (CoordinateRing V) (LocalRingAt v)))
    (IsLocalization.map_units (FractionRing (LocalRingAt v)) (M := (LocalRingAt v)⁰)
      ⟨_, IsLocalization.nonZeroDivisors_le_comap (pointIdeal v).primeCompl
        (S := LocalRingAt v) h.property⟩)

private theorem awayToLocalTotal_base (v : V) (h : (CoordinateRing V)⁰) (r : CoordinateRing V) :
    awayToLocalTotal v h (algebraMap _ _ r) =
      algebraMap (LocalRingAt v) (FractionRing (LocalRingAt v))
        (algebraMap (CoordinateRing V) (LocalRingAt v) r) :=
  IsLocalization.Away.lift_eq h.val _ r

private theorem awayToLocalTotal_fraction (v : V) (g : CoordinateRing V) (h : (CoordinateRing V)⁰) :
    awayToLocalTotal v h (awayFraction g h.val) =
      localFractionMap (pointIdeal v) (IsLocalization.mk' _ g h) := by
  let l := algebraMap (CoordinateRing V) (LocalRingAt v)
  let i := algebraMap (LocalRingAt v) (FractionRing (LocalRingAt v))
  have hu : IsUnit (i (l h.val)) :=
    IsLocalization.map_units (FractionRing (LocalRingAt v)) (M := (LocalRingAt v)⁰)
      ⟨_, IsLocalization.nonZeroDivisors_le_comap (pointIdeal v).primeCompl
        (S := LocalRingAt v) h.property⟩
  apply hu.mul_right_cancel
  have he := congrArg (awayToLocalTotal v h) (IsLocalization.mk'_spec
    (Localization.Away h.val) g ⟨h.val, Submonoid.mem_powers h.val⟩)
  have hspec : awayToLocalTotal v h (awayFraction g h.val) * i (l h.val) = i (l g) := by
    simpa only [map_mul, awayFraction, awayToLocalTotal_base] using he
  exact hspec.trans (localFractionMap_spec (pointIdeal v) g h).symm

set_option maxHeartbeats 800000 in
private theorem bounded_integral_local {I : Ideal (MvPolynomial (Fin n) ℂ)}
    (hV : V = MvPolynomial.zeroLocus ℂ I) (v : V) (f : FractionRing (CoordinateRing V))
    (hf : BoundedNear v f) :
    IsIntegral (LocalRingAt v) (localFractionMap (pointIdeal v) f) := by
  obtain ⟨g, h, M, rfl, hM⟩ := hf
  obtain ⟨p, hp, hroot⟩ := reciprocal_relation hV v g h.val M hM
  let a := awayFraction g h.val
  let A := Localization.Away h.val
  let L := LocalRingAt v
  let T := FractionRing L
  let l := algebraMap (CoordinateRing V) L
  let i := algebraMap L T
  have hz : p.eval₂ (algebraMap (CoordinateRing V) A) a = 0 := by
    apply away_eq_zero h.property
    intro w hw
    rw [Polynomial.hom_eval₂, evalAway_comp, evalAway_fraction]
    exact hroot w hw
  have hza := congrArg (awayToLocalTotal v h) hz
  rw [map_zero, Polynomial.hom_eval₂, awayToLocalTotal_fraction] at hza
  have hcomp : (awayToLocalTotal v h).comp (algebraMap (CoordinateRing V) A) = i.comp l :=
    RingHom.ext (awayToLocalTotal_base v h)
  rw [hcomp] at hza
  let x := localFractionMap (pointIdeal v) (IsLocalization.mk' _ g h)
  have hu : IsUnit (l p.leadingCoeff) :=
    IsLocalization.map_units L (M := (pointIdeal v).primeCompl) ⟨p.leadingCoeff, hp⟩
  have hroot' : (p.map l).aeval x = 0 := by
    change (p.map l).eval₂ i x = 0
    rwa [Polynomial.eval₂_map]
  have hlu : IsUnit (p.map l).leadingCoeff := by
    rwa [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero l hu.ne_zero]
  exact integral_of_unit_leading (L := L) (T := T) (p.map l) x hlu hroot'

private theorem integral_local_bounded (v : V) (f : FractionRing (CoordinateRing V))
    (hf : IsIntegral (LocalRingAt v) (localFractionMap (pointIdeal v) f)) :
    BoundedNear v f := by
  let R := CoordinateRing V
  let L := LocalRingAt v
  let T := FractionRing L
  let m := pointIdeal v
  let l := algebraMap R L
  let i := algebraMap L T
  obtain ⟨s, p, hp, hroot⟩ :=
    monic_local_relation (L := L) (T := T) m.primeCompl (localFractionMap m f) hf
  obtain ⟨⟨g, h⟩, rfl⟩ := IsLocalization.mk'_surjective (M := R⁰) (S := FractionRing R) f
  let A := Localization.Away h.val
  let a := awayFraction g h.val
  let q := p.eval₂ (algebraMap R A) (algebraMap R A s.val * a)
  have hq : awayToLocalTotal v h q = 0 := by
    change awayToLocalTotal v h (p.eval₂ (algebraMap R A) (algebraMap R A s.val * a)) = 0
    have hcomp : (awayToLocalTotal v h).comp (algebraMap R A) = i.comp l :=
      RingHom.ext (awayToLocalTotal_base v h)
    rw [Polynomial.hom_eval₂, hcomp, map_mul, awayToLocalTotal_base, awayToLocalTotal_fraction]
    exact hroot
  obtain ⟨⟨r, d⟩, hd⟩ := IsLocalization.mk'_surjective (M := Submonoid.powers h.val) (S := A) q
  change IsLocalization.mk' A r d = q at hd
  have hr : l r = 0 := by
    have he := congrArg (awayToLocalTotal v h) (IsLocalization.mk'_spec A r d)
    rw [map_mul, hd, hq, zero_mul, awayToLocalTotal_base] at he
    exact IsFractionRing.injective L T (he.symm.trans (map_zero i).symm)
  obtain ⟨k, hk⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl L r).mp hr
  have hps (w : V) (hw : evalAt w h.val ≠ 0) (hkw : evalAt w k.val ≠ 0) :
      p.eval₂ (evalAt w) (evalAt w s.val * (evalAt w g / evalAt w h.val)) = 0 := by
    have hwr : evalAt w r = 0 := by
      have he := congrArg (evalAt w) hk
      rw [map_mul, map_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hkw
    have he := congrArg (evalAway h.val w hw) (IsLocalization.mk'_spec A r d)
    rw [map_mul, hd] at he
    have her : evalAway h.val w hw (algebraMap R A r) = 0 :=
      (evalAway_base h.val w hw r).trans hwr
    rw [her] at he
    have he' : evalAway h.val w hw q = 0 :=
      (mul_eq_zero.mp he).resolve_right ((IsLocalization.map_units A d).map (evalAway h.val w hw)).ne_zero
    change evalAway h.val w hw (p.eval₂ (algebraMap R A) (algebraMap R A s.val * a)) = 0 at he'
    rwa [Polynomial.hom_eval₂, evalAway_comp, map_mul, evalAway_base, evalAway_fraction] at he'
  let δ := ‖evalAt v s.val‖ / 2
  have hs : evalAt v s.val ≠ 0 := s.property
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr hs)
  have hsmall : ∀ᶠ w in 𝓝 v, δ < ‖evalAt w s.val‖ :=
    (eval_continuous s.val).norm.continuousAt.eventually (eventually_gt_nhds
      (half_lt_self (norm_pos_iff.mpr hs)))
  have hkn : ∀ᶠ w in 𝓝 v, evalAt w k.val ≠ 0 :=
    (eval_continuous k.val).continuousAt.eventually (isOpen_ne.mem_nhds k.property)
  let B : V → ℝ := fun w => ((p.map (evalAt w)).cauchyBound : ℝ)
  have hB : Continuous B := NNReal.continuous_coe.comp
    (continuous_monic_bound evalAt eval_continuous hp)
  have hBn : ∀ᶠ w in 𝓝 v, B w < B v + 1 :=
    hB.continuousAt.eventually (eventually_lt_nhds (lt_add_one _))
  refine ⟨g, h, (B v + 1) / δ, rfl, ?_⟩
  filter_upwards [hsmall, hkn, hBn] with w hsw hkw hBw hw
  have hroot' : (p.map (evalAt w)).IsRoot (evalAt w s.val * (evalAt w g / evalAt w h.val)) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    exact hps w hw hkw
  have hcb : ‖evalAt w s.val * (evalAt w g / evalAt w h.val)‖ < B w :=
    NNReal.coe_lt_coe.mpr (hroot'.norm_lt_cauchyBound (hp.map (evalAt w)).ne_zero)
  rw [norm_mul] at hcb
  apply (le_div_iff₀ hδ).mpr
  calc
    _ ≤ ‖evalAt w s.val‖ * ‖evalAt w g / evalAt w h.val‖ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hsw.le (norm_nonneg _)
    _ ≤ B v + 1 := (hcb.trans hBw).le

end

theorem OMA.solution : type_of% @OMA.S_mo_383039.main := by
  intro n V hV v
  let : IsReduced (CoordinateRing V) := coord_isReduced
  let m := pointIdeal v
  rw [isIntegrallyClosed_iff (FractionRing (LocalRingAt v))]
  constructor
  · intro h x hx
    obtain ⟨f, rfl⟩ := localFractionMap_surjective m x
    exact (localFractionMap_regular_iff m f).mp (h f (integral_local_bounded v f hx))
  · intro h f hf
    obtain ⟨I, hI⟩ := hV
    exact (localFractionMap_regular_iff m f).mpr (h (bounded_integral_local hI v f hf))
