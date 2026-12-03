import OMAStatements.S_mo_500004

/- Crux. For all n : ℕ, Ω : Set (E n), M L : ℝ, z : E n, l : ℕ,
p : Fin (l+1) → E n, c : Fin l → E n, and r : Fin l → ℝ, assume
M > 0, L ≥ 1 and dist z (p 0) ≤ L * infDist (p 0) (frontier Ω).
For every i : Fin l put Bᵢ = ball (c i) (r i) and assume r i > 0,
p i.castSucc ∈ Bᵢ, p i.succ ∈ Bᵢ, Bᵢ ⊆ Ω, and
r i / M < ballClearance Ω Bᵢ < r i * M. Put Q = M * (M + 2) + 2*M + 1.
Then for every i : Fin l, infDist z Bᵢ < L * Q^l * (M + 2) * r i.
The induction in Walk.anchorBound carries the entry point of the remaining
chain and multiplies its distance-to-depth ratio by Q at each step.
-/

namespace OMA.Mo500004

open Set Metric OMA.S_mo_500004

private noncomputable abbrev depth {n : ℕ} (Ω : Set (E n)) (x : E n) : ℝ :=
  infDist x (frontier Ω)

private def Good {n : ℕ} (Ω : Set (E n)) (M : ℝ) (c : E n) (r : ℝ) : Prop :=
  0 < r ∧ ball c r ⊆ Ω ∧ r / M < ballClearance Ω (ball c r) ∧
    ballClearance Ω (ball c r) < r * M

-- Each step carries the entry and exit points of one ball, so walks concatenate
-- at a common point even when the last and first balls differ.
private inductive Walk {X : Type*} [MetricSpace X] (P : X → ℝ → Prop) :
    X → X → ℕ → Prop
  | nil (a : X) : Walk P a a 0
  | step {a p b : X} {l : ℕ} {c : X} {r : ℝ} :
      P c r → a ∈ ball c r → p ∈ ball c r → Walk P p b l → Walk P a b (l + 1)

private theorem Walk.map {X : Type*} [MetricSpace X] {P R : X → ℝ → Prop}
    {a b : X} {l : ℕ} (h : Walk P a b l) (f : ∀ c r, P c r → R c r) :
    Walk R a b l := by
  induction h with
  | nil a => exact .nil a
  | step hP ha hp _ ih => exact .step (f _ _ hP) ha hp ih

private theorem Walk.append {X : Type*} [MetricSpace X] {P : X → ℝ → Prop}
    {a b d : X} {l s : ℕ} (h : Walk P a b l) (g : Walk P b d s) :
    Walk P a d (l + s) := by
  induction h with
  | nil a => simpa using g
  | step hP ha hp _ ih =>
    rw [Nat.succ_add]
    exact .step hP ha hp (ih g)

private theorem Walk.reverse {X : Type*} [MetricSpace X] {P : X → ℝ → Prop}
    {a b : X} {l : ℕ} (h : Walk P a b l) : Walk P b a l := by
  induction h with
  | nil a => exact .nil a
  | step hP ha hp _ ih => exact ih.append (.step hP hp ha (.nil _))

private theorem Walk.cross {X : Type*} [MetricSpace X] {P : X → ℝ → Prop}
    {a b : X} {l : ℕ} (h : Walk P a b l) (S : X → Prop) (ha : S a) (hb : ¬ S b) :
    ∃ c r x y, P c r ∧ x ∈ ball c r ∧ y ∈ ball c r ∧ S x ∧ ¬ S y := by
  classical
  induction h with
  | nil => exact (hb ha).elim
  | @step a p b l c r hP hac hpc _ ih =>
    by_cases hp : S p
    · exact ih hp hb
    · exact ⟨c, r, a, p, hP, hac, hpc, ha, hp⟩

private def ChainData {X : Type*} [MetricSpace X] (P : X → ℝ → Prop)
    (a b : X) {m : ℕ} (c : Fin (m+1) → X) (r : Fin (m+1) → ℝ) : Prop :=
  a ∈ ball (c 0) (r 0) ∧ b ∈ ball (c (Fin.last m)) (r (Fin.last m)) ∧
    (∀ j : Fin m, (ball (c j.castSucc) (r j.castSucc) ∩
      ball (c j.succ) (r j.succ)).Nonempty) ∧ ∀ j, P (c j) (r j)

private theorem walkOfData {X : Type*} [MetricSpace X] {P : X → ℝ → Prop}
    {m : ℕ} {a b : X} {c : Fin (m+1) → X} {r : Fin (m+1) → ℝ}
    (h : ChainData P a b c r) : Walk P a b (m+1) := by
  induction m generalizing a with
  | zero =>
    exact .step (h.2.2.2 0) h.1 h.2.1 (.nil _)
  | succ m ih =>
    obtain ⟨p, hp, hp'⟩ := h.2.2.1 0
    have ht : ChainData P p b (fun i : Fin (m+1) => c i.succ)
        (fun i : Fin (m+1) => r i.succ) := by
      refine ⟨hp', h.2.1, ?_, fun j => h.2.2.2 j.succ⟩
      intro j
      exact h.2.2.1 j.succ
    exact .step (h.2.2.2 0) h.1 hp (ih ht)

private theorem Walk.toData {X : Type*} [MetricSpace X] {P : X → ℝ → Prop}
    {a b : X} {l : ℕ} (h : Walk P a b l) :
    ∀ m, l = m+1 → ∃ (c : Fin (m+1) → X) (r : Fin (m+1) → ℝ), ChainData P a b c r := by
  induction h with
  | nil => omega
  | @step a p b l c r hP ha hp _ ih =>
    intro m hm
    have heq : l = m := by omega
    subst l
    cases m with
    | zero =>
      rename_i tail
      cases tail
      exact ⟨fun _ => c, fun _ => r, ha, hp, Fin.elim0, fun _ => hP⟩
    | succ m =>
      obtain ⟨c', r', h⟩ := ih m rfl
      refine ⟨Fin.cons c c', Fin.cons r r', ?_, ?_, ?_, ?_⟩
      · simpa only [Fin.cons_zero] using ha
      · rw [← Fin.succ_last, Fin.cons_succ, Fin.cons_succ]
        exact h.2.1
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact ⟨p, hp, h.1⟩
        · simp only [Fin.castSucc_succ, Fin.cons_succ]
          exact h.2.2.1 i
      · intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simpa only [Fin.cons_zero] using hP
        · simpa only [Fin.cons_succ] using h.2.2.2 i

private theorem dist_in_ball {X : Type*} [MetricSpace X] {x y c : X} {r : ℝ}
    (hx : x ∈ ball c r) (hy : y ∈ ball c r) : dist x y < 2*r := by
  have ht := dist_triangle_right x y c
  have hx' := mem_ball.mp hx
  have hy' := mem_ball.mp hy
  linarith

private theorem good_depth {n : ℕ} {Ω : Set (E n)} {M : ℝ} {c x : E n} {r : ℝ}
    (h : Good Ω M c r) (hx : x ∈ ball c r) :
    r / M < depth Ω x ∧ depth Ω x < (M+2)*r := by
  have hB : BddBelow (range fun y : ball c r => depth Ω (y : E n)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact infDist_nonneg⟩
  have h₁ : ballClearance Ω (ball c r) ≤ depth Ω x := ciInf_le hB ⟨x, hx⟩
  haveI : Nonempty (ball c r) := ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt h.2.2.2
  have hd := dist_in_ball hx y.property
  have ht : depth Ω x ≤ depth Ω (y : E n) + dist x (y : E n) :=
    infDist_le_infDist_add_dist
  change depth Ω (y : E n) < r*M at hy
  constructor
  · exact h.2.2.1.trans_le h₁
  · linarith

private theorem Walk.anchorBound {n : ℕ} {Ω : Set (E n)} {M : ℝ} {a b z : E n}
    {l : ℕ} (h : Walk (Good Ω M) a b l) (hM : 0 < M) {L : ℝ} (hL : 1 ≤ L)
    (ha : dist z a ≤ L * depth Ω a) :
    Walk (fun c r => Good Ω M c r ∧
      infDist z (ball c r) < L * (M*(M+2)+2*M+1)^l * (M+2) * r) a b l := by
  let Q := M*(M+2)+2*M+1
  have hQ : 1 ≤ Q := by dsimp [Q]; nlinarith
  change Walk (fun c r => Good Ω M c r ∧
      infDist z (ball c r) < L * Q^l * (M+2) * r) a b l
  induction h generalizing L with
  | nil a => exact .nil a
  | @step a p b l c r hP hac hpc _ ih =>
    have hr : 0 < r := hP.1
    have hLQ : 1 ≤ L * Q := by nlinarith
    have ha' := (good_depth hP hac).2
    have stepBound (x : E n) (hx : x ∈ ball c r) :
        dist z x ≤ (L * Q) * depth Ω x := by
      have hx' := (div_lt_iff₀ hM).mp (good_depth hP hx).1
      have ht := dist_triangle z a x
      have hd := dist_in_ball hac hx
      have hmul := mul_lt_mul_of_pos_left ha' (by linarith : 0 < L)
      have hfac : 0 < L*(M+2)+2 := by positivity
      have hmul' := mul_lt_mul_of_pos_left hx' hfac
      have hnon : 0 ≤ depth Ω x := infDist_nonneg
      have hsub : (L*(M+2)+2)*M ≤ L*Q := by
        dsimp [Q]
        have := mul_nonneg (show 0 ≤ L-1 by linarith) hM.le
        linarith only [this, show 0 ≤ L by linarith]
      calc
        dist z x ≤ dist z a + dist a x := ht
        _ ≤ (L*(M+2)+2)*r := by linarith
        _ ≤ ((L*(M+2)+2)*M)*depth Ω x := by linarith
        _ ≤ (L*Q)*depth Ω x := mul_le_mul_of_nonneg_right hsub hnon
    have hbnd : infDist z (ball c r) < (L*Q)*(M+2)*r := by
      have hpos : 0 < L*Q := by linarith
      calc
        _ ≤ dist z a := infDist_le_dist_of_mem hac
        _ ≤ (L*Q)*depth Ω a := stepBound a hac
        _ < (L*Q)*(M+2)*r := by
          rw [mul_assoc (L*Q) (M+2) r]
          exact mul_lt_mul_of_pos_left ha' hpos
    have hpow : 1 ≤ Q^l := one_le_pow₀ hQ
    have hcoef : L*Q ≤ L*Q^(l+1) := by
      rw [pow_succ, ← mul_assoc]
      gcongr
      simpa using (mul_le_mul_of_nonneg_left hpow (show 0 ≤ L by linarith))
    have heq : L*Q^(l+1) = (L*Q)*Q^l := by rw [pow_succ]; ring
    refine Walk.step ?_ hac hpc ?_
    · exact ⟨hP, hbnd.trans_le (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcoef (by positivity)) hr.le)⟩
    · rw [heq]
      exact ih hLQ (stepBound p hpc)

private theorem Good.mono {n : ℕ} {Ω : Set (E n)} {M M' : ℝ} {c : E n} {r : ℝ}
    (h : Good Ω M c r) (hM : 0 < M) (hMM : M ≤ M') : Good Ω M' c r := by
  exact ⟨h.1, h.2.1,
    (div_le_div_of_nonneg_left h.1.le hM hMM).trans_lt h.2.2.1,
    h.2.2.2.trans_le (mul_le_mul_of_nonneg_left hMM h.1.le)⟩

private theorem powDistance (d ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ d < (2 : ℝ)^k * ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (d/ε) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k+1, by omega, (div_lt_iff₀ he).mp (hk.trans_le ?_)⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem starToHarnack {n : ℕ} {Ω : Set (E n)} {M M' : ℝ}
    (hM : 0 < M) (hMM : M ≤ M') (h : StarCondition Ω M) : HarnackCondition Ω M' := by
  intro C hC
  obtain ⟨k, hk, hCk⟩ := powDistance C 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_ge (M * (k : ℝ))
  refine ⟨N, ?_⟩
  intro a ha b hb ε he hea heb hab
  have hCe : C * ε ≤ (2 : ℝ)^k * ε :=
    mul_le_mul_of_nonneg_right (by simpa using hCk.le) he.le
  obtain ⟨m, c, r, hm, hc, _⟩ := h a ha b hb ε he hea heb k hk (hab.trans_le hCe)
  refine ⟨m, c, r, ?_, hc.1, hc.2.1, hc.2.2.1, ?_⟩
  · exact_mod_cast hm.trans hN
  · intro j
    exact Good.mono (hc.2.2.2 j) hM hMM

private theorem starToCorkscrew {n : ℕ} {Ω : Set (E n)} {M : ℝ}
    (hΩ : IsOpen Ω) (hbdy : (frontier Ω).Nonempty) {b : E n} (hb : b ∈ Ω)
    (hM : 0 < M) (h : StarCondition Ω M) :
    InnerCorkscrew Ω (16*(M+1)^2) (depth Ω b) := by
  intro q hq r hr hr₀
  have hbq : r < dist b q := hr₀.trans_le (infDist_le_dist_of_mem hq)
  have hr8 : 0 < r/8 := by positivity
  obtain ⟨a, ha, haq⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hq) (r/8) hr8
  have haq' : dist a q < r/8 := by simpa [dist_comm] using haq
  have haδ : 0 < depth Ω a :=
    isClosed_frontier.notMem_iff_infDist_pos hbdy |>.mp (by
      rw [hΩ.frontier_eq]
      exact fun hh => hh.2 ha)
  let ε := min (depth Ω a) (depth Ω b) / 2
  have he : 0 < ε := half_pos (lt_min haδ (hr.trans hr₀))
  have hea : ε < depth Ω a :=
    (half_lt_self (lt_min haδ (hr.trans hr₀))).trans_le (min_le_left _ _)
  have heb : ε < depth Ω b :=
    (half_lt_self (lt_min haδ (hr.trans hr₀))).trans_le (min_le_right _ _)
  obtain ⟨k, hk, hab⟩ := powDistance (dist a b) ε he
  obtain ⟨m, c, s, hm, hch, hstar⟩ := h a ha b hb ε he hea heb k hk hab
  let P := fun (z : E n) (u : ℝ) => Good Ω M z u ∧
    min (infDist a (ball z u)) (infDist b (ball z u)) / M < u
  have H : ChainData P a b c s :=
    ⟨hch.1, hch.2.1, hch.2.2.1, fun j => ⟨hch.2.2.2 j, hstar j⟩⟩
  have haNear : dist a q < r/2 := by linarith
  have hbFar : ¬ dist b q < r/2 := by linarith
  obtain ⟨z, u, x, y, ⟨hg, hstar'⟩, hx, hy, hxq, hyq⟩ :=
    (walkOfData H).cross (fun w => dist w q < r/2) haNear hbFar
  have hu : 0 < u := hg.1
  let T : ℝ := 16*(M+1)^2
  have hT : 0 < T := by dsimp [T]; positivity
  have hlarge : 16*M ≤ T := by dsimp [T]; nlinarith [sq_nonneg M]
  have hsmall : 4*M*M ≤ T := by dsimp [T]; nlinarith [sq_nonneg M]
  -- When the crossing ball is small, its whole diameter lies in the shell,
  -- so both endpoints have a fixed positive distance from that ball.
  have hrad : r * M ≤ u * T := by
    by_cases hru : r/16 ≤ u
    · calc
        r*M ≤ (16*u)*M := mul_le_mul_of_nonneg_right (by linarith) hM.le
        _ = u*(16*M) := by ring
        _ ≤ u*T := mul_le_mul_of_nonneg_left hlarge hu.le
    · have hB : (ball z u).Nonempty := ⟨x, hx⟩
      have hnear (w : E n) (hw : w ∈ ball z u) : dist w q < 5*r/8 := by
        have hd := dist_in_ball hw hx
        have ht := dist_triangle w x q
        linarith
      have hfar (w : E n) (hw : w ∈ ball z u) : 3*r/8 < dist w q := by
        have hd := dist_in_ball hy hw
        have ht := dist_triangle y w q
        have hyy : r/2 ≤ dist y q := le_of_not_gt hyq
        linarith
      have haB : r/4 ≤ infDist a (ball z u) := (le_infDist hB).mpr (by
        intro w hw
        have h1 := hfar w hw
        have h2 := dist_triangle_left w q a
        linarith)
      have hbB : r/4 ≤ infDist b (ball z u) := (le_infDist hB).mpr (by
        intro w hw
        have h1 := hnear w hw
        have h2 := dist_triangle b w q
        linarith)
      have hmin := (le_min haB hbB).trans_lt ((div_lt_iff₀ hM).mp hstar')
      calc
        r*M ≤ (4*u*M)*M := mul_le_mul_of_nonneg_right (by linarith) hM.le
        _ = u*(4*M*M) := by ring
        _ ≤ u*T := mul_le_mul_of_nonneg_left hsmall hu.le
  exact ⟨x, hg.2.1 hx,
    ((div_le_div_iff₀ hT hM).mpr hrad).trans_lt (good_depth hg hx).1, by linarith⟩

private theorem Walk.along {X : Type*} [MetricSpace X] {P : X → ℝ → Prop}
    (p : ℕ → X) (N : ℕ) (steps : ∀ i, ∃ l ≤ N, Walk P (p i) (p (i+1)) l)
    (k : ℕ) : ∃ l ≤ k*N, Walk P (p 0) (p k) l := by
  induction k with
  | zero => exact ⟨0, by simp, .nil _⟩
  | succ k ih =>
    obtain ⟨l, hl, hw⟩ := ih
    obtain ⟨s, hs, hs'⟩ := steps k
    refine ⟨l+s, ?_, hw.append hs'⟩
    rw [Nat.succ_mul]
    omega

private theorem scalePoint {n : ℕ} {Ω : Set (E n)} {M r₀ D lam K : ℝ}
    (hM : 0 < M) (hr₀ : 0 < r₀) (hD : 0 < D)
    (hlam : 0 < lam) (hlam₁ : lam ≤ 1) (hlamD : lam ≤ r₀/(2*D))
    (hK : 1 ≤ K) (hKM : M/lam ≤ K) (hf : (frontier Ω).Nonempty)
    (hIC : InnerCorkscrew Ω M r₀) {a : E n} (ha : a ∈ Ω) {t : ℝ}
    (ht : 0 < t) (htD : t ≤ D) :
    ∃ p ∈ Ω, dist a p ≤ 2*t ∧ t/K ≤ depth Ω p ∧ (t ≤ depth Ω a → p = a) := by
  have hK' : 0 < K := by linarith
  -- A deep enough anchor can itself serve as the point at this scale.
  by_cases hta : t ≤ depth Ω a
  · exact ⟨a, ha, by simpa using ht.le, (div_le_self ht.le hK).trans hta, fun _ => rfl⟩
  · have hs : 0 < lam*t := mul_pos hlam ht
    have hst : lam*t ≤ t := by nlinarith
    have hs₀ : lam*t < r₀ := by
      have ht' := mul_le_mul_of_nonneg_left htD hlam.le
      have hlam' := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hlamD
      linarith
    obtain ⟨q, hq, haq⟩ := (infDist_lt_iff hf).mp (lt_of_not_ge hta)
    obtain ⟨p, hp, hpδ, hpq⟩ := hIC q hq (lam*t) hs hs₀
    refine ⟨p, hp, ?_, ?_, fun h => (hta h).elim⟩
    · have hd := dist_triangle_right a p q
      linarith
    · have hmul := (div_le_iff₀ hlam).mp hKM
      have hquot : t/K ≤ (lam*t)/M := by
        apply (div_le_div_iff₀ hK' hM).mpr
        nlinarith [mul_le_mul_of_nonneg_left hmul ht.le]
      exact hquot.trans hpδ.le

private theorem localWalk {n : ℕ} {Ω : Set (E n)} {M K : ℝ} {N : ℕ}
    (hM : 0 < M) (hK : 1 ≤ K)
    (hHC : ∀ a ∈ Ω, ∀ b ∈ Ω, ∀ ε : ℝ, 0 < ε →
      ε < depth Ω a → ε < depth Ω b → dist a b < (14*K)*ε →
      ∃ (m : ℕ) (c : Fin (m+1) → E n) (r : Fin (m+1) → ℝ),
        m+1 ≤ N ∧ IsHarnackChain Ω M a b c r)
    (z : E n) {a b : E n} (ha : a ∈ Ω) (hb : b ∈ Ω)
    {t : ℝ} (ht : 0 < t) (haz : dist z a ≤ 2*t)
    (haδ : t/K ≤ depth Ω a) (hbδ : t/K ≤ depth Ω b) (hab : dist a b ≤ 6*t) :
    ∃ l : ℕ, 0 < l ∧ l ≤ N ∧
      Walk (fun c r => Good Ω M c r ∧
        infDist z (ball c r) < (2*K)*(M*(M+2)+2*M+1)^N*(M+2)*r) a b l := by
  have hK' : 0 < K := by linarith
  let ε := (t/K)/2
  have he : 0 < ε := by dsimp [ε]; positivity
  have hhalf : ε < t/K := half_lt_self (div_pos ht hK')
  have hCe : (14*K)*ε = 7*t := by
    dsimp [ε]
    field_simp
    <;> ring
  obtain ⟨m, c, r, hm, hc⟩ := hHC a ha b hb ε he
    (hhalf.trans_le haδ) (hhalf.trans_le hbδ) (by rw [hCe]; linarith)
  have hdata : ChainData (Good Ω M) a b c r := hc
  have hstart : dist z a ≤ (2*K)*depth Ω a := by
    have haux := (div_le_iff₀ hK').mp haδ
    nlinarith
  have hw := (walkOfData hdata).anchorBound hM (L := 2*K) (by linarith) hstart
  refine ⟨m+1, by omega, hm, hw.map ?_⟩
  intro c' r' h
  refine ⟨h.1, h.2.trans_le ?_⟩
  have hQ : 1 ≤ M*(M+2)+2*M+1 := by nlinarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hQ hm) (by positivity))
    (by positivity)) h.1.1.le

private theorem dyadicSide {n : ℕ} {Ω : Set (E n)} {P : E n → ℝ → Prop} {K : ℝ} {N : ℕ}
    {z : E n} {ε S : ℝ} (hK : 1 ≤ K) (he : 0 < ε) (heS : ε ≤ S) (hez : ε ≤ depth Ω z)
    (points : ∀ t : ℝ, 0 < t → t ≤ S →
      ∃ p ∈ Ω, dist z p ≤ 2*t ∧ t/K ≤ depth Ω p ∧ (t ≤ depth Ω z → p = z))
    (link : ∀ {a b : E n}, a ∈ Ω → b ∈ Ω → ∀ {t : ℝ}, 0 < t →
      dist z a ≤ 2*t → t/K ≤ depth Ω a → t/K ≤ depth Ω b →
      dist a b ≤ 6*t → ∃ l ≤ N, Walk P a b l)
    (k : ℕ) (hk : S ≤ (2 : ℝ)^k*ε) :
    ∃ p ∈ Ω, dist z p ≤ 2*S ∧ S/K ≤ depth Ω p ∧
      ∃ l ≤ k*N, Walk P z p l := by
  -- Stop increasing the scale once it reaches the separation scale.
  let t := fun i : ℕ => min ((2 : ℝ)^i*ε) S
  have ht (i : ℕ) : 0 < t i := lt_min (by positivity) (he.trans_le heS)
  have htS (i : ℕ) : t i ≤ S := min_le_right _ _
  have ht₀ : t 0 = ε := by simp [t, min_eq_left heS]
  have htk : t k = S := min_eq_right hk
  choose p hpΩ hpdist hpδ hpfix using fun i => points (t i) (ht i) (htS i)
  have hstep (i : ℕ) : t i ≤ t (i+1) ∧ t (i+1) ≤ 2*t i := by
    dsimp [t]
    rw [pow_succ]
    have hpos : 0 ≤ (2 : ℝ)^i*ε := by positivity
    constructor
    · exact min_le_min (by linarith) le_rfl
    · by_cases h : (2 : ℝ)^i*ε ≤ S
      · rw [min_eq_left h]
        exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right (le_of_not_ge h)]
        exact (min_le_right _ _).trans (by linarith)
  have hsteps (i : ℕ) : ∃ l ≤ N, Walk P (p i) (p (i+1)) l := by
    have hdist := dist_triangle_left (p i) (p (i+1)) z
    have hti := hstep i
    have hsep : dist (p i) (p (i+1)) ≤ 6*t i := by
      linarith [hpdist i, hpdist (i+1)]
    have hδ : t i/K ≤ depth Ω (p (i+1)) :=
      (div_le_div_of_nonneg_right hti.1 (by linarith)).trans
        (hpδ (i+1))
    exact link (hpΩ i) (hpΩ (i+1)) (ht i) (hpdist i) (hpδ i) hδ hsep
  obtain ⟨l, hl, hw⟩ := Walk.along p N hsteps k
  have hp₀ : p 0 = z := hpfix 0 (ht₀ ▸ hez)
  rw [hp₀] at hw
  exact ⟨p k, hpΩ k, htk ▸ hpdist k, htk ▸ hpδ k, l, hl, hw⟩

private theorem corkscrewHarnackToStar {n : ℕ} {Ω : Set (E n)} {M r₀ : ℝ}
    (hM : 0 < M) (hr₀ : 0 < r₀) (hb : Bornology.IsBounded Ω)
    (hf : (frontier Ω).Nonempty) (hIC : InnerCorkscrew Ω M r₀)
    (hHC : HarnackCondition Ω M) : ∃ M' : ℝ, 0 < M' ∧ StarCondition Ω M' := by
  obtain ⟨D, hD, hDdist⟩ := (Metric.isBounded_iff_exists_ge 1).mp
    (isBounded_closure_of_isBounded hb)
  have hD' : 0 < D := by linarith
  let lam : ℝ := min 1 (r₀/(2*D))
  have hlam : 0 < lam := lt_min zero_lt_one (by positivity)
  let K : ℝ := max 1 (M/lam)
  have hK : 1 ≤ K := le_max_left _ _
  obtain ⟨N, hN⟩ := hHC (14*K) (by linarith)
  let H : ℝ := (2*K)*(M*(M+2)+2*M+1)^N*(M+2)
  let M' : ℝ := max M (max H (3*(N:ℝ)))
  have hMM : M ≤ M' := le_max_left _ _
  have hM' : 0 < M' := hM.trans_le hMM
  have hHM : H ≤ M' := (le_max_left _ _).trans (le_max_right _ _)
  have hNM : 3*(N:ℝ) ≤ M' := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M', hM', ?_⟩
  intro a ha b hb₁ ε he hea heb k hk hab
  let S : ℝ := max ε (dist a b)
  have heS : ε ≤ S := le_max_left _ _
  have hsab : dist a b ≤ S := le_max_right _ _
  have hS : 0 < S := he.trans_le heS
  obtain ⟨q, hq⟩ := hf
  have hSa : ε ≤ D := hea.le.trans ((infDist_le_dist_of_mem hq).trans
    (hDdist (subset_closure ha) (frontier_subset_closure hq)))
  have hSD : S ≤ D := max_le hSa (hDdist (subset_closure ha) (subset_closure hb₁))
  have hpow : 1 ≤ (2 : ℝ)^k := one_le_pow₀ (by norm_num)
  have hePow : ε ≤ (2 : ℝ)^k*ε := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right hpow he.le)
  have hSk : S ≤ (2 : ℝ)^k*ε := max_le hePow hab.le
  let P : E n → ℝ → Prop := fun c r =>
    Good Ω M c r ∧ min (infDist a (ball c r)) (infDist b (ball c r)) < H*r
  have localLink (z : E n) (hz : z = a ∨ z = b) {u v : E n} (hu : u ∈ Ω) (hv : v ∈ Ω)
      {t : ℝ} (ht : 0 < t) (hd : dist z u ≤ 2*t)
      (huδ : t/K ≤ depth Ω u) (hvδ : t/K ≤ depth Ω v) (huv : dist u v ≤ 6*t) :
      ∃ l : ℕ, 0 < l ∧ l ≤ N ∧ Walk P u v l := by
    obtain ⟨l, hl, hlN, hw⟩ := localWalk hM hK hN z hu hv ht hd huδ hvδ huv
    refine ⟨l, hl, hlN, hw.map ?_⟩
    intro c r hc
    refine ⟨hc.1, ?_⟩
    have hmin : min (infDist a (ball c r)) (infDist b (ball c r)) ≤
        infDist z (ball c r) := by
      rcases hz with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    exact hmin.trans_lt hc.2
  have side (z : E n) (hz : z = a ∨ z = b) (hzΩ : z ∈ Ω) (hzε : ε ≤ depth Ω z) :
      ∃ p ∈ Ω, dist z p ≤ 2*S ∧ S/K ≤ depth Ω p ∧
        ∃ l ≤ k*N, Walk P z p l := by
    apply dyadicSide hK he heS hzε _ _ k hSk
    · intro t ht htS
      exact scalePoint hM hr₀ hD' hlam (min_le_left _ _) (min_le_right _ _) hK
        (le_max_right _ _) ⟨q, hq⟩ hIC hzΩ ht (htS.trans hSD)
    · intro u v hu hv t ht hd huδ hvδ huv
      obtain ⟨l, _, hlN, hw⟩ := localLink z hz hu hv ht hd huδ hvδ huv
      exact ⟨l, hlN, hw⟩
  obtain ⟨p, hp, hap, hpδ, l₁, hl₁, hw₁⟩ := side a (.inl rfl) ha hea.le
  obtain ⟨w, hw, hbw, hwδ, l₂, hl₂, hw₂⟩ := side b (.inr rfl) hb₁ heb.le
  have hpw : dist p w ≤ 6*S := by
    calc
      dist p w ≤ dist a p + dist a w := dist_triangle_left p w a
      _ ≤ dist a p + (dist a b + dist b w) := add_le_add le_rfl (dist_triangle a b w)
      _ ≤ 2*S + (S + 2*S) := add_le_add hap (add_le_add hsab hbw)
      _ ≤ 6*S := by linarith only [hS]
  obtain ⟨l₀, hl₀, hl₀N, hw₀⟩ := localLink a (.inl rfl) hp hw hS hap hpδ hwδ hpw
  have hall := (hw₁.append hw₀).append hw₂.reverse
  obtain ⟨m, hm⟩ : ∃ m, l₁+l₀+l₂ = m+1 := ⟨(l₁+l₀+l₂)-1, by omega⟩
  obtain ⟨c, r, hdata⟩ := hall.toData m hm
  have hlen : m+1 ≤ (3*k)*N := by
    calc
      m+1 ≤ (k*N)+N+(k*N) := by omega
      _ = (2*k+1)*N := by ring
      _ ≤ (3*k)*N := Nat.mul_le_mul_right N (by omega)
  have hlen' : (m:ℝ)+1 ≤ (3*(k:ℝ))*(N:ℝ) := by exact_mod_cast hlen
  refine ⟨m, c, r, ?_, ?_, ?_⟩
  · calc
      (m:ℝ)+1 ≤ (3*(k:ℝ))*(N:ℝ) := hlen'
      _ = (3*(N:ℝ))*(k:ℝ) := by ring
      _ ≤ M'*(k:ℝ) := mul_le_mul_of_nonneg_right hNM (by positivity)
  · refine ⟨hdata.1, hdata.2.1, hdata.2.2.1, fun j => ?_⟩
    exact (hdata.2.2.2 j).1.mono hM hMM
  · intro j
    have hg := hdata.2.2.2 j
    exact (div_lt_iff₀ hM').mpr (hg.2.trans_le (by
      rw [mul_comm (r j) M']
      exact mul_le_mul_of_nonneg_right hHM hg.1.1.le))

private theorem nonemptyFrontier {n : ℕ} (hn : 0 < n) {Ω : Set (E n)}
    (hΩ : Ω.Nonempty) (hb : Bornology.IsBounded Ω) : (frontier Ω).Nonempty := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact nonempty_frontier_iff.mpr ⟨hΩ, fun h => NormedSpace.unbounded_univ ℝ (E n) (h ▸ hb)⟩

end OMA.Mo500004

open Set Metric OMA.S_mo_500004 OMA.Mo500004

theorem OMA.solution : type_of% @OMA.S_mo_500004.main := by
  intro n hn Ω hΩ hc hb
  have hf := nonemptyFrontier hn hc.nonempty hb
  constructor
  · rintro ⟨M, r₀, hM, hr₀, hIC, hHC⟩
    exact corkscrewHarnackToStar hM hr₀ hb hf hIC hHC
  · rintro ⟨M, hM, hStar⟩
    obtain ⟨b, hbΩ⟩ := hc.nonempty
    have hr₀ : 0 < depth Ω b :=
      (isClosed_frontier.notMem_iff_infDist_pos hf).mp (by
        rw [hΩ.frontier_eq]
        exact fun hh => hh.2 hbΩ)
    have hM' : 0 < 16*(M+1)^2 := by positivity
    have hMM : M ≤ 16*(M+1)^2 := by nlinarith [sq_nonneg M]
    exact ⟨16*(M+1)^2, depth Ω b, hM', hr₀,
      starToCorkscrew hΩ hf hbΩ hM hStar, starToHarnack hM hMM hStar⟩
