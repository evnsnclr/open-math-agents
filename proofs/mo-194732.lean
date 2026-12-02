import OMAStatements.S_mo_194732

/- Crux. For every finite type S, every G : Game S and every d : ℝ with
   0 ≤ d < 1, there exist v : S → ℝ and b : ∀ s : S, Action G s
   such that for every s : S, Q_d(v,s,b s) = v s, and for every s : S
   and a : Action G s, Q_d(v,s,a) ≤ v s if G.owner s = .one and
   v s ≤ Q_d(v,s,a) if G.owner s = .two. Here Q_d(v,s,a) is the
   probability of a win for player one less that for player two, plus
   d times the transition-weighted sum of v over the continuing states.
   The verification invariant bounds the signed error simultaneously at
   every history by d^n C at induction step n. -/

open OMA.S_mo_194732
open scoped BigOperators Topology
open Filter

namespace OMA.DiscountedGame

variable {S : Type*} [Fintype S] {G : Game S}

private noncomputable def weighted {A : Type*} [Fintype A]
    (p : A → NNReal) (f : A → ℝ) : ℝ :=
  ∑ a, (p a : ℝ) * f a

private theorem weighted_mono {A : Type*} [Fintype A] (p : A → NNReal)
    {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    weighted p f ≤ weighted p g :=
  Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (h a) (p a).2

private theorem weighted_const {A : Type*} [Fintype A] (p : A → NNReal) (c : ℝ) :
    weighted p (fun _ ↦ c) = (∑ a, (p a : ℝ)) * c := by
  rw [weighted, Finset.sum_mul]

private theorem weighted_sub {A : Type*} [Fintype A] (p : A → NNReal)
    (f g : A → ℝ) :
    weighted p (fun a ↦ f a - g a) = weighted p f - weighted p g := by
  simp only [weighted, mul_sub, Finset.sum_sub_distrib]

private theorem weighted_add {A : Type*} [Fintype A] (p : A → NNReal)
    (f g : A → ℝ) :
    weighted p (fun a ↦ f a + g a) = weighted p f + weighted p g := by
  simp only [weighted, mul_add, Finset.sum_add_distrib]

private theorem weighted_mul {A : Type*} [Fintype A] (p : A → NNReal)
    (d : ℝ) (f : A → ℝ) :
    weighted p (fun a ↦ d * f a) = d * weighted p f := by
  simp only [weighted, Finset.mul_sum, mul_left_comm d]

private theorem weighted_sum {A B : Type*} [Fintype A] (p : A → NNReal)
    (t : Finset B) (f : B → A → ℝ) :
    weighted p (fun a ↦ ∑ i ∈ t, f i a) = ∑ i ∈ t, weighted p (f i) := by
  simp only [weighted, Finset.mul_sum]
  exact Finset.sum_comm

private theorem prob_sum {A : Type*} [Fintype A] (μ : Distribution A) :
    ∑ a, (μ.val a : ℝ) = 1 := by exact_mod_cast μ.property

private theorem prob_weighted_const {A : Type*} [Fintype A] (μ : Distribution A) (c : ℝ) :
    weighted μ.val (fun _ ↦ c) = c := by
  rw [weighted_const, prob_sum μ, one_mul]

private theorem weighted_point {A : Type*} [Fintype A] [DecidableEq A]
    (a : A) (f : A → ℝ) : weighted (pointMass a).val f = f a := by
  simp [weighted, pointMass, apply_ite, ite_mul]

private theorem split_transition (s : S) (a : Action G s) :
    (∑ t, ((G.transition s a).val (.inl t) : ℝ)) +
      ((G.transition s a).val (.inr false) : ℝ) +
      ((G.transition s a).val (.inr true) : ℝ) = 1 := by
  have h := prob_sum (G.transition s a)
  rw [Fintype.sum_sum_type, Fintype.sum_bool] at h
  linarith

private theorem continuation_le_one (s : S) (a : Action G s) :
    ∑ t, ((G.transition s a).val (.inl t) : ℝ) ≤ 1 := by
  have h := split_transition s a
  linarith [((G.transition s a).val (.inr false)).2,
    ((G.transition s a).val (.inr true)).2]

private noncomputable def cont (σ : Strategy G .one) (τ : Strategy G .two)
    (h : History G) (f : History G → ℝ) : ℝ :=
  weighted (actionDistribution σ τ h).val fun a ↦
    weighted (fun t ↦ (G.transition h.current a).val (.inl t))
      fun t ↦ f (h.advance a t)

private theorem cont_sub (σ : Strategy G .one) (τ : Strategy G .two)
    (h : History G) (f g : History G → ℝ) :
    cont σ τ h (fun k ↦ f k - g k) = cont σ τ h f - cont σ τ h g := by
  simp only [cont, weighted_sub]

private theorem cont_le_const (σ : Strategy G .one) (τ : Strategy G .two)
    (h : History G) {f : History G → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ k, f k ≤ C) : cont σ τ h f ≤ C := by
  unfold cont
  calc
    _ ≤ weighted (actionDistribution σ τ h).val (fun _ ↦ C) := by
      apply weighted_mono
      intro a
      calc
        _ ≤ weighted (fun t ↦ (G.transition h.current a).val (.inl t)) (fun _ ↦ C) :=
          weighted_mono _ fun t ↦ hf (h.advance a t)
        _ = (∑ t, ((G.transition h.current a).val (.inl t) : ℝ)) * C :=
          weighted_const _ _
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right (continuation_le_one h.current a) hC
        _ = C := one_mul C
    _ = C := prob_weighted_const _ _

private theorem discounted_error_nonpos {d C : ℝ} (hd : 0 ≤ d) (hd₁ : d < 1)
    (hC : 0 ≤ C) (σ : Strategy G .one) (τ : Strategy G .two) {f : History G → ℝ}
    (hbound : ∀ h, f h ≤ C) (hstep : ∀ h, f h ≤ d * cont σ τ h f) :
    ∀ h, f h ≤ 0 := by
  have inv : ∀ (n : ℕ) (h : History G), f h ≤ d ^ n * C := by
    intro n
    induction n with
    | zero => simpa using hbound
    | succ n ih =>
      intro h
      calc
        f h ≤ d * cont σ τ h f := hstep h
        _ ≤ d * (d ^ n * C) :=
          mul_le_mul_of_nonneg_left (cont_le_const σ τ h (by positivity) ih) hd
        _ = d ^ (n + 1) * C := by rw [pow_succ]; ring
  intro h
  have hlim : Tendsto (fun n : ℕ ↦ d ^ n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hd hd₁).mul_const C
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim (fun n ↦ inv n h)

private noncomputable def immediate (G : Game S) (w : Player) (s : S)
    (a : Action G s) : ℝ :=
  ((G.transition s a).val (.inr (decide (G.owner s = w))) : ℝ)

private noncomputable def reward (G : Game S) (s : S) (a : Action G s) : ℝ :=
  immediate G .one s a - immediate G .two s a

private noncomputable def actionValue (G : Game S) (d : ℝ) (v : S → ℝ)
    (s : S) (a : Action G s) : ℝ :=
  reward G s a + d * weighted (fun t ↦ (G.transition s a).val (.inl t)) v

private theorem exists_best (G : Game S) (d : ℝ) (v : S → ℝ) (s : S) :
    ∃ a : Action G s,
      (G.owner s = .one → ∀ b, actionValue G d v s b ≤ actionValue G d v s a) ∧
      (G.owner s = .two → ∀ b, actionValue G d v s a ≤ actionValue G d v s b) := by
  have hn : (Finset.univ : Finset (Action G s)).Nonempty :=
    ⟨⟨0, G.actionCount_pos s⟩, Finset.mem_univ _⟩
  cases hp : G.owner s with
  | one =>
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image _ (actionValue G d v s) hn
    exact ⟨a, fun _ b ↦ ha b (Finset.mem_univ _), fun h ↦ Player.noConfusion h⟩
  | two =>
    obtain ⟨a, _, ha⟩ := Finset.exists_min_image _ (actionValue G d v s) hn
    exact ⟨a, fun h ↦ Player.noConfusion h, fun _ b ↦ ha b (Finset.mem_univ _)⟩

private noncomputable def best (G : Game S) (d : ℝ) (v : S → ℝ) (s : S) :
    Action G s :=
  (exists_best G d v s).choose

private noncomputable def bellman (G : Game S) (d : ℝ) (v : S → ℝ) (s : S) : ℝ :=
  actionValue G d v s (best G d v s)

private theorem le_bellman (G : Game S) (d : ℝ) (v : S → ℝ) (s : S)
    (a : Action G s) (hp : G.owner s = .one) :
    actionValue G d v s a ≤ bellman G d v s :=
  (exists_best G d v s).choose_spec.1 hp a

private theorem bellman_le (G : Game S) (d : ℝ) (v : S → ℝ) (s : S)
    (a : Action G s) (hp : G.owner s = .two) :
    bellman G d v s ≤ actionValue G d v s a :=
  (exists_best G d v s).choose_spec.2 hp a

private theorem actionValue_sub_le (G : Game S) {d : ℝ} (hd : 0 ≤ d)
    (v u : S → ℝ) (s : S) (a : Action G s) :
    actionValue G d v s a - actionValue G d u s a ≤ d * dist v u := by
  have hi : ∀ t, v t - u t ≤ dist v u := fun t ↦
    (le_abs_self _).trans ((Real.dist_eq (v t) (u t)).symm ▸
      (dist_pi_le_iff dist_nonneg).1 (le_refl (dist v u)) t)
  have hw : weighted (fun t ↦ (G.transition s a).val (.inl t)) (fun t ↦ v t - u t)
      ≤ dist v u := by
    calc
      _ ≤ weighted (fun t ↦ (G.transition s a).val (.inl t)) (fun _ ↦ dist v u) :=
        weighted_mono _ hi
      _ = (∑ t, ((G.transition s a).val (.inl t) : ℝ)) * dist v u := weighted_const _ _
      _ ≤ 1 * dist v u := mul_le_mul_of_nonneg_right (continuation_le_one s a) dist_nonneg
      _ = dist v u := one_mul _
  rw [weighted_sub] at hw
  unfold actionValue
  linarith [mul_le_mul_of_nonneg_left hw hd]

private theorem bellman_sub_le (G : Game S) {d : ℝ} (hd : 0 ≤ d)
    (v u : S → ℝ) (s : S) :
    bellman G d v s - bellman G d u s ≤ d * dist v u := by
  cases hp : G.owner s with
  | one =>
    exact (sub_le_sub_left (le_bellman G d u s (best G d v s) hp) _).trans
      (actionValue_sub_le G hd v u s (best G d v s))
  | two =>
    exact (sub_le_sub_right (bellman_le G d v s (best G d u s) hp) _).trans
      (actionValue_sub_le G hd v u s (best G d u s))

private theorem exists_bellman_certificate (G : Game S) {d : ℝ} (hd : 0 ≤ d) (hd₁ : d < 1) :
    ∃ (v : S → ℝ) (b : ∀ s, Action G s),
      (∀ s, actionValue G d v s (b s) = v s) ∧
      (∀ s, G.owner s = .one → ∀ a, actionValue G d v s a ≤ v s) ∧
      (∀ s, G.owner s = .two → ∀ a, v s ≤ actionValue G d v s a) := by
  let k : NNReal := ⟨d, hd⟩
  have hc : ContractingWith k (bellman G d) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun v u ↦ ?_⟩
    · exact_mod_cast hd₁
    change dist (bellman G d v) (bellman G d u) ≤ d * dist v u
    apply (dist_pi_le_iff (mul_nonneg hd dist_nonneg)).2
    intro s
    rw [Real.dist_eq, abs_le]
    constructor
    · have h := bellman_sub_le G hd u v s
      rw [dist_comm u v] at h
      linarith
    · exact bellman_sub_le G hd v u s
  let v := hc.fixedPoint (bellman G d)
  have hv : ∀ s, bellman G d v s = v s :=
    congrFun hc.fixedPoint_isFixedPt
  exact ⟨v, best G d v, hv,
    fun s hp a ↦ (le_bellman G d v s a hp).trans_eq (hv s),
    fun s hp a ↦ (hv s).symm.trans_le (bellman_le G d v s a hp)⟩

private theorem terminal_zero (σ : Strategy G .one) (τ : Strategy G .two)
    (w : Player) (h : History G) :
    (terminalMass σ τ w 0 h : ℝ) =
      weighted (actionDistribution σ τ h).val (immediate G w h.current) := by
  simp only [terminalMass, weighted, immediate, NNReal.coe_sum, NNReal.coe_mul]

private theorem terminal_succ (σ : Strategy G .one) (τ : Strategy G .two)
    (w : Player) (h : History G) (n : ℕ) :
    (terminalMass σ τ w (n + 1) h : ℝ) =
      cont σ τ h (fun k ↦ (terminalMass σ τ w n k : ℝ)) := by
  simp only [terminalMass, cont, weighted, NNReal.coe_sum, NNReal.coe_mul]

private theorem immediate_add_cont_le (w : Player) (s : S) (a : Action G s) :
    immediate G w s a + (∑ t, ((G.transition s a).val (.inl t) : ℝ)) ≤ 1 := by
  have h := split_transition s a
  unfold immediate
  generalize decide (G.owner s = w) = b
  cases b
  · linarith [((G.transition s a).val (.inr true)).2]
  · linarith [((G.transition s a).val (.inr false)).2]

private theorem terminal_sum_le (σ : Strategy G .one) (τ : Strategy G .two)
    (w : Player) (n : ℕ) (h : History G) :
    (∑ i ∈ Finset.range n, (terminalMass σ τ w i h : ℝ)) ≤ 1 := by
  induction n generalizing h with
  | zero => simp
  | succ n ih =>
    let μ := actionDistribution σ τ h
    calc
      _ = weighted μ.val (fun a ↦ immediate G w h.current a +
          weighted (fun t ↦ (G.transition h.current a).val (.inl t))
            (fun t ↦ ∑ i ∈ Finset.range n, (terminalMass σ τ w i (h.advance a t) : ℝ))) := by
        rw [Finset.sum_range_succ', terminal_zero]
        simp_rw [terminal_succ]
        simp only [cont, weighted_add, weighted_sum, μ, add_comm]
      _ ≤ weighted μ.val (fun _ ↦ 1) := by
        apply weighted_mono
        intro a
        calc
          _ ≤ immediate G w h.current a +
              weighted (fun t ↦ (G.transition h.current a).val (.inl t)) (fun _ ↦ 1) :=
            add_le_add le_rfl (weighted_mono _ fun t ↦ ih (h.advance a t))
          _ ≤ 1 := by
            rw [weighted_const, mul_one]
            exact immediate_add_cont_le w h.current a
      _ = 1 := prob_weighted_const μ 1

private theorem terminal_summable (σ : Strategy G .one) (τ : Strategy G .two)
    (w : Player) (h : History G) :
    Summable (fun n ↦ (terminalMass σ τ w n h : ℝ)) :=
  summable_of_sum_range_le (fun n ↦ (terminalMass σ τ w n h).2)
    (fun n ↦ terminal_sum_le σ τ w n h)

private noncomputable def discountedMass (σ : Strategy G .one) (τ : Strategy G .two)
    (d : ℝ) (w : Player) (h : History G) : ℝ :=
  ∑' n, d ^ n * (terminalMass σ τ w n h : ℝ)

private theorem discount_term_le (σ : Strategy G .one) (τ : Strategy G .two)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) (w : Player) (h : History G) (n : ℕ) :
    d ^ n * (terminalMass σ τ w n h : ℝ) ≤ (terminalMass σ τ w n h : ℝ) :=
  mul_le_of_le_one_left (terminalMass σ τ w n h).2 (pow_le_one₀ hd hd₁)

private theorem discounted_summable (σ : Strategy G .one) (τ : Strategy G .two)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) (w : Player) (h : History G) :
    Summable (fun n ↦ d ^ n * (terminalMass σ τ w n h : ℝ)) :=
  (terminal_summable σ τ w h).of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg hd _) (terminalMass σ τ w n h).2)
    (discount_term_le σ τ hd hd₁ w h)

private theorem discounted_mass_bounds (σ : Strategy G .one) (τ : Strategy G .two)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) (w : Player) (h : History G) :
    0 ≤ discountedMass σ τ d w h ∧ discountedMass σ τ d w h ≤ 1 := by
  constructor
  · exact tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg hd _) (terminalMass σ τ w n h).2
  · calc
      _ ≤ ∑' n, (terminalMass σ τ w n h : ℝ) :=
        (discounted_summable σ τ hd hd₁ w h).tsum_le_tsum
          (discount_term_le σ τ hd hd₁ w h) (terminal_summable σ τ w h)
      _ ≤ 1 := Real.tsum_le_of_sum_range_le (fun n ↦ (terminalMass σ τ w n h).2)
        (fun n ↦ terminal_sum_le σ τ w n h)

private theorem summable_weighted {A : Type*} [Fintype A] (p : A → NNReal)
    (f : ℕ → A → ℝ) (hf : ∀ a, Summable (fun n ↦ f n a)) :
    Summable (fun n ↦ weighted p (f n)) := by
  exact summable_sum (fun a _ ↦ (hf a).mul_left _)

private theorem weighted_tsum {A : Type*} [Fintype A] (p : A → NNReal)
    (f : ℕ → A → ℝ) (hf : ∀ a, Summable (fun n ↦ f n a)) :
    (∑' n, weighted p (f n)) = weighted p (fun a ↦ ∑' n, f n a) := by
  simp only [weighted, ← tsum_mul_left]
  exact Summable.tsum_finsetSum (fun a _ ↦ (hf a).mul_left _)

private theorem cont_tsum (σ : Strategy G .one) (τ : Strategy G .two)
    (h : History G) (f : ℕ → History G → ℝ) (hf : ∀ k, Summable (fun n ↦ f n k)) :
    (∑' n, cont σ τ h (f n)) = cont σ τ h (fun k ↦ ∑' n, f n k) := by
  unfold cont
  rw [weighted_tsum]
  · apply congrArg (weighted (actionDistribution σ τ h).val)
    funext a
    exact weighted_tsum _ _ (fun t ↦ hf (h.advance a t))
  · exact fun a ↦ summable_weighted _ _ (fun t ↦ hf (h.advance a t))

private theorem cont_mul (σ : Strategy G .one) (τ : Strategy G .two) (h : History G)
    (d : ℝ) (f : History G → ℝ) :
    cont σ τ h (fun k ↦ d * f k) = d * cont σ τ h f := by
  simp only [cont, weighted_mul]

private theorem discounted_mass_step (σ : Strategy G .one) (τ : Strategy G .two)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) (w : Player) (h : History G) :
    discountedMass σ τ d w h =
      weighted (actionDistribution σ τ h).val (immediate G w h.current) +
        d * cont σ τ h (discountedMass σ τ d w) := by
  unfold discountedMass
  rw [(discounted_summable σ τ hd hd₁ w h).tsum_eq_zero_add]
  simp only [pow_zero, one_mul, terminal_zero, pow_succ', terminal_succ, mul_assoc]
  rw [tsum_mul_left]
  simp only [← cont_mul]
  rw [cont_tsum σ τ h _ (discounted_summable σ τ hd hd₁ w)]
  simp only [cont_mul]

private noncomputable def discountedScore (σ : Strategy G .one) (τ : Strategy G .two)
    (d : ℝ) (h : History G) : ℝ :=
  discountedMass σ τ d .one h - discountedMass σ τ d .two h

private theorem discounted_score_bounds (σ : Strategy G .one) (τ : Strategy G .two)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) (h : History G) :
    -1 ≤ discountedScore σ τ d h ∧ discountedScore σ τ d h ≤ 1 := by
  obtain ⟨h₁, h₂⟩ := discounted_mass_bounds σ τ hd hd₁ .one h
  obtain ⟨h₃, h₄⟩ := discounted_mass_bounds σ τ hd hd₁ .two h
  unfold discountedScore
  constructor <;> linarith

private theorem discounted_score_step (σ : Strategy G .one) (τ : Strategy G .two)
    {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) (h : History G) :
    discountedScore σ τ d h =
      weighted (actionDistribution σ τ h).val (reward G h.current) +
        d * cont σ τ h (discountedScore σ τ d) := by
  unfold discountedScore
  rw [discounted_mass_step σ τ hd hd₁ .one h, discounted_mass_step σ τ hd hd₁ .two h]
  rw [cont_sub]
  unfold reward
  rw [weighted_sub]
  ring

private noncomputable def evaluation (σ : Strategy G .one) (τ : Strategy G .two)
    (d : ℝ) (h : History G) (f : History G → ℝ) : ℝ :=
  weighted (actionDistribution σ τ h).val (reward G h.current) + d * cont σ τ h f

private theorem evaluation_state (σ : Strategy G .one) (τ : Strategy G .two)
    (d : ℝ) (h : History G) (v : S → ℝ) :
    evaluation σ τ d h (fun k ↦ v k.current) =
      weighted (actionDistribution σ τ h).val (actionValue G d v h.current) := by
  unfold actionValue
  simp only [evaluation, cont, weighted_add, weighted_mul, History.advance]

private theorem discounted_compare (σ : Strategy G .one) (τ : Strategy G .two)
    {d C : ℝ} (hd : 0 ≤ d) (hd₁ : d < 1) (hC : 0 ≤ C) (f g : History G → ℝ)
    (hf : ∀ h, f h ≤ evaluation σ τ d h f)
    (hg : ∀ h, evaluation σ τ d h g ≤ g h)
    (hbound : ∀ h, f h - g h ≤ C) (h : History G) : f h ≤ g h := by
  apply sub_nonpos.mp
  apply discounted_error_nonpos hd hd₁ hC σ τ hbound _ h
  intro k
  rw [cont_sub]
  have hf' := hf k
  have hg' := hg k
  unfold evaluation at hf' hg'
  linarith

private def stationaryChoice (b : ∀ s, Action G s) (p : Player) : Stationary G p :=
  fun s _ ↦ b s

private theorem actionDistribution_one (σ : Strategy G .one) (τ : Strategy G .two)
    (h : History G) (hp : G.owner h.current = .one) :
    actionDistribution σ τ h = σ h hp := by
  unfold actionDistribution
  split
  · rfl
  · rename_i hp'
    cases hp.symm.trans hp'

private theorem actionDistribution_two (σ : Strategy G .one) (τ : Strategy G .two)
    (h : History G) (hp : G.owner h.current = .two) :
    actionDistribution σ τ h = τ h hp := by
  unfold actionDistribution
  split
  · rename_i hp'
    cases hp.symm.trans hp'
  · rfl

private theorem exists_discounted_policy (G : Game S) {d : ℝ} (hd : 0 ≤ d) (hd₁ : d < 1) :
    ∃ b : ∀ s, Action G s,
      ∀ (σ' : Strategy G .one) (τ' : Strategy G .two) (h : History G),
        discountedScore σ' (stationaryChoice b .two).toStrategy d h ≤
          discountedScore (stationaryChoice b .one).toStrategy
            (stationaryChoice b .two).toStrategy d h ∧
        discountedScore (stationaryChoice b .one).toStrategy
          (stationaryChoice b .two).toStrategy d h ≤
          discountedScore (stationaryChoice b .one).toStrategy τ' d h := by
  obtain ⟨v, b, hb, hmax, hmin⟩ := exists_bellman_certificate G hd hd₁
  let σ := (stationaryChoice b .one).toStrategy
  let τ := (stationaryChoice b .two).toStrategy
  have hv (s : S) : -‖v‖ ≤ v s ∧ v s ≤ ‖v‖ := by
    apply abs_le.mp
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm v s)
  have hup (σ' : Strategy G .one) (h : History G) :
      discountedScore σ' τ d h ≤ v h.current := by
    refine discounted_compare σ' τ hd hd₁ (C := 1 + ‖v‖) (by positivity)
      (discountedScore σ' τ d) (fun k ↦ v k.current)
      (fun k ↦ (discounted_score_step σ' τ hd hd₁.le k).le) ?_ ?_ h
    · intro k
      rw [evaluation_state]
      cases hp : G.owner k.current with
      | one => exact (weighted_mono _ (hmax k.current hp)).trans_eq (prob_weighted_const _ _)
      | two =>
        rw [actionDistribution_two σ' τ k hp]
        change weighted (pointMass (b k.current)).val (actionValue G d v k.current) ≤ v k.current
        rw [weighted_point, hb]
    · intro k
      linarith [(discounted_score_bounds σ' τ hd hd₁.le k).2, (hv k.current).1]
  have hdown (τ' : Strategy G .two) (h : History G) :
      v h.current ≤ discountedScore σ τ' d h := by
    refine discounted_compare σ τ' hd hd₁ (C := 1 + ‖v‖) (by positivity)
      (fun k ↦ v k.current) (discountedScore σ τ' d) ?_
      (fun k ↦ (discounted_score_step σ τ' hd hd₁.le k).ge) ?_ h
    · intro k
      rw [evaluation_state]
      cases hp : G.owner k.current with
      | one =>
        rw [actionDistribution_one σ τ' k hp]
        change v k.current ≤ weighted (pointMass (b k.current)).val (actionValue G d v k.current)
        rw [weighted_point, hb]
      | two => exact (prob_weighted_const _ _).symm.trans_le (weighted_mono _ (hmin k.current hp))
    · intro k
      linarith [(discounted_score_bounds σ τ' hd hd₁.le k).1, (hv k.current).2]
  exact ⟨b, fun σ' τ' h ↦ ⟨(hup σ' h).trans (hdown τ h), (hup σ h).trans (hdown τ' h)⟩⟩

private theorem discounted_mass_tendsto (σ : Strategy G .one) (τ : Strategy G .two)
    (w : Player) (h : History G) :
    Tendsto (fun d ↦ discountedMass σ τ d w h) (𝓝[Set.Ico (0 : ℝ) 1] 1)
      (𝓝 (∑' n, (terminalMass σ τ w n h : ℝ))) := by
  apply tendsto_tsum_of_dominated_convergence (terminal_summable σ τ w h)
  · intro n
    have ht : Tendsto (fun d : ℝ ↦ d) (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_pow, one_mul] using (ht.pow n).mul_const (terminalMass σ τ w n h : ℝ)
  · filter_upwards [self_mem_nhdsWithin] with d hd
    intro n
    have hnonneg : 0 ≤ d ^ n * (terminalMass σ τ w n h : ℝ) :=
      mul_nonneg (pow_nonneg hd.1 _) (terminalMass σ τ w n h).2
    rw [Real.norm_of_nonneg hnonneg]
    exact discount_term_le σ τ hd.1 hd.2.le w h n

private theorem discounted_score_tendsto (σ : Strategy G .one) (τ : Strategy G .two) :
    Tendsto (fun d ↦ discountedScore σ τ d ⟨[], G.initial⟩)
      (𝓝[Set.Ico (0 : ℝ) 1] 1) (𝓝 (expectedScore σ τ)) :=
  (discounted_mass_tendsto σ τ .one _).sub (discounted_mass_tendsto σ τ .two _)

end OMA.DiscountedGame

open OMA.DiscountedGame in
theorem OMA.solution : type_of% @OMA.S_mo_194732.main := by
  intro S _ G
  let l := 𝓝[Set.Ico (0 : ℝ) 1] 1
  haveI : l.NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_Ico zero_ne_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hm : ∀ᶠ d in l, d ∈ Set.Ico (0 : ℝ) 1 := self_mem_nhdsWithin
  have hf := (hm.mono fun _ hd ↦ exists_discounted_policy G hd.1 hd.2).frequently
  obtain ⟨b, hb⟩ := frequently_exists.mp hf
  refine ⟨stationaryChoice b .one, stationaryChoice b .two, fun σ' τ' ↦ ⟨?_, ?_⟩⟩
  · exact le_of_tendsto_of_tendsto_of_frequently (discounted_score_tendsto _ _)
      (discounted_score_tendsto _ _) (hb.mono fun _ h ↦ (h σ' τ' ⟨[], G.initial⟩).1)
  · exact le_of_tendsto_of_tendsto_of_frequently (discounted_score_tendsto _ _)
      (discounted_score_tendsto _ _) (hb.mono fun _ h ↦ (h σ' τ' ⟨[], G.initial⟩).2)
