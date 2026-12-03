import OMAStatements.S_mo_250435

-- Crux: For every group G, every k : ℕ, every family s : Fin k → G
-- with Subgroup.closure (Set.range s) = ⊤, and every n : ℕ, there exists
-- a finite set t : Set G with Subgroup.normalClosure t =
-- (⊤ : Subgroup G).lowerCentralSeries n.
-- In the succeeding quotient, the image of each previous generator is central.

open Subgroup
open scoped commutatorElement

private theorem lowerCentral_finite_normal_generators {G : Type*} [Group G]
    {k : ℕ} (s : Fin k → G) (hs : closure (Set.range s) = ⊤) (n : ℕ) :
    ∃ t : Set G, t.Finite ∧ normalClosure t = (⊤ : Subgroup G).lowerCentralSeries n := by
  induction n with
  | zero =>
    refine ⟨Set.range s, Set.finite_range s, ?_⟩
    exact top_unique (hs ▸ closure_le_normalClosure)
  | succ n ih =>
    obtain ⟨t, ht, htn⟩ := ih
    let u := (fun p : G × G => ⁅p.1, p.2⁆) '' (t ×ˢ Set.range s)
    let N := normalClosure u
    let q := QuotientGroup.mk' N
    refine ⟨u, (ht.prod (Set.finite_range s)).image _, ?_⟩
    rw [Subgroup.lowerCentralSeries_succ]
    refine le_antisymm (normalClosure_le_normal ?_) (commutator_le.mpr ?_)
    · rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      exact commutator_mem_commutator (htn ▸ subset_normalClosure ha) (mem_top b)
    have hqgen : closure (q '' Set.range s) = ⊤ := by
      rw [← MonoidHom.map_closure, hs, map_top_of_surjective q (QuotientGroup.mk'_surjective N)]
    have hcentral : normalClosure t ≤ (center (G ⧸ N)).comap q := by
      apply normalClosure_le_normal
      intro x hx
      have hxc : q x ∈ centralizer (q '' Set.range s) := by
        rw [mem_centralizer_iff]
        rintro _ ⟨y, hy, rfl⟩
        have hmem : ⁅x, y⁆ ∈ N := subset_normalClosure ⟨(x, y), ⟨hx, hy⟩, rfl⟩
        have hkill : q ⁅x, y⁆ = 1 := (QuotientGroup.eq_one_iff _).2 hmem
        rw [map_commutatorElement] at hkill
        exact (commutatorElement_eq_one_iff_mul_comm.mp hkill).symm
      rwa [← centralizer_closure, hqgen, coe_top, centralizer_univ] at hxc
    intro x hx y _
    apply (QuotientGroup.eq_one_iff _).1
    change q ⁅x, y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      ((mem_center_iff.mp (hcentral (htn.symm ▸ hx))) (q y)).symm

private theorem finite_enumeration {A : Type*} (t : Set A) (ht : t.Finite) :
    ∃ (k : ℕ) (s : Fin k → A), Set.range s = t := by
  classical
  letI := ht.fintype
  let e := (Fintype.equivFin t).symm
  refine ⟨_, fun i => (e i).val, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact (e i).property
  · intro x hx
    obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    exact ⟨i, congrArg Subtype.val hi⟩

private theorem exists_generators (G : Type*) [Group G] [Group.FG G] :
    ∃ (k : ℕ) (s : Fin k → G), closure (Set.range s) = ⊤ := by
  obtain ⟨t, ht, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨k, s, hs⟩ := finite_enumeration t hfin
  exact ⟨k, s, hs.symm ▸ ht⟩

private theorem fg_of_map_and_inf {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (H : Subgroup G) (hmap : (H.map f).FG) (hker : (H ⊓ f.ker).FG) : H.FG := by
  classical
  obtain ⟨t, hgen, ht⟩ := (Subgroup.fg_iff _).mp hmap
  obtain ⟨k, s, hs⟩ := finite_enumeration t ht
  have hmem (i : Fin k) : s i ∈ H.map f :=
    hgen ▸ subset_closure (hs ▸ Set.mem_range_self i)
  choose a ha haf using hmem
  let K := closure (Set.range a)
  have hKH : K ≤ H := (closure_le H).mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  have hKmap : K.map f = H.map f := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    simpa only [Function.comp_def, haf, hs] using hgen
  have heq : K ⊔ (H ⊓ f.ker) = H := by
    refine le_antisymm (sup_le hKH inf_le_left) ?_
    intro x hx
    have hfx : f x ∈ K.map f := hKmap ▸ mem_map_of_mem f hx
    obtain ⟨y, hy, hfy⟩ := hfx
    have hdiff : y⁻¹ * x ∈ H ⊓ f.ker := by
      refine ⟨H.mul_mem (H.inv_mem (hKH hy)) hx, ?_⟩
      simp [MonoidHom.mem_ker, hfy]
    simpa using (K ⊔ (H ⊓ f.ker)).mul_mem
      ((le_sup_left : K ≤ K ⊔ (H ⊓ f.ker)) hy)
      ((le_sup_right : H ⊓ f.ker ≤ K ⊔ (H ⊓ f.ker)) hdiff)
  rw [← heq]
  exact ((Subgroup.fg_iff K).2 ⟨Set.range a, rfl, Set.finite_range a⟩).sup hker

private abbrev centralCommGroup {G : Type*} [Group G] {N : Subgroup G}
    (h : N ≤ center G) : CommGroup N where
  mul_comm a b := Subtype.ext (((Subgroup.mem_center_iff.mp (h a.property)) b.val).symm)

private theorem fg_abelian_subgroup {A : Type*} [CommGroup A] [Group.FG A]
    (H : Subgroup A) : H.FG := by
  letI : Module.Finite ℤ (Additive A) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  apply (Subgroup.fg_iff_add_fg H).2
  rw [← AddSubgroup.toIntSubmodule_toAddSubgroup H.toAddSubgroup, ← Submodule.fg_iff_addSubgroup_fg]
  exact IsNoetherian.noetherian _

private theorem last_central_term {G : Type*} [Group G] [Group.FG G] {n : ℕ}
    (h : (⊤ : Subgroup G).lowerCentralSeries (n + 1) = ⊥) :
    let N := (⊤ : Subgroup G).lowerCentralSeries n
    N ≤ center G ∧ N.FG ∧ (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries n = ⊥ := by
  dsimp only
  let N := (⊤ : Subgroup G).lowerCentralSeries n
  let q := QuotientGroup.mk' N
  have hcentral : N ≤ center G :=
    commutator_top_right_eq_bot_iff_le_center.mp h
  refine ⟨hcentral, ?_, ?_⟩
  · obtain ⟨k, s, hs⟩ := exists_generators G
    obtain ⟨t, ht, htn⟩ := lowerCentral_finite_normal_generators s hs n
    have htN : t ⊆ N := by
      change t ⊆ (⊤ : Subgroup G).lowerCentralSeries n
      rw [← htn]
      exact subset_normalClosure
    have htc : Group.conjugatesOfSet t = t := by
      refine Set.Subset.antisymm ?_ Group.subset_conjugatesOfSet
      intro x hx
      obtain ⟨y, hy, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      rwa [← hconj.eq_of_left_mem_center (hcentral (htN hy))]
    exact (Subgroup.fg_iff _).2 ⟨t, by simpa [normalClosure, htc] using htn, ht⟩
  · rw [← map_top_of_surjective q (QuotientGroup.mk'_surjective N), ← Subgroup.map_lowerCentralSeries]
    exact (Subgroup.map_eq_bot_iff N).mpr (QuotientGroup.ker_mk' N).ge

private theorem fg_nilpotent_subgroup {G : Type*} [Group G] [Group.FG G] {n : ℕ}
    (hn : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) (H : Subgroup G) : H.FG := by
  induction n generalizing G with
  | zero =>
    have ht : (⊤ : Subgroup G) = ⊥ := hn
    have hh : H = ⊥ := le_bot_iff.mp (ht ▸ le_top)
    exact hh ▸ Subgroup.FG.bot
  | succ n ih =>
    let N := (⊤ : Subgroup G).lowerCentralSeries n
    let q := QuotientGroup.mk' N
    obtain ⟨hc, hf, hq⟩ := last_central_term hn
    letI : CommGroup N := centralCommGroup hc
    letI : Group.FG N := (Group.fg_iff_subgroup_fg N).mpr hf
    apply fg_of_map_and_inf q H (ih hq (H.map q))
    rw [show q.ker = N from QuotientGroup.ker_mk' N, ← Subgroup.subgroupOf_map_subtype]
    obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp (fg_abelian_subgroup (H.comap N.subtype))
    exact (Subgroup.fg_iff _).2
      ⟨N.subtype '' S, by rw [← MonoidHom.map_closure, hS]; rfl, hfin.image _⟩

private theorem finite_relators {G : Type*} [Group G] {n k : ℕ}
    (hn : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) (s : Fin k → G)
    (hs : closure (Set.range s) = ⊤) :
    ∃ (m : ℕ) (r : Fin m → FreeGroup (Fin k)),
      normalClosure (Set.range r) = (FreeGroup.lift s).ker := by
  classical
  let F := FreeGroup (Fin k)
  let R := (⊤ : Subgroup F).lowerCentralSeries n
  let q := QuotientGroup.mk' R
  let K := (FreeGroup.lift s).ker
  have hR : R ≤ K := by
    apply (Subgroup.map_eq_bot_iff R (f := FreeGroup.lift s)).mp
    rw [Subgroup.map_lowerCentralSeries,
      map_top_of_surjective _ (FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hs), hn]
  have hQ : (⊤ : Subgroup (F ⧸ R)).lowerCentralSeries n = ⊥ := by
    rw [← map_top_of_surjective q (QuotientGroup.mk'_surjective R), ← Subgroup.map_lowerCentralSeries]
    exact (Subgroup.map_eq_bot_iff R).mpr (QuotientGroup.ker_mk' R).ge
  obtain ⟨t, ht, htn⟩ := lowerCentral_finite_normal_generators
    (FreeGroup.of : Fin k → F) (FreeGroup.closure_range_of _) n
  obtain ⟨u, hKu, hu⟩ := (Subgroup.fg_iff _).mp (fg_nilpotent_subgroup hQ (K.map q))
  obtain ⟨l, b, hb⟩ := finite_enumeration u hu
  have hmem (i : Fin l) : b i ∈ K.map q :=
    hKu ▸ subset_closure (hb ▸ Set.mem_range_self i)
  choose a ha haq using hmem
  let v := t ∪ Set.range a
  obtain ⟨m, r, hr⟩ := finite_enumeration v (ht.union (Set.finite_range a))
  refine ⟨m, r, ?_⟩
  rw [hr]
  have hVK : normalClosure v ≤ K := by
    apply normalClosure_le_normal
    rintro x (hx | ⟨i, rfl⟩)
    · apply hR
      change x ∈ (⊤ : Subgroup F).lowerCentralSeries n
      rw [← htn]
      exact subset_normalClosure hx
    · exact ha i
  have hVR : R ≤ normalClosure v := by
    change (⊤ : Subgroup F).lowerCentralSeries n ≤ normalClosure v
    rw [← htn]
    exact normalClosure_mono Set.subset_union_left
  have heq : (normalClosure v).map q = K.map q := by
    refine le_antisymm (map_mono hVK) ?_
    rw [← hKu, closure_le]
    intro x hx
    obtain ⟨i, rfl⟩ : x ∈ Set.range b := hb.symm ▸ hx
    exact ⟨a i, subset_normalClosure (Or.inr (Set.mem_range_self i)), haq i⟩
  exact map_injective_of_ker_le q (by simpa only [q, QuotientGroup.ker_mk'] using hVR)
    (by simpa only [q, QuotientGroup.ker_mk'] using hR) heq

open OMA.S_mo_250435 (wordValue)

private abbrev Word (k : ℕ) := List (Fin k × Bool)

private theorem value_eq_lift {G : Type*} [Group G] {k : ℕ}
    (s : Fin k → G) (w : Word k) : wordValue s w = FreeGroup.lift s (FreeGroup.mk w) := by
  rw [wordValue, FreeGroup.lift_mk]
  congr 1
  apply List.map_congr_left
  rintro ⟨i, b⟩ _
  cases b <;> rfl

private theorem value_append {G : Type*} [Group G] {k : ℕ}
    (s : Fin k → G) (u v : Word k) :
    wordValue s (u ++ v) = wordValue s u * wordValue s v := by
  simp only [value_eq_lift, ← FreeGroup.mul_mk, map_mul]

private theorem value_inverse {G : Type*} [Group G] {k : ℕ}
    (s : Fin k → G) (w : Word k) :
    wordValue s (FreeGroup.invRev w) = (wordValue s w)⁻¹ := by
  simp only [value_eq_lift, ← FreeGroup.inv_mk, map_inv]

private theorem value_map {G Q : Type*} [Group G] [Group Q] {k : ℕ}
    (f : G →* Q) (s : Fin k → G) (w : Word k) :
    wordValue (f ∘ s) w = f (wordValue s w) := by
  simp only [value_eq_lift]
  symm
  exact FreeGroup.lift_unique (f.comp (FreeGroup.lift s)) (by simp [Function.comp_def])

private theorem inverse_primrec (k : ℕ) : Primrec (FreeGroup.invRev : Word k → Word k) :=
  Primrec.list_reverse.comp (Primrec.list_map Primrec.id
    ((Primrec.dom_finite (fun a : Fin k × Bool => (a.1, !a.2))).comp₂ Primrec₂.right))

private theorem reduce_primrec (k : ℕ) : Primrec (FreeGroup.reduce : Word k → Word k) := by
  let step (a : Fin k × Bool) (l : Word k) :=
    @List.casesOn (Fin k × Bool) (fun _ => Word k) l [a]
      (fun b t => if a.1 = b.1 ∧ a.2 = !b.2 then t else a :: b :: t)
  have htest : Primrec₂ (fun (a b : Fin k × Bool) => decide (a.1 = b.1 ∧ a.2 = !b.2)) :=
    Primrec.dom_finite _
  have hstep : Primrec₂ step := by
    have hcons : Primrec₂ (fun (a : (Fin k × Bool) × Word k) (b : (Fin k × Bool) × Word k) =>
        if a.1.1 = b.1.1 ∧ a.1.2 = !b.1.2 then b.2 else a.1 :: b.1 :: b.2) :=
      (Primrec.cond
        (htest.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
        (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))).to₂.of_eq
            (by intro a b; simp [Bool.cond_decide])
    exact Primrec.list_casesOn Primrec.snd
      (Primrec.list_cons.comp Primrec.fst (Primrec.const [])) hcons
  apply (Primrec.list_foldr Primrec.id (Primrec.const [])
    (hstep.comp₂ (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))).of_eq
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    change w.foldr step [] = _ at ih
    change step a (w.foldr step []) = _
    rw [ih, FreeGroup.reduce.cons]

private theorem computable_exists_re {A B : Type*} [Primcodable A] [Primcodable B]
    {p : A × B → Prop} (hp : ComputablePred p) :
    REPred (fun a => ∃ b, p (a, b)) := by
  classical
  let f (a : A) (b : B) : Option Unit := if p (a, b) then some () else none
  have hf : Computable₂ f := by
    exact (Computable.cond hp.decide (Computable.const (some ())) (Computable.const none)).of_eq
      (by intro ab; simp [f, Bool.cond_decide])
  refine (Partrec.rfindOpt (Computable.bind_decode_iff.mpr hf)).dom_re.of_eq ?_
  intro a
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨i, u, hi⟩
    obtain ⟨b, _, hb⟩ := Option.mem_bind_iff.mp hi
    exact ⟨b, by simpa [f, Option.mem_def, ite_eq_left_iff] using hb⟩
  · rintro ⟨b, hb⟩
    exact ⟨Encodable.encode b, (), by simp [Encodable.encodek, f, hb]⟩

private abbrev Certificate (k m : ℕ) := List (Word k × (Fin m × Bool))

private def relatorPiece {k m : ℕ} (r : Fin m → Word k) (a : Word k × (Fin m × Bool)) :
    Word k :=
  a.1 ++ (if a.2.2 then r a.2.1 else FreeGroup.invRev (r a.2.1)) ++ FreeGroup.invRev a.1

private def certificateWord {k m : ℕ} (r : Fin m → Word k) (c : Certificate k m) : Word k :=
  c.flatMap (relatorPiece r)

private theorem piece_primrec {k m : ℕ} (r : Fin m → Word k) : Primrec (relatorPiece r) := by
  let signed (p : Fin m × Bool) := if p.2 then r p.1 else FreeGroup.invRev (r p.1)
  exact Primrec.list_append.comp
    (Primrec.list_append.comp Primrec.fst ((Primrec.dom_finite signed).comp Primrec.snd))
    ((inverse_primrec k).comp Primrec.fst)

private theorem piece_value {k m : ℕ} (r : Fin m → Word k)
    (a : Word k × (Fin m × Bool)) :
    FreeGroup.mk (relatorPiece r a) =
      FreeGroup.mk a.1 * (if a.2.2 then FreeGroup.mk (r a.2.1) else (FreeGroup.mk (r a.2.1))⁻¹) *
        (FreeGroup.mk a.1)⁻¹ := by
  rcases a with ⟨v, j, b⟩
  cases b <;> simp [relatorPiece, FreeGroup.mul_mk, FreeGroup.inv_mk]

private theorem certificate_correct {k m : ℕ} (r : Fin m → Word k) (g : FreeGroup (Fin k)) :
    (∃ c, FreeGroup.mk (certificateWord r c) = g) ↔
      g ∈ normalClosure (Set.range fun i => FreeGroup.mk (r i)) := by
  let N := normalClosure (Set.range fun i => FreeGroup.mk (r i))
  constructor
  · rintro ⟨c, rfl⟩
    change FreeGroup.mk (certificateWord r c) ∈ N
    induction c with
    | nil => exact N.one_mem
    | cons a c ih =>
      rw [certificateWord, List.flatMap_cons, ← FreeGroup.mul_mk, piece_value]
      apply N.mul_mem _ ih
      apply (inferInstance : N.Normal).conj_mem
      have h : FreeGroup.mk (r a.2.1) ∈ N := subset_normalClosure (Set.mem_range_self _)
      split
      · exact h
      · exact N.inv_mem h
  · intro hg
    have happ (a b : Certificate k m) :
        FreeGroup.mk (certificateWord r (a ++ b)) =
          FreeGroup.mk (certificateWord r a) * FreeGroup.mk (certificateWord r b) := by
      simp [certificateWord, FreeGroup.mul_mk]
    have hinv (c : Certificate k m) :
        ∃ d, FreeGroup.mk (certificateWord r d) = (FreeGroup.mk (certificateWord r c))⁻¹ := by
      induction c with
      | nil => exact ⟨[], by simp [certificateWord, ← FreeGroup.one_eq_mk]⟩
      | cons a c ih =>
        obtain ⟨d, hd⟩ := ih
        have hflip : FreeGroup.mk (relatorPiece r (a.1, (a.2.1, !a.2.2))) =
            (FreeGroup.mk (relatorPiece r a))⁻¹ := by
          rw [piece_value, piece_value]
          cases h : a.2.2 <;> simp [h, mul_inv_rev, mul_assoc]
        refine ⟨d ++ [(a.1, (a.2.1, !a.2.2))], ?_⟩
        rw [happ, hd, show certificateWord r [(a.1, (a.2.1, !a.2.2))] =
          relatorPiece r (a.1, (a.2.1, !a.2.2)) by simp [certificateWord], hflip]
        change _ = (FreeGroup.mk (relatorPiece r a ++ certificateWord r c))⁻¹
        rw [← FreeGroup.mul_mk, mul_inv_rev]
    change g ∈ Subgroup.closure (Group.conjugatesOfSet _) at hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨_, ⟨i, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨z, rfl⟩ := isConj_iff.mp hconj
      refine ⟨[(z.toWord, (i, true))], ?_⟩
      simp [certificateWord, piece_value, FreeGroup.mk_toWord]
    | one => exact ⟨[], rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a ++ b, happ a b⟩
    | inv x _ hx =>
      obtain ⟨c, rfl⟩ := hx
      exact hinv c

private def verifies {k m : ℕ} (r : Fin m → Word k) (w : Word k) (c : Certificate k m) : Prop :=
  FreeGroup.reduce (certificateWord r c) = FreeGroup.reduce w

private theorem verifies_primitive {k m : ℕ} (r : Fin m → Word k) :
    PrimrecPred (fun p : Word k × Certificate k m => verifies r p.1 p.2) :=
  Primrec.eq.comp
    ((reduce_primrec k).comp (Primrec.list_flatMap Primrec.snd
      ((piece_primrec r).comp₂ Primrec₂.right)))
    ((reduce_primrec k).comp Primrec.fst)

private theorem null_certificate {G : Type*} [Group G] {k m : ℕ} (s : Fin k → G)
    (r : Fin m → Word k)
    (hr : normalClosure (Set.range fun i => FreeGroup.mk (r i)) = (FreeGroup.lift s).ker)
    (w : Word k) : (∃ c, verifies r w c) ↔ wordValue s w = 1 := by
  simp only [verifies, value_eq_lift, ← MonoidHom.mem_ker, ← hr, ← certificate_correct]
  exact exists_congr fun c => ⟨FreeGroup.reduce.exact, FreeGroup.reduce.sound⟩

private theorem computable_pred_comp {A B : Type*} [Primcodable A] [Primcodable B]
    {p : B → Prop} {f : A → B} (hp : ComputablePred p) (hf : Computable f) :
    ComputablePred (fun a => p (f a)) := by
  classical
  exact ((hp.decide.comp hf).of_eq (by intro a; congr)).computablePred

private theorem computable_pred_and {A : Type*} [Primcodable A] {p q : A → Prop}
    (hp : ComputablePred p) (hq : ComputablePred q) :
    ComputablePred (fun a => p a ∧ q a) := by
  classical
  exact ((Primrec.and.to_comp.comp hp.decide hq.decide).of_eq
    (by intro a; by_cases h : p a <;> by_cases h' : q a <;> simp [h, h'])).computablePred

private theorem computable_pred_forall {A I : Type*} [Primcodable A] [Finite I]
    {p : I → A → Prop} (hp : ∀ i, ComputablePred (p i)) :
    ComputablePred (fun a => ∀ i, p i a) := by
  classical
  letI := Fintype.ofFinite I
  have hlist (l : List I) : ComputablePred (fun a => ∀ i ∈ l, p i a) := by
    induction l with
    | nil =>
      have htrue : ComputablePred (fun _ : A => True) :=
        ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const _, by simp⟩
      exact htrue.of_eq (by simp)
    | cons i l ih =>
      exact (computable_pred_and (hp i) ih).of_eq (by simp)
  exact (hlist Finset.univ.toList).of_eq (by simp)

private theorem value_cons {G : Type*} [Group G] {k : ℕ} (s : Fin k → G)
    (a : Fin k × Bool) (w : Word k) :
    wordValue s (a :: w) = (if a.2 then s a.1 else (s a.1)⁻¹) * wordValue s w := rfl

private theorem word_problem_finite {A : Type*} [Group A] [Finite A] {k : ℕ} (s : Fin k → A) :
    ComputablePred (fun w => wordValue s w = 1) := by
  classical
  letI := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let step (a : Fin k × Bool) (x : Fin (Fintype.card A)) :=
    e ((if a.2 then s a.1 else (s a.1)⁻¹) * e.symm x)
  have hstep : Primrec₂ step := Primrec.dom_finite _
  have hf : Primrec (fun w : Word k => w.foldr step (e 1)) :=
    Primrec.list_foldr Primrec.id (Primrec.const _) (hstep.comp₂
      (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))
  have hval (w : Word k) : w.foldr step (e 1) = e (wordValue s w) := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      rw [List.foldr_cons, ih, value_cons]
      simp [step]
  exact ((Primrec.eq.comp hf (Primrec.const (e 1))).computablePred).of_eq
    (by intro w; simpa only [hval] using e.injective.eq_iff)

private theorem word_problem_int {k : ℕ} (s : Fin k → Multiplicative ℤ) :
    ComputablePred (fun w => wordValue s w = 1) := by
  let v (a : Fin k × Bool) : ℤ := if a.2 then (s a.1).toAdd else -(s a.1).toAdd
  let step (a : Fin k × Bool) (x : ℕ × ℕ) := ((v a).toNat + x.1, (-(v a)).toNat + x.2)
  let F (w : Word k) := w.foldr step (0, 0)
  have hstep : Primrec₂ step :=
    (Primrec.pair
      (Primrec.nat_add.comp ((Primrec.dom_finite (fun a => (v a).toNat)).comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))
      (Primrec.nat_add.comp ((Primrec.dom_finite (fun a => (-(v a)).toNat)).comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))).to₂
  have hf : Primrec F :=
    Primrec.list_foldr Primrec.id (Primrec.const _) (hstep.comp₂
      (Primrec.fst.comp₂ Primrec₂.right) (Primrec.snd.comp₂ Primrec₂.right))
  have hval (w : Word k) : ((F w).1 : ℤ) - ((F w).2 : ℤ) = (wordValue s w).toAdd := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      have ha : ((v a).toNat : ℤ) - ((-(v a)).toNat : ℤ) = v a := by omega
      have hv : (if a.2 then s a.1 else (s a.1)⁻¹ : Multiplicative ℤ).toAdd = v a := by
        cases h : a.2 <;> simp [v, h]
      rw [value_cons, toAdd_mul, hv, ← ih]
      change (((v a).toNat + (F w).1 : ℕ) : ℤ) -
        (((-(v a)).toNat + (F w).2 : ℕ) : ℤ) = _
      omega
  refine ((Primrec.eq.comp (Primrec.fst.comp hf) (Primrec.snd.comp hf)).computablePred).of_eq ?_
  intro w
  change (F w).1 = (F w).2 ↔ (wordValue s w).toAdd = 0
  rw [← hval]
  omega

private theorem word_problem_abelian {A : Type*} [CommGroup A] [Group.FG A] {k : ℕ}
    (s : Fin k → A) : ComputablePred (fun w => wordValue s w = 1) := by
  obtain ⟨ι, j, _, _, p, hp, d, ⟨e⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod A
  let f (i : j) : A →* Multiplicative ℤ :=
    { toFun := fun a => (e a).1 i
      map_one' := by simp
      map_mul' := by intros; simp }
  let g (i : ι) : A →* Multiplicative (ZMod (p i ^ d i)) :=
    { toFun := fun a => (e a).2 i
      map_one' := by simp
      map_mul' := by intros; simp }
  have h₁ : ComputablePred (fun w => ∀ i : j, wordValue (f i ∘ s) w = 1) :=
    computable_pred_forall (fun i => word_problem_int (f i ∘ s))
  have h₂ : ComputablePred (fun w => ∀ i : ι, wordValue (g i ∘ s) w = 1) :=
    computable_pred_forall (fun i => by
      letI : NeZero (p i ^ d i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
      exact word_problem_finite (g i ∘ s))
  refine (computable_pred_and h₁ h₂).of_eq ?_
  intro w
  simp only [value_map]
  constructor
  · rintro ⟨h, h'⟩
    apply e.injective
    rw [map_one]
    exact Prod.ext (funext h) (funext h')
  · intro hw
    simp [hw]

private theorem value_surjective {G : Type*} [Group G] {k : ℕ} (s : Fin k → G)
    (hs : closure (Set.range s) = ⊤) : Function.Surjective (wordValue s) := by
  intro x
  obtain ⟨y, hy⟩ := (FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hs) x
  exact ⟨y.toWord, by simpa only [value_eq_lift, FreeGroup.mk_toWord] using hy⟩

private def substitute {k l : ℕ} (r : Fin l → Word k) (w : Word l) : Word k :=
  w.flatMap fun a => if a.2 then r a.1 else FreeGroup.invRev (r a.1)

private theorem substitute_primrec {k l : ℕ} (r : Fin l → Word k) : Primrec (substitute r) :=
  Primrec.list_flatMap Primrec.id ((Primrec.dom_finite
    (fun a : Fin l × Bool => if a.2 then r a.1 else FreeGroup.invRev (r a.1))).comp₂ Primrec₂.right)

private theorem value_substitute {G : Type*} [Group G] {k l : ℕ} (s : Fin k → G)
    (r : Fin l → Word k) (t : Fin l → G) (h : ∀ i, wordValue s (r i) = t i) (w : Word l) :
    wordValue s (substitute r w) = wordValue t w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change wordValue s ((if a.2 then r a.1 else FreeGroup.invRev (r a.1)) ++ substitute r w) = _
    rw [value_append, ih, value_cons]
    cases ha : a.2 <;> simp [ha, h, value_inverse]

-- For a nonidentity word, certify that its quotient image is nonidentity or
-- certify equality to a nonidentity word written in the central kernel.
private theorem computable_word_problem {G : Type*} [Group G] {n k : ℕ}
    (hn : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) (s : Fin k → G)
    (hs : closure (Set.range s) = ⊤) : ComputablePred (fun w => wordValue s w = 1) := by
  classical
  induction n generalizing G with
  | zero =>
    have ht : (⊤ : Subgroup G) = ⊥ := hn
    have h (x : G) : x = 1 := mem_bot.mp (ht ▸ mem_top x)
    have hp : ComputablePred (fun _ : Word k => True) :=
      ComputablePred.computable_iff.mpr ⟨fun _ => true, Computable.const _, by simp⟩
    exact hp.of_eq (by intro w; simp [h (wordValue s w)])
  | succ n ih =>
    letI : Group.FG G := Group.fg_iff.mpr ⟨Set.range s, hs, Set.finite_range s⟩
    let N := (⊤ : Subgroup G).lowerCentralSeries n
    let q := QuotientGroup.mk' N
    obtain ⟨hc, hf, hq⟩ := last_central_term hn
    letI : CommGroup N := centralCommGroup hc
    letI : Group.FG N := (Group.fg_iff_subgroup_fg N).mpr hf
    have hqs : closure (Set.range (q ∘ s)) = ⊤ := by
      rw [Set.range_comp, ← MonoidHom.map_closure, hs,
        map_top_of_surjective q (QuotientGroup.mk'_surjective N)]
    have hquot := ih hq (q ∘ s) hqs
    obtain ⟨l, t, ht⟩ := exists_generators N
    have hab := word_problem_abelian t
    obtain ⟨u, hu⟩ := (value_surjective s hs).hasRightInverse
    let d (i : Fin l) := u ((t i).val)
    have hexpand (v : Word l) : wordValue s (substitute d v) = ((wordValue t v : N) : G) := by
      rw [value_substitute s d (N.subtype ∘ t) (fun i => hu (t i).val), value_map]
      rfl
    obtain ⟨m, relators, hrelators⟩ := finite_relators hn s hs
    let r (i : Fin m) := (relators i).toWord
    have hr : normalClosure (Set.range fun i => FreeGroup.mk (r i)) = (FreeGroup.lift s).ker := by
      simpa only [r, FreeGroup.mk_toWord] using hrelators
    have hpos : REPred (fun w => wordValue s w = 1) :=
      (computable_exists_re (verifies_primitive r).computablePred).of_eq (null_certificate s r hr)
    let X := Bool × Word l × Certificate k m
    let p (a : Word k × X) : Prop :=
      if a.2.1 then wordValue (q ∘ s) a.1 ≠ 1
      else wordValue t a.2.2.1 ≠ 1 ∧ verifies r
        (a.1 ++ FreeGroup.invRev (substitute d a.2.2.1)) a.2.2.2
    have htrue : ComputablePred (fun a : Word k × X => wordValue (q ∘ s) a.1 ≠ 1) :=
      computable_pred_comp (f := fun a : Word k × X => a.1) hquot.not Computable.fst
    have hnonzero : ComputablePred (fun a : Word k × X => wordValue t a.2.2.1 ≠ 1) :=
      computable_pred_comp (f := fun a : Word k × X => a.2.2.1) hab.not
        (Computable.fst.comp (Computable.snd.comp Computable.snd))
    have hcert : ComputablePred (fun a : Word k × X => verifies r
        (a.1 ++ FreeGroup.invRev (substitute d a.2.2.1)) a.2.2.2) :=
      (verifies_primitive r).computablePred |> fun hp => computable_pred_comp hp <|
        (Primrec.pair (Primrec.list_append.comp Primrec.fst
          ((inverse_primrec k).comp ((substitute_primrec d).comp
            (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to_comp
    have hp : ComputablePred p := by
      refine ((Computable.cond (Computable.fst.comp Computable.snd) htrue.decide
        (computable_pred_and hnonzero hcert).decide).of_eq ?_).computablePred
      rintro ⟨w, b, v, c⟩
      cases b <;> simp [p]
    have heq (w : Word k) (v : Word l) :
        (∃ c, verifies r (w ++ FreeGroup.invRev (substitute d v)) c) ↔
          wordValue s w = ((wordValue t v : N) : G) := by
      rw [null_certificate s r hr, value_append, value_inverse, hexpand, mul_inv_eq_one]
    refine ComputablePred.computable_iff_re_compl_re'.2
      ⟨hpos, (computable_exists_re hp).of_eq ?_⟩
    intro w
    constructor
    · rintro ⟨⟨b, v, c⟩, h⟩ hw
      cases b with
      | true =>
        change wordValue (q ∘ s) w ≠ 1 at h
        exact h (by rw [value_map, hw, map_one])
      | false =>
        change wordValue t v ≠ 1 ∧ verifies r _ c at h
        have hwv := (heq w v).mp ⟨c, h.2⟩
        exact h.1 (N.subtype_injective (hwv.symm.trans hw))
    · intro hw
      by_cases hwq : wordValue (q ∘ s) w = 1
      · have hmem : wordValue s w ∈ N := (QuotientGroup.eq_one_iff _).mp
          ((value_map q s w).symm.trans hwq)
        obtain ⟨v, hv⟩ := value_surjective t ht ⟨wordValue s w, hmem⟩
        have hGv : wordValue s w = ((wordValue t v : N) : G) :=
          (congrArg Subtype.val hv).symm
        obtain ⟨c, hcv⟩ := (heq w v).mpr hGv
        refine ⟨(false, v, c), ?_⟩
        change wordValue t v ≠ 1 ∧ verifies r _ c
        exact ⟨fun hv1 => hw (hGv.trans (congrArg Subtype.val hv1)), hcv⟩
      · exact ⟨(true, [], []), hwq⟩

private theorem torsion_bound {G : Type*} [Group G] [Group.FG G] {n : ℕ}
    (hn : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : G, IsOfFinOrder g → g ^ m = 1 := by
  induction n generalizing G with
  | zero =>
    have ht : (⊤ : Subgroup G) = ⊥ := hn
    exact ⟨1, Nat.one_pos, fun g _ => (pow_one g).trans (mem_bot.mp (ht ▸ mem_top g))⟩
  | succ n ih =>
    let N := (⊤ : Subgroup G).lowerCentralSeries n
    let q := QuotientGroup.mk' N
    obtain ⟨hc, hf, hq⟩ := last_central_term hn
    letI : CommGroup N := centralCommGroup hc
    letI : Group.FG N := (Group.fg_iff_subgroup_fg N).mpr hf
    let T := CommGroup.torsion N
    letI : Group.FG T := (Group.fg_iff_subgroup_fg T).mpr (fg_abelian_subgroup T)
    letI : Finite T := CommGroup.finite_of_fg_isMulTorsion T (by
      intro x
      obtain ⟨b, hb, heq⟩ := (CommGroup.mem_torsion x.val).mp x.property |>.exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨b, hb, Subtype.ext heq⟩)
    obtain ⟨a, ha, hqa⟩ := ih hq
    refine ⟨a * Nat.card T, Nat.mul_pos ha Nat.card_pos, ?_⟩
    intro g hg
    have hgq : IsOfFinOrder (q g) := by
      obtain ⟨b, hb, heq⟩ := hg.exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨b, hb, by rw [← map_pow, heq, map_one]⟩
    have hpow : g ^ a ∈ N := (QuotientGroup.eq_one_iff _).mp (by
      change q (g ^ a) = 1
      rw [map_pow, hqa _ hgq])
    let x : N := ⟨g ^ a, hpow⟩
    have hxt : x ∈ T := by
      obtain ⟨b, hb, heq⟩ := (hg.pow (n := a)).exists_pow_eq_one
      exact (CommGroup.mem_torsion x).mpr
        (isOfFinOrder_iff_pow_eq_one.mpr ⟨b, hb, Subtype.ext heq⟩)
    let y : T := ⟨x, hxt⟩
    have hy : y ^ Nat.card T = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard y)
    rw [pow_mul]
    exact congrArg (fun z : T => (z.val : G)) hy

private def wordPower {k : ℕ} : ℕ → Word k → Word k
  | 0, _ => []
  | n + 1, w => wordPower n w ++ w

private theorem wordPower_primrec (k n : ℕ) : Primrec (wordPower (k := k) n) := by
  induction n with
  | zero => exact Primrec.const []
  | succ n ih => exact Primrec.list_append.comp ih Primrec.id

private theorem value_wordPower {G : Type*} [Group G] {k : ℕ} (s : Fin k → G)
    (n : ℕ) (w : Word k) : wordValue s (wordPower n w) = wordValue s w ^ n := by
  induction n with
  | zero => simp [wordPower, wordValue]
  | succ n ih => rw [wordPower, value_append, ih, pow_succ]

theorem OMA.solution : type_of% @OMA.S_mo_250435.main := by
  intro G _ _ k s hs
  letI : Group.FG G := Group.fg_iff.mpr ⟨Set.range s, hs, Set.finite_range s⟩
  obtain ⟨n, hn⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := G)).mp inferInstance
  obtain ⟨m, hm, hbound⟩ := torsion_bound hn
  refine (computable_pred_comp (computable_word_problem hn s hs)
    (wordPower_primrec k m).to_comp).of_eq ?_
  intro w
  rw [value_wordPower]
  exact ⟨fun h => isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, h⟩, hbound _⟩
