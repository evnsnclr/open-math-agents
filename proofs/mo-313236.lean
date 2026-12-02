import OMAStatements.S_mo_313236

/-!
Crux. For every family of seed types S : ℕ → Type u, there is a family of types
T : ℕ → Type u depending only on S with the following property. For every
inclusion prespectrum X and every family of seed maps sₙ : S n → Xₙ, there
are subsets Aₙ ⊆ Xₙ and injections Aₙ → T n, for all n : ℕ, such that
sₙ(a) ∈ Aₙ for every n and a : S n, and for every n and x : Xₙ,
x ∈ Aₙ if and only if eval(X.adjointMap n x, z) ∈ Aₙ₊₁ for every z : Circle.
With the compactly generated subspace topologies, this equivalence makes
each restricted adjoint a pullback of the original closed embedding.
-/

namespace OMA.PrespectrumProof

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Set
open OMA.S_mo_313236

universe u v

private inductive Term (S : ℕ → Type u) : ℕ → Type u
  | seed {n} : S n → Term S n
  | eval {n} : Term S n → Circle → Term S (n + 1)
  | prev {n} : (Circle → Term S (n + 1)) → Term S n

private theorem eq_of_eval {X : InclusionPrespectrum.{u}} {n : ℕ}
    {x y : (X.obj.level n).toTop}
    (h : ∀ z, (X.obj.adjointMap n x).eval z = (X.obj.adjointMap n y).eval z) : x = y := by
  apply (X.property n).injective
  apply Subtype.ext
  exact ContinuousMap.ext h

private noncomputable def interpret {S : ℕ → Type u} (X : InclusionPrespectrum.{u})
    (seed : ∀ n, S n → (X.obj.level n).toTop) {n : ℕ} (t : Term S n) :
    Option (X.obj.level n).toTop := by
  classical
  refine Term.rec (motive := fun n _ => Option (X.obj.level n).toTop) (fun a => some (seed _ a))
    (fun t z r => r.map (fun x => (X.obj.adjointMap _ x).eval z)) ?_ t
  intro n ts r
  exact if h : ∃ x, ∀ z, r z = some ((X.obj.adjointMap n x).eval z)
    then some (Classical.choose h) else none

private def generated {S : ℕ → Type u} {X : InclusionPrespectrum.{u}}
    (seed : ∀ n, S n → (X.obj.level n).toTop) (n : ℕ) : Set (X.obj.level n).toTop :=
  {x | ∃ t : Term S n, interpret X seed t = some x}

private theorem seed_mem {S : ℕ → Type u} {X : InclusionPrespectrum.{u}}
    (seed : ∀ n, S n → (X.obj.level n).toTop) (n : ℕ) (s : S n) :
    seed n s ∈ generated seed n :=
  ⟨.seed s, rfl⟩

private theorem mem_generated_iff {S : ℕ → Type u} {X : InclusionPrespectrum.{u}}
    (seed : ∀ n, S n → (X.obj.level n).toTop) (n : ℕ) (x : (X.obj.level n).toTop) :
    x ∈ generated seed n ↔ ∀ z, (X.obj.adjointMap n x).eval z ∈ generated seed (n + 1) := by
  classical
  constructor
  · rintro ⟨t, ht⟩ z
    refine ⟨.eval t z, ?_⟩
    change (interpret X seed t).map _ = _
    rw [ht]
    rfl
  · intro h
    choose ts hts using h
    refine ⟨.prev ts, ?_⟩
    change (if h' : ∃ y, ∀ z, interpret X seed (ts z) =
      some ((X.obj.adjointMap n y).eval z) then some (Classical.choose h') else none) = some x
    have hex : ∃ y, ∀ z, interpret X seed (ts z) =
        some ((X.obj.adjointMap n y).eval z) := ⟨x, hts⟩
    rw [dif_pos hex]
    congr 1
    apply eq_of_eval (X := X)
    intro z
    exact Option.some.inj ((Classical.choose_spec hex z).symm.trans (hts z))

private noncomputable def termRepresentation {S : ℕ → Type u} {X : InclusionPrespectrum.{u}}
    (seed : ∀ n, S n → (X.obj.level n).toTop) (n : ℕ) :
    generated seed n ↪ Term S n where
  toFun x := Classical.choose x.property
  inj' := by
    intro x y h
    apply Subtype.ext
    have hx : interpret X seed (Classical.choose x.property) = some x.val :=
      Classical.choose_spec x.property
    have hy : interpret X seed (Classical.choose y.property) = some y.val :=
      Classical.choose_spec y.property
    rw [show Classical.choose x.property = Classical.choose y.property from h] at hx
    exact Option.some.inj (hx.symm.trans hy)

private def WeakHausdorff (A : Type u) [TopologicalSpace A] : Prop :=
  ∀ (K : CompHaus.{u}) (f : C(K, A)), IsClosed (Set.range f)

private theorem probe_to_k {A : Type v} [t : TopologicalSpace A]
    (K : CompHaus.{u}) (g : C(K, A)) :
    Continuous[inferInstance, compactlyGenerated.{u} A] g := by
  let I := Σ K : CompHaus.{u}, C(K, A)
  let F : (Σ i : I, (i.1 : Type u)) → A := fun i => i.1.2 i.2
  have hF : Continuous[inferInstance, coinduced F inferInstance] F :=
    continuous_coinduced_rng
  exact @Continuous.comp (K : Type u) (Σ i : I, (i.1 : Type u)) A _ _
    (coinduced F inferInstance) _ _ hF
    (continuous_sigmaMk (σ := fun i : I => (i.1 : Type u)) (i := ⟨K, g⟩))

private theorem continuous_from_k {A : Type v} [t : TopologicalSpace A] :
    Continuous[compactlyGenerated.{u} A, t] (id : A → A) :=
  continuous_from_compactlyGenerated _ fun _ g => g.continuous

private theorem cg_k (A : Type v) [tA : TopologicalSpace A] :
    @UCompactlyGeneratedSpace.{u} A (compactlyGenerated.{u} A) := by
  let t : TopologicalSpace A := compactlyGenerated.{u} A
  refine @uCompactlyGeneratedSpace_of_continuous_maps A t ?_
  intro Y tY f hf
  refine @continuous_from_compactlyGenerated A Y tA tY f ?_
  intro K g
  exact hf K (@ContinuousMap.mk (K : Type u) A K.toTop.str t
    (@ContinuousMap.toFun _ _ K.toTop.str tA g) (@probe_to_k A tA K g))

private theorem continuous_to_k {A : Type v} {B : Type*} [tA : TopologicalSpace A]
    [tB : TopologicalSpace B] [UCompactlyGeneratedSpace.{u} A] {f : A → B}
    (hf : Continuous f) : Continuous[inferInstance, compactlyGenerated.{u} B] f := by
  let t : TopologicalSpace B := compactlyGenerated.{u} B
  refine continuous_from_uCompactlyGeneratedSpace (tY := t) f ?_
  intro K g
  exact @probe_to_k B tB K
    (@ContinuousMap.mk (K : Type u) B K.toTop.str tB (f ∘ g.toFun)
      (@Continuous.comp _ A B K.toTop.str tA tB _ _ hf g.continuous_toFun))

private theorem probe_cg (K : CompHaus.{u}) : CompactlyGeneratedSpace K :=
  ⟨continuous_id_iff_le.mp (probe_to_k K (ContinuousMap.id K))⟩

private theorem wh_k {A : Type u} [t : TopologicalSpace A] (h : WeakHausdorff A) :
    @WeakHausdorff A (compactlyGenerated.{u} A) := by
  intro K g
  let tK := @compactlyGenerated.{u} A t
  let f := @ContinuousMap.toFun (K : Type u) A K.toTop.str tK g
  have h₁ : @Continuous A A tK t id := @continuous_from_k A t
  have h₂ : @Continuous (K : Type u) A K.toTop.str t f :=
    @Continuous.comp (K : Type u) A A K.toTop.str tK t f id h₁
      (@ContinuousMap.continuous_toFun _ _ K.toTop.str tK g)
  exact @IsClosed.preimage A A tK t id h₁ _ (h K (@ContinuousMap.mk _ _ K.toTop.str t f h₂))

private theorem wh_induced {A B : Type u} [TopologicalSpace B] {f : A → B}
    (hf : Function.Injective f) (hB : WeakHausdorff B) :
    @WeakHausdorff A (TopologicalSpace.induced f inferInstance) := by
  intro K g
  let t : TopologicalSpace A := induced f inferInstance
  have hc : Continuous[t, inferInstance] f :=
    continuous_induced_dom
  have hh : IsClosed[t] (f ⁻¹' Set.range (f ∘ g)) :=
    (hB K ⟨f ∘ g, hc.comp g.continuous⟩).preimage hc
  convert hh using 1
  ext x
  change (∃ k, g k = x) ↔ ∃ k, f (g k) = f x
  exact exists_congr (fun _ => hf.eq_iff.symm)

private theorem wh_t1 {A : Type u} [TopologicalSpace A] (h : WeakHausdorff A) : T1Space A := by
  constructor
  intro x
  have hc := h (CompHaus.of PUnit.{u + 1}) (ContinuousMap.const _ x)
  change IsClosed (Set.range (fun _ : PUnit.{u + 1} => x)) at hc
  rwa [Set.range_const] at hc

private theorem wh_closedMap {A : Type u} [TopologicalSpace A] (h : WeakHausdorff A)
    (K : CompHaus.{u}) (f : C(K, A)) : IsClosedMap f := by
  intro s hs
  letI : CompactSpace s := isCompact_iff_compactSpace.mp hs.isCompact
  let g : C(s, A) := ⟨f ∘ Subtype.val, f.continuous.comp continuous_subtype_val⟩
  have hg := h (CompHaus.of s) g
  convert hg using 1
  ext a
  exact ⟨fun ⟨x, hx, hax⟩ => ⟨⟨x, hx⟩, hax⟩,
    fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩⟩

private theorem wh_range_t2 {A : Type u} [TopologicalSpace A] (h : WeakHausdorff A)
    (K : CompHaus.{u}) (f : C(K, A)) : T2Space (Set.range f) := by
  letI : T1Space A := wh_t1 h
  letI : NormalSpace K := @NormalSpace.of_compactSpace_r1Space (K : Type u) K.toTop.str
    K.is_compact (@T2Space.r1Space (K : Type u) K.toTop.str K.is_hausdorff)
  let q : K → Set.range f := Set.rangeFactorization f
  have cq : Continuous q := f.continuous.subtype_mk _
  have hq : IsClosedMap q := (wh_closedMap h K f).subtype_mk _
  have sq : Function.Surjective q := Set.rangeFactorization_surjective
  constructor
  intro x y hxy
  have hd : Disjoint (q ⁻¹' {x}) (q ⁻¹' {y}) :=
    Set.disjoint_left.2 fun a hx hy => hxy ((Set.mem_singleton_iff.mp hx).symm.trans
      (Set.mem_singleton_iff.mp hy))
  obtain ⟨U, V, hU, hV, hxU, hyV, huv⟩ :=
    normal_separation (isClosed_singleton.preimage cq) (isClosed_singleton.preimage cq) hd
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hq _ hU.isClosed_compl).isOpen_compl,
    (hq _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨a, ha, hax⟩
    exact ha (hxU hax)
  · rintro ⟨a, ha, hay⟩
    exact ha (hyV hay)
  · refine Set.disjoint_left.2 fun z hz hz' => ?_
    obtain ⟨a, rfl⟩ := sq z
    have haU : a ∈ U := Classical.byContradiction fun ha => hz ⟨a, ha, rfl⟩
    have haV : a ∈ V := Classical.byContradiction fun ha => hz' ⟨a, ha, rfl⟩
    exact Set.disjoint_left.1 huv haU haV

private theorem wh_pi {ι : Type u} {A : ι → Type u} [∀ i, TopologicalSpace (A i)]
    (h : ∀ i, WeakHausdorff (A i)) : WeakHausdorff (∀ i, A i) := by
  intro K f
  let fi (i : ι) : C(K, A i) := ⟨fun x => f x i, (continuous_apply i).comp f.continuous⟩
  letI (i : ι) : T2Space (Set.range (fi i)) := wh_range_t2 (h i) K (fi i)
  let q : K → ∀ i, Set.range (fi i) := fun x i => Set.rangeFactorization (fi i) x
  have cq : Continuous q := continuous_pi fun i => (fi i).continuous.subtype_mk _
  have he : IsClosedEmbedding (fun (x : ∀ i, Set.range (fi i)) i => (x i).val) :=
    IsClosedEmbedding.piMap fun i => (h i K (fi i)).isClosedEmbedding_subtypeVal
  have hh := he.isClosedMap _ (isCompact_range cq).isClosed
  rw [← Set.range_comp] at hh
  exact hh

private abbrev RawLoop (X : BasedCGWH.{u}) :=
  {f : C(Circle, X.toTop) // f 1 = X.basepoint}

private theorem loop_cg (X : BasedCGWH.{u}) : CompactlyGeneratedSpace (LoopSpace X) :=
  cg_k (RawLoop X)

private theorem continuous_loop_val (X : BasedCGWH.{u}) :
    Continuous (fun f : LoopSpace X => (Subtype.val f : C(Circle, X.toTop))) := by
  exact continuous_subtype_val.comp (continuous_from_k (A := RawLoop X))

private theorem continuous_eval_loop {A : Type v} [TopologicalSpace A]
    {X : BasedCGWH.{u}} {f : A → LoopSpace X} (h : Continuous f) :
    Continuous (fun p : A × Circle => (f p.1).eval p.2) :=
  continuous_eval.comp (((continuous_loop_val X).comp h).prodMap continuous_id)

private theorem continuous_loop {A : Type u} [TopologicalSpace A] [CompactlyGeneratedSpace A]
    {X : BasedCGWH.{u}} (f : A → LoopSpace X)
    (h : ∀ (K : CompHaus.{u}) (g : C(K, A)),
      Continuous (fun p : K × Circle => (f (g p.1)).eval p.2)) : Continuous f := by
  apply continuous_from_uCompactlyGeneratedSpace f
  intro K g
  letI := probe_cg K
  have hc : Continuous (fun x : K => (Subtype.val (f (g x)) : C(Circle, X.toTop))) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (h K g)
  have hd : @Continuous (K : Type u) (RawLoop X) _ instTopologicalSpaceSubtype
      (fun x => f (g x)) :=
    hc.subtype_mk _
  exact @continuous_to_k _ (RawLoop X) _ instTopologicalSpaceSubtype _ _ hd

private noncomputable def loopMap {X Y : BasedCGWH.{u}} (f : C(X.toTop, Y.toTop))
    (hf : f X.basepoint = Y.basepoint) (l : LoopSpace X) : LoopSpace Y :=
  ⟨f.comp l.val, (congrArg f l.property).trans hf⟩

private theorem continuous_loopMap {X Y : BasedCGWH.{u}} (f : C(X.toTop, Y.toTop))
    (hf : f X.basepoint = Y.basepoint) : Continuous (loopMap f hf) := by
  letI := loop_cg X
  have h : @Continuous (LoopSpace X) (RawLoop Y) _ instTopologicalSpaceSubtype
      (loopMap f hf) :=
    ((ContinuousMap.continuous_postcomp f).comp (continuous_loop_val X)).subtype_mk _
  exact @continuous_to_k _ (RawLoop Y) _ instTopologicalSpaceSubtype _ _ h

private theorem loop_ext {X : BasedCGWH.{u}} {f g : LoopSpace X}
    (h : ∀ z, f.eval z = g.eval z) : f = g :=
  Subtype.ext (ContinuousMap.ext h)

private theorem closedEmbedding_of_probe_lifts {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [CompactlyGeneratedSpace B] {f : A → B}
    (hf : Continuous f) (hi : Function.Injective f) (hr : IsClosed (Set.range f))
    (hl : ∀ (K : CompHaus.{u}) (g : C(K, B)), (∀ x, g x ∈ Set.range f) →
      ∃ q : C(K, A), ∀ x, f (q x) = g x) : IsClosedEmbedding f := by
  refine IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨hf, hi, fun s hs => UCompactlyGeneratedSpace.isClosed ?_⟩
  intro K g
  let P := g ⁻¹' Set.range f
  have hP : IsClosed P := hr.preimage g.continuous
  letI : CompactSpace P := isCompact_iff_compactSpace.mp hP.isCompact
  let g' : C(P, B) := ⟨g ∘ Subtype.val, g.continuous.comp continuous_subtype_val⟩
  obtain ⟨q, hq⟩ := hl (CompHaus.of P) g' (fun x => x.property)
  have he : g ⁻¹' (f '' s) = Subtype.val '' (q ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨a, ha, hax⟩
      let y : P := ⟨x, ⟨a, hax⟩⟩
      refine ⟨y, ?_, rfl⟩
      change q y ∈ s
      rwa [hi ((hq y).trans hax.symm)]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨q y, hy, hq y⟩
  rw [he]
  exact hP.isClosedMap_subtype_val _ (hs.preimage q.continuous)

private abbrev Coordinates {ι : Type u} (X : ι → InclusionPrespectrum.{u}) (n : ℕ) :=
  ∀ i, ((X i).obj.level n).toTop

private noncomputable def stepTuple {ι : Type u} (X : ι → InclusionPrespectrum.{u}) (n : ℕ)
    (x : Coordinates X n) (z : Circle) : Coordinates X (n + 1) :=
  fun i => ((X i).obj.adjointMap n (x i)).eval z

private structure Model {ι : Type u} (X : ι → InclusionPrespectrum.{u}) where
  carrier : ℕ → Type u
  embed : ∀ n, carrier n ↪ Coordinates X n
  point : ∀ n, carrier n
  point_eq : ∀ n i, embed n (point n) i = ((X i).obj.level n).basepoint
  saturated : ∀ n (x : Coordinates X n), x ∈ Set.range (embed n) ↔
    ∀ z, stepTuple X n x z ∈ Set.range (embed (n + 1))

namespace Model

variable {ι : Type u} {X : ι → InclusionPrespectrum.{u}} (M : Model X)

private abbrev raw (n : ℕ) : TopologicalSpace (M.carrier n) :=
  induced (M.embed n) inferInstance

private noncomputable def level (n : ℕ) : BasedCGWH.{u} where
  toTop := @TopCat.of (M.carrier n) (@compactlyGenerated.{u} _ (M.raw n))
  basepoint := M.point n
  isCompactlyGenerated := @cg_k _ (M.raw n)
  isWeakHausdorff := @wh_k _ (M.raw n) <|
    wh_induced (M.embed n).injective (wh_pi fun i => ((X i).obj.level n).isWeakHausdorff)

private theorem continuous_coordinate (n : ℕ) (i : ι) :
    Continuous (fun a : (M.level n).toTop => M.embed n a i) := by
  have h : Continuous[M.raw n, inferInstance] (M.embed n : M.carrier n → Coordinates X n) :=
    continuous_induced_dom
  have h' : Continuous (fun a : (M.level n).toTop => M.embed n a) :=
    @Continuous.comp (M.level n).toTop (M.carrier n) (Coordinates X n)
      (M.level n).toTop.str (M.raw n) _ _ _ h (@continuous_from_k _ (M.raw n))
  exact (continuous_apply i).comp h'

private theorem continuous_lift {A : Type v} [TopologicalSpace A] [UCompactlyGeneratedSpace.{u} A]
    {n : ℕ} (f : A → (M.level n).toTop) (h : ∀ i, Continuous (fun a => M.embed n (f a) i)) :
    Continuous f := by
  have hc : @Continuous A (M.carrier n) _ (M.raw n) f :=
    continuous_induced_rng.mpr (continuous_pi h)
  exact @continuous_to_k _ _ _ (M.raw n) _ _ hc

private noncomputable def step (n : ℕ) (a : M.carrier n) (z : Circle) : M.carrier (n + 1) :=
  Classical.choose ((M.saturated n (M.embed n a)).mp (mem_range_self a) z)

private theorem step_embed (n : ℕ) (a : M.carrier n) (z : Circle) :
    M.embed (n + 1) (M.step n a z) = stepTuple X n (M.embed n a) z :=
  Classical.choose_spec ((M.saturated n (M.embed n a)).mp (mem_range_self a) z)

private noncomputable def adj (n : ℕ) (a : (M.level n).toTop) : LoopSpace (M.level (n + 1)) :=
  ⟨⟨M.step n a, by
      apply M.continuous_lift
      intro i
      change Continuous (fun z : Circle => M.embed (n + 1) (M.step n a z) i)
      exact (continuous_congr (fun z => congrFun (M.step_embed n a z) i)).mpr
        (((X i).obj.adjointMap n (M.embed n a i)).val).continuous⟩, by
    apply (M.embed (n + 1)).injective
    change M.embed (n + 1) (M.step n a 1) = M.embed (n + 1) (M.point (n + 1))
    exact (M.step_embed n a 1).trans (funext fun i =>
      (((X i).obj.adjointMap n (M.embed n a i)).property).trans (M.point_eq (n + 1) i).symm)⟩

private theorem adj_eval (n : ℕ) (a : (M.level n).toTop) (z : Circle) (i : ι) :
    M.embed (n + 1) ((M.adj n a).eval z) i =
      ((X i).obj.adjointMap n (M.embed n a i)).eval z :=
  congrFun (M.step_embed n a z) i

private theorem continuous_adj (n : ℕ) : Continuous (M.adj n) := by
  letI := (M.level n).isCompactlyGenerated
  apply continuous_loop
  intro K g
  letI : CompactlyGeneratedSpace (K × Circle) := probe_cg (CompHaus.of (K × Circle))
  apply M.continuous_lift
  intro i
  simp only [M.adj_eval]
  exact continuous_eval_loop <|
    ((X i).obj.adjointMap n).continuous.comp ((M.continuous_coordinate n i).comp g.continuous)

private noncomputable def spectrum : Prespectrum.{u} where
  level := M.level
  adjointMap n := ⟨M.adj n, M.continuous_adj n⟩
  adjointMap_basepoint n z := by
    apply (M.embed (n + 1)).injective
    funext i
    change M.embed (n + 1) ((M.adj n (M.point n)).eval z) i = M.embed (n + 1) (M.point (n + 1)) i
    refine (M.adj_eval n (M.point n) z i).trans ?_
    rw [M.point_eq n i, (X i).obj.adjointMap_basepoint, M.point_eq (n + 1) i]

private noncomputable def coordinate (n : ℕ) (i : ι) :
    C((M.level n).toTop, ((X i).obj.level n).toTop) :=
  ⟨fun a => M.embed n a i, M.continuous_coordinate n i⟩

private theorem loop_coordinate_adj (n : ℕ) (i : ι) (a : (M.level n).toTop) :
    loopMap (M.coordinate (n + 1) i) (M.point_eq (n + 1) i) (M.adj n a) =
      (X i).obj.adjointMap n (M.coordinate n i a) :=
  loop_ext (fun z => M.adj_eval n a z i)

private theorem adj_range (n : ℕ) (l : LoopSpace (M.level (n + 1))) :
    l ∈ Set.range (M.adj n) ↔ ∀ i,
      loopMap (M.coordinate (n + 1) i) (M.point_eq (n + 1) i) l ∈
        Set.range ((X i).obj.adjointMap n) := by
  constructor
  · rintro ⟨a, rfl⟩ i
    exact ⟨M.coordinate n i a, (M.loop_coordinate_adj n i a).symm⟩
  · intro h
    choose x hx using h
    have h' : ∀ z, stepTuple X n x z ∈ Set.range (M.embed (n + 1)) := by
      intro z
      refine ⟨l.eval z, funext fun i => ?_⟩
      exact congrArg (fun f : LoopSpace ((X i).obj.level (n + 1)) => f.eval z) (hx i).symm
    obtain ⟨a, ha⟩ := (M.saturated n x).mpr h'
    refine ⟨a, loop_ext (fun z => (M.embed (n + 1)).injective (funext fun i => ?_))⟩
    refine (M.adj_eval n a z i).trans ?_
    rw [ha]
    exact congrArg (fun f : LoopSpace ((X i).obj.level (n + 1)) => f.eval z) (hx i)

private theorem isClosedEmbedding_adj (n : ℕ) : IsClosedEmbedding (M.adj n) := by
  letI := loop_cg (M.level (n + 1))
  refine closedEmbedding_of_probe_lifts (M.continuous_adj n) ?_ ?_ ?_
  · intro a b hab
    apply (M.embed n).injective
    funext i
    apply eq_of_eval (X := X i)
    intro z
    exact (M.adj_eval n a z i).symm.trans
      ((congrArg (fun l : LoopSpace (M.level (n + 1)) => M.embed (n + 1) (l.eval z) i) hab).trans
        (M.adj_eval n b z i))
  · have h : Set.range (M.adj n) = ⋂ i,
        (loopMap (M.coordinate (n + 1) i) (M.point_eq (n + 1) i)) ⁻¹'
          Set.range ((X i).obj.adjointMap n) := by
      ext l
      rw [Set.mem_iInter, M.adj_range]
      rfl
    rw [h]
    exact isClosed_iInter fun i => ((X i).property n).isClosed_range.preimage (continuous_loopMap _ _)
  · intro K g hg
    choose a ha using hg
    letI := probe_cg K
    refine ⟨⟨a, M.continuous_lift a (fun i => ?_)⟩, ha⟩
    apply ((X i).property n).isEmbedding.continuous_iff.mpr
    have hh : (fun k => (X i).obj.adjointMap n (M.embed n (a k) i)) =
        loopMap (M.coordinate (n + 1) i) (M.point_eq (n + 1) i) ∘ g := by
      funext k
      change _ = loopMap (M.coordinate (n + 1) i) (M.point_eq (n + 1) i) (g k)
      exact (M.loop_coordinate_adj n i (a k)).symm.trans
        (congrArg (loopMap (M.coordinate (n + 1) i) (M.point_eq (n + 1) i)) (ha k))
    change Continuous (fun k => (X i).obj.adjointMap n (M.embed n (a k) i))
    rw [hh]
    exact (continuous_loopMap _ _).comp g.continuous

private noncomputable abbrev object : InclusionPrespectrum.{u} :=
  ⟨M.spectrum, M.isClosedEmbedding_adj⟩

private noncomputable def proj (i : ι) : M.object ⟶ X i :=
  ObjectProperty.homMk
    { component := fun n => M.coordinate n i
      component_basepoint := fun n => M.point_eq n i
      commutes := fun n a z => M.adj_eval n a z i }

private noncomputable def lift {Y : InclusionPrespectrum.{u}}
    (f : ∀ n, (Y.obj.level n).toTop → M.carrier n) (φ : ∀ i, Y ⟶ X i)
    (h : ∀ n a i, M.embed n (f n a) i = (φ i).hom.component n a) : Y ⟶ M.object :=
  ObjectProperty.homMk
    { component := fun n => ⟨f n, by
        letI := (Y.obj.level n).isCompactlyGenerated
        apply M.continuous_lift
        intro i
        exact (continuous_congr (fun a => h n a i)).mpr ((φ i).hom.component n).continuous⟩
      component_basepoint := fun n => (M.embed n).injective (funext fun i =>
        (h n _ i).trans (((φ i).hom.component_basepoint n).trans (M.point_eq n i).symm))
      commutes := fun n a z => (M.embed (n + 1)).injective (funext fun i => by
        change M.embed (n + 1) (f (n + 1) ((Y.obj.adjointMap n a).eval z)) i =
          M.embed (n + 1) ((M.adj n (f n a)).eval z) i
        exact (h (n + 1) _ i).trans (((φ i).hom.commutes n a z).trans
          ((congrArg (fun b => ((X i).obj.adjointMap n b).eval z) (h n a i).symm).trans
            (M.adj_eval n (f n a) z i).symm))) }

end Model

private theorem hom_ext {X Y : InclusionPrespectrum.{u}} (f g : X ⟶ Y)
    (h : ∀ n x, f.hom.component n x = g.hom.component n x) : f = g := by
  rcases f with ⟨⟨f, hf, hfc⟩⟩
  rcases g with ⟨⟨g, hg, hgc⟩⟩
  have e : f = g := funext fun n => ContinuousMap.ext (h n)
  subst g
  rfl

private theorem component_comp {X Y Z : InclusionPrespectrum.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (n : ℕ) (x : (X.obj.level n).toTop) :
    (f ≫ g).hom.component n x = g.hom.component n (f.hom.component n x) := rfl

section Limits

variable {J : Type u} [Category.{u} J] (F : J ⥤ InclusionPrespectrum.{u})

private def compatible (n : ℕ) : Set (Coordinates F.obj n) :=
  {x | ∀ ⦃i j⦄ (f : i ⟶ j), (F.map f).hom.component n (x i) = x j}

private theorem compatible_step (n : ℕ) (x : Coordinates F.obj n) :
    x ∈ compatible F n ↔ ∀ z, stepTuple F.obj n x z ∈ compatible F (n + 1) := by
  constructor
  · intro h z i j f
    change (F.map f).hom.component (n + 1) (((F.obj i).obj.adjointMap n (x i)).eval z) =
      ((F.obj j).obj.adjointMap n (x j)).eval z
    rw [(F.map f).hom.commutes, h f]
  · intro h i j f
    apply eq_of_eval (X := F.obj j)
    intro z
    rw [← (F.map f).hom.commutes]
    exact h z f

private noncomputable def limitModel : Model F.obj where
  carrier := fun n => ↥(compatible F n)
  embed := fun _ => ⟨Subtype.val, Subtype.val_injective⟩
  point := fun n => ⟨fun i => ((F.obj i).obj.level n).basepoint,
    fun _ _ f => (F.map f).hom.component_basepoint n⟩
  point_eq := fun _ _ => rfl
  saturated := fun n x => by
    change x ∈ Set.range (Subtype.val : compatible F n → _) ↔
      ∀ z, stepTuple F.obj n x z ∈ Set.range (Subtype.val : compatible F (n + 1) → _)
    simp only [Subtype.range_coe]
    exact compatible_step F n x

private noncomputable def limitCone : Cone F where
  pt := (limitModel F).object
  π :=
    { app := (limitModel F).proj
      naturality := fun i j f => by
        apply hom_ext
        intro n a
        exact ((show ↥(compatible F n) from a).property f).symm }

private noncomputable def limitIsLimit : IsLimit (limitCone F) where
  lift s := (limitModel F).lift
    (fun n a => show ↥(compatible F n) from ⟨fun i => (s.π.app i).hom.component n a, fun i j f => by
      have e := s.w f
      exact congrArg (fun g : s.pt ⟶ F.obj j => g.hom.component n a) e⟩)
    (fun i => s.π.app i) (fun _ _ _ => rfl)
  fac := fun s j => by
    apply hom_ext
    intro n a
    rfl
  uniq := fun s m hm => by
    apply hom_ext
    intro n a
    apply ((limitModel F).embed n).injective
    funext j
    exact congrArg (fun g : s.pt ⟶ F.obj j => g.hom.component n a) (hm j)

end Limits

private theorem all_limits : HasLimits InclusionPrespectrum.{u} :=
  ⟨fun _ _ => ⟨fun F => ⟨⟨⟨limitCone F, limitIsLimit F⟩⟩⟩⟩⟩

private structure BasedCode (T : Type u) where
  support : Set T
  topology : TopologicalSpace support
  point : support
  cg : @CompactlyGeneratedSpace support topology
  wh : @WeakHausdorff support topology

private def BasedCode.decode {T : Type u} (c : BasedCode T) : BasedCGWH.{u} :=
  ⟨@TopCat.of c.support c.topology, c.point, c.cg, c.wh⟩

private structure SpectrumCode (T : ℕ → Type u) where
  level : ∀ n, BasedCode (T n)
  adj : ∀ n, C((level n).decode.toTop, LoopSpace (level (n + 1)).decode)
  base : ∀ n z, (adj n (level n).point).eval z = (level (n + 1)).point
  closed : ∀ n, IsClosedEmbedding (adj n)

private abbrev SpectrumCode.decode {T : ℕ → Type u} (c : SpectrumCode T) :
    InclusionPrespectrum.{u} :=
  ⟨⟨fun n => (c.level n).decode, c.adj, c.base⟩, c.closed⟩

private theorem solution_set {J : Type u} [Category.{u} J] :
    SolutionSetCondition.{u} (Functor.const J : InclusionPrespectrum.{u} ⥤ _) := by
  classical
  intro F
  let S (n : ℕ) := Option (Σ j, ((F.obj j).obj.level n).toTop)
  let I := Σ c : SpectrumCode (Term S), F ⟶ (Functor.const J).obj c.decode
  refine ⟨I, fun i => i.1.decode, fun i => i.2, ?_⟩
  intro X h
  let seed (n : ℕ) (s : S n) : (X.obj.level n).toTop :=
    match s with
    | none => (X.obj.level n).basepoint
    | some ⟨j, a⟩ => (h.app j).hom.component n a
  let e (n : ℕ) := Equiv.ofInjective (termRepresentation seed n)
    (termRepresentation seed n).injective
  let A (n : ℕ) := Set.range (termRepresentation seed n)
  let family : PUnit.{u + 1} → InclusionPrespectrum.{u} := fun _ => X
  let emb (n : ℕ) : A n ↪ Coordinates family n :=
    ⟨fun a _ => ((e n).symm a).val, fun a b hh =>
      (e n).symm.injective (Subtype.ext (congrFun hh PUnit.unit))⟩
  have hmem (n : ℕ) (x : Coordinates family n) :
      x ∈ Set.range (emb n) ↔ x PUnit.unit ∈ generated seed n := by
    constructor
    · rintro ⟨a, rfl⟩
      exact ((e n).symm a).property
    · intro hx
      refine ⟨e n ⟨x PUnit.unit, hx⟩, ?_⟩
      funext i
      cases i
      exact congrArg Subtype.val ((e n).symm_apply_apply ⟨x PUnit.unit, hx⟩)
  let M : Model family :=
    { carrier := fun n => ↥(A n)
      embed := emb
      point := fun n => e n ⟨_, seed_mem seed n none⟩
      point_eq := fun n i => congrArg Subtype.val ((e n).symm_apply_apply ⟨_, seed_mem seed n none⟩)
      saturated := fun n x => by
        simp only [hmem]
        exact mem_generated_iff seed n (x PUnit.unit) }
  let code : SpectrumCode (Term S) :=
    { level := fun n =>
        { support := A n
          topology := (M.level n).toTop.str
          point := M.point n
          cg := (M.level n).isCompactlyGenerated
          wh := (M.level n).isWeakHausdorff }
      adj := M.spectrum.adjointMap
      base := M.spectrum.adjointMap_basepoint
      closed := M.isClosedEmbedding_adj }
  let f (j : J) (n : ℕ) (a : ((F.obj j).obj.level n).toTop) : M.carrier n :=
    e n ⟨_, seed_mem seed n (some ⟨j, a⟩)⟩
  have hf (j : J) (n : ℕ) (a : ((F.obj j).obj.level n).toTop) (i : PUnit.{u + 1}) :
      M.embed n (f j n a) i = (h.app j).hom.component n a :=
    congrArg Subtype.val ((e n).symm_apply_apply ⟨_, seed_mem seed n (some ⟨j, a⟩)⟩)
  let l (j : J) : F.obj j ⟶ M.object := M.lift (f j) (fun _ => h.app j) (hf j)
  let t : F ⟶ (Functor.const J).obj M.object :=
    { app := l
      naturality := fun i j g => by
        apply hom_ext
        intro n a
        change f j n ((F.map g).hom.component n a) = f i n a
        apply (M.embed n).injective
        funext k
        exact (hf j n _ k).trans ((congrArg (fun φ : F.obj i ⟶ X => φ.hom.component n a)
          (h.naturality g)).trans (hf i n a k).symm) }
  refine ⟨⟨code, t⟩, M.proj PUnit.unit, ?_⟩
  apply NatTrans.ext
  funext j
  apply hom_ext
  intro n a
  exact hf j n a PUnit.unit

private theorem all_colimits [HasLimits InclusionPrespectrum.{u}] :
    HasColimits InclusionPrespectrum.{u} := by
  constructor
  intro J hJ
  apply hasColimitsOfShape_iff_isRightAdjoint_const.mpr
  exact isRightAdjoint_of_preservesLimits_of_solutionSetCondition (Functor.const J) solution_set

end OMA.PrespectrumProof

theorem OMA.solution : type_of% @OMA.S_mo_313236.main := by
  letI := OMA.PrespectrumProof.all_limits
  exact ⟨inferInstance, OMA.PrespectrumProof.all_colimits⟩
