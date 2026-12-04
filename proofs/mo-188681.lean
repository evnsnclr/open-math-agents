import OMAStatements.S_mo_188681

/- Crux. For every algebraically closed field K of characteristic zero, and every
i : Fin 3, the map from the affine Zariski plane K² to the chart of the family
of planes a·K³ of ternary quadratics given by aᵢ ≠ 0, sending the two affine
coordinates to the plane obtained by setting aᵢ = 1, is a homeomorphism.
Here the chart has the topology induced by the pinned homogeneous Plücker
topology, and the affine Zariski plane has the topology of polynomial zero sets.
The chart inverse is obtained from ratios of the minors aᵢ²aⱼ and aᵢ³. -/

namespace OMA.MO188681

noncomputable section

open OMA.S_mo_188681

variable {K : Type*} [Field K]

private def quadratic (a b : Fin 3 → K) : Fin 6 → K :=
  ![a 0 * b 0, a 1 * b 1, a 2 * b 2,
    a 0 * b 1 + a 1 * b 0, a 0 * b 2 + a 2 * b 0, a 1 * b 2 + a 2 * b 1]

private def mult (a : Fin 3 → K) : (Fin 3 → K) →ₗ[K] (Fin 6 → K) where
  toFun := quadratic a
  map_add' b c := by
    ext j
    fin_cases j <;> simp [quadratic, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring
  map_smul' c b := by
    ext j
    fin_cases j <;> simp [quadratic, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

private theorem mult_apply (a b : Fin 3 → K) : mult a b = quadratic a b := rfl

private theorem coordinate_ne_zero {a : Fin 3 → K} (ha : a ≠ 0) :
    ∃ i, a i ≠ 0 := by
  by_contra! h
  exact ha (funext h)

private theorem mult_injective {a : Fin 3 → K} (ha : a ≠ 0) :
    Function.Injective (mult a) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro b hb
  have hz : quadratic a b = 0 := hb
  obtain ⟨i, hi⟩ := coordinate_ne_zero ha
  have h0 := congrFun hz 0
  have h1 := congrFun hz 1
  have h2 := congrFun hz 2
  have h3 := congrFun hz 3
  have h4 := congrFun hz 4
  have h5 := congrFun hz 5
  simp only [quadratic, Matrix.cons_val_zero, Matrix.cons_val_succ, Pi.zero_apply,
    show (1 : Fin 6) = Fin.succ 0 from rfl, show (2 : Fin 6) = Fin.succ 1 from rfl,
    show (3 : Fin 6) = Fin.succ 2 from rfl, show (4 : Fin 6) = Fin.succ 3 from rfl,
    show (5 : Fin 6) = Fin.succ 4 from rfl, Fin.reduceFinMk] at h0 h1 h2 h3 h4 h5
  change a 0 * b 0 = 0 at h0
  change a 1 * b 1 = 0 at h1
  change a 2 * b 2 = 0 at h2
  change a 0 * b 1 + a 1 * b 0 = 0 at h3
  change a 0 * b 2 + a 2 * b 0 = 0 at h4
  change a 1 * b 2 + a 2 * b 1 = 0 at h5
  fin_cases i
  · change a 0 ≠ 0 at hi
    have hb0 := (mul_eq_zero.mp h0).resolve_left hi
    rw [hb0, mul_zero, add_zero] at h3 h4
    have hb1 := (mul_eq_zero.mp h3).resolve_left hi
    have hb2 := (mul_eq_zero.mp h4).resolve_left hi
    ext j
    fin_cases j <;> assumption
  · change a 1 ≠ 0 at hi
    have hb1 := (mul_eq_zero.mp h1).resolve_left hi
    rw [hb1, mul_zero, zero_add] at h3
    rw [hb1, mul_zero, add_zero] at h5
    have hb0 := (mul_eq_zero.mp h3).resolve_left hi
    have hb2 := (mul_eq_zero.mp h5).resolve_left hi
    ext j
    fin_cases j <;> assumption
  · change a 2 ≠ 0 at hi
    have hb2 := (mul_eq_zero.mp h2).resolve_left hi
    rw [hb2, mul_zero, zero_add] at h4 h5
    have hb0 := (mul_eq_zero.mp h4).resolve_left hi
    have hb1 := (mul_eq_zero.mp h5).resolve_left hi
    ext j
    fin_cases j <;> assumption

private def plane (a : {a : Fin 3 → K // a ≠ 0}) : Grassmannian K 3 6 where
  subspace := LinearMap.range (mult a.val)
  finrank_subspace := by
    rw [LinearMap.finrank_range_of_inj (mult_injective a.property)]
    simp

private def family (K : Type*) [Field K] : Set (Grassmannian K 3 6) :=
  Set.range plane

private theorem quadratic_comm (a b : Fin 3 → K) : quadratic a b = quadratic b a := by
  ext j
  fin_cases j <;> simp [quadratic, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

private theorem pairwise_intersect (U : Grassmannian K 3 6) (hU : U ∈ family K)
    (V : Grassmannian K 3 6) (hV : V ∈ family K) :
    U.subspace ⊓ V.subspace ≠ ⊥ := by
  obtain ⟨a, rfl⟩ := hU
  obtain ⟨b, rfl⟩ := hV
  have hv : quadratic a.val b.val ∈ (plane a).subspace ⊓ (plane b).subspace :=
    ⟨⟨b.val, rfl⟩, ⟨a.val, quadratic_comm _ _⟩⟩
  intro h
  have hz : quadratic a.val b.val = 0 := by
    rwa [h, Submodule.mem_bot] at hv
  exact b.property ((mult_injective a.property) (hz.trans (map_zero (mult a.val)).symm))

private def coordinate (i : Fin 3) : {a : Fin 3 → K // a ≠ 0} :=
  ⟨Pi.single i 1, by
    intro h
    have := congrFun h i
    simpa using this⟩

private theorem coordinate_mem (i : Fin 3) :
    plane (coordinate i : {a : Fin 3 → K // a ≠ 0}) ∈ family K :=
  ⟨coordinate i, rfl⟩

private theorem core_zero : (⨅ U : family K, U.val.subspace) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have take (i : Fin 3) : ∃ b, quadratic (coordinate i : {a : Fin 3 → K // a ≠ 0}).val b = v :=
    (iInf_le (fun U : family K => U.val.subspace) ⟨_, coordinate_mem i⟩) hv
  obtain ⟨b0, hb0⟩ := take 0
  obtain ⟨b1, hb1⟩ := take 1
  obtain ⟨b2, hb2⟩ := take 2
  ext j
  fin_cases j
  · rw [← hb1]; change (@Pi.single (Fin 3) (fun _ => K) _ _ 1 1) 0 * b1 0 = 0; simp
  · rw [← hb0]; change (@Pi.single (Fin 3) (fun _ => K) _ _ 0 1) 1 * b0 1 = 0; simp
  · rw [← hb0]; change (@Pi.single (Fin 3) (fun _ => K) _ _ 0 1) 2 * b0 2 = 0; simp
  · rw [← hb2]
    change @Pi.single (Fin 3) (fun _ => K) _ _ 2 1 0 * b2 1 + @Pi.single (Fin 3) (fun _ => K) _ _ 2 1 1 * b2 0 = 0
    simp
  · rw [← hb1]
    change @Pi.single (Fin 3) (fun _ => K) _ _ 1 1 0 * b1 2 + @Pi.single (Fin 3) (fun _ => K) _ _ 1 1 2 * b1 0 = 0
    simp
  · rw [← hb0]
    change @Pi.single (Fin 3) (fun _ => K) _ _ 0 1 1 * b0 2 + @Pi.single (Fin 3) (fun _ => K) _ _ 0 1 2 * b0 1 = 0
    simp

private theorem no_hyperplane (H : Submodule K (Fin 6 → K))
    (h : ∀ U ∈ family K, U.subspace ≤ H) : Module.finrank K H ≠ 5 := by
  have take (i j : Fin 3) :
      quadratic (Pi.single i 1) (Pi.single j 1) ∈ H :=
    h _ (coordinate_mem i) ⟨Pi.single j 1, rfl⟩
  have hsingle (j : Fin 6) : Pi.single j 1 ∈ H := by
    have eq (i k : Fin 3) (l : Fin 6)
        (heq : quadratic (Pi.single i (1 : K)) (Pi.single k 1) = Pi.single l 1) :
        Pi.single l 1 ∈ H := heq ▸ take i k
    fin_cases j
    · apply eq 0 0
      ext t
      fin_cases t <;> simp [quadratic, Pi.single_apply]
    · apply eq 1 1
      ext t
      fin_cases t <;> simp [quadratic, Pi.single_apply]
    · apply eq 2 2
      ext t
      fin_cases t <;> simp [quadratic, Pi.single_apply]
    · apply eq 0 1
      ext t
      fin_cases t <;> simp [quadratic, Pi.single_apply]
    · apply eq 0 2
      ext t
      fin_cases t <;> simp [quadratic, Pi.single_apply]
    · apply eq 1 2
      ext t
      fin_cases t <;> simp [quadratic, Pi.single_apply]
  have ht : H = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun K (Fin 6)).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    simpa using hsingle i
  rw [ht, finrank_top]
  simp

open MvPolynomial
open scoped BigOperators

private def quadMatrix {R : Type*} [Semiring R] (a : Fin 3 → R) : Matrix (Fin 6) (Fin 3) R :=
  ![![a 0, 0, 0], ![0, a 1, 0], ![0, 0, a 2],
    ![a 1, a 0, 0], ![a 2, 0, a 0], ![0, a 2, a 1]]

private theorem quadMatrix_column (a : Fin 3 → K) (i : Fin 6) (j : Fin 3) :
    quadMatrix a i j = quadratic a (Pi.single j 1) i := by
  fin_cases i <;> fin_cases j <;> simp [quadratic, quadMatrix, Pi.single_apply]

private noncomputable def planeBasis (a : {a : Fin 3 → K // a ≠ 0}) :
    Module.Basis (Fin 3) K (plane a).subspace :=
  (Pi.basisFun K (Fin 3)).map (LinearEquiv.ofInjective (mult a.val) (mult_injective a.property))

private theorem planeBasis_apply (a : {a : Fin 3 → K // a ≠ 0}) (i : Fin 6) (j : Fin 3) :
    (planeBasis a j).val i = quadMatrix a.val i j := by
  rw [quadMatrix_column]
  change (mult a.val (Pi.basisFun K (Fin 3) j)) i = _
  rw [Pi.basisFun_apply, mult_apply]

private theorem plane_coordinates (a : {a : Fin 3 → K // a ≠ 0}) :
    ∃ c : K, c ≠ 0 ∧ ∀ I : PluckerIndex 3 6,
      pluckerCoordinates (plane a) I = c * ((quadMatrix a.val).submatrix I id).det := by
  let b := planeBasis a
  let b' := Module.finBasisOfFinrankEq K (plane a).subspace (plane a).finrank_subspace
  refine ⟨(b.toMatrix b').det, ?_, ?_⟩
  · exact (b.isUnit_det b').ne_zero
  intro I
  have he : (fun i j : Fin 3 => (b' j).val (I i)) =
      (quadMatrix a.val).submatrix I id * b.toMatrix b' := by
    funext i j
    have e := congrArg (fun v : (plane a).subspace => v.val (I i))
      (b.sum_toMatrix_smul_self b' j)
    have es := e.symm
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul] at es
    simpa only [Matrix.mul_apply, Matrix.submatrix_apply, id, b, ← planeBasis_apply, mul_comm] using es
  change (Matrix.of (fun i j : Fin 3 => (b' j).val (I i))).det = _
  rw [show Matrix.of (fun i j : Fin 3 => (b' j).val (I i)) =
    (quadMatrix a.val).submatrix I id * b.toMatrix b' from he, Matrix.det_mul, mul_comm]

private theorem det_homogeneous {σ : Type*} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ K))
    (hM : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous n := by
  classical
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro s _
  have h := IsHomogeneous.prod Finset.univ (fun i => M (s i) i) (fun _ => 1) (fun i _ => hM (s i) i)
  have h' : (∏ i, M (s i) i).IsHomogeneous n := by simpa using h
  rcases Int.units_eq_one_or (Equiv.Perm.sign s) with hs | hs
  · simpa [hs] using h'
  · simpa [hs] using h'.neg

private theorem homogeneous_scale {σ : Type*} {d : ℕ} {p : MvPolynomial σ K}
    (hp : p.IsHomogeneous d) (c : K) (a : σ → K) :
    eval (fun i => c * a i) p = c ^ d * eval a p := by
  classical
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hd : (∑ i ∈ m.support, m i) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (mem_support_iff.mp hm)
  rw [hd]
  ac_rfl

private theorem grass_open (p : MvPolynomial (PluckerIndex 3 6) K) {d : ℕ}
    (hp : p.IsHomogeneous d) :
    IsOpen {U : Grassmannian K 3 6 | eval (pluckerCoordinates U) p ≠ 0} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨p, d, hp, rfl⟩

private theorem grass_closed (p : MvPolynomial (PluckerIndex 3 6) K) {d : ℕ}
    (hp : p.IsHomogeneous d) :
    IsClosed {U : Grassmannian K 3 6 | eval (pluckerCoordinates U) p = 0} := by
  rw [← isOpen_compl_iff]
  exact grass_open p hp

private def triple (a b c : Fin 6) (hab : a < b) (hbc : b < c) : PluckerIndex 3 6 :=
  OrderEmbedding.ofStrictMono ![a, b, c] (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | contradiction | exact hab | exact hbc | exact hab.trans hbc)

private noncomputable def pureMinor (i : Fin 3) : MvPolynomial (PluckerIndex 3 6) K :=
  ![X (triple 0 3 4 (by decide) (by decide)),
    -X (triple 1 3 5 (by decide) (by decide)),
    X (triple 2 4 5 (by decide) (by decide))] i

private noncomputable def mixedMinor (i : Fin 3) (j : Fin 2) : MvPolynomial (PluckerIndex 3 6) K :=
  ![![X (triple 0 1 4 (by decide) (by decide)), -X (triple 0 2 3 (by decide) (by decide))],
    ![X (triple 0 1 5 (by decide) (by decide)), X (triple 1 2 3 (by decide) (by decide))],
    ![-X (triple 0 2 5 (by decide) (by decide)), X (triple 1 2 4 (by decide) (by decide))]] i j

private theorem pure_homogeneous (i : Fin 3) : (pureMinor (K := K) i).IsHomogeneous 1 := by
  fin_cases i <;> first | exact isHomogeneous_X K _ | exact (isHomogeneous_X K _).neg

private theorem mixed_homogeneous (i : Fin 3) (j : Fin 2) :
    (mixedMinor (K := K) i j).IsHomogeneous 1 := by
  fin_cases i <;> fin_cases j <;> first | exact isHomogeneous_X K _ | exact (isHomogeneous_X K _).neg

private theorem pure_value (a : Fin 3 → K) (i : Fin 3) :
    eval (fun I : PluckerIndex 3 6 => ((quadMatrix a).submatrix I id).det) (pureMinor i) = a i ^ 3 := by
  fin_cases i <;> simp [pureMinor, Matrix.det_fin_three, Matrix.submatrix, triple, quadMatrix,
    OrderEmbedding.ofStrictMono] <;> ring

private theorem mixed_value (a : Fin 3 → K) (i : Fin 3) (j : Fin 2) :
    eval (fun I : PluckerIndex 3 6 => ((quadMatrix a).submatrix I id).det) (mixedMinor i j) =
      a i ^ 2 * a (i.succAbove j) := by
  fin_cases i <;> fin_cases j <;>
    simp [mixedMinor, Matrix.det_fin_three, Matrix.submatrix, triple, quadMatrix, OrderEmbedding.ofStrictMono, Fin.succAbove] <;>
    ring

open Set Topology TopologicalSpace

private structure Affine (K : Type*) (n : ℕ) where
  coords : Fin n → K

private def affineSpec (a : Affine K n) : PrimeSpectrum (MvPolynomial (Fin n) K) :=
  pointToPoint a.coords

private instance : TopologicalSpace (Affine K n) :=
  TopologicalSpace.induced affineSpec inferInstance

private theorem affine_inducing : IsInducing (affineSpec : Affine K n → _) := ⟨rfl⟩

private theorem affine_basic_preimage (p : MvPolynomial (Fin n) K) :
    affineSpec ⁻¹' (PrimeSpectrum.basicOpen p : Set _) =
      {a : Affine K n | eval a.coords p ≠ 0} := by
  ext a
  change affineSpec a ∈ PrimeSpectrum.basicOpen p ↔ eval a.coords p ≠ 0
  rw [PrimeSpectrum.mem_basicOpen]
  exact not_congr (mem_vanishingIdeal_singleton_iff _ _)

private theorem affine_basis :
    IsTopologicalBasis (Set.range (fun p : MvPolynomial (Fin n) K =>
      {a : Affine K n | eval a.coords p ≠ 0})) := by
  have h := (PrimeSpectrum.isTopologicalBasis_basic_opens (R := MvPolynomial (Fin n) K)).isInducing
    (affine_inducing (K := K) (n := n))
  rw [← Set.range_comp] at h
  simpa only [Function.comp_def, affine_basic_preimage] using h

private theorem affine_open (p : MvPolynomial (Fin n) K) :
    IsOpen {a : Affine K n | eval a.coords p ≠ 0} :=
  affine_basis.isOpen ⟨p, rfl⟩

private theorem affineSpec_range [IsAlgClosed K] :
    Set.range (affineSpec : Affine K n → _) = closedPoints (PrimeSpectrum (MvPolynomial (Fin n) K)) := by
  ext z
  rw [mem_closedPoints_iff, PrimeSpectrum.isClosed_singleton_iff_isMaximal]
  constructor
  · rintro ⟨a, rfl⟩
    exact inferInstanceAs (vanishingIdeal K {a.coords}).IsMaximal
  · intro hz
    obtain ⟨a, ha⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hz
    exact ⟨⟨a⟩, PrimeSpectrum.ext ha.symm⟩

private theorem irreducible_of_inducing_image {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] {f : A → B} (hf : IsInducing f) {S : Set A}
    (hS : IsIrreducible (f '' S)) : IsIrreducible S := by
  constructor
  · obtain ⟨_, a, ha, rfl⟩ := hS.nonempty
    exact ⟨a, ha⟩
  · intro U V hU hV hSU hSV
    obtain ⟨U', hU', rfl⟩ := hf.isOpen_iff.mp hU
    obtain ⟨V', hV', rfl⟩ := hf.isOpen_iff.mp hV
    obtain ⟨a, ha, ha'⟩ := hSU
    obtain ⟨b, hb, hb'⟩ := hSV
    obtain ⟨_, ⟨c, hc, rfl⟩, hcu, hcv⟩ :=
      hS.isPreirreducible U' V' hU' hV' ⟨f a, ⟨a, ha, rfl⟩, ha'⟩ ⟨f b, ⟨b, hb, rfl⟩, hb'⟩
    exact ⟨c, hc, hcu, hcv⟩

private theorem affine_irreducible [IsAlgClosed K] : IrreducibleSpace (Affine K n) := by
  rw [irreducibleSpace_def]
  apply irreducible_of_inducing_image affine_inducing
  change IsIrreducible (affineSpec '' (Set.univ : Set (Affine K n)))
  rw [Set.image_univ, affineSpec_range, ← isIrreducible_iff_closure, closure_closedPoints]
  exact IrreducibleSpace.isIrreducible_univ _

private theorem affine_dim [IsAlgClosed K] : topologicalKrullDim (Affine K n) = n := by
  let f := (affineSpec : Affine K n → PrimeSpectrum (MvPolynomial (Fin n) K))
  have hf : IsInducing f := affine_inducing
  let g := TopologicalSpace.IrreducibleCloseds.map f hf.continuous
  have hp (Z : TopologicalSpace.IrreducibleCloseds (PrimeSpectrum (MvPolynomial (Fin n) K))) :
      closure (f '' f ⁻¹' (Z : Set (PrimeSpectrum (MvPolynomial (Fin n) K)))) = Z := by
    rw [Set.image_preimage_eq_inter_range, show Set.range f = _ from affineSpec_range,
      closure_inter_closedPoints Z.isClosed]
  have hsurj : Function.Surjective g := by
    intro Z
    have hirr : IsIrreducible (f ⁻¹' (Z : Set _)) :=
      irreducible_of_inducing_image hf (isIrreducible_iff_closure.mp ((hp Z).symm ▸ Z.isIrreducible))
    exact ⟨⟨_, hirr, Z.isClosed.preimage hf.continuous⟩, SetLike.coe_injective (hp Z)⟩
  have hi : Function.Injective g :=
    TopologicalSpace.IrreducibleCloseds.map_injective_of_isInducing hf
  let e : TopologicalSpace.IrreducibleCloseds (Affine K n) ≃o
      TopologicalSpace.IrreducibleCloseds (PrimeSpectrum (MvPolynomial (Fin n) K)) :=
    { Equiv.ofBijective g ⟨hi, hsurj⟩ with
      map_rel_iff' := by
        intro A B
        change g A ≤ g B ↔ A ≤ B
        refine ⟨fun hab => ?_, fun hab => TopologicalSpace.IrreducibleCloseds.map_mono hf.continuous hab⟩
        change closure (f '' (A : Set _)) ⊆ closure (f '' (B : Set _)) at hab
        change (A : Set (Affine K n)) ⊆ (B : Set (Affine K n))
        simpa only [← hf.closure_eq_preimage_closure_image, A.isClosed.closure_eq, B.isClosed.closure_eq]
          using Set.preimage_mono (f := f) hab }
  calc
    topologicalKrullDim (Affine K n) =
        topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin n) K)) :=
      Order.krullDim_eq_of_orderIso e
    _ = n := by
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
        MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
      simp

private noncomputable def parameterMinor (I : PluckerIndex 3 6) : MvPolynomial (Fin 3) K :=
  ((quadMatrix (X : Fin 3 → MvPolynomial (Fin 3) K)).submatrix I id).det

private theorem parameterMinor_eval (I : PluckerIndex 3 6) (a : Fin 3 → K) :
    eval a (parameterMinor I) = ((quadMatrix a).submatrix I id).det := by
  rw [parameterMinor, RingHom.map_det]
  congr 1
  ext i j
  change eval a (quadMatrix X (I i) j) = quadMatrix a (I i) j
  generalize I i = l
  fin_cases l <;> fin_cases j <;> simp [quadMatrix]

private theorem eval_substitution {σ τ : Type*} (a : τ → K)
    (q : σ → MvPolynomial τ K) (p : MvPolynomial σ K) :
    eval a (aeval q p) = eval (fun j => eval a (q j)) p := by
  rw [aeval_def, eval₂_comp_left]
  congr 1
  ext c
  simp

private theorem plane_continuous {A : Type*} [TopologicalSpace A]
    (f : A → {a : Fin 3 → K // a ≠ 0})
    (hf : ∀ p : MvPolynomial (Fin 3) K, IsOpen {x : A | eval (f x).val p ≠ 0}) :
    Continuous (fun x => plane (f x)) := by
  apply continuous_generateFrom_iff.mpr
  rintro S ⟨p, d, hp, rfl⟩
  convert hf (aeval parameterMinor p) using 1
  ext x
  obtain ⟨c, hc, h⟩ := plane_coordinates (f x)
  change eval (pluckerCoordinates (plane (f x))) p ≠ 0 ↔ eval (f x).val (aeval parameterMinor p) ≠ 0
  rw [show pluckerCoordinates (plane (f x)) =
    fun I : PluckerIndex 3 6 => c * ((quadMatrix (f x).val).submatrix I id).det from funext h,
    homogeneous_scale hp, eval_substitution, mul_ne_zero_iff]
  simpa only [parameterMinor_eval] using and_iff_right (pow_ne_zero d hc)

private theorem plane_eq {U V : Grassmannian K 3 6} (h : U.subspace = V.subspace) : U = V := by
  cases U
  cases V
  cases h
  rfl

private theorem plane_rescale (a : {a : Fin 3 → K // a ≠ 0}) (c : K) (hc : c ≠ 0)
    (b : {a : Fin 3 → K // a ≠ 0}) (hb : ∀ j, b.val j = c * a.val j) :
    plane b = plane a := by
  have he (v : Fin 3 → K) : quadratic b.val v = c • quadratic a.val v := by
    ext j
    fin_cases j <;> simp [quadratic, hb] <;> ring
  apply plane_eq
  change LinearMap.range (mult b.val) = LinearMap.range (mult a.val)
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨c • v, (map_smul (mult a.val) c v).trans (he v).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨c⁻¹ • v, ?_⟩
    rw [map_smul, mult_apply, he, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rfl

private def chartSet (i : Fin 3) : Set (family K) :=
  {U | eval (pluckerCoordinates U.val) (pureMinor i) ≠ 0}

private theorem chart_isOpen (i : Fin 3) : IsOpen (chartSet (K := K) i) :=
  (grass_open _ (pure_homogeneous i)).preimage continuous_subtype_val

private theorem chart_values (a : {a : Fin 3 → K // a ≠ 0}) (i : Fin 3) :
    ∃ c : K, c ≠ 0 ∧
      eval (pluckerCoordinates (plane a)) (pureMinor i) = c * a.val i ^ 3 ∧
      ∀ j, eval (pluckerCoordinates (plane a)) (mixedMinor i j) =
        c * (a.val i ^ 2 * a.val (i.succAbove j)) := by
  obtain ⟨c, hc, he⟩ := plane_coordinates a
  rw [show pluckerCoordinates (plane a) =
    fun I : PluckerIndex 3 6 => c * ((quadMatrix a.val).submatrix I id).det from funext he]
  exact ⟨c, hc, by rw [homogeneous_scale (pure_homogeneous i), pow_one, pure_value],
    fun j => by rw [homogeneous_scale (mixed_homogeneous i j), pow_one, mixed_value]⟩

private theorem chart_membership (a : {a : Fin 3 → K // a ≠ 0}) (i : Fin 3) :
    (⟨plane a, ⟨a, rfl⟩⟩ : family K) ∈ chartSet i ↔ a.val i ≠ 0 := by
  obtain ⟨c, hc, he, _⟩ := chart_values a i
  change eval (pluckerCoordinates (plane a)) (pureMinor i) ≠ 0 ↔ _
  rw [he, mul_ne_zero_iff]
  simp [hc]

private def normalParam (i : Fin 3) (x : Affine K 2) : {a : Fin 3 → K // a ≠ 0} :=
  ⟨i.insertNth 1 x.coords, fun h => by simpa using congrFun h i⟩

private def chartMap (i : Fin 3) (x : Affine K 2) : chartSet (K := K) i :=
  ⟨⟨plane (normalParam i x), ⟨_, rfl⟩⟩,
    (chart_membership _ _).2 (by simp [normalParam])⟩

private theorem normal_values (i : Fin 3) (x : Affine K 2) :
    ∃ c : K, c ≠ 0 ∧
      eval (pluckerCoordinates (plane (normalParam i x))) (pureMinor i) = c ∧
      ∀ j, eval (pluckerCoordinates (plane (normalParam i x))) (mixedMinor i j) = c * x.coords j := by
  obtain ⟨c, hc, he, hm⟩ := chart_values (normalParam i x) i
  exact ⟨c, hc, by simpa [normalParam] using he, fun j => by simpa [normalParam] using hm j⟩

private theorem normal_continuous (i : Fin 3) :
    Continuous (fun x : Affine K 2 => plane (normalParam i x)) := by
  apply plane_continuous
  intro p
  convert affine_open (aeval (i.insertNth (1 : MvPolynomial (Fin 2) K) X) p) using 1
  ext x
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq, eval_substitution]
  have hg : (fun j => eval x.coords (i.insertNth (α := fun _ => MvPolynomial (Fin 2) K) 1 X j)) =
      (normalParam i x).val := by
    funext j
    refine Fin.succAboveCases i ?_ (fun l => ?_) j <;> simp [normalParam]
  rw [hg]

private theorem chart_bijective (i : Fin 3) : Function.Bijective (chartMap (K := K) i) := by
  constructor
  · intro x y h
    have huv := congrArg (fun z : chartSet (K := K) i => z.val.val) h
    change plane (normalParam i x) = plane (normalParam i y) at huv
    obtain ⟨c, hc, hp, hm⟩ := normal_values i x
    obtain ⟨d, _, hq, hn⟩ := normal_values i y
    have hcd : c = d := hp.symm.trans ((congrArg
      (fun U => eval (pluckerCoordinates U) (pureMinor i)) huv).trans hq)
    rw [← hcd] at hn
    have he : x.coords = y.coords := funext fun j =>
      mul_left_cancel₀ hc ((hm j).symm.trans ((congrArg
        (fun U => eval (pluckerCoordinates U) (mixedMinor i j)) huv).trans (hn j)))
    cases x
    cases y
    cases he
    rfl
  · rintro ⟨⟨_, a, rfl⟩, ha⟩
    have hne := (chart_membership a i).1 ha
    let x : Affine K 2 := ⟨fun j => (a.val i)⁻¹ * a.val (i.succAbove j)⟩
    refine ⟨x, Subtype.ext (Subtype.ext (plane_rescale a _ (inv_ne_zero hne) _ ?_))⟩
    intro j
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · simp [normalParam, x, hne]
    · simp [normalParam, x]

private noncomputable def homogeneousLift (i : Fin 3) (p : MvPolynomial (Fin 2) K) :
    MvPolynomial (PluckerIndex 3 6) K :=
  ∑ m ∈ p.support, C (p.coeff m) *
    (pureMinor i ^ (p.totalDegree - m.sum fun _ e => e) *
      ∏ j ∈ m.support, mixedMinor i j ^ m j)

private theorem homogeneousLift_homogeneous (i : Fin 3) (p : MvPolynomial (Fin 2) K) :
    (homogeneousLift i p).IsHomogeneous p.totalDegree := by
  classical
  apply IsHomogeneous.sum
  intro m hm
  have h := ((pure_homogeneous (K := K) i).pow (p.totalDegree - m.sum fun _ e => e)).mul
    (IsHomogeneous.prod m.support (fun j => mixedMinor (K := K) i j ^ m j)
      (fun j => m j) (fun j _ => by simpa using (mixed_homogeneous (K := K) i j).pow (m j)))
  have hle : (∑ j ∈ m.support, m j) ≤ p.totalDegree := le_totalDegree hm
  simpa only [one_mul, Finsupp.sum, Nat.sub_add_cancel hle] using h.C_mul (p.coeff m)

private theorem homogeneousLift_eval (i : Fin 3) (p : MvPolynomial (Fin 2) K) (x : Affine K 2) :
    eval (pluckerCoordinates (plane (normalParam i x))) (homogeneousLift i p) ≠ 0 ↔
      eval x.coords p ≠ 0 := by
  classical
  obtain ⟨c, hc, hp, hm⟩ := normal_values i x
  have he : eval (pluckerCoordinates (plane (normalParam i x))) (homogeneousLift i p) =
      c ^ p.totalDegree * eval x.coords p := by
    rw [homogeneousLift, show eval x.coords p = _ from eval_eq _ _, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m hmem
    simp only [map_mul, map_pow, map_prod, eval_C, hp, hm, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [← mul_assoc (c ^ _) (c ^ _), ← pow_add]
    change p.coeff m * (c ^ (p.totalDegree - m.sum (fun _ e => e) + m.sum (fun _ e => e)) * _) = _
    rw [Nat.sub_add_cancel (le_totalDegree hmem)]
    ac_rfl
  rw [he, mul_ne_zero_iff]
  simp [hc]

private theorem chart_inducing (i : Fin 3) : IsInducing (chartMap (K := K) i) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · apply continuous_iff_le_induced.mp
    exact (normal_continuous i).subtype_mk _ |>.subtype_mk _
  · rw [affine_basis.eq_generateFrom, le_generateFrom_iff_subset_isOpen]
    rintro U ⟨p, rfl⟩
    change IsOpen[TopologicalSpace.induced (chartMap (K := K) i) _] _
    refine isOpen_induced_iff.mpr ⟨{V | eval (pluckerCoordinates V.val.val) (homogeneousLift i p) ≠ 0},
      ((grass_open _ (homogeneousLift_homogeneous i p)).preimage continuous_subtype_val).preimage
        continuous_subtype_val, ?_⟩
    ext x
    exact homogeneousLift_eval i p x

private theorem chart_dimension [IsAlgClosed K] (i : Fin 3) :
    topologicalKrullDim (chartSet (K := K) i) = 2 := by
  have hb := chart_bijective (K := K) i
  have h : IsHomeomorph (chartMap (K := K) i) :=
    isHomeomorph_iff_isEmbedding_surjective.mpr ⟨⟨chart_inducing i, hb.injective⟩, hb.surjective⟩
  simpa using (IsHomeomorph.topologicalKrullDim_eq _ h).symm.trans (affine_dim (K := K) (n := 2))

private theorem independent_iff_minor {m : ℕ} {n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    LinearIndependent K A.col ↔ ∃ r : PluckerIndex n m, (A.submatrix r id).det ≠ 0 := by
  classical
  constructor
  · intro hA
    have hr : A.rank = n := by
      rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hA, Fintype.card_fin]
    obtain ⟨κ, f, hf, hs, hli⟩ := exists_linearIndependent' (K := K) A.row
    letI : Finite κ := Finite.of_injective f hf
    letI : Fintype κ := Fintype.ofFinite κ
    have hc : Fintype.card κ = n := by
      rw [← finrank_span_eq_card hli, hs, ← Matrix.rank_eq_finrank_span_row, hr]
    let e : Fin n ≃ κ := (Fintype.equivFinOfCardEq hc).symm
    let g := f ∘ e
    have hg : Function.Injective g := hf.comp e.injective
    have hgi : LinearIndependent K (A.submatrix g id).row := by
      change LinearIndependent K ((A.row ∘ f) ∘ e)
      exact hli.comp e e.injective
    have hdet : (A.submatrix g id).det ≠ 0 :=
      isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hgi))
    let s := Tuple.sort g
    let r : PluckerIndex n m :=
      OrderEmbedding.ofStrictMono (g ∘ s) ((Tuple.monotone_sort g).strictMono_of_injective (hg.comp s.injective))
    refine ⟨r, ?_⟩
    change ((A.submatrix g id).submatrix s id).det ≠ 0
    rw [Matrix.det_permute]
    rcases Int.units_eq_one_or (Equiv.Perm.sign s) with h | h <;> simpa [h] using hdet
  · rintro ⟨r, hr⟩
    exact LinearIndependent.of_comp (LinearMap.funLeft K K r)
      (Matrix.linearIndependent_cols_of_det_ne_zero hr)

private def incidence (r : PluckerIndex 4 6) (v : Fin 6 → K) :
    MvPolynomial (PluckerIndex 3 6) K :=
  ∑ l : Fin 4, C ((-1) ^ (l : ℕ) * v (r l)) * X ((Fin.succAboveOrderEmb l).trans r)

private theorem incidence_homogeneous (r : PluckerIndex 4 6) (v : Fin 6 → K) :
    (incidence r v).IsHomogeneous 1 := by
  apply IsHomogeneous.sum
  intro l _
  exact (isHomogeneous_X K ((Fin.succAboveOrderEmb l).trans r)).C_mul _

private theorem mem_iff_incidence (U : Grassmannian K 3 6) (v : Fin 6 → K) :
    v ∈ U.subspace ↔ ∀ r : PluckerIndex 4 6, eval (pluckerCoordinates U) (incidence r v) = 0 := by
  let b := Module.finBasisOfFinrankEq K U.subspace U.finrank_subspace
  let A : Matrix (Fin 6) (Fin 4) K := Matrix.of fun i j => Fin.cons (α := fun _ => Fin 6 → K) v (fun l => (b l).val) j i
  have hb : Submodule.span K (Set.range (U.subspace.subtype ∘ b)) = U.subspace := by
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, ← LinearMap.range_eq_map,
      Submodule.range_subtype]
  have hA : LinearIndependent K A.col ↔ v ∉ U.subspace := by
    change LinearIndependent K (Fin.cons (α := fun _ => Fin 6 → K) v (U.subspace.subtype ∘ b)) ↔ _
    rw [linearIndependent_finCons, hb]
    exact and_iff_right (b.linearIndependent.map' U.subspace.subtype (Submodule.ker_subtype _))
  have h (r : PluckerIndex 4 6) :
      (A.submatrix r id).det = eval (pluckerCoordinates U) (incidence r v) := by
    rw [Matrix.det_succ_column_zero, incidence, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [map_mul, eval_C, eval_X]
    rfl
  rw [← not_iff_not, not_forall, ← hA, independent_iff_minor]
  exact exists_congr fun r => by rw [h]

private def incidenceLinear (U : Grassmannian K 3 6) (r : PluckerIndex 4 6) :
    (Fin 6 → K) →ₗ[K] K :=
  ∑ l : Fin 4, (((-1) ^ (l : ℕ) : K) * pluckerCoordinates U ((Fin.succAboveOrderEmb l).trans r)) •
    LinearMap.proj (r l)

private theorem incidenceLinear_apply (U : Grassmannian K 3 6) (r : PluckerIndex 4 6)
    (v : Fin 6 → K) : incidenceLinear U r v = eval (pluckerCoordinates U) (incidence r v) := by
  simp only [incidenceLinear, incidence, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, map_sum, map_mul, eval_C, eval_X]
  exact Finset.sum_congr rfl fun _ _ => by ring

private def familyMatrix : Matrix (Fin 3 × PluckerIndex 4 6) (Fin 3)
    (MvPolynomial (PluckerIndex 3 6) K) :=
  Matrix.of fun (j, r) i => incidence r (quadratic (Pi.single j 1) (Pi.single i 1))

private def familyLinear (U : Grassmannian K 3 6) : (Fin 3 → K) →ₗ[K] (Fin 3 × PluckerIndex 4 6 → K) :=
  LinearMap.pi fun (j, r) => (incidenceLinear U r).comp (mult (Pi.single j 1))

private theorem familyLinear_matrix (U : Grassmannian K 3 6) :
    familyMatrix.map (eval (pluckerCoordinates U)) = LinearMap.toMatrix' (familyLinear U) := by
  ext ⟨j, r⟩ i
  change eval (pluckerCoordinates U) (incidence r _) = incidenceLinear U r (quadratic _ _)
  rw [incidenceLinear_apply]

private theorem familyLinear_zero (U : Grassmannian K 3 6) (a : Fin 3 → K) :
    familyLinear U a = 0 ↔ LinearMap.range (mult a) ≤ U.subspace := by
  have h (j : Fin 3) (r : PluckerIndex 4 6) :
      familyLinear U a (j, r) = eval (pluckerCoordinates U)
        (incidence r (quadratic a (Pi.single j 1))) := by
    change incidenceLinear U r (quadratic (Pi.single j 1) a) = _
    rw [incidenceLinear_apply, quadratic_comm (Pi.single j 1) a]
  constructor
  · intro hz
    have hj (j : Fin 3) : mult a (Pi.basisFun K (Fin 3) j) ∈ U.subspace := by
      rw [Pi.basisFun_apply, mult_apply, mem_iff_incidence]
      intro r
      rw [← h j r, hz]
      rfl
    rintro _ ⟨b, rfl⟩
    rw [← (Pi.basisFun K (Fin 3)).sum_repr b, map_sum]
    exact U.subspace.sum_mem fun j _ => by
      rw [map_smul]
      exact U.subspace.smul_mem _ (hj j)
  · intro hle
    ext ⟨j, r⟩
    rw [h]
    exact (mem_iff_incidence U _).mp (hle ⟨Pi.single j 1, rfl⟩) r

private theorem family_iff_not_injective (U : Grassmannian K 3 6) :
    U ∈ family K ↔ ¬ Function.Injective (familyLinear U) := by
  constructor
  · rintro ⟨a, rfl⟩ h
    exact a.property (h ((familyLinear_zero (plane a) a.val).mpr le_rfl |>.trans (map_zero _).symm))
  · intro h
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp h
    have hz : familyLinear U (a - b) = 0 := by rw [map_sub, hab, sub_self]
    let c : {c : Fin 3 → K // c ≠ 0} := ⟨a - b, sub_ne_zero.mpr hne⟩
    refine ⟨c, plane_eq (Submodule.eq_of_le_of_finrank_le ((familyLinear_zero U _).mp hz) ?_)⟩
    rw [U.finrank_subspace, (plane c).finrank_subspace]

private theorem family_closed : IsClosed (family K) := by
  classical
  let p (r : PluckerIndex 3 (Fintype.card (Fin 3 × PluckerIndex 4 6))) :
      MvPolynomial (PluckerIndex 3 6) K :=
    ((familyMatrix (K := K)).submatrix (fun i => (Fintype.equivFin _).symm (r i)) id).det
  have hp (r) : (p r).IsHomogeneous 3 :=
    det_homogeneous _ (fun _ _ => incidence_homogeneous _ _)
  have he : family K = ⋂ r, {U | eval (pluckerCoordinates U) (p r) = 0} := by
    ext U
    let e := Fintype.equivFin (Fin 3 × PluckerIndex 4 6)
    let M := familyMatrix.map (eval (pluckerCoordinates U))
    let N := M.submatrix e.symm id
    have hN : Function.Injective N.mulVec ↔ Function.Injective (familyLinear U) := by
      have hN' (a : Fin 3 → K) : N.mulVec a = (familyLinear U a) ∘ e.symm := by
        have hM : M.mulVec a = familyLinear U a := by
          change (Matrix.toLin' M) a = _
          rw [show M = _ from familyLinear_matrix U, Matrix.toLin'_toMatrix']
        funext i
        exact congrFun hM (e.symm i)
      simp_rw [Function.Injective, hN']
      exact ⟨fun h a b hab => h (congrArg (· ∘ e.symm) hab),
        fun h a b hab => h (funext fun i => by simpa using congrFun hab (e i))⟩
    rw [family_iff_not_injective, ← hN, Matrix.mulVec_injective_iff, independent_iff_minor]
    simp only [Set.mem_iInter, Set.mem_setOf_eq, not_exists, not_not]
    refine forall_congr' fun r => ?_
    change (N.submatrix r id).det = 0 ↔
      eval (pluckerCoordinates U) (((familyMatrix (K := K)).submatrix
        (fun i => e.symm (r i)) id).det) = 0
    rw [RingHom.map_det] <;> rfl
  rw [he]
  exact isClosed_iInter fun r => grass_closed (p r) (hp r)

private def puncture : Set (Affine K 3) := {a | a.coords ≠ 0}

private theorem puncture_open : IsOpen (puncture (K := K)) := by
  have he : puncture (K := K) = ⋃ i : Fin 3, {a : Affine K 3 | eval a.coords (X i) ≠ 0} := by
    ext a
    simp only [puncture, Set.mem_iUnion, Set.mem_setOf_eq, eval_X]
    exact ⟨coordinate_ne_zero, fun ⟨i, hi⟩ h => hi (congrFun h i)⟩
  rw [he]
  exact isOpen_iUnion fun i => affine_open (X i)

private theorem family_irreducible [IsAlgClosed K] : IsIrreducible (family K) := by
  letI : IrreducibleSpace (Affine K 3) := affine_irreducible
  let f : puncture (K := K) → Grassmannian K 3 6 := fun a => plane ⟨a.val.coords, a.property⟩
  have hc : Continuous f := plane_continuous (fun a : puncture (K := K) => ⟨a.val.coords, a.property⟩)
    (fun p => (affine_open p).preimage continuous_subtype_val)
  have hi : IsIrreducible (Set.univ : Set (puncture (K := K))) := by
    refine ⟨⟨⟨⟨(coordinate 0).val⟩, (coordinate 0).property⟩, Set.mem_univ _⟩, ?_⟩
    exact (IrreducibleSpace.isIrreducible_univ (Affine K 3)).isPreirreducible.preimage
      puncture_open.isOpenEmbedding_subtypeVal
  have he : f '' Set.univ = family K := by
    ext U
    constructor
    · rintro ⟨a, _, rfl⟩
      exact ⟨⟨a.val.coords, a.property⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨⟨⟨a.val⟩, a.property⟩, Set.mem_univ _, rfl⟩
  rw [← he]
  exact hi.image f hc.continuousOn

private theorem family_dimension [IsAlgClosed K] : topologicalKrullDim (family K) = 2 := by
  apply le_antisymm
  · change Order.krullDim (IrreducibleCloseds (family K)) ≤ _
    rw [Order.krullDim_eq_iSup_coheight]
    apply iSup_le
    intro Z
    obtain ⟨⟨_, a, rfl⟩, hx⟩ := Z.isIrreducible.nonempty
    obtain ⟨i, hi⟩ := coordinate_ne_zero a.property
    let x : family K := ⟨plane a, ⟨a, rfl⟩⟩
    have hxi : x ∈ chartSet i := (chart_membership a i).2 hi
    let f : chartSet (K := K) i → family K := Subtype.val
    have hopen : IsOpenEmbedding f := (chart_isOpen i).isOpenEmbedding_subtypeVal
    let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding f hopen
    let W := e.symm ⟨Z, ⟨⟨x, hxi⟩, hx⟩⟩
    have he : IrreducibleCloseds.map f hopen.continuous W = Z :=
      congrArg Subtype.val (e.apply_symm_apply ⟨Z, ⟨⟨x, hxi⟩, hx⟩⟩)
    rw [← he, hopen.coheight_map]
    exact (Order.coheight_le_krullDim W).trans (chart_dimension (K := K) i).le
  · rw [← chart_dimension (K := K) 0]
    exact topologicalKrullDim_subspace_le (family K) (chartSet 0)

universe u

private theorem counterproof : ¬ (
    ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
      (k : ℕ) (_ : 1 ≤ k) (X : Set (Grassmannian K (k + 1) (2 * k + 2))),
    IsClosed X →
    IsIrreducible X →
    (∀ U ∈ X, ∀ V ∈ X, U.subspace ⊓ V.subspace ≠ ⊥) →
    (⨅ U : X, U.val.subspace) = ⊥ →
    topologicalKrullDim X = (k : WithBot ℕ∞) →
    ∃ H : Submodule K (Fin (2 * k + 2) → K),
      Module.finrank K H = 2 * k + 1 ∧ ∀ U ∈ X, U.subspace ≤ H) := by
  intro h
  let L := ULift.{u} ℚ
  letI : CharZero L := RingHom.charZero (ULift.ringEquiv : L ≃+* ℚ).toRingHom
  let K := AlgebraicClosure L
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  obtain ⟨H, hH, hcontains⟩ := h K 2 (by decide) (family K)
    family_closed family_irreducible pairwise_intersect core_zero family_dimension
  exact no_hyperplane H hcontains hH

end

end OMA.MO188681

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188681.main) := by
  exact OMA.MO188681.counterproof
