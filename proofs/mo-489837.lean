import OMAStatements.S_mo_489837

/- Crux. For every universe u, every A : Type u with a CommRing structure,
every ideal I of A, and all A-modules N and M in universe u, if for each
f ∈ I the map on sequences in M given by x ↦ (n ↦ x n - f • x (n + 1))
is bijective, then for each f ∈ I the map on sequences in N →ₗ[A] M
given by x ↦ (n ↦ x n - f • x (n + 1)) is bijective. -/

open OMA.S_mo_489837

universe u

private theorem derivedComplete_linearMap {A : Type u} [CommRing A] (I : Ideal A)
    (N M : ModuleCat.{u} A) (hM : IsDerivedComplete I M) :
    IsDerivedComplete I (ModuleCat.of A (N →ₗ[A] M)) := by
  intro f hf
  change Function.Bijective
    (fun x : ℕ → (N →ₗ[A] M) => fun n => x n - f • x (n + 1))
  have h := hM f hf
  constructor
  · intro x y hxy
    funext n
    apply LinearMap.ext
    intro z
    have hz : (fun i => x i z) = (fun i => y i z) :=
      h.injective (funext fun i => LinearMap.congr_fun (congrFun hxy i) z)
    exact congrFun hz n
  · intro y
    let evalAt (n : ℕ) : (ℕ → M) →ₗ[A] M :=
      LinearMap.proj (φ := fun _ : ℕ => M) n
    let delta : (ℕ → M) →ₗ[A] (ℕ → M) :=
      LinearMap.pi fun n : ℕ => evalAt n - f • evalAt (n + 1)
    let deltaEquiv : (ℕ → M) ≃ₗ[A] (ℕ → M) := LinearEquiv.ofBijective delta h
    let lift : N →ₗ[A] (ℕ → M) := deltaEquiv.symm.toLinearMap.comp (LinearMap.pi y)
    refine ⟨fun n => (evalAt n).comp lift, ?_⟩
    funext n
    apply LinearMap.ext
    intro z
    exact congrFun (deltaEquiv.apply_symm_apply (LinearMap.pi y z)) n

theorem OMA.solution : type_of% @OMA.S_mo_489837.main := by
  intro A _ I _ B η completion
  let e : B := η (1 : A)
  have extAtOne (P : ModuleCat A) (hP : IsDerivedComplete I P)
      {g h : B →ₗ[A] P} (he : g e = h e) : g = h :=
    (completion.2 P hP).injective (LinearMap.ext_ring he)
  let E := ModuleCat.of A (B →ₗ[A] B)
  have hE : IsDerivedComplete I E := derivedComplete_linearMap I B B completion.1
  let unitMap : A →ₗ[A] E := LinearMap.toSpanSingleton A E LinearMap.id
  obtain ⟨κ, hκ⟩ := (completion.2 E hE).surjective unitMap
  have hleftMap : κ e = (LinearMap.id : B →ₗ[A] B) :=
    (LinearMap.congr_fun hκ (1 : A)).trans
      (LinearMap.toSpanSingleton_apply_one A E LinearMap.id)
  have hleft (x : B) : κ e x = x := LinearMap.congr_fun hleftMap x
  have hcommMap : κ = κ.flip := by
    apply extAtOne E hE
    apply extAtOne B completion.1
    rfl
  have hcomm (x y : B) : κ x y = κ y x :=
    LinearMap.congr_fun₂ hcommMap x y
  have hassoc (x y z : B) : κ (κ x y) z = κ x (κ y z) := by
    have heq : (κ.flip z).comp (κ.flip y) = κ.flip (κ y z) := by
      apply extAtOne B completion.1
      change κ (κ e y) z = κ e (κ y z)
      rw [hleft, hleft]
    exact LinearMap.congr_fun heq x
  have hη (a : A) : η a = a • e := by
    simpa only [smul_eq_mul, mul_one] using η.map_smul a (1 : A)
  let ring : CommRing B :=
    { __ := (inferInstance : AddCommGroup B)
      one := e
      mul := fun x y => κ x y
      one_mul := hleft
      mul_one := fun x => (hcomm x e).trans (hleft x)
      mul_assoc := hassoc
      mul_comm := hcomm
      zero_mul := κ.map_zero₂
      mul_zero := fun x => (κ x).map_zero
      left_distrib := fun x y z => (κ x).map_add y z
      right_distrib := κ.map_add₂ }
  refine ⟨ring.toRing, rfl, rfl, ?_⟩
  intro a b
  change η (a * b) = κ (η a) (η b)
  calc
    η (a * b) = a • η b := η.map_smul a b
    _ = κ (η a) (η b) := by rw [hη a, κ.map_smul₂, hleft]
