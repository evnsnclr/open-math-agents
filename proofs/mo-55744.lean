import OMAStatements.S_mo_55744

/-
Crux. For every choice of universes v, w, z, let D : Type v and S : Type w
be commutative Noetherian local rings. For every local ring homomorphism
l : D →+* S and every r : S →+* D with r.comp l = RingHom.id D, assume the following
lifting property. For every commutative ring C : Type (max v w z), every
j : D →+* C killing some power of the maximal ideal of D, every ideal K of C
with K ^ 2 = 0, and every g : S →+* C ⧸ K killing some power of the maximal
ideal of S with g.comp l = (Ideal.Quotient.mk K).comp j, there exists
f : S →+* C with f.comp l = j and (Ideal.Quotient.mk K).comp f = g.
Then there exist n : ℕ and y : ULift.{max w z} (Fin n) → S spanning ker r,
and a ring equivalence from the M-adic completion of
MvPolynomial (ULift.{max w z} (Fin n)) D to the maximal-ideal-adic completion
of S. Here M is the sum of the extended maximal ideal of D and the ideal of
the variables. For every polynomial p, the equivalence sends the completion
image of p to the completion image of MvPolynomial.eval₂Hom l y p.
-/

open OMA.S_mo_55744
open scoped TensorProduct

namespace OMA.Mo55744

variable {R S : Type*} [CommRing R] [CommRing S]

theorem extend_eval (I : Ideal R) (K : Ideal S) [IsAdicComplete K S]
    (f : R →+* S) (hf : I.map f ≤ K) (n : ℕ) (x : AdicCompletion I R) :
    Ideal.Quotient.mk (K ^ n) (extendToCompletion I K f hf x) =
      Ideal.quotientMap (K ^ n) f
        (by
          rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
          exact Ideal.pow_right_mono hf n)
        (AdicCompletion.evalₐ I n x) := by
  unfold extendToCompletion
  dsimp only
  rw [IsAdicComplete.mk_liftRingHom]
  · rfl
  · intro m j hmj
    ext x
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I R x
    simp only [RingHom.comp_apply, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
    change Ideal.Quotient.mk (K ^ m) (f (c.val j)) = _
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    apply Ideal.pow_right_mono hf m
    rw [← Ideal.map_pow]
    apply Ideal.mem_map_of_mem
    exact Ideal.Quotient.eq.mp (AdicCompletion.Ideal.mk_eq_mk I hmj c)

theorem extend_of (I : Ideal R) (K : Ideal S) [IsAdicComplete K S]
    (f : R →+* S) (hf : I.map f ≤ K) (x : R) :
    extendToCompletion I K f hf (algebraMap R (AdicCompletion I R) x) = f x := by
  rw [IsHausdorff.eq_iff_smodEq (I := K)]
  intro n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  apply Ideal.Quotient.eq.mp
  simp [extend_eval, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of]

theorem approximate_pow (f : R →+* S) (I : Ideal R) (K : Ideal S)
    (hmap : I.map f = K) (hmod : Function.Surjective ((Ideal.Quotient.mk K).comp f))
    (n : ℕ) {x : S} (hx : x ∈ K ^ n) :
    ∃ y ∈ I ^ n, x - f y ∈ K ^ (n + 1) := by
  let P : S → Prop := fun x => ∃ y ∈ I ^ n, x - f y ∈ K ^ (n + 1)
  have hx' : x ∈ Ideal.span (f '' (↑(I ^ n) : Set R)) := by
    change x ∈ (I ^ n).map f
    rwa [Ideal.map_pow, hmap]
  change P x
  refine Submodule.span_induction (p := fun x _ => P x) ?_ ?_ ?_ ?_ hx'
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simp⟩
  · exact ⟨0, by simp, by simp⟩
  · rintro x z _ _ ⟨y, hy, hxy⟩ ⟨w, hw, hzw⟩
    refine ⟨y + w, (I ^ n).add_mem hy hw, ?_⟩
    rw [map_add, add_sub_add_comm]
    exact (K ^ (n + 1)).add_mem hxy hzw
  · rintro s x _ ⟨y, hy, hxy⟩
    obtain ⟨r, hr⟩ := hmod (Ideal.Quotient.mk K s)
    have hrs : s - f r ∈ K := by
      apply Ideal.Quotient.eq.mp
      exact hr.symm
    refine ⟨r * y, (I ^ n).mul_mem_left _ hy, ?_⟩
    have hy' : f y ∈ K ^ n := by
      rw [← hmap, ← Ideal.map_pow]
      exact Ideal.mem_map_of_mem f hy
    change s * x - f (r * y) ∈ _
    rw [map_mul, show s * x - f r * f y = s * (x - f y) + f y * (s - f r) by ring]
    apply Ideal.add_mem _ (Ideal.mul_mem_left _ _ hxy)
    rw [pow_succ]
    exact Ideal.mul_mem_mul hy' hrs

theorem extend_surjective (f : R →+* S) (I : Ideal R) (K : Ideal S)
    [IsAdicComplete K S] (hmap : I.map f = K)
    (hmod : Function.Surjective ((Ideal.Quotient.mk K).comp f)) :
    Function.Surjective (extendToCompletion I K f hmap.le) := by
  classical
  intro x
  have liftStep (n : ℕ) (z : R) (hz : x - f z ∈ K ^ n) :
      ∃ w : R, w - z ∈ I ^ n ∧ x - f w ∈ K ^ (n + 1) := by
    obtain ⟨y, hy, hxy⟩ := approximate_pow f I K hmap hmod n hz
    refine ⟨z + y, by simpa, ?_⟩
    simpa [sub_sub] using hxy
  let seq : (n : ℕ) → {z : R // x - f z ∈ K ^ n} :=
    Nat.rec ⟨0, by simp⟩ fun n z =>
      ⟨(liftStep n z.val z.property).choose, (liftStep n z.val z.property).choose_spec.2⟩
  have step (n : ℕ) : (seq (n + 1)).val - (seq n).val ∈ I ^ n := by
    show (liftStep n (seq n).val (seq n).property).choose - (seq n).val ∈ I ^ n
    exact (liftStep n (seq n).val (seq n).property).choose_spec.1
  have concord {m n : ℕ} (h : m ≤ n) : (seq n).val - (seq m).val ∈ I ^ m := by
    induction n, h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      rw [← sub_add_sub_cancel (seq (n + 1)).val (seq n).val (seq m).val]
      exact Ideal.add_mem _ (Ideal.pow_le_pow_right h (step n)) ih
  let c : AdicCompletion.AdicCauchySequence I R := ⟨fun n => (seq n).val, fun {m n} h => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    simpa only [neg_sub] using (I ^ m).neg_mem (concord h)⟩
  refine ⟨AdicCompletion.mk I R c, ?_⟩
  rw [IsHausdorff.eq_iff_smodEq (I := K)]
  intro n
  rw [SModEq.sub_mem]
  simp only [smul_eq_mul, Ideal.mul_top]
  apply Ideal.Quotient.eq.mp
  rw [extend_eval, AdicCompletion.evalₐ_mk, Ideal.quotientMap_mk]
  exact Ideal.Quotient.eq.mpr (seq n).property |>.symm

end OMA.Mo55744

namespace OMA.Mo55744

open scoped TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]

theorem noetherian_of_complete [IsNoetherianRing R]
    (I : Ideal S) [IsAdicComplete I S] (hI : I.FG)
    (f : R →+* S) (hf : Function.Surjective ((Ideal.Quotient.mk I).comp f)) :
    IsNoetherianRing S := by
  classical
  obtain ⟨s, hs⟩ := hI
  let g : MvPolynomial s R →+* S := MvPolynomial.eval₂Hom f Subtype.val
  have hg : (MvPolynomial.idealOfVars s R).map g = I := by
    rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp, ← hs]
    congr 1
    ext x
    change (∃ i : s, g (MvPolynomial.X i) = x) ↔ x ∈ (↑s : Set S)
    simp [g]
  have hmod : Function.Surjective ((Ideal.Quotient.mk I).comp g) := by
    intro x
    obtain ⟨r, hr⟩ := hf x
    use MvPolynomial.C r
    simpa [g] using hr
  let e := MvPowerSeries.toAdicCompletionAlgEquiv s R
  exact isNoetherianRing_of_surjective (MvPowerSeries s R) S
    ((extendToCompletion _ I g hg.le).comp e.toRingEquiv.toRingHom)
    ((extend_surjective g _ I hg hmod).comp e.surjective)

section Tensor

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

abbrev leftT : B →+* B ⊗[A] B :=
  (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B).toRingHom

abbrev rightT : B →+* B ⊗[A] B :=
  (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B).toRingHom

abbrev E (b : Ideal B) := AdicCompletion (envelopingIdeal A b) (B ⊗[A] B)

noncomputable abbrev toE (b : Ideal B) : B ⊗[A] B →+* E (A := A) b := algebraMap _ _

noncomputable abbrev leftE (b : Ideal B) : B →+* E (A := A) b := (toE b).comp leftT

noncomputable abbrev EIdeal (b : Ideal B) : Ideal (E (A := A) b) :=
  (envelopingIdeal A b).map (toE b)

theorem envelope_fg (b : Ideal B) (hb : b.FG) : (envelopingIdeal A b).FG :=
  Submodule.FG.sup (hb.map (leftT (A := A))) (hb.map (rightT (A := A)))

theorem tensor_residue_finite (b : Ideal B) (hft : Algebra.FiniteType A (B ⧸ b)) :
    ∃ (n : ℕ) (f : MvPolynomial (Fin n) B →+* B ⊗[A] B),
      Function.Surjective ((Ideal.Quotient.mk (envelopingIdeal A b)).comp f) := by
  classical
  obtain ⟨s, hs⟩ := hft.out
  let e := Fintype.equivFin s
  let z : Fin (Fintype.card s) → B ⧸ b := fun i => (e.symm i).1
  have hz : Set.range z = ↑s := by
    ext x
    change (∃ i, (e.symm i).1 = x) ↔ x ∈ (↑s : Set (B ⧸ b))
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hx
      exact ⟨e ⟨x, hx⟩, by simp⟩
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := A) z) := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, hz]
    exact hs
  choose liftZ hlift using fun i => Ideal.Quotient.mk_surjective (z i)
  let I := envelopingIdeal A b
  let q := Ideal.Quotient.mk I
  let f := MvPolynomial.eval₂Hom (leftT (A := A))
    (fun i => rightT (A := A) (liftZ i))
  refine ⟨_, f, ?_⟩
  let range := ((q.comp f).range)
  have hright : ∀ y : B, q (rightT (A := A) y) ∈ range := by
    have hb : b ≤ RingHom.ker (q.comp (rightT (A := A))) := by
      intro y hy
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact (le_sup_right : b.map (rightT (A := A)) ≤ I) (Ideal.mem_map_of_mem _ hy)
    let qb := Ideal.Quotient.lift b (q.comp (rightT (A := A))) hb
    have hcomp : qb.comp (MvPolynomial.aeval (R := A) z).toRingHom =
        (q.comp f).comp (MvPolynomial.map (algebraMap A B)) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, MvPolynomial.map_C]
        change qb (MvPolynomial.aeval (R := A) z (MvPolynomial.C a)) =
          q (MvPolynomial.eval₂Hom (leftT (A := A)) _ (MvPolynomial.C (algebraMap A B a)))
        rw [MvPolynomial.aeval_C, MvPolynomial.eval₂Hom_C]
        change q (rightT (A := A) (algebraMap A B a)) =
          q (leftT (A := A) (algebraMap A B a))
        congr 1
        exact (AlgHom.commutes Algebra.TensorProduct.includeRight a).trans
          (AlgHom.commutes Algebra.TensorProduct.includeLeft a).symm
      · intro i
        simp [qb, f, ← hlift i]
    intro y
    obtain ⟨g, hg⟩ := hsurj (Ideal.Quotient.mk b y)
    refine ⟨MvPolynomial.map (algebraMap A B) g, ?_⟩
    change ((q.comp f).comp (MvPolynomial.map (algebraMap A B))) g = _
    rw [← hcomp, RingHom.comp_apply]
    change qb (MvPolynomial.aeval (R := A) z g) = _
    rw [hg]
    rfl
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  change q x ∈ range
  induction x using TensorProduct.induction_on with
  | zero => simpa only [map_zero] using range.zero_mem
  | tmul u v =>
    have hleft : q (leftT (A := A) u) ∈ range := ⟨MvPolynomial.C u, by simp [f]⟩
    have hmul : leftT (A := A) u * rightT (A := A) v = u ⊗ₜ[A] v := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [← hmul, map_mul]
    exact range.mul_mem hleft (hright v)
  | add x y hx hy =>
    rw [map_add]
    exact range.add_mem hx hy

theorem tensor_noetherian [IsNoetherianRing B] (b : Ideal B)
    (hft : Algebra.FiniteType A (B ⧸ b)) : IsNoetherianRing (E (A := A) b) := by
  let H := envelopingIdeal A b
  have hfg : H.FG := envelope_fg b b.fg_of_isNoetherianRing
  letI : IsAdicComplete (EIdeal (A := A) b) (E (A := A) b) :=
    (IsAdicComplete.map_algebraMap_iff H _).mpr (AdicCompletion.isAdicComplete hfg)
  obtain ⟨n, f, hf⟩ := tensor_residue_finite (A := A) b hft
  apply noetherian_of_complete (EIdeal (A := A) b) (hfg.map _) ((toE b).comp f)
  intro x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z, hz⟩ := hf (AdicCompletion.evalOneₐ H r)
  refine ⟨z, ?_⟩
  apply Ideal.Quotient.eq.mpr
  have he : RingHom.ker (AdicCompletion.evalOneₐ H).toRingHom = EIdeal (A := A) b :=
    AdicCompletion.ker_evalOneₐ_eq_map H hfg
  change ((toE b).comp f) z - r ∈ EIdeal (A := A) b
  rw [← he, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact hz

end Tensor

end OMA.Mo55744

namespace OMA.Mo55744

variable {R S : Type*} [CommRing R] [CommRing S]

theorem eval_ker (I : Ideal R) (hI : I.FG) (n : ℕ) :
    RingHom.ker (AdicCompletion.evalₐ I n).toRingHom =
      (I.map (algebraMap R (AdicCompletion I R))) ^ n := by
  ext x
  rw [← Ideal.map_pow, RingHom.mem_ker]
  change AdicCompletion.evalₐ I n x = 0 ↔
    x ∈ (I ^ n).map (algebraMap R (AdicCompletion I R))
  have he : (I ^ n : Ideal R) = I ^ n • ⊤ := by simp
  have hi : Function.Injective (Ideal.Quotient.factor he.le) := by
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.Quotient.factor_ker]
    exact Ideal.map_mk_eq_bot_of_le he.ge
  rw [← map_eq_zero_iff _ hi, AdicCompletion.factor_evalₐ_eq_eval, ← LinearMap.mem_ker,
    ← AdicCompletion.pow_smul_top_eq_ker_eval hI]
  simp

noncomputable def extendDiscrete (I : Ideal R) (f : R →+* S) (n : ℕ)
    (hf : I ^ n ≤ RingHom.ker f) : AdicCompletion I R →+* S :=
  (Ideal.Quotient.lift (I ^ n) f hf).comp (AdicCompletion.evalₐ I n).toRingHom

theorem extendDiscrete_of (I : Ideal R) (f : R →+* S) (n : ℕ)
    (hf : I ^ n ≤ RingHom.ker f) :
    (extendDiscrete I f n hf).comp (algebraMap R (AdicCompletion I R)) = f := by
  ext x
  simp only [RingHom.comp_apply, extendDiscrete, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of]
  rfl

theorem extendDiscrete_ker (I : Ideal R) (hI : I.FG) (f : R →+* S) (n : ℕ)
    (hf : I ^ n ≤ RingHom.ker f) :
    (I.map (algebraMap R (AdicCompletion I R))) ^ n ≤ RingHom.ker (extendDiscrete I f n hf) := by
  rw [← eval_ker I hI]
  intro x hx
  have e : AdicCompletion.evalₐ I n x = 0 := RingHom.mem_ker.mp hx
  rw [RingHom.mem_ker]
  change Ideal.Quotient.lift (I ^ n) f hf (AdicCompletion.evalₐ I n x) = 0
  rw [e, map_zero]

theorem discrete_ext (I : Ideal R) (hI : I.FG) (f g : AdicCompletion I R →+* S)
    (n m : ℕ)
    (hf : (I.map (algebraMap R (AdicCompletion I R))) ^ n ≤ RingHom.ker f)
    (hg : (I.map (algebraMap R (AdicCompletion I R))) ^ m ≤ RingHom.ker g)
    (h : f.comp (algebraMap R (AdicCompletion I R)) =
      g.comp (algebraMap R (AdicCompletion I R))) : f = g := by
  ext x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (n + m) x)
  let y := algebraMap R (AdicCompletion I R) r
  have hxy : x - y ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ (n + m) := by
    rw [← eval_ker I hI, RingHom.mem_ker, map_sub, sub_eq_zero]
    simpa [y, AdicCompletion.algebraMap_apply] using hr.symm
  have hfy := RingHom.mem_ker.mp (hf (Ideal.pow_le_pow_right (Nat.le_add_right n m) hxy))
  have hgy := RingHom.mem_ker.mp (hg (Ideal.pow_le_pow_right (Nat.le_add_left m n) hxy))
  rw [map_sub, sub_eq_zero] at hfy hgy
  rw [hfy, hgy]
  exact RingHom.congr_fun h r

section Tensor

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

noncomputable abbrev rightE (b : Ideal B) : B →+* E (A := A) b := (toE b).comp rightT

theorem completedMul_left (b : Ideal B) [IsAdicComplete b B] :
    (completedMul A b).comp (leftE (A := A) b) = RingHom.id B := by
  ext y
  have hf : (envelopingIdeal A b).map (Algebra.TensorProduct.lmul' A).toRingHom ≤ b := by
    let μ := (Algebra.TensorProduct.lmul' A : B ⊗[A] B →ₐ[A] B).toRingHom
    have hl : μ.comp (leftT (A := A)) = RingHom.id B :=
      congrArg AlgHom.toRingHom (Algebra.TensorProduct.lmul'_comp_includeLeft (R := A) (S := B))
    have hr : μ.comp (rightT (A := A)) = RingHom.id B :=
      congrArg AlgHom.toRingHom (Algebra.TensorProduct.lmul'_comp_includeRight (R := A) (S := B))
    change (b.map (leftT (A := A)) ⊔ b.map (rightT (A := A))).map μ ≤ b
    rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map, hl, hr]
    simp
  change extendToCompletion (envelopingIdeal A b) b (Algebra.TensorProduct.lmul' A).toRingHom
    hf (algebraMap _ _ (leftT (A := A) y)) = y
  rw [extend_of]
  exact AlgHom.congr_fun (Algebra.TensorProduct.lmul'_comp_includeLeft (R := A) (S := B)) y

theorem tensor_lifting (a : Ideal A) (b : Ideal B) (hb : b.FG)
    (ha : ∃ n : ℕ, (a ^ n).map (algebraMap A B) ≤ b)
    (hs : AdicFormallySmooth a b)
    {C : Type (max u v)} [CommRing C] (K : Ideal C) (hK : K ^ 2 = 0)
    (l : B →+* C) (hl : ContinuousToDiscrete b l)
    (g : E (A := A) b →+* C ⧸ K)
    (hgl : g.comp (leftE (A := A) b) = (Ideal.Quotient.mk K).comp l)
    (hg : ContinuousToDiscrete (EIdeal (A := A) b) g) :
    ∃ f : E (A := A) b →+* C, f.comp (leftE (A := A) b) = l ∧
      (Ideal.Quotient.mk K).comp f = g := by
  obtain ⟨k, hk⟩ := hl
  obtain ⟨m, hm⟩ := hg
  letI : Algebra A C := (l.comp (algebraMap A B)).toAlgebra
  have hx : ContinuousToDiscrete a (algebraMap A C) := by
    obtain ⟨n, hn⟩ := ha
    refine ⟨n * k, ?_⟩
    rw [pow_mul]
    intro x hx
    apply hk
    apply Ideal.pow_right_mono hn k
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  let r : B →ₐ[A] C ⧸ K :=
    { toRingHom := g.comp (rightE (A := A) b)
      commutes' := fun x => by
        have hrl : rightT (A := A) (algebraMap A B x) = leftT (A := A) (algebraMap A B x) :=
          (AlgHom.commutes Algebra.TensorProduct.includeRight x).trans
            (AlgHom.commutes Algebra.TensorProduct.includeLeft x).symm
        change g (toE b (rightT (A := A) (algebraMap A B x))) =
          (Ideal.Quotient.mk K) (l (algebraMap A B x))
        rw [hrl]
        exact RingHom.congr_fun hgl (algebraMap A B x) }
  have hr : ContinuousToDiscrete b r.toRingHom := by
    refine ⟨m, fun x hx => hm ?_⟩
    rw [← Ideal.map_pow]
    apply Ideal.mem_map_of_mem
    have hx' := Ideal.mem_map_of_mem (rightT (A := A)) hx
    rw [Ideal.map_pow] at hx'
    exact Ideal.pow_right_mono (show b.map (rightT (A := A)) ≤ envelopingIdeal A b
      from le_sup_right) m hx'
  obtain ⟨r', ⟨n, hn⟩, hrl⟩ := hs C hx K hK r hr
  let l' : B →ₐ[A] C := ⟨l, fun _ => rfl⟩
  let t := (Algebra.TensorProduct.lift l' r' (fun _ _ => Commute.all _ _)).toRingHom
  have htL : t.comp (leftT (A := A)) = l :=
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeLeft _ _ _)
  have htR : t.comp (rightT (A := A)) = r'.toRingHom :=
    congrArg AlgHom.toRingHom (Algebra.TensorProduct.lift_comp_includeRight' _ _ _)
  have hk' : (b.map (leftT (A := A))) ^ k ≤ RingHom.ker t := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap, RingHom.comap_ker, htL]
    exact hk
  have hn' : (b.map (rightT (A := A))) ^ n ≤ RingHom.ker t := by
    rw [← Ideal.map_pow, Ideal.map_le_iff_le_comap, RingHom.comap_ker, htR]
    exact hn
  have ht : envelopingIdeal A b ^ (k + n) ≤ RingHom.ker t :=
    Ideal.sup_pow_add_le_pow_sup_pow.trans (sup_le hk' hn')
  let f := extendDiscrete (envelopingIdeal A b) t (k + n) ht
  have hf := extendDiscrete_of (envelopingIdeal A b) t (k + n) ht
  refine ⟨f, ?_, ?_⟩
  · rw [leftE, ← RingHom.comp_assoc, hf, htL]
  · apply discrete_ext (envelopingIdeal A b) (envelope_fg b hb) _ _ (k + n) m
    · intro x hx
      have hz := RingHom.mem_ker.mp (extendDiscrete_ker _ (envelope_fg b hb) _ _ ht hx)
      change (Ideal.Quotient.mk K) (f x) = 0
      change f x = 0 at hz
      rw [hz, map_zero]
    · exact hm
    · change ((Ideal.Quotient.mk K).comp f).comp (toE b) = g.comp (toE b)
      rw [RingHom.comp_assoc, hf]
      apply Algebra.TensorProduct.ringHom_ext
      · change ((Ideal.Quotient.mk K).comp t).comp (leftT (A := A)) =
          (g.comp (toE b)).comp (leftT (A := A))
        rw [RingHom.comp_assoc, htL, RingHom.comp_assoc]
        exact hgl.symm
      · change ((Ideal.Quotient.mk K).comp t).comp (rightT (A := A)) =
          (g.comp (toE b)).comp (rightT (A := A))
        rw [RingHom.comp_assoc, htR, RingHom.comp_assoc]
        exact congrArg AlgHom.toRingHom hrl

end Tensor

end OMA.Mo55744

namespace OMA.Mo55744

variable {R S : Type*} [CommRing R] [CommRing S]

theorem tangent_injective (I : Ideal R) [IsHausdorff I R] (f : R →+* R)
    (h : ∀ x, f x - x ∈ I ^ 2) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  refine le_antisymm (fun x hx => ?_) bot_le
  rw [Ideal.mem_bot, IsHausdorff.eq_iff_smodEq (I := I)]
  have hpow (n : ℕ) : ∀ x ∈ I ^ n, f x - x ∈ I ^ (n + 1) := by
    induction n with
    | zero =>
      intro x _
      exact Ideal.pow_le_pow_right (by decide : 0 + 1 ≤ 2) (h x)
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        rw [map_mul, show f y * f z - y * z =
          (f y - y) * z + f y * (f z - z) by ring]
        apply Ideal.add_mem
        · rw [show n + 1 + 1 = (n + 1) + 1 by rfl, pow_succ]
          exact Ideal.mul_mem_mul (ih y hy) hz
        · have hfy : f y ∈ I ^ n := by
            have hy' := Ideal.add_mem _ (Ideal.pow_le_pow_right
              (Nat.le_succ n) (ih y hy)) hy
            simpa only [sub_add_cancel] using hy'
          rw [show n + 1 + 1 = n + 2 by rfl, pow_add]
          exact Ideal.mul_mem_mul hfy (h z)
      · intro y z hy hz
        rw [map_add, add_sub_add_comm]
        exact Ideal.add_mem _ hy hz
  have hmem (n : ℕ) : x ∈ I ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh := hpow n x ih
      rw [RingHom.mem_ker.mp hx, zero_sub] at hh
      exact (I ^ (n + 1)).neg_mem_iff.mp hh
  intro n
  simpa [SModEq.sub_mem, smul_eq_mul] using hmem n

theorem extend_maps (I : Ideal R) (hI : I.FG) (K : Ideal S)
    [IsAdicComplete K S] (f : R →+* S) (hf : I.map f ≤ K) (n : ℕ) :
    (I.map (algebraMap R (AdicCompletion I R))) ^ n ≤
      (K ^ n).comap (extendToCompletion I K f hf) := by
  intro x hx
  rw [← eval_ker I hI, RingHom.mem_ker] at hx
  change (extendToCompletion I K f hf) x ∈ K ^ n
  rw [← Ideal.Quotient.eq_zero_iff_mem, extend_eval]
  have hx' : AdicCompletion.evalₐ I n x = 0 := hx
  rw [hx', map_zero]

theorem completion_comparison (I : Ideal R) (J : Ideal S) (hI : I.FG) (hJ : J.FG)
    (f : R →+* S) (hf : I.map f = J)
    (hmod : Function.Surjective ((Ideal.Quotient.mk J).comp f))
    (g : S →+* AdicCompletion I R)
    (hg : J.map g ≤ I.map (algebraMap R (AdicCompletion I R)))
    (hgf : ∀ x, g (f x) - algebraMap R (AdicCompletion I R) x ∈
      (I.map (algebraMap R (AdicCompletion I R))) ^ 2) :
    ∃ e : AdicCompletion I R ≃+* AdicCompletion J S,
      ∀ x, e (algebraMap R (AdicCompletion I R) x) =
        algebraMap S (AdicCompletion J S) (f x) := by
  let Ic := I.map (algebraMap R (AdicCompletion I R))
  let Jc := J.map (algebraMap S (AdicCompletion J S))
  letI : IsAdicComplete Ic (AdicCompletion I R) :=
    (IsAdicComplete.map_algebraMap_iff I _).mpr (AdicCompletion.isAdicComplete hI)
  letI : IsAdicComplete Jc (AdicCompletion J S) :=
    (IsAdicComplete.map_algebraMap_iff J _).mpr (AdicCompletion.isAdicComplete hJ)
  let f₀ := (algebraMap S (AdicCompletion J S)).comp f
  have hf₀ : I.map f₀ = Jc := by rw [← Ideal.map_map, hf]
  have hs₀ : Function.Surjective ((Ideal.Quotient.mk Jc).comp f₀) := by
    intro x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, hz⟩ := hmod (AdicCompletion.evalOneₐ J y)
    refine ⟨z, Ideal.Quotient.eq.mpr ?_⟩
    change f₀ z - y ∈ J.map (algebraMap S (AdicCompletion J S))
    rw [← AdicCompletion.ker_evalOneₐ_eq_map J hJ, RingHom.mem_ker, map_sub, sub_eq_zero]
    simpa [f₀, AdicCompletion.algebraMap_apply] using hz
  let F := extendToCompletion I Jc f₀ hf₀.le
  let G := extendToCompletion J Ic g hg
  have hF : ∀ x, F (algebraMap R (AdicCompletion I R) x) = f₀ x := extend_of _ _ _ _
  have hG : ∀ x, G (algebraMap S (AdicCompletion J S) x) = g x := extend_of _ _ _ _
  have hclose : ∀ x, (G.comp F) x - x ∈ Ic ^ 2 := by
    intro x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I 2 x)
    let Y := algebraMap R (AdicCompletion I R) y
    have hd : x - Y ∈ Ic ^ 2 := by
      change x - Y ∈ (I.map (algebraMap R (AdicCompletion I R))) ^ 2
      rw [← eval_ker I hI, RingHom.mem_ker, map_sub, sub_eq_zero]
      simpa [Y, AdicCompletion.algebraMap_apply] using hy.symm
    have hfd : F (x - Y) ∈ Jc ^ 2 := extend_maps _ hI _ _ _ 2 hd
    have hgd : G (F (x - Y)) ∈ Ic ^ 2 := extend_maps _ hJ _ _ _ 2 hfd
    have hY : G (F Y) - Y ∈ Ic ^ 2 := by
      change G (F (algebraMap R (AdicCompletion I R) y)) - Y ∈ Ic ^ 2
      rw [hF]
      change G (algebraMap S (AdicCompletion J S) (f y)) - Y ∈ Ic ^ 2
      rw [hG]
      exact hgf y
    have hsum := (Ic ^ 2).sub_mem ((Ic ^ 2).add_mem hgd hY) hd
    change G (F x) - x ∈ Ic ^ 2
    convert hsum using 1
    simp only [map_sub]
    abel
  have hinj : Function.Injective F := fun x y hxy =>
    tangent_injective Ic (G.comp F) hclose (congrArg G hxy)
  exact ⟨RingEquiv.ofBijective F ⟨hinj, extend_surjective f₀ I Jc hf₀ hs₀⟩, hF⟩

end OMA.Mo55744

namespace OMA.Mo55744

open IsLocalRing

universe w u v z

def LocalLifting {D : Type v} {S : Type w} [CommRing D] [CommRing S] [IsLocalRing D] [IsLocalRing S]
    (l : D →+* S) : Prop :=
  ∀ (C : Type (max v w z)) [CommRing C] (j : D →+* C),
    ContinuousToDiscrete (maximalIdeal D) j →
    ∀ (K : Ideal C), K ^ 2 = 0 →
    ∀ g : S →+* C ⧸ K, g.comp l = (Ideal.Quotient.mk K).comp j →
      ContinuousToDiscrete (maximalIdeal S) g →
      ∃ f : S →+* C, f.comp l = j ∧ (Ideal.Quotient.mk K).comp f = g

theorem regular_of_maximal {R : Type*} [CommRing R] (J : Ideal R)
    (h : ∀ (q : Ideal R) [q.IsMaximal], J ≤ q →
      ∃ rs : List (Localization.AtPrime q),
        RingTheory.Sequence.IsWeaklyRegular (Localization.AtPrime q) rs ∧
        Ideal.ofList rs = J.map (algebraMap R (Localization.AtPrime q))) :
    LocallyRegular J := by
  intro p hp hjp
  obtain ⟨q, hq, hpq⟩ := Ideal.exists_le_maximal p hp.ne_top
  let S := Localization.AtPrime q
  let T := Localization.AtPrime p
  let r := p.map (algebraMap R S)
  letI : r.IsPrime := Ideal.isPrime_map_of_isLocalizationAtPrime (S := S) q hpq
  let V := Localization.AtPrime r
  have hr : r.comap (algebraMap R S) = p :=
    Ideal.under_map_of_isLocalizationAtPrime (S := S) q hpq
  have hcompl : (r.comap (algebraMap R S)).primeCompl = p.primeCompl := by
    ext x
    change (x ∉ r.comap (algebraMap R S)) ↔ x ∉ p
    rw [hr]
  letI : IsLocalization p.primeCompl V := hcompl ▸
    (inferInstance : IsLocalization (r.comap (algebraMap R S)).primeCompl V)
  let e : T ≃ₐ[R] V := IsLocalization.algEquiv p.primeCompl T V
  obtain ⟨rs, hrs, hgen⟩ := h q (hjp.trans hpq)
  have hm : ∀ x ∈ rs, x ∈ r := by
    intro x hx
    apply Ideal.map_mono hjp
    rw [← hgen]
    exact Ideal.subset_span hx
  have hV := hrs.isRegular_of_isLocalization_of_mem V r hm
  have hgenV : Ideal.ofList (rs.map (algebraMap S V)) = J.map (algebraMap R V) := by
    rw [← Ideal.map_ofList, hgen, Ideal.map_map, ← IsScalarTower.algebraMap_eq R S V]
  let ys := (rs.map (algebraMap S V)).map e.symm
  refine ⟨ys, ?_, ?_⟩
  · apply (e.symm.toRingEquiv.toAddEquiv.isRegular_congr _).mp hV
    apply List.forall₂_map_right_iff.mpr
    apply List.forall₂_same.mpr
    intro x _ y
    exact map_mul e.symm x y
  · change Ideal.ofList ((rs.map (algebraMap S V)).map e.symm.toRingEquiv.toRingHom) = _
    rw [← Ideal.map_ofList, hgenV, Ideal.map_map]
    congr 1
    ext x
    exact e.symm.commutes x

theorem localized_lifting {A : Type u} {B : Type v}
    [CommRing A] [CommRing B] [Algebra A B]
    (a : Ideal A) (b : Ideal B) (hb : b.FG)
    (ha : ∃ n : ℕ, (a ^ n).map (algebraMap A B) ≤ b)
    (hs : AdicFormallySmooth a b)
    (q : Ideal (E (A := A) b)) [q.IsMaximal] (m : Ideal B) [m.IsMaximal]
    (hm : q.comap (leftE (A := A) b) = m)
    (hH : EIdeal (A := A) b ≤ q)
    (hb' : b ≤ m) :
    LocalLifting.{v, v, u}
      (Localization.localRingHom m q (leftE (A := A) b) hm.symm) := by
  let R := E (A := A) b
  let S := Localization.AtPrime q
  let D := Localization.AtPrime m
  let l := Localization.localRingHom m q (leftE (A := A) b) hm.symm
  intro C instC j hj K hK g hg hgcont
  let j' := j.comp (algebraMap B D)
  let g' := g.comp (algebraMap R S)
  have hl : ContinuousToDiscrete b j' := by
    obtain ⟨n, hn⟩ := hj
    refine ⟨n, fun x hx => hn ?_⟩
    have hx' := Ideal.mem_map_of_mem (algebraMap B D) hx
    rw [Ideal.map_pow] at hx'
    apply Ideal.pow_right_mono _ n hx'
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m]
    exact Ideal.map_mono hb'
  have hgc : ContinuousToDiscrete (EIdeal (A := A) b) g' := by
    obtain ⟨n, hn⟩ := hgcont
    refine ⟨n, fun x hx => hn ?_⟩
    have hx' := Ideal.mem_map_of_mem (algebraMap R S) hx
    rw [Ideal.map_pow] at hx'
    apply Ideal.pow_right_mono _ n hx'
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q]
    exact Ideal.map_mono hH
  have hgl : g'.comp (leftE (A := A) b) = (Ideal.Quotient.mk K).comp j' := by
    ext x
    have h := RingHom.congr_fun hg (algebraMap B D x)
    change g (algebraMap R S (leftE (A := A) b x)) = _
    change g (Localization.localRingHom m q (leftE (A := A) b) hm.symm (algebraMap B _ x)) =
      (Ideal.Quotient.mk K) (j (algebraMap B _ x)) at h
    rwa [Localization.localRingHom_to_map] at h
  obtain ⟨f, hf, hfg⟩ := tensor_lifting a b hb ha hs K hK j' hl g' hgl hgc
  have hu (z : q.primeCompl) : IsUnit (f z) := by
    apply (IsNilpotent.isUnit_quotient_mk_iff (show IsNilpotent K from ⟨2, hK⟩)).mp
    change IsUnit (((Ideal.Quotient.mk K).comp f) z)
    rw [hfg]
    exact (IsLocalization.map_units S z).map g
  let F : S →+* C := IsLocalization.lift hu
  have hF : F.comp (algebraMap R S) = f := IsLocalization.lift_comp hu
  refine ⟨F, ?_, ?_⟩
  · apply IsLocalization.ringHom_ext m.primeCompl
    ext x
    have hx := RingHom.congr_fun hf x
    have hy := RingHom.congr_fun hF (leftE (A := A) b x)
    change F (l (algebraMap B D x)) = j (algebraMap B D x)
    rw [Localization.localRingHom_to_map]
    exact hy.trans hx
  · apply IsLocalization.ringHom_ext q.primeCompl
    rw [RingHom.comp_assoc, hF]
    exact hfg

end OMA.Mo55744

namespace OMA.Mo55744

open IsLocalRing

universe v w z

theorem lift_one_power {D : Type v} {S : Type w} {P : Type (max v w z)}
    [CommRing D] [CommRing S] [CommRing P] [IsLocalRing D] [IsLocalRing S]
    (l : D →+* S) (j : D →+* P) (hl : LocalLifting.{w, v, z} l)
    (M : Ideal P) (hj : (maximalIdeal D).map j ≤ M)
    (n : ℕ) (hn : 1 ≤ n)
    (g : S →+* P ⧸ M ^ n)
    (hgl : g.comp l = (Ideal.Quotient.mk (M ^ n)).comp j)
    (hg : ContinuousToDiscrete (maximalIdeal S) g) :
    ∃ f : S →+* P ⧸ M ^ (n + 1),
      f.comp l = (Ideal.Quotient.mk (M ^ (n + 1))).comp j ∧
      (Ideal.Quotient.factorPow M (Nat.le_succ n)).comp f = g := by
  let q := Ideal.Quotient.mk (M ^ (n + 1))
  let t := Ideal.Quotient.factorPow M (Nat.le_succ n)
  let K := RingHom.ker t
  let e := RingHom.quotientKerEquivOfSurjective (f := t)
    (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ n)))
  have hK : K ^ 2 = 0 := by
    change (RingHom.ker t) ^ 2 = ⊥
    change (RingHom.ker (Ideal.Quotient.factor (Ideal.pow_le_pow_right
      (I := M) (Nat.le_succ n)))) ^ 2 = ⊥
    rw [Ideal.Quotient.factor_ker, ← Ideal.map_pow, ← pow_mul]
    exact Ideal.map_mk_eq_bot_of_le (Ideal.pow_le_pow_right (by omega))
  have hj' : ContinuousToDiscrete (maximalIdeal D) (q.comp j) := by
    refine ⟨n + 1, ?_⟩
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have h := Ideal.mem_map_of_mem j hx
    rw [Ideal.map_pow] at h
    exact Ideal.pow_right_mono hj (n + 1) h
  have he : e.toRingHom.comp (Ideal.Quotient.mk K) = t := rfl
  let g' := e.symm.toRingHom.comp g
  have hgl' : g'.comp l = (Ideal.Quotient.mk K).comp (q.comp j) := by
    ext x
    apply e.injective
    change e (e.symm (g (l x))) = e (Ideal.Quotient.mk K (q (j x)))
    rw [RingEquiv.apply_symm_apply]
    exact RingHom.congr_fun hgl x
  have hg' : ContinuousToDiscrete (maximalIdeal S) g' := by
    obtain ⟨i, hi⟩ := hg
    refine ⟨i, fun x hx => ?_⟩
    change e.symm (g x) = 0
    rw [RingHom.mem_ker.mp (hi hx), map_zero]
  obtain ⟨f, hf, hfg⟩ := hl _ (q.comp j) hj' K hK g' hgl' hg'
  refine ⟨f, hf, ?_⟩
  ext x
  have hh := congrArg e (RingHom.congr_fun hfg x)
  change e (Ideal.Quotient.mk K (f x)) = e (e.symm (g x)) at hh
  rw [RingEquiv.apply_symm_apply] at hh
  exact hh

theorem completion_from_successive {S : Type*} {P : Type*}
    [CommRing S] [CommRing P] (M : Ideal P)
    (f : (n : ℕ) → S →+* P ⧸ M ^ (n + 2))
    (hf : ∀ {n : ℕ}, (Ideal.Quotient.factorPow M (by omega : n + 2 ≤ n + 1 + 2)).comp
      (f (n + 1)) = f n) :
    ∃ g : S →+* AdicCompletion M P,
      (∀ n x, AdicCompletion.evalₐ M (n + 2) (g x) = f n x) ∧
      (∀ x, AdicCompletion.evalₐ M 1 (g x) =
        Ideal.Quotient.factorPow M (by decide : 1 ≤ 1 + 2) (f 1 x)) := by
  have hstrict : StrictMono (fun n : ℕ => n + 2) := fun a b hab => by dsimp; omega
  let fn (n : ℕ) := (Ideal.Quotient.factorPow M (by omega : n ≤ n + 2)).comp (f n)
  have hfn {m n : ℕ} (hle : m ≤ n) : (Ideal.Quotient.factorPow M hle).comp (fn n) = fn m := by
    have h := IsAdicComplete.StrictMono.factorPow_comp_eq_of_factorPow_comp_succ_eq'
      hstrict f (fun {i} => hf (n := i)) hle
    ext x
    have hh := RingHom.congr_fun h x
    change Ideal.Quotient.factorPow M (by omega : m + 2 ≤ n + 2) (f n x) = f m x at hh
    change Ideal.Quotient.factorPow M hle
      (Ideal.Quotient.factorPow M (by omega : n ≤ n + 2) (f n x)) =
      Ideal.Quotient.factorPow M (by omega : m ≤ m + 2) (f m x)
    rw [← hh]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f n x)
    rw [← ha]
    rfl
  let g := AdicCompletion.liftRingHom M fn hfn
  have hg (n : ℕ) (x : S) : AdicCompletion.evalₐ M n (g x) = fn n x := by
    exact AdicCompletion.evalₐ_liftRingHom M fn hfn n x
  have hge (n : ℕ) (x : S) : AdicCompletion.evalₐ M (n + 2) (g x) = f n x := by
    rw [hg]
    have hh := RingHom.congr_fun
      (IsAdicComplete.StrictMono.factorPow_comp_eq_of_factorPow_comp_succ_eq'
        hstrict f (fun {i} => hf (n := i)) (Nat.le_add_right n 2)) x
    exact hh
  refine ⟨g, hge, fun x => ?_⟩
  exact hg 1 x

def LiftStage {D : Type*} {S : Type*} {P : Type*}
    [CommRing D] [CommRing S] [CommRing P] [IsLocalRing S]
    (l : D →+* S) (j : D →+* P) (M : Ideal P) (n : ℕ) :=
  {g : S →+* P ⧸ M ^ (n + 2) //
    g.comp l = (Ideal.Quotient.mk (M ^ (n + 2))).comp j ∧
    maximalIdeal S ≤ RingHom.ker
      ((Ideal.Quotient.factorPow M (by omega : 1 ≤ n + 2)).comp g)}

private theorem continuous_of_reduction {S P : Type*} [CommRing S] [CommRing P]
    (J : Ideal S) (M : Ideal P) (n : ℕ) (hn : 1 ≤ n) (g : S →+* P ⧸ M ^ n)
    (hg : J ≤ RingHom.ker ((Ideal.Quotient.factorPow M hn).comp g)) :
    ContinuousToDiscrete J g := by
  have hmap : J.map g ≤ M.map (Ideal.Quotient.mk (M ^ n)) := by
    rw [Ideal.map_le_iff_le_comap]
    change J ≤ RingHom.ker ((Ideal.Quotient.factor
      (Ideal.pow_le_pow_right (I := M) hn)).comp g) at hg
    rw [← RingHom.comap_ker, Ideal.Quotient.factor_ker] at hg
    simpa only [pow_one] using hg
  refine ⟨n, fun x hx => ?_⟩
  have hx' := Ideal.mem_map_of_mem g hx
  rw [Ideal.map_pow] at hx'
  have hh := Ideal.pow_right_mono hmap n hx'
  rw [← Ideal.map_pow, Ideal.map_quotient_self] at hh
  exact hh

private theorem factorPow_twice {P : Type*} [CommRing P]
    (M : Ideal P) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) (x : P ⧸ M ^ k) :
    Ideal.Quotient.factorPow M hij (Ideal.Quotient.factorPow M hjk x) =
      Ideal.Quotient.factorPow M (hij.trans hjk) x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem lift_stage_next {D : Type v} {S : Type w} {P : Type (max v w z)}
    [CommRing D] [CommRing S] [CommRing P] [IsLocalRing D] [IsLocalRing S]
    (l : D →+* S) (j : D →+* P) (hl : LocalLifting.{w, v, z} l)
    (M : Ideal P) (hj : (maximalIdeal D).map j ≤ M)
    (n : ℕ) (g : LiftStage l j M n) :
    ∃ f : LiftStage l j M (n + 1),
      (Ideal.Quotient.factorPow M (by omega : n + 2 ≤ n + 1 + 2)).comp f.val = g.val := by
  have hn : 1 ≤ n + 2 := by omega
  have hs : n + 2 ≤ (n + 1) + 2 := by omega
  have hcont := continuous_of_reduction (maximalIdeal S) M (n + 2) hn g.val g.property.2
  obtain ⟨f, hfl, hf⟩ := lift_one_power l j hl M hj (n + 2) hn g.val g.property.1 hcont
  refine ⟨⟨f, hfl, ?_⟩, hf⟩
  change maximalIdeal S ≤ RingHom.ker ((Ideal.Quotient.factorPow M (hn.trans hs)).comp f)
  intro x hx
  change Ideal.Quotient.factorPow M (hn.trans hs) (f x) = 0
  rw [← factorPow_twice M hn hs, show Ideal.Quotient.factorPow M hs (f x) = g.val x
      from RingHom.congr_fun hf x]
  exact RingHom.mem_ker.mp (g.property.2 hx)

private theorem exists_compatible_sequence {T : ℕ → Type*}
    (R : ∀ n, T (n + 1) → T n → Prop)
    (step : ∀ n (x : T n), ∃ y, R n y x) (x₀ : T 0) :
    ∃ x : (n : ℕ) → T n, x 0 = x₀ ∧ ∀ n, R n (x (n + 1)) (x n) := by
  classical
  let x : (n : ℕ) → T n := Nat.rec x₀ (fun n x => (step n x).choose)
  exact ⟨x, rfl, fun n => (step n (x n)).choose_spec⟩

set_option maxHeartbeats 1000000 in
theorem lift_from_second_order {D : Type v} {S : Type w} {P : Type (max v w z)}
    [CommRing D] [CommRing S] [CommRing P] [IsLocalRing D] [IsLocalRing S]
    (l : D →+* S) (j : D →+* P) (hl : LocalLifting.{w, v, z} l)
    (M : Ideal P) (hM : M.FG) (hj : (maximalIdeal D).map j ≤ M)
    (g₂ : S →+* P ⧸ M ^ 2)
    (hgl : g₂.comp l = (Ideal.Quotient.mk (M ^ 2)).comp j)
    (hg₂ : (maximalIdeal S) ≤ RingHom.ker
      ((Ideal.Quotient.factorPow M (by decide : 1 ≤ 2)).comp g₂)) :
    ∃ g : S →+* AdicCompletion M P,
      (maximalIdeal S).map g ≤ M.map (algebraMap P (AdicCompletion M P)) ∧
      (AdicCompletion.evalₐ M 2).toRingHom.comp g = g₂ := by
  obtain ⟨lifts, hbase, hnext⟩ := exists_compatible_sequence
    (T := LiftStage l j M)
    (fun n f g => (Ideal.Quotient.factorPow M (by omega : n + 2 ≤ n + 1 + 2)).comp
      f.val = g.val)
    (lift_stage_next l j hl M hj) ⟨g₂, hgl, hg₂⟩
  let f (n : ℕ) := (lifts n).val
  obtain ⟨g, hge, hone⟩ := completion_from_successive M f (fun {n} => hnext n)
  refine ⟨g, ?_, RingHom.ext fun x => ?_⟩
  swap
  · have hzero : f 0 = g₂ := congrArg Subtype.val hbase
    exact (hge 0 x).trans (RingHom.congr_fun hzero x)
  rw [Ideal.map_le_iff_le_comap, ← AdicCompletion.ker_evalOneₐ_eq_map M hM]
  intro x hx
  change AdicCompletion.evalOneₐ M (g x) = 0
  have he : AdicCompletion.evalₐ M 1 (g x) = 0 := by
    rw [hone]
    exact RingHom.mem_ker.mp ((lifts 1).property.2 hx)
  rw [← AdicCompletion.factorₐ_evalₐ_one, he, map_zero]

end OMA.Mo55744

namespace OMA.Mo55744

open RingTheory.Sequence IsLocalRing

theorem weakRegular_iff_mul_mem {R : Type*} [CommRing R] (rs : List R) :
    IsWeaklyRegular R rs ↔ ∀ (i : ℕ) (hi : i < rs.length) (x : R),
      rs[i] * x ∈ Ideal.ofList (rs.take i) → x ∈ Ideal.ofList (rs.take i) := by
  rw [isWeaklyRegular_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [Ideal.smul_eq_mul, Ideal.mul_top]
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro h x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply h
    change (Ideal.Quotient.mk _) (rs[i] * x) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  · intro h x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (Ideal.Quotient.mk _) (rs[i] * y) = 0 at hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h y (Ideal.Quotient.eq_zero_iff_mem.mp hx))

theorem polynomial_variables_regular {D : Type*} {σ : Type*} [CommRing D]
    (xs : List σ) (hxs : xs.Nodup) :
    IsWeaklyRegular (MvPolynomial σ D) (xs.map (MvPolynomial.X : σ → MvPolynomial σ D)) := by
  classical
  rw [weakRegular_iff_mul_mem]
  intro n hn p hp
  have hn' : n < xs.length := by simpa using hn
  let i := xs[n]
  let pre := xs.take n
  let J : Ideal (MvPolynomial σ D) := Ideal.ofList (pre.map MvPolynomial.X)
  have hi : i ∉ pre := by
    intro h
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
    have hj' : j < n := by
      have q : pre.length = min n xs.length := List.length_take
      omega
    have hji : xs[j] = xs[n] := by simpa [pre, i] using he
    have he' : (⟨j, by omega⟩ : Fin xs.length) = ⟨n, hn'⟩ :=
      hxs.injective_get (by simpa using hji)
    exact (Nat.ne_of_lt hj') (congrArg Fin.val he')
  let t : MvPolynomial σ D →+* MvPolynomial σ D :=
    (MvPolynomial.aeval (fun j => if j ∈ pre then 0 else MvPolynomial.X j)).toRingHom
  have ht (j : σ) : t (MvPolynomial.X j) = if j ∈ pre then 0 else MvPolynomial.X j :=
    MvPolynomial.aeval_X _ _
  let q := Ideal.Quotient.mk J
  have hq : q.comp t = q := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change q (MvPolynomial.aeval _ (MvPolynomial.C a)) = _
      rw [MvPolynomial.aeval_C]
      rfl
    · intro j
      change q (t (MvPolynomial.X j)) = q (MvPolynomial.X j)
      rw [ht]
      split
      · rw [map_zero, eq_comm]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (List.mem_map_of_mem ‹j ∈ pre›))
      · rfl
  have hkill : J ≤ RingHom.ker t := by
    apply Ideal.span_le.mpr
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact RingHom.mem_ker.mpr (by rw [ht, if_pos hj])
  rw [← List.map_take] at hp ⊢
  change p ∈ J
  have hp' : MvPolynomial.X i * p ∈ J := by simpa [J, pre, i] using hp
  have hz := RingHom.mem_ker.mp (hkill hp')
  rw [map_mul, ht, if_neg hi] at hz
  have htzero : t p = 0 := MvPolynomial.isRegular_X.left
    (show MvPolynomial.X i * t p = MvPolynomial.X i * 0 by simpa only [mul_zero] using hz)
  have he : q (t p) = q p := RingHom.congr_fun hq p
  rw [htzero, map_zero] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm

theorem weakRegular_descends {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] (rs : List R)
    (h : IsWeaklyRegular S (rs.map (algebraMap R S))) : IsWeaklyRegular R rs := by
  rw [weakRegular_iff_mul_mem] at h ⊢
  intro i hi x hx
  have hi' : i < (rs.map (algebraMap R S)).length := by simpa
  have hf := Ideal.mem_map_of_mem (algebraMap R S) hx
  rw [Ideal.map_ofList, map_mul, List.map_take] at hf
  have he := h i hi' (algebraMap R S x) (by simpa using hf)
  rw [← List.map_take, ← Ideal.map_ofList] at he
  have he' : x ∈ (Ideal.map (algebraMap R S) (Ideal.ofList (rs.take i))).comap (algebraMap R S) := he
  rwa [Ideal.comap_map_eq_self_of_faithfullyFlat] at he'

end OMA.Mo55744

namespace OMA.Mo55744

open IsLocalRing RingTheory.Sequence

universe v w z

noncomputable def coordinateIdeal (D : Type v) [CommRing D] [IsLocalRing D] (σ : Type*) :
    Ideal (MvPolynomial σ D) :=
  (maximalIdeal D).map MvPolynomial.C ⊔ MvPolynomial.idealOfVars σ D

set_option maxHeartbeats 1000000 in
theorem second_order_coordinates {D : Type v} {S : Type w} [CommRing D] [CommRing S]
    [IsLocalRing D] [IsLocalRing S] [IsNoetherianRing D] [IsNoetherianRing S]
    (l : D →+* S) [IsLocalHom l] (r : S →+* D) (hr : r.comp l = RingHom.id D) :
    ∃ (n : ℕ) (y : ULift.{max w z} (Fin n) → S),
      Ideal.span (Set.range y) = RingHom.ker r ∧
      ∃ g : S →+* MvPolynomial (ULift.{max w z} (Fin n)) D ⧸
          coordinateIdeal D (ULift.{max w z} (Fin n)) ^ 2,
        g.comp l = (Ideal.Quotient.mk _).comp MvPolynomial.C ∧
        maximalIdeal S ≤ RingHom.ker
          ((Ideal.Quotient.factorPow (coordinateIdeal D (ULift.{max w z} (Fin n)))
            (by decide : 1 ≤ 2)).comp g) ∧
        g.comp (MvPolynomial.eval₂Hom l y) = Ideal.Quotient.mk _ := by
  classical
  let J := RingHom.ker r
  let m := maximalIdeal S
  let hls (x : D) : r (l x) = x := RingHom.congr_fun hr x
  letI : IsLocalHom r := IsLocalHom.of_surjective r (fun x => ⟨l x, hls x⟩)
  have hm : m = (maximalIdeal D).comap r := (IsLocalRing.maximalIdeal_comap r).symm
  have hrm (a : S) (ha : a ∈ m) : r a ∈ maximalIdeal D := by
    change a ∈ (maximalIdeal D).comap r
    rwa [← hm]
  have hJ : J ≤ m := by
    rw [hm]
    exact Ideal.comap_mono bot_le
  let U : Submodule S J := m • ⊤
  let V := J ⧸ U
  let k := S ⧸ m
  letI : Field k := Ideal.Quotient.field m
  let VT : Module.IsTorsionBySet S V m := Module.isTorsionBySet_quotient_ideal_smul J m
  letI : IsScalarTower S k V := VT.isScalarTower
  letI : Module.Finite k V := Module.Finite.of_restrictScalars_finite S k V
  let n := Module.finrank k V
  let σ := ULift.{max w z} (Fin n)
  let basis : Module.Basis σ k V := (Module.finBasis k V).reindex Equiv.ulift.symm
  choose y hy using fun i => U.mkQ_surjective (basis i)
  let ys : σ → S := fun i => (y i : J).val
  have hgen : Ideal.span (Set.range ys) = J := by
    let N := Submodule.span S (Set.range y)
    have hb : N.map U.mkQ = ⊤ := by
      rw [Submodule.map_span, ← Set.range_comp]
      have hby : U.mkQ ∘ y = basis := funext hy
      rw [hby, ← Submodule.restrictScalars_span S k
        (Ideal.Quotient.mk_surjective (I := m)), basis.span_eq]
      rfl
    have hN : (⊤ : Submodule S J) ≤ N := by
      apply Submodule.le_of_map_mkQ_le_map_mkQ_of_le_jacobson_bot
        (I := m) (IsNoetherian.noetherian _) (maximalIdeal_le_jacobson ⊥)
      exact le_top.trans hb.ge
    have hmap := congrArg (Submodule.map J.subtype) (top_unique hN)
    rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, J.range_subtype] at hmap
  let P := MvPolynomial σ D
  let M := coordinateIdeal D σ
  let T := P ⧸ M ^ 2
  let q : P →+* T := Ideal.Quotient.mk (M ^ 2)
  let c : D →+* T := q.comp MvPolynomial.C
  let W : Ideal T := M.map q
  letI : Algebra S T := (c.comp r).toAlgebra
  have hW : W ^ 2 = ⊥ := by
    change (M.map q) ^ 2 = ⊥
    rw [← Ideal.map_pow]
    exact Ideal.map_quotient_self (M ^ 2)
  have mulW {a b : T} (ha : a ∈ W) (hb : b ∈ W) : a * b = 0 :=
    Ideal.mem_bot.mp (hW ▸ (by simpa only [pow_two] using Ideal.mul_mem_mul ha hb :
      a * b ∈ W ^ 2))
  have c_mem {a : D} (ha : a ∈ maximalIdeal D) : c a ∈ W :=
    Ideal.mem_map_of_mem q ((show (maximalIdeal D).map MvPolynomial.C ≤ M from le_sup_left)
      (Ideal.mem_map_of_mem MvPolynomial.C ha))
  let WT : Module.IsTorsionBySet S W m := by
    intro x a
    apply Subtype.ext
    change c (r (a : S)) * (x : T) = 0
    exact mulW (c_mem (hrm a a.property)) x.property
  letI : Module k W := WT.module
  letI : IsScalarTower S k W := WT.isScalarTower
  let vars (i : σ) : W := ⟨q (MvPolynomial.X i),
    Ideal.mem_map_of_mem q ((show MvPolynomial.idealOfVars σ D ≤ M from le_sup_right)
      (Ideal.subset_span ⟨i, rfl⟩))⟩
  let F : V →ₗ[k] W := basis.constr k vars
  let d (x : S) : J := ⟨x - l (r x), by
    change r (x - l (r x)) = 0
    rw [map_sub, hls, sub_self]⟩
  let δ (x : S) : V := U.mkQ (d x)
  have dl (a : D) : d (l a) = 0 := by
    apply Subtype.ext
    change l a - l (r (l a)) = 0
    rw [hls, sub_self]
  have dy (i : σ) : d (ys i) = y i := by
    apply Subtype.ext
    have hh : r (ys i) = 0 := RingHom.mem_ker.mp (y i).property
    change ys i - l (r (ys i)) = ys i
    rw [hh, map_zero, sub_zero]
  have dadd (x y : S) : δ (x + y) = δ x + δ y := by
    change U.mkQ (d (x + y)) = U.mkQ (d x) + U.mkQ (d y)
    rw [← map_add]
    apply congrArg U.mkQ
    apply Subtype.ext
    change x + y - l (r (x + y)) = x - l (r x) + (y - l (r y))
    rw [map_add, map_add]
    abel
  have dmul (x y : S) : δ (x * y) =
      l (r x) • δ y + l (r y) • δ x := by
    change U.mkQ (d (x * y)) = l (r x) • U.mkQ (d y) + l (r y) • U.mkQ (d x)
    rw [← map_smul, ← map_smul, ← map_add, ← sub_eq_zero, ← map_sub, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    have hh : d (x * y) - (l (r x) • d y + l (r y) • d x) = (d x).val • d y := by
      apply Subtype.ext
      change x * y - l (r (x * y)) - (l (r x) * (y - l (r y)) +
        l (r y) * (x - l (r x))) = (x - l (r x)) * (y - l (r y))
      rw [map_mul, map_mul]
      ring
    rw [hh]
    exact Submodule.smul_mem_smul (hJ (d x).property) Submodule.mem_top
  let F' := F.restrictScalars S
  let L (x : S) : T := (F' (δ x) : W).val
  have hLadd (x y : S) : L (x + y) = L x + L y := by
    change ((F' (δ (x + y)) : W) : T) = _
    rw [dadd, map_add]
    rfl
  have hLmul (x y : S) : L (x * y) = c (r x) * L y + c (r y) * L x := by
    change ((F' (δ (x * y)) : W) : T) = _
    rw [dmul, map_add, map_smul, map_smul]
    change c (r (l (r x))) * L y + c (r (l (r y))) * L x = _
    rw [hls, hls]
  have hLl (a : D) : L (l a) = 0 := by
    change ((F' (U.mkQ (d (l a))) : W) : T) = 0
    rw [dl, map_zero, map_zero]
    rfl
  let g : S →+* T :=
    { toFun := fun x => c (r x) + L x
      map_one' := by rw [map_one, map_one, ← map_one l, hLl, add_zero]
      map_zero' := by rw [map_zero, map_zero, ← map_zero l, hLl, add_zero]
      map_add' := fun x y => by rw [map_add, map_add, hLadd]; abel
      map_mul' := fun x y => by
        rw [map_mul, map_mul, hLmul]
        have hprod : L x * L y = 0 := mulW (F' (δ x)).property (F' (δ y)).property
        linear_combination -hprod }
  have hgl : g.comp l = c := by
    ext a
    change c (r (l a)) + L (l a) = c a
    rw [hls, hLl, add_zero]
  refine ⟨n, ys, hgen, g, hgl, ?_, ?_⟩
  · rw [← RingHom.comap_ker, Ideal.Quotient.factor_ker]
    intro x hx
    change c (r x) + L x ∈ (M ^ 1).map q
    have he : (M ^ 1).map q = W := by simp [W]
    rw [he]
    exact Ideal.add_mem W (c_mem (hrm x hx)) (F' (δ x)).property
  · apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
      exact RingHom.congr_fun hgl a
    · intro i
      change g (MvPolynomial.eval₂Hom l ys (MvPolynomial.X i)) = _
      rw [MvPolynomial.eval₂Hom_X']
      have hh : r (ys i) = 0 := RingHom.mem_ker.mp (y i).property
      change c (r (ys i)) + ((F (U.mkQ (d (ys i))) : W) : T) = q (MvPolynomial.X i)
      rw [hh, map_zero, zero_add, dy, hy, Module.Basis.constr_basis]


theorem split_local_presentation {D : Type v} {S : Type w} [CommRing D] [CommRing S]
    [IsLocalRing D] [IsLocalRing S] [IsNoetherianRing D] [IsNoetherianRing S]
    (l : D →+* S) [IsLocalHom l] (r : S →+* D) (hr : r.comp l = RingHom.id D)
    (hl : LocalLifting.{w, v, z} l) :
    ∃ (n : ℕ) (y : ULift.{max w z} (Fin n) → S),
      Ideal.span (Set.range y) = RingHom.ker r ∧
      ∃ e : AdicCompletion (coordinateIdeal D (ULift.{max w z} (Fin n)))
          (MvPolynomial (ULift.{max w z} (Fin n)) D) ≃+* AdicCompletion (maximalIdeal S) S,
        ∀ x, e (algebraMap _ _ x) = algebraMap _ _ (MvPolynomial.eval₂Hom l y x) := by
  obtain ⟨n, y, hy, g₂, hgl, hg₂, hgf⟩ := second_order_coordinates l r hr
  let σ := ULift.{max w z} (Fin n)
  let P := MvPolynomial σ D
  let M := coordinateIdeal D σ
  let J := maximalIdeal S
  let f : P →+* S := MvPolynomial.eval₂Hom l y
  have hls (x : D) : r (l x) = x := RingHom.congr_fun hr x
  have hrj : RingHom.ker r ≤ J := by
    letI : IsLocalHom r := IsLocalHom.of_surjective r (fun x => ⟨l x, hls x⟩)
    change RingHom.ker r ≤ maximalIdeal S
    rw [← IsLocalRing.maximalIdeal_comap r]
    exact Ideal.comap_mono bot_le
  have hJ : J = (maximalIdeal D).map l ⊔ RingHom.ker r := by
    apply le_antisymm
    · intro x hx
      have hxD : r x ∈ maximalIdeal D := by
        letI : IsLocalHom r := IsLocalHom.of_surjective r (fun x => ⟨l x, hls x⟩)
        change x ∈ maximalIdeal S at hx
        rwa [← IsLocalRing.maximalIdeal_comap r] at hx
      refine Submodule.mem_sup.mpr ⟨l (r x), Ideal.mem_map_of_mem l hxD, x - l (r x), ?_, ?_⟩
      · change r (x - l (r x)) = 0
        rw [map_sub, hls, sub_self]
      · abel
    · exact sup_le (IsLocalRing.map_maximalIdeal_le l) hrj
  have hf : M.map f = J := by
    change (coordinateIdeal D σ).map f = J
    rw [coordinateIdeal, Ideal.map_sup, Ideal.map_map, hJ]
    have hC : f.comp (MvPolynomial.C : D →+* P) = l :=
      RingHom.ext (MvPolynomial.eval₂Hom_C _ _)
    have hX : (MvPolynomial.idealOfVars σ D).map f = RingHom.ker r := by
      have hfx : f ∘ (MvPolynomial.X : σ → P) = y :=
        funext (MvPolynomial.eval₂Hom_X' l y)
      rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp, hfx, hy]
    rw [hC, hX]
  have hfmod : Function.Surjective ((Ideal.Quotient.mk J).comp f) := by
    intro x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨MvPolynomial.C (r s), Ideal.Quotient.eq.mpr ?_⟩
    change f (MvPolynomial.C (r s)) - s ∈ J
    rw [show f (MvPolynomial.C (r s)) = l (r s) from MvPolynomial.eval₂Hom_C l y (r s)]
    apply hrj
    change r (l (r s) - s) = 0
    rw [map_sub, hls, sub_self]
  have hM : M.FG := M.fg_of_isNoetherianRing
  obtain ⟨g, hg, he⟩ := lift_from_second_order l (MvPolynomial.C : D →+* P) hl M hM
    (show (maximalIdeal D).map MvPolynomial.C ≤ M from le_sup_left) g₂ hgl hg₂
  have hcomp (x : P) : g (f x) - algebraMap P (AdicCompletion M P) x ∈
      (M.map (algebraMap P (AdicCompletion M P))) ^ 2 := by
    rw [← eval_ker M hM, RingHom.mem_ker, map_sub, sub_eq_zero]
    change AdicCompletion.evalₐ M 2 (g (f x)) =
      AdicCompletion.evalₐ M 2 (algebraMap P (AdicCompletion M P) x)
    exact (RingHom.congr_fun he (f x)).trans (RingHom.congr_fun hgf x)
  exact ⟨n, y, hy, completion_comparison M J hM J.fg_of_isNoetherianRing f hf hfmod g hg hcomp⟩

theorem split_local_weak_regular {D : Type v} {S : Type w} [CommRing D] [CommRing S]
    [IsLocalRing D] [IsLocalRing S] [IsNoetherianRing D] [IsNoetherianRing S]
    (l : D →+* S) [IsLocalHom l] (r : S →+* D) (hr : r.comp l = RingHom.id D)
    (hl : LocalLifting.{w, v, z} l) :
    ∃ ys : List S, IsWeaklyRegular S ys ∧ Ideal.ofList ys = RingHom.ker r := by
  classical
  obtain ⟨n, y, hy, e, he⟩ := split_local_presentation l r hr hl
  let σ := ULift.{max w z} (Fin n)
  let P := MvPolynomial σ D
  let M := coordinateIdeal D σ
  let J := maximalIdeal S
  let is : List σ := List.ofFn ULift.up
  have hnodup : is.Nodup := by
    apply List.nodup_iff_injective_get.mpr
    intro i j h
    apply Fin.ext
    simpa [is] using congrArg ULift.down h
  let xs : List P := is.map MvPolynomial.X
  let ys : List S := is.map y
  have hreg : IsWeaklyRegular P xs := polynomial_variables_regular is hnodup
  have hhat : IsWeaklyRegular (AdicCompletion M P) (xs.map (algebraMap P (AdicCompletion M P))) :=
    hreg.of_flat
  have hmaps : (xs.map (algebraMap P (AdicCompletion M P))).map e =
      ys.map (algebraMap S (AdicCompletion J S)) := by
    simp only [xs, ys, List.map_map]
    apply congrArg (fun k => is.map k)
    funext i
    change e (algebraMap P (AdicCompletion M P) (MvPolynomial.X i)) = _
    exact (he (MvPolynomial.X i)).trans
      (congrArg (algebraMap S (AdicCompletion J S)) (MvPolynomial.eval₂Hom_X' l y i))
  have hhat' : IsWeaklyRegular (AdicCompletion J S)
      (ys.map (algebraMap S (AdicCompletion J S))) := by
    rw [← hmaps]
    apply (e.toAddEquiv.isWeaklyRegular_congr _).mp hhat
    apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr (fun a _ b => map_mul e a b)
  have : Module.FaithfullyFlat S (AdicCompletion J S) :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  refine ⟨ys, weakRegular_descends ys hhat', ?_⟩
  rw [← hy]
  change Ideal.span {x | x ∈ ys} = Ideal.span (Set.range y)
  congr 1
  ext x
  change x ∈ is.map y ↔ x ∈ Set.range y
  rw [List.mem_map]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i, (List.mem_ofFn' ULift.up i).mpr ?_, rfl⟩
    exact ⟨i.down, by cases i; rfl⟩

end OMA.Mo55744

namespace OMA.Mo55744

open IsLocalRing

universe u v

theorem localized_kernel {R : Type u} {D : Type v} [CommRing R] [CommRing D]
    (μ : R →+* D) (hs : Function.Surjective μ)
    (q : Ideal R) [q.IsPrime] (m : Ideal D) [m.IsPrime] (h : q = m.comap μ) :
    RingHom.ker (Localization.localRingHom q m μ h) =
      (RingHom.ker μ).map (algebraMap R (Localization.AtPrime q)) := by
  apply le_antisymm
  · intro z hz
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
    have hz' := RingHom.mem_ker.mp hz
    rw [Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz'
    obtain ⟨c, hc⟩ := hz'
    obtain ⟨d, hd⟩ := hs (c : D)
    have hdq : d ∈ q.primeCompl := by
      change d ∉ q
      rw [h]
      change μ d ∉ m
      rw [hd]
      exact c.property
    exact (IsLocalization.mk'_mem_map_algebraMap_iff q.primeCompl
      (Localization.AtPrime q) (RingHom.ker μ) x s).mpr
      ⟨d, hdq, RingHom.mem_ker.mpr (by rw [map_mul, hd, hc])⟩
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change Localization.localRingHom q m μ h (algebraMap _ _ x) = 0
    rw [Localization.localRingHom_to_map, RingHom.mem_ker.mp hx, map_zero]

theorem diagonal {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (a : Ideal A) (b : Ideal B) [IsNoetherianRing A] [IsNoetherianRing B]
    [IsAdicComplete a A] [IsAdicComplete b B]
    (ha : ∃ n : ℕ, (a ^ n).map (algebraMap A B) ≤ b)
    (hs : AdicFormallySmooth a b) (hft : Algebra.FiniteType A (B ⧸ b)) :
    LocallyRegular (RingHom.ker (completedMul A b)) := by
  let R := E (A := A) b
  let μ : R →+* B := completedMul A b
  let j : B →+* R := leftE (A := A) b
  have hj : μ.comp j = RingHom.id B := completedMul_left b
  have hμ : Function.Surjective μ := fun x => ⟨j x, RingHom.congr_fun hj x⟩
  letI : IsNoetherianRing R := tensor_noetherian b hft
  let H := envelopingIdeal A b
  have hb := b.fg_of_isNoetherianRing
  letI : IsAdicComplete (EIdeal (A := A) b) R :=
    (IsAdicComplete.map_algebraMap_iff H R).mpr
      (AdicCompletion.isAdicComplete (envelope_fg b hb))
  apply regular_of_maximal
  intro q hq hJ
  let m := q.map μ
  letI : m.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hμ hJ
  have hqμ : q = m.comap μ := by
    rw [Ideal.comap_map_of_surjective μ hμ, ← RingHom.ker_eq_comap_bot, sup_of_le_left hJ]
  have hqj : q.comap j = m := by
    rw [hqμ, Ideal.comap_comap, hj, Ideal.comap_id]
  have hH : EIdeal (A := A) b ≤ q :=
    (IsAdicComplete.le_jacobson_bot _).trans (sInf_le ⟨bot_le, hq⟩)
  have hbm : b ≤ m :=
    (IsAdicComplete.le_jacobson_bot b).trans (sInf_le ⟨bot_le, ‹m.IsMaximal›⟩)
  let l := Localization.localRingHom m q j hqj.symm
  let r := Localization.localRingHom q m μ hqμ
  letI : IsLocalHom l := Localization.isLocalHom_localRingHom m q j hqj.symm
  have hr : r.comp l = RingHom.id (Localization.AtPrime m) := by
    apply IsLocalization.ringHom_ext m.primeCompl
    ext x
    change Localization.localRingHom q m μ hqμ
      (Localization.localRingHom m q j hqj.symm (algebraMap _ _ x)) = algebraMap _ _ x
    rw [Localization.localRingHom_to_map, Localization.localRingHom_to_map]
    exact congrArg (algebraMap B (Localization.AtPrime m)) (RingHom.congr_fun hj x)
  have hl : LocalLifting.{v, v, u} l := localized_lifting a b hb ha hs q m hqj hH hbm
  obtain ⟨ys, hys, hy⟩ := split_local_weak_regular l r hr hl
  exact ⟨ys, hys, hy.trans (localized_kernel μ hμ q m hqμ)⟩

end OMA.Mo55744

theorem OMA.solution : type_of% @OMA.S_mo_55744.main := by
  intro A B _ _ _ a b _ _ _ _ ha hs hft
  exact OMA.Mo55744.diagonal a b ha hs hft
