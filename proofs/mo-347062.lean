import OMAStatements.S_mo_347062

/- Crux. Let A be the path algebra over ZMod 2 on the arrows
   a : 0 → 1, b : 1 → 2, c : 2 → 3, d : 3 → 2, modulo abc and cdc,
   with multiplication in path order, and let J be its Jacobson radical.
   For every right A-linear g : Hom_A(J,A) → A there exists a unique
   x : J such that for every left A-linear f : J → A, g f = f x. -/

namespace OMA.Mo347062

open CategoryTheory
open scoped BigOperators

universe u v

private abbrev F := ZMod 2
private abbrev Path := Fin 14
private structure A : Type u where
  coords : Path → F

private def coordEquiv : A ≃ (Path → F) where
  toFun := A.coords
  invFun := A.mk
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private instance : AddCommGroup A.{u} := coordEquiv.addCommGroup
private instance : Module F A.{u} := coordEquiv.module F
private instance : Finite A.{u} := Finite.of_equiv _ coordEquiv.symm

private def ofFun (f : Path → F) : A.{u} := A.mk f

@[simp] private theorem ofFun_apply (f : Path → F) (i : Path) : (ofFun f).coords i = f i := rfl

private theorem Aext {x y : A.{u}} (h : ∀ i : Path, x.coords i = y.coords i) : x = y :=
  coordEquiv.injective (funext h)

-- The coordinates, in order, are the four vertices and a,b,c,d,ab,bc,cd,dc,bcd,dcd.
private def mulA (x y : A.{u}) : A.{u} := ofFun fun k =>
  match k.val with
  | 0 => x.coords 0 * y.coords 0
  | 1 => x.coords 1 * y.coords 1
  | 2 => x.coords 2 * y.coords 2
  | 3 => x.coords 3 * y.coords 3
  | 4 => x.coords 0 * y.coords 4 + x.coords 4 * y.coords 1
  | 5 => x.coords 1 * y.coords 5 + x.coords 5 * y.coords 2
  | 6 => x.coords 2 * y.coords 6 + x.coords 6 * y.coords 3
  | 7 => x.coords 3 * y.coords 7 + x.coords 7 * y.coords 2
  | 8 => x.coords 0 * y.coords 8 + x.coords 4 * y.coords 5 + x.coords 8 * y.coords 2
  | 9 => x.coords 1 * y.coords 9 + x.coords 5 * y.coords 6 + x.coords 9 * y.coords 3
  | 10 => x.coords 2 * y.coords 10 + x.coords 6 * y.coords 7 + x.coords 10 * y.coords 2
  | 11 => x.coords 3 * y.coords 11 + x.coords 7 * y.coords 6 + x.coords 11 * y.coords 3
  | 12 => x.coords 1 * y.coords 12 + x.coords 5 * y.coords 10 + x.coords 9 * y.coords 7 + x.coords 12 * y.coords 2
  | 13 => x.coords 3 * y.coords 13 + x.coords 7 * y.coords 10 + x.coords 11 * y.coords 7 + x.coords 13 * y.coords 2
  | _ => 0

private theorem pathCases {Q : Path → Prop}
    (h0 : Q 0) (h1 : Q 1) (h2 : Q 2) (h3 : Q 3) (h4 : Q 4)
    (h5 : Q 5) (h6 : Q 6) (h7 : Q 7) (h8 : Q 8) (h9 : Q 9)
    (h10 : Q 10) (h11 : Q 11) (h12 : Q 12) (h13 : Q 13) :
    ∀ k, Q k := by
  intro k
  fin_cases k <;> assumption

@[simp] private theorem mulAt0 (x y : A.{u}) :
    (mulA x y).coords 0 = x.coords 0 * y.coords 0 := rfl

@[simp] private theorem mulAt1 (x y : A.{u}) :
    (mulA x y).coords 1 = x.coords 1 * y.coords 1 := rfl

@[simp] private theorem mulAt2 (x y : A.{u}) :
    (mulA x y).coords 2 = x.coords 2 * y.coords 2 := rfl

@[simp] private theorem mulAt3 (x y : A.{u}) :
    (mulA x y).coords 3 = x.coords 3 * y.coords 3 := rfl

@[simp] private theorem mulAt4 (x y : A.{u}) :
    (mulA x y).coords 4 = x.coords 0 * y.coords 4 + x.coords 4 * y.coords 1 := rfl

@[simp] private theorem mulAt5 (x y : A.{u}) :
    (mulA x y).coords 5 = x.coords 1 * y.coords 5 + x.coords 5 * y.coords 2 := rfl

@[simp] private theorem mulAt6 (x y : A.{u}) :
    (mulA x y).coords 6 = x.coords 2 * y.coords 6 + x.coords 6 * y.coords 3 := rfl

@[simp] private theorem mulAt7 (x y : A.{u}) :
    (mulA x y).coords 7 = x.coords 3 * y.coords 7 + x.coords 7 * y.coords 2 := rfl

@[simp] private theorem mulAt8 (x y : A.{u}) :
    (mulA x y).coords 8 = x.coords 0 * y.coords 8 + x.coords 4 * y.coords 5 + x.coords 8 * y.coords 2 := rfl

@[simp] private theorem mulAt9 (x y : A.{u}) :
    (mulA x y).coords 9 = x.coords 1 * y.coords 9 + x.coords 5 * y.coords 6 + x.coords 9 * y.coords 3 := rfl

@[simp] private theorem mulAt10 (x y : A.{u}) :
    (mulA x y).coords 10 = x.coords 2 * y.coords 10 + x.coords 6 * y.coords 7 + x.coords 10 * y.coords 2 := rfl

@[simp] private theorem mulAt11 (x y : A.{u}) :
    (mulA x y).coords 11 = x.coords 3 * y.coords 11 + x.coords 7 * y.coords 6 + x.coords 11 * y.coords 3 := rfl

@[simp] private theorem mulAt12 (x y : A.{u}) :
    (mulA x y).coords 12 = x.coords 1 * y.coords 12 + x.coords 5 * y.coords 10 + x.coords 9 * y.coords 7 + x.coords 12 * y.coords 2 := rfl

@[simp] private theorem mulAt13 (x y : A.{u}) :
    (mulA x y).coords 13 = x.coords 3 * y.coords 13 + x.coords 7 * y.coords 10 + x.coords 11 * y.coords 7 + x.coords 13 * y.coords 2 := rfl

private def oneA : A.{u} := ofFun fun k => if k.val < 4 then 1 else 0

@[simp] private theorem add_apply (x y : A.{u}) (k : Path) :
    (x + y).coords k = x.coords k + y.coords k := rfl

@[simp] private theorem zero_apply (k : Path) : (0 : A.{u}).coords k = 0 := rfl

@[simp] private theorem smul_apply (r : F) (x : A.{u}) (k : Path) :
    (r • x).coords k = r * x.coords k := rfl

set_option maxHeartbeats 2000000 in
private instance : Ring A.{u} :=
  { (inferInstance : AddCommGroup A.{u}) with
    mul := mulA
    one := oneA
    mul_assoc := fun x y z => by
      change mulA (mulA x y) z = mulA x (mulA y z)
      apply Aext
      apply pathCases <;> simp <;> ring1
    one_mul := fun x => by
      change mulA oneA x = x
      apply Aext
      apply pathCases <;> simp [oneA]
    mul_one := fun x => by
      change mulA x oneA = x
      apply Aext
      apply pathCases <;> simp [oneA]
    left_distrib := fun x y z => by
      change mulA x (y + z) = mulA x y + mulA x z
      apply Aext
      apply pathCases <;> simp [add_apply] <;> ring1
    right_distrib := fun x y z => by
      change mulA (x + y) z = mulA x z + mulA y z
      apply Aext
      apply pathCases <;> simp [add_apply] <;> ring1
    zero_mul := fun x => by
      change mulA 0 x = 0
      apply Aext
      apply pathCases <;> simp [zero_apply]
    mul_zero := fun x => by
      change mulA x 0 = 0
      apply Aext
      apply pathCases <;> simp [zero_apply] }

@[simp] private theorem productAt0 (x y : A.{u}) :
    (x * y).coords 0 = x.coords 0 * y.coords 0 := rfl

@[simp] private theorem productAt1 (x y : A.{u}) :
    (x * y).coords 1 = x.coords 1 * y.coords 1 := rfl

@[simp] private theorem productAt2 (x y : A.{u}) :
    (x * y).coords 2 = x.coords 2 * y.coords 2 := rfl

@[simp] private theorem productAt3 (x y : A.{u}) :
    (x * y).coords 3 = x.coords 3 * y.coords 3 := rfl

@[simp] private theorem productAt4 (x y : A.{u}) :
    (x * y).coords 4 = x.coords 0 * y.coords 4 + x.coords 4 * y.coords 1 := rfl

@[simp] private theorem productAt5 (x y : A.{u}) :
    (x * y).coords 5 = x.coords 1 * y.coords 5 + x.coords 5 * y.coords 2 := rfl

@[simp] private theorem productAt6 (x y : A.{u}) :
    (x * y).coords 6 = x.coords 2 * y.coords 6 + x.coords 6 * y.coords 3 := rfl

@[simp] private theorem productAt7 (x y : A.{u}) :
    (x * y).coords 7 = x.coords 3 * y.coords 7 + x.coords 7 * y.coords 2 := rfl

@[simp] private theorem productAt8 (x y : A.{u}) :
    (x * y).coords 8 = x.coords 0 * y.coords 8 + x.coords 4 * y.coords 5 + x.coords 8 * y.coords 2 := rfl

@[simp] private theorem productAt9 (x y : A.{u}) :
    (x * y).coords 9 = x.coords 1 * y.coords 9 + x.coords 5 * y.coords 6 + x.coords 9 * y.coords 3 := rfl

@[simp] private theorem productAt10 (x y : A.{u}) :
    (x * y).coords 10 = x.coords 2 * y.coords 10 + x.coords 6 * y.coords 7 + x.coords 10 * y.coords 2 := rfl

@[simp] private theorem productAt11 (x y : A.{u}) :
    (x * y).coords 11 = x.coords 3 * y.coords 11 + x.coords 7 * y.coords 6 + x.coords 11 * y.coords 3 := rfl

@[simp] private theorem productAt12 (x y : A.{u}) :
    (x * y).coords 12 = x.coords 1 * y.coords 12 + x.coords 5 * y.coords 10 + x.coords 9 * y.coords 7 + x.coords 12 * y.coords 2 := rfl

@[simp] private theorem productAt13 (x y : A.{u}) :
    (x * y).coords 13 = x.coords 3 * y.coords 13 + x.coords 7 * y.coords 10 + x.coords 11 * y.coords 7 + x.coords 13 * y.coords 2 := rfl

set_option maxHeartbeats 1000000 in
private instance : Algebra F A.{u} :=
  Algebra.ofModule (fun r x y => by
    change mulA (r • x) y = r • mulA x y
    apply Aext
    apply pathCases <;> simp [smul_apply] <;> ring1)
  (fun r x y => by
    change mulA x (r • y) = r • mulA x y
    apply Aext
    apply pathCases <;> simp [smul_apply] <;> ring1)

private instance : Algebra (ULift.{v} F) A.{u} :=
  ((algebraMap F A.{u}).comp (ULift.ringEquiv : ULift.{v} F ≃+* F).toRingHom).toAlgebra' fun r x =>
    Algebra.commutes (R := F) r.down x

private def e (i : Path) : A.{u} := ofFun fun j => if i = j then 1 else 0

private theorem field_cases (r : F) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem one_add_one_F : (1 : F) + 1 = 0 := by decide

set_option maxHeartbeats 1000000 in
private theorem mem_rad (x : A.{u}) :
    x ∈ Ring.jacobson A.{u} ↔ x.coords 0 = 0 ∧ x.coords 1 = 0 ∧ x.coords 2 = 0 ∧ x.coords 3 = 0 := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := h 1
    have hz' : z * x + z - 1 = 0 := by simpa using hz
    have step (i : Path) (hm : ∀ y w : A.{u}, (y * w).coords i = y.coords i * w.coords i)
        (hi : (1 : A.{u}).coords i = 1) : x.coords i = 0 := by
      rcases field_cases (x.coords i) with h0 | h1
      · exact h0
      · have h' := congrArg (fun w : A.{u} => w.coords i) hz'
        change (z * x).coords i + z.coords i - (1 : A.{u}).coords i = 0 at h'
        rw [hm, hi, h1, mul_one] at h'
        have hh : z.coords i + z.coords i = 0 := by
          rcases field_cases (z.coords i) with h0 | h1
          · simp [h0]
          · simp [h1, one_add_one_F]
        have hfalse : False := by simp [hh] at h'
        exact hfalse.elim
    exact ⟨step 0 (fun _ _ => rfl) rfl, step 1 (fun _ _ => rfl) rfl,
      step 2 (fun _ _ => rfl) rfl, step 3 (fun _ _ => rfl) rfl⟩
  · rintro ⟨h0, h1, h2, h3⟩ y
    have hn : IsNilpotent (y * x) := by
      use 4
      rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_two, pow_two]
      have hz0 : (y * x).coords 0 = 0 := by simp [h0]
      have hz1 : (y * x).coords 1 = 0 := by simp [h1]
      have hz2 : (y * x).coords 2 = 0 := by simp [h2]
      have hz3 : (y * x).coords 3 = 0 := by simp [h3]
      generalize y * x = w at hz0 hz1 hz2 hz3 ⊢
      apply Aext
      apply pathCases <;> simp [zero_apply, hz0, hz1, hz2, hz3]
    obtain ⟨a, ha⟩ := hn.isUnit_add_one
    refine ⟨↑a⁻¹, ?_⟩
    rw [mul_assoc, ← mul_add_one, ← ha, Units.inv_mul, sub_self]
    exact Ideal.zero_mem _

private abbrev J := Ring.jacobson A.{u}
private abbrev D := (J.{u} →ₗ[A.{u}] A.{u})

private theorem Jext {x y : J.{u}} (h : ∀ i : Path, (x : A.{u}).coords i = (y : A.{u}).coords i) : x = y :=
  Subtype.ext (Aext h)

private def p (i : Path) : J.{u} := ⟨if 4 ≤ i.val then e.{u} i else 0, by
  apply (mem_rad _).2
  by_cases hi : 4 ≤ i.val
  · rw [if_pos hi]
    have hn (j : Path) (hj : j.val < 4) : i ≠ j := by
      intro he
      subst j
      omega
    exact ⟨if_neg (hn 0 (by decide)), if_neg (hn 1 (by decide)),
      if_neg (hn 2 (by decide)), if_neg (hn 3 (by decide))⟩
  · rw [if_neg hi]
    exact ⟨rfl, rfl, rfl, rfl⟩⟩

@[simp] private theorem jsmul (w : A.{u}) (x : J.{u}) :
    ((w • x : J.{u}) : A.{u}) = w * (x : A.{u}) := rfl

private theorem sum_coords (f : Path → A.{u}) (k : Path) :
    (∑ i, f i).coords k = ∑ i, (f i).coords k := by
  let ev : A.{u} →+ F := { toFun := fun t => t.coords k, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i, f i) = ∑ i, ev (f i)
  exact map_sum ev f Finset.univ

private theorem rad_expand (x : J.{u}) :
    x = ∑ i : Path, algebraMap F A.{u} ((x : A.{u}).coords i) • p.{u} i := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, jsmul, ← Algebra.smul_def]
  apply Aext
  intro k
  rw [sum_coords, Finset.sum_eq_single k]
  · by_cases hk : 4 ≤ k.val
    · simp [p, hk, e, smul_apply]
    · have h := (mem_rad (x : A.{u})).1 x.property
      have hxi : (x : A.{u}).coords k = 0 := by
        fin_cases k <;> simp_all
      simp [hxi, smul_apply]
  · intro i _ hik
    by_cases hi : 4 ≤ i.val <;> simp [p, hi, e, hik, smul_apply, zero_apply]
  · simp

set_option maxHeartbeats 1200000 in
private theorem arrow_ext {f g : D.{u}} (ha : f (p.{u} 4) = g (p.{u} 4))
    (hb : f (p.{u} 5) = g (p.{u} 5)) (hc : f (p.{u} 6) = g (p.{u} 6)) (hd : f (p.{u} 7) = g (p.{u} 7)) :
    f = g := by
  have h8 : (p.{u} 8 : J.{u}) = e.{u} 4 • p.{u} 5 := by
    apply Jext; apply pathCases <;> simp [p, e]
  have h9 : (p.{u} 9 : J.{u}) = e.{u} 5 • p.{u} 6 := by
    apply Jext; apply pathCases <;> simp [p, e]
  have h10 : (p.{u} 10 : J.{u}) = e.{u} 6 • p.{u} 7 := by
    apply Jext; apply pathCases <;> simp [p, e]
  have h11 : (p.{u} 11 : J.{u}) = e.{u} 7 • p.{u} 6 := by
    apply Jext; apply pathCases <;> simp [p, e]
  have h12 : (p.{u} 12 : J.{u}) = e.{u} 9 • p.{u} 7 := by
    apply Jext; apply pathCases <;> simp [p, e]
  have h13 : (p.{u} 13 : J.{u}) = e.{u} 11 • p.{u} 7 := by
    apply Jext; apply pathCases <;> simp [p, e]
  have hz (i : Path) (hi : i.val < 4) : (p.{u} i : J.{u}) = 0 := by
    apply Subtype.ext
    exact if_neg (by omega)
  have he : ∀ i : Path, f (p.{u} i) = g (p.{u} i) := by
    apply pathCases
    · rw [hz 0 (by decide), map_zero, map_zero]
    · rw [hz 1 (by decide), map_zero, map_zero]
    · rw [hz 2 (by decide), map_zero, map_zero]
    · rw [hz 3 (by decide), map_zero, map_zero]
    · exact ha
    · exact hb
    · exact hc
    · exact hd
    · rw [h8, map_smul, map_smul, hb]
    · rw [h9, map_smul, map_smul, hc]
    · rw [h10, map_smul, map_smul, hd]
    · rw [h11, map_smul, map_smul, hc]
    · rw [h12, map_smul, map_smul, hd]
    · rw [h13, map_smul, map_smul, hd]
  apply LinearMap.ext
  intro x
  conv_lhs => rw [rad_expand x]
  conv_rhs => rw [rad_expand x]
  simp only [map_sum, map_smul, he]

set_option maxHeartbeats 600000 in
private def fa : D.{u} where
  toFun x := ofFun fun k => match k.val with
    | 0 => (x : A.{u}).coords 4
    | _ => 0
  map_add' x y := by
    apply Aext
    apply pathCases <;> simp [add_apply]
  map_smul' w x := by
    obtain ⟨h0, h1, h2, h3⟩ := (mem_rad (x : A.{u})).1 x.property
    apply Aext
    apply pathCases <;> simp [h0, h1, h2, h3]

set_option maxHeartbeats 600000 in
private def fb : D.{u} where
  toFun x := ofFun fun k => match k.val with
    | 1 => (x : A.{u}).coords 5
    | 4 => (x : A.{u}).coords 8
    | _ => 0
  map_add' x y := by
    apply Aext
    apply pathCases <;> simp [add_apply]
  map_smul' w x := by
    obtain ⟨h0, h1, h2, h3⟩ := (mem_rad (x : A.{u})).1 x.property
    apply Aext
    apply pathCases <;> simp [h0, h1, h2, h3]

set_option maxHeartbeats 600000 in
private def fc : D.{u} where
  toFun x := ofFun fun k => match k.val with
    | 6 => (x : A.{u}).coords 6
    | 9 => (x : A.{u}).coords 9
    | 11 => (x : A.{u}).coords 11
    | _ => 0
  map_add' x y := by
    apply Aext
    apply pathCases <;> simp [add_apply]
  map_smul' w x := by
    obtain ⟨h0, h1, h2, h3⟩ := (mem_rad (x : A.{u})).1 x.property
    apply Aext
    apply pathCases <;> simp [h0, h1, h2, h3]

set_option maxHeartbeats 600000 in
private def fd : D.{u} where
  toFun x := ofFun fun k => match k.val with
    | 3 => (x : A.{u}).coords 7
    | 6 => (x : A.{u}).coords 10
    | 9 => (x : A.{u}).coords 12
    | 11 => (x : A.{u}).coords 13
    | _ => 0
  map_add' x y := by
    apply Aext
    apply pathCases <;> simp [add_apply]
  map_smul' w x := by
    obtain ⟨h0, h1, h2, h3⟩ := (mem_rad (x : A.{u})).1 x.property
    apply Aext
    apply pathCases <;> simp [h0, h1, h2, h3]

private theorem left_fix (f : D.{u}) (i j : Path) (h : e.{u} i • p.{u} j = p.{u} j) :
    e.{u} i * f (p.{u} j) = f (p.{u} j) :=
  ((f.map_smul (e.{u} i) (p.{u} j)).symm.trans (congrArg f h))

-- A functional is determined on the four arrows. Their left supports and
-- the relation abc = 0 determine the possible values there.
set_option maxHeartbeats 1800000 in
private theorem dual_gen (f : D.{u}) :
    ∃ a b c d : A.{u}, f = MulOpposite.op a • fa + MulOpposite.op b • fb +
      MulOpposite.op c • fc + MulOpposite.op d • fd := by
  have ha : e.{u} 0 * f (p.{u} 4) = f (p.{u} 4) := left_fix f 0 4 <| by
    apply Jext; apply pathCases <;> simp [p, e]
  have hb : e.{u} 1 * f (p.{u} 5) = f (p.{u} 5) := left_fix f 1 5 <| by
    apply Jext; apply pathCases <;> simp [p, e]
  have hc : e.{u} 2 * f (p.{u} 6) = f (p.{u} 6) := left_fix f 2 6 <| by
    apply Jext; apply pathCases <;> simp [p, e]
  have hd : e.{u} 3 * f (p.{u} 7) = f (p.{u} 7) := left_fix f 3 7 <| by
    apply Jext; apply pathCases <;> simp [p, e]
  have hc0 : e.{u} 8 * f (p.{u} 6) = 0 := by
    change e.{u} 8 • f (p.{u} 6) = 0
    rw [← map_smul, show e.{u} 8 • p.{u} 6 = (0 : J.{u}) by
      apply Jext; apply pathCases <;> simp [p, e, zero_apply], map_zero]
  have hc2 : (f (p.{u} 6)).coords 2 = 0 :=
    by simpa [e, zero_apply] using congrArg (fun w : A.{u} => w.coords 8) hc0
  let c : A.{u} := ofFun fun k => match k.val with
    | 3 => (f (p.{u} 6)).coords 6
    | 7 => (f (p.{u} 6)).coords 10
    | _ => 0
  have hc' : e.{u} 6 * c = f (p.{u} 6) := by
    rw [← hc]
    apply Aext
    apply pathCases <;> simp [c, e, hc2]
  refine ⟨f (p.{u} 4), f (p.{u} 5), c, f (p.{u} 7), arrow_ext ?_ ?_ ?_ ?_⟩
  all_goals
    simp only [LinearMap.add_apply, LinearMap.smul_apply, op_smul_eq_mul]
    first
    | change f (p.{u} 4) = e.{u} 0 * f (p.{u} 4) + 0 * f (p.{u} 5) + 0 * c + 0 * f (p.{u} 7)
      simpa using ha.symm
    | change f (p.{u} 5) = 0 * f (p.{u} 4) + e.{u} 1 * f (p.{u} 5) + 0 * c + 0 * f (p.{u} 7)
      simpa using hb.symm
    | change f (p.{u} 6) = 0 * f (p.{u} 4) + 0 * f (p.{u} 5) + e.{u} 6 * c + 0 * f (p.{u} 7)
      simpa using hc'.symm
    | change f (p.{u} 7) = 0 * f (p.{u} 4) + 0 * f (p.{u} 5) + 0 * c + e.{u} 3 * f (p.{u} 7)
      simpa using hd.symm

private abbrev DD := D.{u} →ₗ[A.{u}ᵐᵒᵖ] A.{u}

private theorem dual_action (g : DD.{u}) (w : A.{u}) (f : D.{u}) :
    g (MulOpposite.op w • f) = g f * w := g.map_smul _ _

private theorem right_fix (g : DD.{u}) (w : A.{u}) (f : D.{u}) (h : MulOpposite.op w • f = f) :
    g f * w = g f := (dual_action g w f).symm.trans (congrArg g h)

set_option maxHeartbeats 2000000 in
private theorem radical_reflexive :
    Function.Bijective (OMA.S_mo_347062.evalDoubleDual A.{u} (Ring.jacobson A.{u})) := by
  constructor
  · intro x y h
    have ha : fa x = fa y := congrArg (fun g : DD.{u} => g fa) h
    have hb : fb x = fb y := congrArg (fun g : DD.{u} => g fb) h
    have hc : fc x = fc y := congrArg (fun g : DD.{u} => g fc) h
    have hd : fd x = fd y := congrArg (fun g : DD.{u} => g fd) h
    obtain ⟨hx0, hx1, hx2, hx3⟩ := (mem_rad (x : A.{u})).1 x.property
    obtain ⟨hy0, hy1, hy2, hy3⟩ := (mem_rad (y : A.{u})).1 y.property
    apply Jext
    apply pathCases
    · exact hx0.trans hy0.symm
    · exact hx1.trans hy1.symm
    · exact hx2.trans hy2.symm
    · exact hx3.trans hy3.symm
    · exact @congrArg A.{u} F (fa x) (fa y) (fun z => z.coords 0) ha
    · exact @congrArg A.{u} F (fb x) (fb y) (fun z => z.coords 1) hb
    · exact @congrArg A.{u} F (fc x) (fc y) (fun z => z.coords 6) hc
    · exact @congrArg A.{u} F (fd x) (fd y) (fun z => z.coords 3) hd
    · exact @congrArg A.{u} F (fb x) (fb y) (fun z => z.coords 4) hb
    · exact @congrArg A.{u} F (fc x) (fc y) (fun z => z.coords 9) hc
    · exact @congrArg A.{u} F (fd x) (fd y) (fun z => z.coords 6) hd
    · exact @congrArg A.{u} F (fc x) (fc y) (fun z => z.coords 11) hc
    · exact @congrArg A.{u} F (fd x) (fd y) (fun z => z.coords 9) hd
    · exact @congrArg A.{u} F (fd x) (fd y) (fun z => z.coords 11) hd
  · intro g
    have ha : g fa * e.{u} 0 = g fa := right_fix g (e.{u} 0) fa <| by
      apply LinearMap.ext; intro y; apply Aext
      apply pathCases <;> simp [fa, LinearMap.smul_apply, op_smul_eq_mul, e]
    have hb : g fb * e.{u} 1 = g fb := right_fix g (e.{u} 1) fb <| by
      apply LinearMap.ext; intro y; apply Aext
      apply pathCases <;> simp [fb, LinearMap.smul_apply, op_smul_eq_mul, e]
    have hc : g fc * e.{u} 3 = g fc := right_fix g (e.{u} 3) fc <| by
      apply LinearMap.ext; intro y; apply Aext
      apply pathCases <;> simp [fc, LinearMap.smul_apply, op_smul_eq_mul, e]
    have hd : g fd * e.{u} 3 = g fd := right_fix g (e.{u} 3) fd <| by
      apply LinearMap.ext; intro y; apply Aext
      apply pathCases <;> simp [fd, LinearMap.smul_apply, op_smul_eq_mul, e]
    have hc0 : g fc * e.{u} 11 = 0 := by
      rw [← dual_action, show MulOpposite.op (e.{u} 11) • fc = (0 : D.{u}) by
        apply LinearMap.ext; intro y; apply Aext
        apply pathCases <;> simp [fc, LinearMap.smul_apply, op_smul_eq_mul, e, zero_apply], map_zero]
    have hc3 : (g fc).coords 3 = 0 :=
      by simpa [e, zero_apply] using congrArg (fun w : A.{u} => w.coords 11) hc0
    let y : A.{u} := ofFun fun k => match k.val with
      | 4 => (g fa).coords 0
      | 5 => (g fb).coords 1
      | 6 => (g fc).coords 6
      | 7 => (g fd).coords 3
      | 8 => (g fb).coords 4
      | 9 => (g fc).coords 9
      | 10 => (g fd).coords 6
      | 11 => (g fc).coords 11
      | 12 => (g fd).coords 9
      | 13 => (g fd).coords 11
      | _ => 0
    let x : J.{u} := ⟨y, (mem_rad y).2 ⟨rfl, rfl, rfl, rfl⟩⟩
    have hxa : fa x = g fa := by
      rw [← ha]
      apply Aext; apply pathCases <;> simp [fa, x, y, e]
    have hxb : fb x = g fb := by
      rw [← hb]
      apply Aext; apply pathCases <;> simp [fb, x, y, e]
    have hxc : fc x = g fc := by
      rw [← hc]
      apply Aext; apply pathCases <;> simp [fc, x, y, e]
      exact hc3.symm
    have hxd : fd x = g fd := by
      rw [← hd]
      apply Aext; apply pathCases <;> simp [fd, x, y, e]
    refine ⟨x, LinearMap.ext fun f => ?_⟩
    change f x = g f
    obtain ⟨a, b, c, d, hf⟩ := dual_gen f
    rw [hf]
    simp only [map_add, LinearMap.add_apply, LinearMap.smul_apply, op_smul_eq_mul,
      dual_action, hxa, hxb, hxc, hxd]

private def rmul (w : A.{u}) : A.{u} →ₗ[A.{u}] A.{u} where
  toFun x := x * w
  map_add' x y := add_mul x y w
  map_smul' x y := mul_assoc x y w

private def P (i : Path) : Ideal A.{u} where
  carrier := {x | x * e.{u} i = x}
  zero_mem' := zero_mul _
  add_mem' := by
    intro x y hx hy
    change (x + y) * e.{u} i = x + y
    rw [add_mul, hx, hy]
  smul_mem' := by
    intro r x hx
    change (r * x) * e.{u} i = r * x
    rw [mul_assoc, hx]

private def proj (i : Path) (h : e.{u} i * e.{u} i = e.{u} i) : A.{u} →ₗ[A.{u}] P.{u} i :=
  (rmul (e.{u} i)).codRestrict (P.{u} i) (fun x => show (x * e.{u} i) * e.{u} i = x * e.{u} i by
    rw [mul_assoc, h])

private theorem projective_P (i : Path) (h : e.{u} i * e.{u} i = e.{u} i) :
    Projective (ModuleCat.of A.{u} (P.{u} i)) := by
  have hp : Module.Projective A.{u} (P.{u} i) := Module.Projective.of_split (P.{u} i).subtype (proj i h)
    (LinearMap.ext fun x => Subtype.ext x.property)
  exact (IsProjective.iff_projective (P.{u} i)).1 hp

private theorem mul_e0 (x : A.{u}) : x * e.{u} 0 = x.coords 0 • e.{u} 0 := by
  apply Aext; apply pathCases <;> simp [e, smul_apply]

private theorem mul_e1 (x : A.{u}) : x * e.{u} 1 = x.coords 1 • e.{u} 1 + x.coords 4 • e.{u} 4 := by
  apply Aext; apply pathCases <;> simp [e, smul_apply, add_apply]

private theorem mul_e4 (x : A.{u}) : x * e.{u} 4 = x.coords 0 • e.{u} 4 := by
  apply Aext; apply pathCases <;> simp [e, smul_apply]

private theorem mul_e9 (x : A.{u}) : x * e.{u} 9 = x.coords 1 • e.{u} 9 := by
  apply Aext; apply pathCases <;> simp [e, smul_apply]

private theorem e00 : e.{u} 0 * e.{u} 0 = e.{u} 0 := by
  rw [mul_e0, show (e.{u} 0).coords 0 = 1 from rfl, one_smul]

private theorem e11 : e.{u} 1 * e.{u} 1 = e.{u} 1 := by
  rw [mul_e1, show (e.{u} 1).coords 1 = 1 from rfl, show (e.{u} 1).coords 4 = 0 from rfl, one_smul, zero_smul, add_zero]

private theorem e33 : e.{u} 3 * e.{u} 3 = e.{u} 3 := by
  apply Aext; apply pathCases <;> simp [e]

private theorem e41 : e.{u} 4 * e.{u} 1 = e.{u} 4 := by
  rw [mul_e1, show (e.{u} 4).coords 1 = 0 from rfl, show (e.{u} 4).coords 4 = 1 from rfl, one_smul, zero_smul, zero_add]

private theorem e19 : e.{u} 1 * e.{u} 9 = e.{u} 9 := by
  rw [mul_e9, show (e.{u} 1).coords 1 = 1 from rfl, one_smul]

private theorem e93 : e.{u} 9 * e.{u} 3 = e.{u} 9 := by
  apply Aext; apply pathCases <;> simp [e]

private abbrev K := LinearMap.range (rmul (e.{u} 9 : A.{u}))

private def aMap : P.{u} 0 →ₗ[A.{u}] P.{u} 1 :=
  ((rmul (e.{u} 4)).comp (P.{u} 0).subtype).codRestrict (P.{u} 1)
    (fun x => show ((x : A.{u}) * e.{u} 4) * e.{u} 1 = (x : A.{u}) * e.{u} 4 by rw [mul_assoc, e41.{u}])

private def bMap : P.{u} 1 →ₗ[A.{u}] K.{u} :=
  ((rmul (e.{u} 9)).comp (P.{u} 1).subtype).codRestrict K.{u} (fun x => ⟨x, rfl⟩)

private theorem aMap_inj : Function.Injective aMap.{u} := by
  intro x y h
  have h0 := congrArg (fun z : P.{u} 1 => (z : A.{u}).coords 4) h
  change ((x : A.{u}) * e.{u} 4).coords 4 = ((y : A.{u}) * e.{u} 4).coords 4 at h0
  rw [mul_e4, mul_e4] at h0
  simp [e] at h0
  apply Subtype.ext
  calc
    (x : A.{u}) = (x : A.{u}) * e.{u} 0 := x.property.symm
    _ = (x : A.{u}).coords 0 • e.{u} 0 := mul_e0 _
    _ = (y : A.{u}).coords 0 • e.{u} 0 := by rw [h0]
    _ = (y : A.{u}) * e.{u} 0 := (mul_e0 _).symm
    _ = (y : A.{u}) := y.property

private theorem bMap_surj : Function.Surjective bMap.{u} := by
  intro y
  obtain ⟨w, hw⟩ := y.property
  refine ⟨proj 1 e11.{u} w, Subtype.ext ?_⟩
  change (w * e.{u} 1) * e.{u} 9 = (y : A.{u})
  rw [mul_assoc, e19.{u}]
  exact hw

private theorem ab_exact : Function.Exact aMap.{u} bMap.{u} := by
  intro x
  constructor
  · intro hx
    have hx1 := congrArg (fun z : K.{u} => (z : A.{u}).coords 9) hx
    change ((x : A.{u}) * e.{u} 9).coords 9 = (0 : A.{u}).coords 9 at hx1
    rw [mul_e9] at hx1
    simp [e] at hx1
    let y : P.{u} 0 := ⟨(x : A.{u}).coords 4 • e.{u} 0, by
      change ((x : A.{u}).coords 4 • e.{u} 0) * e.{u} 0 = (x : A.{u}).coords 4 • e.{u} 0
      rw [smul_mul_assoc, e00.{u}]⟩
    refine ⟨y, Subtype.ext ?_⟩
    change ((x : A.{u}).coords 4 • e.{u} 0) * e.{u} 4 = (x : A.{u})
    calc
      _ = (x : A.{u}).coords 4 • e.{u} 4 := by rw [smul_mul_assoc, mul_e4, show (e.{u} 0).coords 0 = 1 from rfl, one_smul]
      _ = (x : A.{u}) * e.{u} 1 := by simp [mul_e1, hx1]
      _ = (x : A.{u}) := x.property
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    change ((y : A.{u}) * e.{u} 4) * e.{u} 9 = 0
    rw [mul_assoc, mul_e9 (e.{u} 4), show (e.{u} 4).coords 1 = 0 from rfl, zero_smul, mul_zero]

-- A section of multiplication by bc would send bc to an element with
-- vertex-1 coefficient one. Left multiplication by a rules this out.
private theorem K_not_projective : ¬ Projective (ModuleCat.of A.{u} K.{u}) := by
  intro hp
  let : Projective (ModuleCat.of A.{u} K.{u}) := hp
  let : Module.Projective A.{u} K.{u} := (IsProjective.iff_projective K.{u}).2 hp
  obtain ⟨s, hs⟩ := Module.projective_lifting_property bMap.{u} (LinearMap.id : K.{u} →ₗ[A.{u}] K.{u}) bMap_surj
  let y : K.{u} := ⟨e.{u} 9, ⟨e.{u} 1, e19.{u}⟩⟩
  have h1 := congrArg (fun f : K.{u} →ₗ[A.{u}] K.{u} => (f y : A.{u}).coords 9) hs
  change (((s y : P.{u} 1) : A.{u}) * e.{u} 9).coords 9 = (e.{u} 9).coords 9 at h1
  rw [mul_e9] at h1
  simp [e] at h1
  have hy : e.{u} 4 • y = (0 : K.{u}) := by
    apply Subtype.ext
    change e.{u} 4 * e.{u} 9 = 0
    rw [mul_e9, show (e.{u} 4).coords 1 = 0 from rfl, zero_smul]
  have h := s.map_smul (e.{u} 4) y
  rw [hy, map_zero] at h
  have hh := congrArg (fun z : P.{u} 1 => (z : A.{u}).coords 4) h
  change (0 : A.{u}).coords 4 = (e.{u} 4 * (s y : A.{u})).coords 4 at hh
  have hz : (s y : A.{u}).coords 1 = 0 := by
    simpa [e, zero_apply] using hh.symm
  exact zero_ne_one (hz.symm.trans h1)

private def inc : K.{u} →ₗ[A.{u}] P.{u} 3 := Submodule.inclusion <| by
  intro x hx
  obtain ⟨w, rfl⟩ := hx
  change (w * e.{u} 9) * e.{u} 3 = w * e.{u} 9
  rw [mul_assoc, e93.{u}]

-- Splice the short exact sequences through the image K of multiplication by bc.
private theorem module_dim_two :
    ∃ (M : ModuleCat.{u} A.{u}), Module.Finite A.{u} M ∧
      projectiveDimension M < ⊤ ∧ ¬ projectiveDimension M ≤ 1 := by
  let S := ModuleCat.shortComplexOfCompEqZero (aMap.{u}) bMap.{u}
    (LinearMap.ext fun x => (ab_exact (aMap.{u} x)).2 ⟨x, rfl⟩)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S ab_exact aMap_inj bMap_surj
  let : Projective (ModuleCat.of A.{u} (P.{u} 0)) := projective_P 0 e00.{u}
  have hK : HasProjectiveDimensionLT (ModuleCat.of A.{u} K.{u}) 2 :=
    (hS.hasProjectiveDimensionLT_X₃_iff 0 (projective_P 1 e11.{u})).mpr inferInstance
  let N := LinearMap.range (inc.{u})
  let M := ModuleCat.of A.{u} (P.{u} 3 ⧸ N)
  let T := ModuleCat.shortComplexOfCompEqZero inc.{u} N.mkQ
    (LinearMap.ext fun x => by
      change N.mkQ (inc.{u} x) = 0
      exact (Submodule.Quotient.mk_eq_zero N).mpr ⟨x, rfl⟩)
  have hT : T.ShortExact := ModuleCat.shortComplex_shortExact T
    (fun x => Submodule.Quotient.mk_eq_zero N) (fun x y h => by
      apply Subtype.ext
      exact congrArg (fun z : P.{u} 3 => (z : A.{u})) h)
    N.mkQ_surjective
  have hM : HasProjectiveDimensionLT M 3 :=
    (hT.hasProjectiveDimensionLT_X₃_iff 1 (projective_P 3 e33.{u})).mpr hK
  have hmfinite : Module.Finite A.{u} M :=
    Module.Finite.of_surjective N.mkQ N.mkQ_surjective
  refine ⟨M, hmfinite, lt_top_iff_ne_top.mpr ((projectiveDimension_ne_top_iff M).mpr ⟨2, hM⟩), ?_⟩
  intro hc
  have hM' : HasProjectiveDimensionLT M 2 := (projectiveDimension_le_iff M 1).mp hc
  exact K_not_projective (projective_iff_hasProjectiveDimensionLT_one.mpr
    ((hT.hasProjectiveDimensionLT_X₃_iff 0 (projective_P 3 e33.{u})).mp hM'))

end OMA.Mo347062

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_347062.main) := by
  intro h
  obtain ⟨M, hf, hm, hn⟩ := OMA.Mo347062.module_dim_two
  let := hf
  exact hn (h (ULift OMA.Mo347062.F) OMA.Mo347062.A OMA.Mo347062.radical_reflexive M hm)
