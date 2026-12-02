import OMAStatements.S_oeis_a338123

-- Crux. For every n : ℕ with 0 < n, the transverse triples satisfy
-- ((concurrentTriples n true).card : ℤ) =
--   3 * mirrorFormula n + triangleFormula n + tripleCorrection n.


namespace A338123

-- Kernel-checked modular sine certificate for the 120-point grid.
def gridCode (a : ℕ) : ℕ :=
  #[0, 40292, 20149, 50371, 65488, 32768, 16432, 8312, 4348, 2558, 2047, 42850, 24497, 58683, 1339, 65536, 1339, 58683, 24497, 42850, 2047, 2558, 4348, 8312, 16432, 32768, 65488, 50371, 20149, 40292, 0, 40289, 60432, 30210, 15093, 47813, 64149, 72269, 76233, 78023, 78534, 37731, 56084, 21898, 79242, 15045, 79242, 21898, 56084, 37731, 78534, 78023, 76233, 72269, 64149, 47813, 15093, 30210, 60432, 40289][a]?.getD 0

def gridCross (i j : ℕ) : Prop :=
  (50 < i ∧ i < j+40 ∧ j < 70 ∧ 10 ≤ j) ∨
  (50 ≤ i ∧ 70 < j ∧ j+40 < i) ∨
  (i < 50 ∧ 70 < j ∧ j < i+80) ∨
  (i < 50 ∧ j < 10 ∧ j+40 < i)

instance (i j : ℕ) : Decidable (gridCross i j) := by
  unfold gridCross
  infer_instance

def gridTriangle (i j k : ℕ) : Bool :=
  (i%20 == j%20) && (i%20 == k%20) &&
  (i%60 != j%60) && (i%60 != k%60) && (j%60 != k%60)

def gridWeight (i j k : ℕ) : ℤ :=
  let a := j+k+120-i
  let b := k+i+120-j
  let c := i+j+120-k
  1 - (if a%60 = 0 then 1 else 0) - (if b%60 = 0 then 1 else 0) -
    (if c%60 = 0 then 1 else 0) - (if gridTriangle i j k then 1 else 0)

def gridComputed (i j k : ℕ) : ℤ :=
  if gridCross i j ∧ gridCross j k ∧ gridCross k i ∧ (i+j+k)%2 = 0 then
    let a := j+k+120-i
    let b := k+i+120-j
    let c := i+j+120-k
    if (gridCode (a/2%60) + gridCode (b/2%60) + gridCode (c/2%60)) % 80581 = 0 then
      gridWeight i j k
    else 0
  else 0

def gridSupport : List (ℕ × ℕ × ℕ × ℤ) :=
  [
    (16, 78, 52, 1),
    (16, 88, 54, 1),
    (18, 76, 52, 1),
    (18, 92, 56, 1),
    (28, 76, 54, 1),
    (28, 102, 64, 1),
    (30, 90, 60, -2),
    (32, 78, 56, 1),
    (32, 104, 66, 1),
    (40, 80, 60, -1),
    (42, 88, 64, 1),
    (42, 104, 68, 1),
    (44, 92, 66, 1),
    (44, 102, 68, 1),
    (52, 16, 78, 1),
    (52, 18, 76, 1),
    (52, 64, 66, 1),
    (52, 66, 64, 1),
    (54, 16, 88, 1),
    (54, 28, 76, 1),
    (54, 56, 68, 1),
    (54, 68, 56, 1),
    (56, 18, 92, 1),
    (56, 32, 78, 1),
    (56, 54, 68, 1),
    (56, 68, 54, 1),
    (60, 30, 90, -2),
    (60, 40, 80, -1),
    (60, 60, 60, -2),
    (64, 28, 102, 1),
    (64, 42, 88, 1),
    (64, 52, 66, 1),
    (64, 66, 52, 1),
    (66, 32, 104, 1),
    (66, 44, 92, 1),
    (66, 52, 64, 1),
    (66, 64, 52, 1),
    (68, 42, 104, 1),
    (68, 44, 102, 1),
    (68, 54, 56, 1),
    (68, 56, 54, 1),
    (76, 52, 18, 1),
    (76, 54, 28, 1),
    (78, 52, 16, 1),
    (78, 56, 32, 1),
    (80, 60, 40, -1),
    (88, 54, 16, 1),
    (88, 64, 42, 1),
    (90, 60, 30, -2),
    (92, 56, 18, 1),
    (92, 66, 44, 1),
    (102, 64, 28, 1),
    (102, 68, 44, 1),
    (104, 66, 32, 1),
    (104, 68, 42, 1)
  ]

def gridListed (i j k : ℕ) : ℤ :=
  ((gridSupport.find? fun r => r.1 == i && r.2.1 == j && r.2.2.1 == k).map
    fun r => r.2.2.2).getD 0


def gridInverse (a : ℕ) : List ℕ :=
  if a < 40289 then
    if a < 15093 then
      if a < 2558 then
        if a < 1339 then
          if a < 0 then
            []
          else if a = 0 then [0, 30]
          else
            []
        else if a = 1339 then [14, 16]
        else
          if a < 2047 then
            []
          else if a = 2047 then [10, 20]
          else
            []
      else if a = 2558 then [9, 21]
      else
        if a < 8312 then
          if a < 4348 then
            []
          else if a = 4348 then [8, 22]
          else
            []
        else if a = 8312 then [7, 23]
        else
          if a < 15045 then
            []
          else if a = 15045 then [45]
          else
            []
    else if a = 15093 then [34, 56]
    else
      if a < 24497 then
        if a < 20149 then
          if a < 16432 then
            []
          else if a = 16432 then [6, 24]
          else
            []
        else if a = 20149 then [2, 28]
        else
          if a < 21898 then
            []
          else if a = 21898 then [43, 47]
          else
            []
      else if a = 24497 then [12, 18]
      else
        if a < 32768 then
          if a < 30210 then
            []
          else if a = 30210 then [33, 57]
          else
            []
        else if a = 32768 then [5, 25]
        else
          if a < 37731 then
            []
          else if a = 37731 then [41, 49]
          else
            []
  else if a = 40289 then [31, 59]
  else
    if a < 64149 then
      if a < 50371 then
        if a < 42850 then
          if a < 40292 then
            []
          else if a = 40292 then [1, 29]
          else
            []
        else if a = 42850 then [11, 19]
        else
          if a < 47813 then
            []
          else if a = 47813 then [35, 55]
          else
            []
      else if a = 50371 then [3, 27]
      else
        if a < 58683 then
          if a < 56084 then
            []
          else if a = 56084 then [42, 48]
          else
            []
        else if a = 58683 then [13, 17]
        else
          if a < 60432 then
            []
          else if a = 60432 then [32, 58]
          else
            []
    else if a = 64149 then [36, 54]
    else
      if a < 76233 then
        if a < 65536 then
          if a < 65488 then
            []
          else if a = 65488 then [4, 26]
          else
            []
        else if a = 65536 then [15]
        else
          if a < 72269 then
            []
          else if a = 72269 then [37, 53]
          else
            []
      else if a = 76233 then [38, 52]
      else
        if a < 78534 then
          if a < 78023 then
            []
          else if a = 78023 then [39, 51]
          else
            []
        else if a = 78534 then [40, 50]
        else
          if a < 79242 then
            []
          else if a = 79242 then [44, 46]
          else
            []

def gridTarget (a b : ℕ) : ℕ :=
  (161162 - (gridCode a + gridCode b)) % 80581

def gridLift (a b d : ℕ) : ℕ := (a+b)%60 + d

def gridCheckLift (a b c : ℕ) : Bool :=
  ([0,60] : List ℕ).all fun e =>
    ([0,60] : List ℕ).all fun f =>
      ([0,60] : List ℕ).all fun g =>
        let i := gridLift b c e
        let j := gridLift c a f
        let k := gridLift a b g
        let w := gridComputed i j k
        (w == 0) || (w == gridListed i j k)

def gridCheckPhase (a : ℕ) : Bool :=
  (List.range 60).all fun b =>
    (gridInverse (gridTarget a b)).all fun c =>
      gridCheckLift a b c

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck0 : gridCheckPhase 0 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck1 : gridCheckPhase 1 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck2 : gridCheckPhase 2 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck3 : gridCheckPhase 3 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck4 : gridCheckPhase 4 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck5 : gridCheckPhase 5 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck6 : gridCheckPhase 6 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck7 : gridCheckPhase 7 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck8 : gridCheckPhase 8 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck9 : gridCheckPhase 9 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck10 : gridCheckPhase 10 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck11 : gridCheckPhase 11 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck12 : gridCheckPhase 12 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck13 : gridCheckPhase 13 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck14 : gridCheckPhase 14 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck15 : gridCheckPhase 15 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck16 : gridCheckPhase 16 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck17 : gridCheckPhase 17 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck18 : gridCheckPhase 18 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck19 : gridCheckPhase 19 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck20 : gridCheckPhase 20 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck21 : gridCheckPhase 21 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck22 : gridCheckPhase 22 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck23 : gridCheckPhase 23 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck24 : gridCheckPhase 24 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck25 : gridCheckPhase 25 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck26 : gridCheckPhase 26 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck27 : gridCheckPhase 27 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck28 : gridCheckPhase 28 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck29 : gridCheckPhase 29 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck30 : gridCheckPhase 30 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck31 : gridCheckPhase 31 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck32 : gridCheckPhase 32 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck33 : gridCheckPhase 33 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck34 : gridCheckPhase 34 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck35 : gridCheckPhase 35 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck36 : gridCheckPhase 36 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck37 : gridCheckPhase 37 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck38 : gridCheckPhase 38 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck39 : gridCheckPhase 39 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck40 : gridCheckPhase 40 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck41 : gridCheckPhase 41 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck42 : gridCheckPhase 42 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck43 : gridCheckPhase 43 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck44 : gridCheckPhase 44 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck45 : gridCheckPhase 45 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck46 : gridCheckPhase 46 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck47 : gridCheckPhase 47 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck48 : gridCheckPhase 48 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck49 : gridCheckPhase 49 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck50 : gridCheckPhase 50 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck51 : gridCheckPhase 51 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck52 : gridCheckPhase 52 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck53 : gridCheckPhase 53 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck54 : gridCheckPhase 54 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck55 : gridCheckPhase 55 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck56 : gridCheckPhase 56 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck57 : gridCheckPhase 57 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck58 : gridCheckPhase 58 = true := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
private def gridPhaseCheck59 : gridCheckPhase 59 = true := by decide +kernel

theorem gridPhaseCheck (a : Fin 60) : gridCheckPhase a.val = true := by
  fin_cases a
  · exact gridPhaseCheck0
  · exact gridPhaseCheck1
  · exact gridPhaseCheck2
  · exact gridPhaseCheck3
  · exact gridPhaseCheck4
  · exact gridPhaseCheck5
  · exact gridPhaseCheck6
  · exact gridPhaseCheck7
  · exact gridPhaseCheck8
  · exact gridPhaseCheck9
  · exact gridPhaseCheck10
  · exact gridPhaseCheck11
  · exact gridPhaseCheck12
  · exact gridPhaseCheck13
  · exact gridPhaseCheck14
  · exact gridPhaseCheck15
  · exact gridPhaseCheck16
  · exact gridPhaseCheck17
  · exact gridPhaseCheck18
  · exact gridPhaseCheck19
  · exact gridPhaseCheck20
  · exact gridPhaseCheck21
  · exact gridPhaseCheck22
  · exact gridPhaseCheck23
  · exact gridPhaseCheck24
  · exact gridPhaseCheck25
  · exact gridPhaseCheck26
  · exact gridPhaseCheck27
  · exact gridPhaseCheck28
  · exact gridPhaseCheck29
  · exact gridPhaseCheck30
  · exact gridPhaseCheck31
  · exact gridPhaseCheck32
  · exact gridPhaseCheck33
  · exact gridPhaseCheck34
  · exact gridPhaseCheck35
  · exact gridPhaseCheck36
  · exact gridPhaseCheck37
  · exact gridPhaseCheck38
  · exact gridPhaseCheck39
  · exact gridPhaseCheck40
  · exact gridPhaseCheck41
  · exact gridPhaseCheck42
  · exact gridPhaseCheck43
  · exact gridPhaseCheck44
  · exact gridPhaseCheck45
  · exact gridPhaseCheck46
  · exact gridPhaseCheck47
  · exact gridPhaseCheck48
  · exact gridPhaseCheck49
  · exact gridPhaseCheck50
  · exact gridPhaseCheck51
  · exact gridPhaseCheck52
  · exact gridPhaseCheck53
  · exact gridPhaseCheck54
  · exact gridPhaseCheck55
  · exact gridPhaseCheck56
  · exact gridPhaseCheck57
  · exact gridPhaseCheck58
  · exact gridPhaseCheck59

theorem gridCode_bounds (a : Fin 60) : gridCode a.val < 80581 := by
  revert a
  decide +kernel

theorem gridInverse_spec (a : Fin 60) : a.val ∈ gridInverse (gridCode a.val) := by
  revert a
  decide +kernel

theorem gridTarget_eq {a b c : Fin 60}
    (h : (gridCode a.val + gridCode b.val + gridCode c.val) % 80581 = 0) :
    gridTarget a.val b.val = gridCode c.val := by
  have ha := gridCode_bounds a
  have hb := gridCode_bounds b
  have hc := gridCode_bounds c
  unfold gridTarget
  omega

def gridPhase (i j k : ℕ) : Fin 60 :=
  ⟨(j+k+120-i)/2%60, Nat.mod_lt _ (by decide)⟩

theorem gridPhase_lift (i j k : Fin 120) (hp : (i.val+j.val+k.val)%2 = 0) :
    ∃ d ∈ ([0,60] : List ℕ),
      i.val = gridLift (gridPhase j.val k.val i.val).val (gridPhase k.val i.val j.val).val d := by
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have h : i.val % 60 = ((gridPhase j.val k.val i.val).val + (gridPhase k.val i.val j.val).val)%60 := by
    simp only [gridPhase]
    omega
  by_cases h' : i.val < 60
  · exact ⟨0, by simp, by unfold gridLift; omega⟩
  · exact ⟨60, by simp, by unfold gridLift; omega⟩

theorem gridComputed_complete (i j k : Fin 120)
    (h : gridComputed i.val j.val k.val ≠ 0) :
    (i.val,j.val,k.val,gridComputed i.val j.val k.val) ∈ gridSupport := by
  let a := gridPhase i.val j.val k.val
  let b := gridPhase j.val k.val i.val
  let c := gridPhase k.val i.val j.val
  have htest : (i.val+j.val+k.val)%2 = 0 ∧
      (gridCode a.val + gridCode b.val + gridCode c.val) % 80581 = 0 := by
    unfold gridComputed at h
    split at h
    · rename_i h₁
      dsimp only at h
      split at h
      · exact ⟨h₁.2.2.2, by assumption⟩
      · exact (h rfl).elim
    · exact (h rfl).elim
  have hc : c.val ∈ gridInverse (gridTarget a.val b.val) := by
    rw [gridTarget_eq htest.2]
    exact gridInverse_spec c
  obtain ⟨e,he,hi⟩ := gridPhase_lift i j k htest.1
  obtain ⟨f,hf,hj⟩ := gridPhase_lift j k i (by omega)
  obtain ⟨g,hg,hk⟩ := gridPhase_lift k i j (by omega)
  have h₁ := List.all_eq_true.mp (gridPhaseCheck a) b.val (List.mem_range.mpr b.isLt)
  have h₂ := List.all_eq_true.mp h₁ c.val hc
  have h₃ := List.all_eq_true.mp h₂ e he
  have h₄ := List.all_eq_true.mp h₃ f hf
  have h₅ := List.all_eq_true.mp h₄ g hg
  change (gridComputed (gridLift b.val c.val e) (gridLift c.val a.val f) (gridLift a.val b.val g) == 0 ||
    gridComputed (gridLift b.val c.val e) (gridLift c.val a.val f) (gridLift a.val b.val g) ==
      gridListed (gridLift b.val c.val e) (gridLift c.val a.val f) (gridLift a.val b.val g)) = true at h₅
  change i.val = gridLift b.val c.val e at hi
  change j.val = gridLift c.val a.val f at hj
  change k.val = gridLift a.val b.val g at hk
  rw [← hi, ← hj, ← hk] at h₅
  simp only [Bool.or_eq_true, beq_iff_eq] at h₅
  have hw := h₅.resolve_left h
  unfold gridListed at hw
  cases hfind : gridSupport.find? (fun r => r.1 == i.val && r.2.1 == j.val && r.2.2.1 == k.val) with
  | none => exact (h (by simpa only [hfind,Option.map_none,Option.getD_none] using hw)).elim
  | some r =>
    have hr := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [Bool.and_eq_true,beq_iff_eq] at hp
    rw [hfind] at hw
    change gridComputed i.val j.val k.val = r.2.2.2 at hw
    have he : (i.val,j.val,k.val,gridComputed i.val j.val k.val) = r := by
      obtain ⟨ri,rj,rk,rw⟩ := r
      exact Prod.ext hp.1.1.symm (Prod.ext hp.1.2.symm (Prod.ext hp.2.symm hw))
    rw [he]
    exact hr

end A338123

namespace A338123
open scoped BigOperators
open Polynomial IntermediateField

private theorem primitive_power_left {z : ℂ} {p m : ℕ}
    (hp : 0 < p) (hz : IsPrimitiveRoot z (p * m)) :
    IsPrimitiveRoot (z ^ p) m := by
  convert hz.pow_of_dvd hp.ne' (dvd_mul_right p m) using 1
  rw [Nat.mul_comm, Nat.mul_div_cancel _ hp]

private theorem adjoin_root_degree {z : ℂ} {n : ℕ} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) :
    Module.finrank ℚ (adjoin ℚ ({z} : Set ℂ)) = n.totient := by
  rw [adjoin.finrank ((hz.isIntegral hn).tower_top : IsIntegral ℚ z),
    ← cyclotomic_eq_minpoly_rat hz hn,
    natDegree_cyclotomic]

private theorem natDegree_minpoly_relative {z : ℂ} {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hz : IsPrimitiveRoot z (p * m)) :
    let K := adjoin ℚ ({z ^ p} : Set ℂ)
    (minpoly K z).natDegree = if p ∣ m then p else p - 1 := by
  let K := adjoin ℚ ({z ^ p} : Set ℂ)
  let L := adjoin K ({z} : Set ℂ)
  change (minpoly K z).natDegree = _
  have hKL : L.restrictScalars ℚ = adjoin ℚ ({z} : Set ℂ) := by
    refine (restrictScalars_adjoin_eq_sup ℚ K ({z} : Set ℂ)).trans ?_
    rw [sup_eq_right]
    apply adjoin_simple_le_iff.mpr
    exact pow_mem (subset_adjoin ℚ _ (Set.mem_singleton z)) _
  have hL : Module.finrank ℚ L = (p * m).totient := by
    change Module.finrank ℚ (L.restrictScalars ℚ) = _
    rw [hKL]
    exact adjoin_root_degree (Nat.mul_pos hp.pos hm) hz
  have hK : Module.finrank ℚ K = m.totient :=
    adjoin_root_degree hm (primitive_power_left hp.pos hz)
  have hDegree : Module.finrank K L = (minpoly K z).natDegree :=
    adjoin.finrank ((hz.isIntegral (Nat.mul_pos hp.pos hm)).tower_top)
  have hmul := Module.finrank_mul_finrank ℚ K L
  rw [hK, hL, hDegree] at hmul
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hm)
  split_ifs with h
  · rw [hmul, Nat.totient_mul_of_prime_of_dvd hp h, Nat.mul_comm]
  · rw [hmul, Nat.totient_mul_of_prime_of_not_dvd hp h, Nat.mul_comm]

private theorem power_sum_poly_coeff {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (e : ι → ℕ) (c : ι → K) (j : ℕ) :
    (∑ i ∈ s, monomial (e i) (c i) : K[X]).coeff j =
      ∑ i ∈ s.filter (fun i => e i = j), c i := by
  simp [finsetSum_coeff, coeff_monomial, Finset.sum_filter]

private theorem sum_poly_degree_le {K : Type*} [Field K] {ι : Type*}
    (s : Finset ι) (e : ι → ℕ) (c : ι → K) {p : ℕ}
    (he : ∀ i ∈ s, e i < p) :
    (∑ i ∈ s, monomial (e i) (c i) : K[X]).natDegree ≤ p - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_monomial_le _).trans (by have := he i hi; omega)

private theorem vanishing_poly_below_degree {K E : Type*} [Field K] [Field E]
    [Algebra K E] {z : E} {P : K[X]} (hP : aeval z P = 0)
    (hd : P.natDegree < (minpoly K z).natDegree) : P = 0 := by
  by_contra hne
  exact (not_le_of_gt hd) (natDegree_le_of_dvd (minpoly.dvd K z hP) hne)

private theorem vanishing_poly_eq_mul {K E : Type*} [Field K] [Field E]
    [Algebra K E] {z : E} {P : K[X]} (hP : aeval z P = 0)
    (hd : P.natDegree ≤ (minpoly K z).natDegree) :
    ∃ c : K, P = minpoly K z * C c := by
  by_cases hzero : P = 0
  · exact ⟨0, by simp [hzero]⟩
  obtain ⟨Q, hQ⟩ := minpoly.dvd K z hP
  have hm : minpoly K z ≠ 0 := by
    intro h
    simp [h, hzero] at hQ
  have hQne : Q ≠ 0 := by
    intro h
    simp [h, hzero] at hQ
  have hdQ : Q.natDegree = 0 := by
    rw [hQ, natDegree_mul hm hQne] at hd
    omega
  exact ⟨Q.coeff 0, hQ.trans (congrArg (minpoly K z * ·) (eq_C_of_natDegree_eq_zero hdQ))⟩

private theorem power_sum_all_coeff_zero {K E ι : Type*} [Field K] [Field E]
    [Algebra K E] {z : E} {p : ℕ} (hp : p.Prime) (s : Finset ι) (e : ι → ℕ)
    (c : ι → K) (he : ∀ i ∈ s, e i < p)
    (hzero : ∑ i ∈ s, algebraMap K E (c i) * z ^ e i = 0)
    (hdeg : p ≤ (minpoly K z).natDegree ∨
      ((minpoly K z) = cyclotomic p K ∧ s.card < p)) :
    ∀ j, ∑ i ∈ s.filter (fun i => e i = j), c i = 0 := by
  classical
  let P := ∑ i ∈ s, monomial (e i) (c i)
  have hzP : aeval z P = 0 := by
    simpa [P, map_sum, aeval_monomial] using hzero
  have hdP : P.natDegree ≤ p - 1 := sum_poly_degree_le s e c he
  have hP : P = 0 := by
    rcases hdeg with hdeg | ⟨hmin, hcard⟩
    · apply vanishing_poly_below_degree hzP
      have := hp.pos
      omega
    · have hminD : (minpoly K z).natDegree = p - 1 := by
        rw [hmin, natDegree_cyclotomic, Nat.totient_prime hp]
      obtain ⟨q, hq⟩ := vanishing_poly_eq_mul hzP (hdP.trans_eq hminD.symm)
      have hlt : (s.image e).card < (Finset.range p).card := by
        simpa using Finset.card_image_le.trans_lt hcard
      obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      have hjlt : j < p := Finset.mem_range.mp hj
      have hf : s.filter (fun i => e i = j) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i hi hij
        exact hj' (Finset.mem_image.mpr ⟨i, hi, hij⟩)
      have hcoeff : P.coeff j = 0 := by
        rw [power_sum_poly_coeff s e c j, hf, Finset.sum_empty]
      let : Fact p.Prime := ⟨hp⟩
      have hcyclo : (cyclotomic p K).coeff j = 1 := by
        rw [cyclotomic_prime, finsetSum_coeff, Finset.sum_eq_single j]
        · simp
        · intro b hb hbj
          simp [coeff_X_pow, Ne.symm hbj]
        · simp [hj]
      have hq0 : q = 0 := by
        rwa [hq, coeff_mul_C, hmin, hcyclo, one_mul] at hcoeff
      simp [hq, hq0]
  intro j
  rw [← power_sum_poly_coeff, show (∑ i ∈ s, monomial (e i) (c i)) = P from rfl,
    hP, coeff_zero]

private theorem equal_powers_of_single_fiber {ι : Type*} {K : IntermediateField ℚ ℂ}
    {s : Finset ι} {f : ι → ℂ} {e : ι → ℕ} {c : ι → K} {z : ℂ} {m : ℕ}
    (hrep : ∀ i ∈ s, f i = (c i : ℂ) * z ^ e i)
    (hc : ∀ i ∈ s, (c i : ℂ) ^ m = 1)
    (hm : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, f i) = 0 → t = s)
    (hcoeff : ∀ j, (∑ i ∈ s.filter (fun i => e i = j), c i) = 0) :
    ∀ i ∈ s, ∀ j ∈ s, f i ^ m = f j ^ m := by
  intro i hi j hj
  let t := s.filter (fun k => e k = e i)
  have ht : t ⊆ s := Finset.filter_subset _ _
  have hz : ∑ k ∈ t, f k = 0 := by
    calc
      ∑ k ∈ t, f k = ∑ k ∈ t, (c k : ℂ) * z ^ e i := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [hrep k (ht hk), (Finset.mem_filter.mp hk).2]
      _ = ((∑ k ∈ t, c k : K) : ℂ) * z ^ e i := by
        change _ = algebraMap K ℂ (∑ k ∈ t, c k) * _
        rw [map_sum, Finset.sum_mul]
        rfl
      _ = 0 := by rw [hcoeff (e i)]; simp
  have heq : t = s := hm t ht ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩ hz
  have hji : e j = e i := (Finset.mem_filter.mp (show j ∈ t by rwa [heq])).2
  rw [hrep i hi, hrep j hj, mul_pow, mul_pow, hc i hi, hc j hj, hji]

private theorem root_bezout {z : ℂ} {p m : ℕ} (hz : z ≠ 0)
    (hcop : p.Coprime m) :
    z = (z ^ p) ^ (p.gcdA m) * (z ^ m) ^ (p.gcdB m) := by
  have h := Nat.gcd_eq_gcd_ab p m
  rw [hcop.gcd_eq_one, Nat.cast_one] at h
  calc
    z = z ^ ((p : ℤ) * p.gcdA m + (m : ℤ) * p.gcdB m) := by rw [← h, zpow_one]
    _ = _ := by rw [zpow_add₀ hz, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]

set_option maxHeartbeats 600000 in
private theorem prime_component_minpoly {z : ℂ} {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hz : IsPrimitiveRoot z (p * m))
    (hn : ¬p ∣ m) :
    let K := adjoin ℚ ({z ^ p} : Set ℂ)
    minpoly K (z ^ m) = cyclotomic p K := by
  let K := adjoin ℚ ({z ^ p} : Set ℂ)
  change minpoly K (z ^ m) = cyclotomic p K
  have hpz : IsPrimitiveRoot (z ^ m) p :=
    primitive_power_left hm (by simpa [Nat.mul_comm] using hz)
  have hz0 := hz.ne_zero (Nat.mul_pos hp.pos hm).ne'
  have hKL : adjoin K ({z ^ m} : Set ℂ) = adjoin K ({z} : Set ℂ) := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · exact pow_mem (mem_adjoin_simple_self K z) m
    · have hmem : z ^ p ∈ adjoin K ({z ^ m} : Set ℂ) :=
        IntermediateField.algebraMap_mem (adjoin K ({z ^ m} : Set ℂ))
          (⟨z ^ p, mem_adjoin_simple_self ℚ (z ^ p)⟩ : K)
      have heq := root_bezout hz0 (hp.coprime_iff_not_dvd.mpr hn)
      exact (congrArg (fun x : ℂ => x ∈ adjoin K ({z ^ m} : Set ℂ)) heq).mpr
        (mul_mem (zpow_mem hmem _) (zpow_mem (mem_adjoin_simple_self K (z ^ m)) _))
  have hdeg : (minpoly K (z ^ m)).natDegree = (minpoly K z).natDegree := by
    rw [← adjoin.finrank ((hpz.isIntegral hp.pos).tower_top : IsIntegral K (z ^ m)),
      ← adjoin.finrank ((hz.isIntegral (Nat.mul_pos hp.pos hm)).tower_top : IsIntegral K z), hKL]
  rw [natDegree_minpoly_relative hp hm hz, if_neg hn] at hdeg
  have hroot : aeval (z ^ m) (cyclotomic p K) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]
    exact hpz.isRoot_cyclotomic hp.pos
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic ((hpz.isIntegral hp.pos).tower_top))
    (cyclotomic.monic p K) (minpoly.dvd K _ hroot) ?_
  rw [hdeg, natDegree_cyclotomic, Nat.totient_prime hp]

set_option maxHeartbeats 600000 in
private theorem remove_prime_from_minimal_sum {ι : Type*} {p m : ℕ}
    (hp : p.Prime) (hm : 0 < m) (hremove : p ∣ m ∨ 6 < p)
    {s : Finset ι} {f : ι → ℂ} (hs : s.card ≤ 6)
    (hf : ∀ i ∈ s, f i ^ (p * m) = 1) (hz : ∑ i ∈ s, f i = 0)
    (hmin : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, f i) = 0 → t = s) :
    ∀ i ∈ s, ∀ j ∈ s, f i ^ m = f j ^ m := by
  classical
  let z := Complex.exp (2 * Real.pi * Complex.I / ((p * m : ℕ) : ℂ))
  let : NeZero (p * m) := ⟨(Nat.mul_pos hp.pos hm).ne'⟩
  have hzprim : IsPrimitiveRoot z (p * m) := Complex.isPrimitiveRoot_exp _ (NeZero.ne _)
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hex : ∀ i, ∃ k : ℕ, i ∈ s → f i = z ^ k := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨k, -, hk⟩ := hzprim.eq_pow_of_pow_eq_one (hf i hi)
      exact ⟨k, fun _ => hk.symm⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose k hk using hex
  let K := adjoin ℚ ({z ^ p} : Set ℂ)
  let w : K := ⟨z ^ p, mem_adjoin_simple_self ℚ (z ^ p)⟩
  have hw : (w : ℂ) ^ m = 1 := (primitive_power_left hp.pos hzprim).pow_eq_one
  by_cases hpdiv : p ∣ m
  · let e (i : ι) := k i % p
    let c (i : ι) : K := w ^ (k i / p)
    have hrep : ∀ i ∈ s, f i = (c i : ℂ) * z ^ e i := by
      intro i hi
      rw [hk i hi]
      change z ^ k i = (z ^ p) ^ (k i / p) * z ^ (k i % p)
      rw [← pow_mul, ← pow_add, add_comm, Nat.mod_add_div]
    have hc : ∀ i ∈ s, (c i : ℂ) ^ m = 1 := by
      intro i _
      change ((w : ℂ) ^ (k i / p)) ^ m = 1
      rw [← pow_mul, Nat.mul_comm, pow_mul, hw, one_pow]
    apply equal_powers_of_single_fiber hrep hc hmin
    apply power_sum_all_coeff_zero (z := z) hp s e c (fun i _ => Nat.mod_lt (k i) hp.pos)
    · rw [← hz]
      exact Finset.sum_congr rfl (fun i hi => (hrep i hi).symm)
    · left
      rw [natDegree_minpoly_relative hp hm hzprim, if_pos hpdiv]
  · let θ := z ^ m
    have hθ : IsPrimitiveRoot θ p :=
      primitive_power_left hm (by simpa [Nat.mul_comm] using hzprim)
    let e (i : ι) := ((p.gcdB m * (k i : ℤ)) % (p : ℤ)).toNat
    let c (i : ι) : K := w ^ (p.gcdA m * (k i : ℤ))
    have hep (a : ℤ) : 0 ≤ a % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne_zero)
    have he : ∀ i ∈ s, e i < p := by
      intro i _
      dsimp [e]
      have hlt := Int.emod_lt_of_pos (p.gcdB m * (k i : ℤ))
        (show (0 : ℤ) < p by exact_mod_cast hp.pos)
      omega
    have hθmod (a : ℤ) : θ ^ a = θ ^ (a % (p : ℤ)).toNat := by
      have hθne : θ ≠ 0 := pow_ne_zero m hz0
      calc
        θ ^ a = θ ^ (a % (p : ℤ) + (p : ℤ) * (a / (p : ℤ))) :=
          congrArg (fun d : ℤ => θ ^ d) (Int.emod_add_mul_ediv a (p : ℤ)).symm
        _ = θ ^ (a % (p : ℤ)) := by
          rw [zpow_add₀ hθne, zpow_mul, hθ.zpow_eq_one, one_zpow, mul_one]
        _ = θ ^ (a % (p : ℤ)).toNat := by
          rw [← zpow_natCast θ (a % (p : ℤ)).toNat, Int.toNat_of_nonneg (hep a)]
    have hc_coe (i : ι) : (c i : ℂ) = (w : ℂ) ^ (p.gcdA m * (k i : ℤ)) := by
      change (algebraMap K ℂ (w ^ (p.gcdA m * (k i : ℤ))) : ℂ) = _
      rw [map_zpow₀, IntermediateField.algebraMap_apply]
    have hrep : ∀ i ∈ s, f i = (c i : ℂ) * θ ^ e i := by
      intro i hi
      calc
        f i = z ^ k i := hk i hi
        _ = ((w : ℂ) ^ p.gcdA m * θ ^ p.gcdB m) ^ k i := by
          congr 1
          exact root_bezout hz0 (hp.coprime_iff_not_dvd.mpr hpdiv)
        _ = (c i : ℂ) * θ ^ e i := by
          rw [hc_coe, mul_pow, ← zpow_natCast ((w : ℂ) ^ p.gcdA m) (k i), ← zpow_mul,
            ← zpow_natCast (θ ^ p.gcdB m) (k i), ← zpow_mul, hθmod]
    have hc : ∀ i ∈ s, (c i : ℂ) ^ m = 1 := by
      intro i _
      rw [hc_coe, ← zpow_natCast ((w : ℂ) ^ _) m, ← zpow_mul,
        mul_comm (p.gcdA m * (k i : ℤ)) (m : ℤ), zpow_mul, zpow_natCast, hw, one_zpow]
    apply equal_powers_of_single_fiber hrep hc hmin
    apply power_sum_all_coeff_zero (z := θ) hp s e c he
    · rw [← hz]
      exact Finset.sum_congr rfl (fun i hi => (hrep i hi).symm)
    · exact Or.inr ⟨prime_component_minpoly hp hm hzprim hpdiv,
        hs.trans_lt (hremove.resolve_left hpdiv)⟩

private theorem short_minimal_root_sum {ι : Type*} (n : ℕ) (hn : 0 < n)
    (s : Finset ι) (f : ι → ℂ) (hs : s.card ≤ 6)
    (hf : ∀ i ∈ s, f i ^ n = 1) (hz : ∑ i ∈ s, f i = 0)
    (hmin : ∀ t ⊆ s, t.Nonempty → (∑ i ∈ t, f i) = 0 → t = s) :
    ∀ i ∈ s, ∀ j ∈ s, f i ^ 30 = f j ^ 30 := by
  classical
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hbad : ∃ p, p.Prime ∧ p ∣ n ∧ (p * p ∣ n ∨ 6 < p)
    · obtain ⟨p, hp, ⟨m, rfl⟩, hbad⟩ := hbad
      have hm : 0 < m := Nat.pos_of_mul_pos_left hn
      have hlt : m < p * m := by nlinarith [hp.two_le]
      have hremove : p ∣ m ∨ 6 < p := by
        simpa only [Nat.mul_dvd_mul_iff_left hp.pos] using hbad
      have h := remove_prime_from_minimal_sum hp hm hremove hs hf hz hmin
      intro i hi j hj
      have hj0 : f j ≠ 0 := by
        intro hzj
        simpa [hzj, hn.ne'] using hf j hj
      let g (k : ι) := f k / f j
      have hg : ∀ k ∈ s, g k ^ m = 1 := by
        intro k hk
        rw [show g k = f k / f j from rfl, div_pow, h k hk j hj,
          div_self (pow_ne_zero _ hj0)]
      have hgz : ∑ k ∈ s, g k = 0 := by
        simp [g, ← Finset.sum_div, hz]
      have hgm : ∀ t ⊆ s, t.Nonempty → (∑ k ∈ t, g k) = 0 → t = s := by
        intro t ht htne htg
        apply hmin t ht htne
        simpa [g, ← Finset.sum_div, hj0] using htg
      have heq := ih m hlt hm g hg hgz hgm i hi j hj
      change (f i / f j) ^ 30 = (f j / f j) ^ 30 at heq
      rw [div_pow, div_self hj0, one_pow] at heq
      exact (div_eq_one_iff_eq (pow_ne_zero _ hj0)).mp heq
    · have hsq : Squarefree n := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hpp
        exact hbad ⟨p, hp, (dvd_mul_right p p).trans hpp, Or.inl hpp⟩
      have hdiv : n ∣ 30 := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq, Nat.prod_primeFactors_dvd_iff (by decide)]
        intro p hp
        have hprime := (Nat.mem_primeFactors.mp hp).1
        have hsmall : p ≤ 6 :=
          le_of_not_gt (fun h => hbad ⟨p, hprime, (Nat.mem_primeFactors.mp hp).2.1, Or.inr h⟩)
        have hp2 := hprime.two_le
        interval_cases p
        · exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
        · exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
        · exact ((by decide : ¬Nat.Prime 4) hprime).elim
        · exact Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
        · exact ((by decide : ¬Nat.Prime 6) hprime).elim
      obtain ⟨q, hq⟩ := hdiv
      intro i hi j hj
      rw [hq, pow_mul, pow_mul, hf i hi, hf j hj]

private theorem short_root_sum_iff_fibers {ι : Type*} (n : ℕ) (hn : 0 < n)
    (s : Finset ι) (f : ι → ℂ) (hs : s.card ≤ 6)
    (hf : ∀ i ∈ s, f i ^ n = 1) :
    (∑ i ∈ s, f i) = 0 ↔
      ∀ z : ℂ, (∑ i ∈ s.filter (fun i => f i ^ 30 = z), f i) = 0 := by
  classical
  refine ⟨?_, ?_⟩
  · induction s using Finset.strongInductionOn
    rename_i s ih
    ·
      intro hz z
      by_cases he : s.Nonempty
      swap
      · simp [Finset.not_nonempty_iff_eq_empty.mp he]
      let Z := s.powerset.filter fun t => t.Nonempty ∧ (∑ i ∈ t, f i) = 0
      have hZ : Z.Nonempty :=
        ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl s), he, hz⟩⟩
      obtain ⟨t, ht, hcard⟩ := Finset.exists_min_image Z Finset.card hZ
      obtain ⟨hts, htne, htzero⟩ := Finset.mem_filter.mp ht
      have htss := Finset.mem_powerset.mp hts
      have htmin : ∀ u ⊆ t, u.Nonempty → (∑ i ∈ u, f i) = 0 → u = t := by
        intro u hut hune huz
        have hu : u ∈ Z :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hut.trans htss), hune, huz⟩
        exact Finset.eq_of_subset_of_card_le hut (hcard u hu)
      have hpow := short_minimal_root_sum n hn t f ((Finset.card_le_card htss).trans hs)
        (fun i hi => hf i (htss hi)) htzero htmin
      have htfilter : ∑ i ∈ t.filter (fun i => f i ^ 30 = z), f i = 0 := by
        by_cases h : ∃ j ∈ t, f j ^ 30 = z
        · obtain ⟨j, hj, hjz⟩ := h
          rw [Finset.filter_eq_self.mpr (fun i hi => (hpow i hi j hj).trans hjz), htzero]
        · rw [Finset.filter_eq_empty_iff.mpr (fun i hi hiz => h ⟨i, hi, hiz⟩)]
          simp
      have hdsub : s \ t ⊆ s := Finset.sdiff_subset
      have hdis : Disjoint (s \ t) t := Finset.sdiff_disjoint
      have hunion : s \ t ∪ t = s := Finset.sdiff_union_of_subset htss
      have hdzero : (∑ i ∈ s \ t, f i) = 0 := by
        rw [← hunion, Finset.sum_union hdis, htzero, add_zero] at hz
        exact hz
      have hdfilter := ih (s \ t) (Finset.sdiff_ssubset htss htne)
        ((Finset.card_le_card hdsub).trans hs) (fun i hi => hf i (hdsub hi)) hdzero z
      have hu := congrArg (Finset.filter fun i => f i ^ 30 = z) hunion
      rw [← hu, Finset.filter_union, Finset.sum_union
        (hdis.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        hdfilter, htfilter, add_zero]
  · intro hz
    rw [← Finset.sum_fiberwise_of_maps_to (t := s.image (fun i => f i ^ 30))
      (fun i hi => Finset.mem_image_of_mem _ hi) f]
    exact Finset.sum_eq_zero fun z _ => hz z

private theorem root_zpow_eq_iff {z : ℂ} {m : ℕ}
    (hm : 0 < m) (hz : IsPrimitiveRoot z m) (a b : ℤ) :
    z ^ a = z ^ b ↔ (m : ℤ) ∣ a - b := by
  rw [← hz.zpow_eq_one_iff_dvd, zpow_sub₀ (hz.ne_zero hm.ne')]
  exact (div_eq_one_iff_eq (zpow_ne_zero _ (hz.ne_zero hm.ne'))).symm

private theorem root_zpow_reduce {z : ℂ} {m : ℕ}
    (hm : 0 < m) (hz : IsPrimitiveRoot z m) (a : ℤ) :
    z ^ a = z ^ (a % (m : ℤ)).toNat := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hm.ne')),
    root_zpow_eq_iff hm hz]
  exact ⟨a / (m : ℤ), by have := Int.emod_add_mul_ediv a (m : ℤ); linarith⟩

private def rootExponent (m : ℕ) (a b : ℤ) : ℕ :=
  ((30 * (b - a) / (m : ℤ)) % 30).toNat

private def rootFiber {ι : Type*} (m : ℕ) (s : Finset ι) (k : ι → ℤ) (i : ι) :
    Finset ι :=
  s.filter fun j => (m : ℤ) ∣ 30 * (k j - k i)

private noncomputable def rootFiberPolynomial {ι : Type*}
    (m : ℕ) (s : Finset ι) (k : ι → ℤ) (i : ι) : ℚ[X] :=
  ∑ j ∈ rootFiber m s k i, monomial (rootExponent m (k i) (k j)) 1

private theorem short_grid_root_sum_iff {ι : Type*} {m : ℕ} {ξ : ℂ}
    (hm : 0 < m) (hξ : IsPrimitiveRoot ξ (30 * m))
    (s : Finset ι) (k : ι → ℤ) (hs : s.card ≤ 6) :
    (∑ i ∈ s, (ξ ^ (30 : ℕ)) ^ k i) = 0 ↔
      ∀ i ∈ s, cyclotomic 30 ℚ ∣ rootFiberPolynomial m s k i := by
  classical
  let ζ := ξ ^ (30 : ℕ)
  let ω := ξ ^ m
  have hζ : IsPrimitiveRoot ζ m := primitive_power_left (by decide) hξ
  have hω : IsPrimitiveRoot ω 30 := primitive_power_left hm (by simpa [Nat.mul_comm] using hξ)
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hm.ne'
  let f (i : ι) := ζ ^ k i
  change (∑ i ∈ s, f i) = 0 ↔ _
  have hfm : ∀ i ∈ s, (f i) ^ m = 1 := by
    intro i _
    rw [show f i = ζ ^ k i from rfl, ← zpow_natCast, ← zpow_mul, hζ.zpow_eq_one_iff_dvd]
    exact dvd_mul_left _ _
  have hfiber (i : ι) :
      s.filter (fun j => f j ^ 30 = f i ^ 30) = rootFiber m s k i := by
    apply Finset.filter_congr
    intro j _
    simp only [f, ← zpow_natCast (ζ ^ k j) 30, ← zpow_natCast (ζ ^ k i) 30,
      ← zpow_mul, root_zpow_eq_iff hm hζ, Nat.cast_ofNat]
    rw [show k j * 30 - k i * 30 = 30 * (k j - k i) by ring]
  have hval (i : ι) :
      (∑ j ∈ rootFiber m s k i, f j) =
        f i * aeval ω (rootFiberPolynomial m s k i) := by
    simp only [rootFiberPolynomial, map_sum, aeval_monomial, map_one, one_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hd : (m : ℤ) ∣ 30 * (k j - k i) := (Finset.mem_filter.mp hj).2
    have hdiv := Int.ediv_mul_cancel hd
    have heq : ζ ^ (k j - k i) = ω ^ rootExponent m (k i) (k j) := by
      have hr := root_zpow_reduce (by decide) hω (30 * (k j - k i) / (m : ℤ))
      simp only [Nat.cast_ofNat] at hr
      rw [rootExponent, ← hr]
      change (ξ ^ (30 : ℕ)) ^ (k j - k i) =
        (ξ ^ m) ^ (30 * (k j - k i) / (m : ℤ))
      simp only [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat]
      congr 1
      linarith
    change ζ ^ k j = ζ ^ k i * ω ^ rootExponent m (k i) (k j)
    rw [← heq, ← zpow_add₀ hζ0]
    congr 1
    ring
  have hl (i : ι) :
      (∑ j ∈ rootFiber m s k i, f j) = 0 ↔
        cyclotomic 30 ℚ ∣ rootFiberPolynomial m s k i := by
    rw [hval, mul_eq_zero, or_iff_right (zpow_ne_zero _ hζ0),
      cyclotomic_eq_minpoly_rat hω (by decide)]
    constructor
    · exact minpoly.dvd ℚ ω
    · rintro ⟨Q, hQ⟩
      rw [hQ, map_mul, minpoly.aeval, zero_mul]
  rw [short_root_sum_iff_fibers m hm s f hs hfm]
  constructor
  · intro h i _
    apply (hl i).mp
    rw [← hfiber]
    exact h (f i ^ 30)
  · intro h z
    by_cases hex : ∃ i ∈ s, f i ^ 30 = z
    · obtain ⟨i, hi, rfl⟩ := hex
      rw [hfiber]
      exact (hl i).mpr (h i hi)
    · rw [Finset.filter_eq_empty_iff.mpr (fun j hj hz => hex ⟨j, hj, hz⟩)]
      simp

end A338123

namespace A338123
open OMA.S_oeis_a338123

private noncomputable def concurrenceSines (x y z : ℝ) : ℝ :=
  Real.sin (x + y - z) + Real.sin (y + z - x) + Real.sin (z + x - y)

private theorem cross_unitVector (x y : ℝ) :
    cross (unitVector x) (unitVector y) = Real.sin (y - x) := by
  simp only [cross, unitVector, Real.sin_sub]
  ring

private theorem sine_identity (x y z : ℝ) :
    Real.sin x * Real.sin ((z + 4 * Real.pi / 3) - (y + 2 * Real.pi / 3)) +
    Real.sin y * Real.sin (x - (z + 4 * Real.pi / 3)) +
    Real.sin z * Real.sin ((y + 2 * Real.pi / 3) - x) =
      Real.sin (2 * Real.pi / 3) * concurrenceSines x y z := by
  have h₁ : (z + 4 * Real.pi / 3) - (y + 2 * Real.pi / 3) =
      z - y + 2 * Real.pi / 3 := by ring
  have h₂ : x - (z + 4 * Real.pi / 3) =
      x - z + 2 * Real.pi / 3 - 2 * Real.pi := by ring
  have h₃ : (y + 2 * Real.pi / 3) - x = y - x + 2 * Real.pi / 3 := by ring
  rw [h₁, h₂, h₃, Real.sin_sub_two_pi]
  simp only [concurrenceSines, Real.sin_add, Real.sin_sub, Real.cos_sub, Real.cos_add]
  ring

private noncomputable def localAngle (n : ℕ) (i : Fin n) : ℝ :=
  2 * Real.pi * (i.val : ℝ) / (n : ℝ)

private noncomputable def radialAngle (v : Fin 3) : ℝ := 2 * Real.pi * (v.val : ℝ) / 3

private theorem direction_angles (n : ℕ) (r : Ray n) :
    direction n r = unitVector (localAngle n r.2 + radialAngle r.1) := by
  unfold direction localAngle radialAngle
  congr 1
  ring

private theorem cross_direction_start (n : ℕ) (r : Ray n) :
    cross (direction n r) (startPoint r.1) = - Real.sin (localAngle n r.2) := by
  rw [direction_angles, show startPoint r.1 = unitVector (radialAngle r.1) from rfl,
    cross_unitVector]
  rw [show radialAngle r.1 - (localAngle n r.2 + radialAngle r.1) =
    -(localAngle n r.2) by ring, Real.sin_neg]

private def onSupportingLine (n : ℕ) (r : Ray n) (p : Point) : Prop :=
  cross (direction n r) p = cross (direction n r) (startPoint r.1)

private theorem rayPoint_onSupportingLine (n : ℕ) (r : Ray n) (t : ℝ) :
    onSupportingLine n r (rayPoint n r t) := by
  unfold onSupportingLine rayPoint cross
  change (direction n r).1 * ((startPoint r.1).2 + t * (direction n r).2) -
    (direction n r).2 * ((startPoint r.1).1 + t * (direction n r).1) = _
  ring

private theorem cross_syzygy (u v w p : Point) :
    cross v w * cross u p + cross w u * cross v p + cross u v * cross w p = 0 := by
  unfold cross
  ring

private theorem compatible_third_line {n : ℕ} {i j k : Fin n} {p : Point}
    (hd : determinant n (0, i) (1, j) ≠ 0)
    (hi : onSupportingLine n (0, i) p) (hj : onSupportingLine n (1, j) p) :
    onSupportingLine n (2, k) p ↔
      concurrenceSines (localAngle n i) (localAngle n j) (localAngle n k) = 0 := by
  let u := direction n (0, i)
  let v := direction n (1, j)
  let w := direction n (2, k)
  let x := localAngle n i
  let y := localAngle n j
  let z := localAngle n k
  have hu : u = unitVector x := by
    rw [show u = direction n (0, i) from rfl, direction_angles]
    change unitVector (x + radialAngle 0) = _
    norm_num [radialAngle]
  have hv : v = unitVector (y + 2 * Real.pi / 3) := by
    rw [show v = direction n (1, j) from rfl, direction_angles]
    change unitVector (y + radialAngle 1) = _
    norm_num [radialAngle]
  have hw : w = unitVector (z + 4 * Real.pi / 3) := by
    rw [show w = direction n (2, k) from rfl, direction_angles]
    change unitVector (z + 2 * Real.pi * 2 / 3) = _
    congr 1
    ring
  have hd' : cross u v ≠ 0 := hd
  have hc : Real.sin x * cross v w + Real.sin y * cross w u + Real.sin z * cross u v =
      Real.sin (2 * Real.pi / 3) * concurrenceSines x y z := by
    rw [hu, hv, hw, cross_unitVector, cross_unitVector, cross_unitVector]
    exact sine_identity x y z
  have hsin : Real.sin (2 * Real.pi / 3) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).ne'
  unfold onSupportingLine at hi hj ⊢
  rw [cross_direction_start] at hi hj ⊢
  change cross u p = -Real.sin x at hi
  change cross v p = -Real.sin y at hj
  change cross w p = -Real.sin z ↔ concurrenceSines x y z = 0
  have hs := cross_syzygy u v w p
  rw [hi, hj] at hs
  constructor
  · intro h
    rw [h] at hs
    exact (mul_eq_zero.mp (by linarith only [hs, hc])).resolve_left hsin
  · intro h
    rw [h, mul_zero] at hc
    have hg : cross u v * (cross w p + Real.sin z) = 0 := by
      linarith only [hs, hc]
    have hzg := (mul_eq_zero.mp hg).resolve_left hd'
    linarith only [hzg]

private theorem crossing_point_eq {n : ℕ} {r s : Ray n}
    (hd : determinant n r s ≠ 0) :
    rayPoint n r (crossingParameter n r s) =
      rayPoint n s (crossingParameter n s r) := by
  let u := direction n r
  let v := direction n s
  let p := startPoint r.1
  let q := startPoint s.1
  have hdet : cross u v ≠ 0 := hd
  have hneg : cross v u = -(cross u v) := by unfold cross; ring
  change p + (cross (q - p) v / cross u v) • u =
    q + (cross (p - q) u / cross v u) • v
  rw [hneg]
  apply Prod.ext
  · change p.1 + cross (q - p) v / cross u v * u.1 =
      q.1 + cross (p - q) u / (-cross u v) * v.1
    field_simp [hdet]
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring
  · change p.2 + cross (q - p) v / cross u v * u.2 =
      q.2 + cross (p - q) u / (-cross u v) * v.2
    field_simp [hdet]
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring

private theorem crossing_third_line {n : ℕ} {i j k : Fin n}
    (hd : determinant n (0, i) (1, j) ≠ 0) :
    onSupportingLine n (2, k) (rayPoint n (0, i) (crossingParameter n (0, i) (1, j))) ↔
      concurrenceSines (localAngle n i) (localAngle n j) (localAngle n k) = 0 := by
  apply compatible_third_line hd (rayPoint_onSupportingLine _ _ _)
  rw [crossing_point_eq hd]
  exact rayPoint_onSupportingLine _ _ _

private theorem supporting_line_intersection_unique {n : ℕ} {r s : Ray n} {p q : Point}
    (hd : determinant n r s ≠ 0)
    (hpr : onSupportingLine n r p) (hps : onSupportingLine n s p)
    (hqr : onSupportingLine n r q) (hqs : onSupportingLine n s q) : p = q := by
  let u := direction n r
  let v := direction n s
  have hdet : cross u v ≠ 0 := hd
  have hu : cross u p = cross u q := hpr.trans hqr.symm
  have hv : cross v p = cross v q := hps.trans hqs.symm
  unfold cross at hu hv
  apply Prod.ext
  · have ht : cross u v * (p.1 - q.1) = 0 := by
      unfold cross
      linear_combination v.1 * hu - u.1 * hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hdet)
  · have ht : cross u v * (p.2 - q.2) = 0 := by
      unfold cross
      linear_combination v.2 * hu - u.2 * hv
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left hdet)

private theorem common_crossing_iff_sines {n : ℕ} {i j k : Fin n}
    (hij : determinant n (0, i) (1, j) ≠ 0)
    (hik : determinant n (0, i) (2, k) ≠ 0) :
    rayPoint n (0, i) (crossingParameter n (0, i) (1, j)) =
      rayPoint n (0, i) (crossingParameter n (0, i) (2, k)) ↔
      concurrenceSines (localAngle n i) (localAngle n j) (localAngle n k) = 0 := by
  rw [← crossing_third_line hij]
  have h₂ : onSupportingLine n (2, k)
      (rayPoint n (0, i) (crossingParameter n (0, i) (2, k))) := by
    rw [crossing_point_eq hik]
    exact rayPoint_onSupportingLine _ _ _
  constructor
  · intro h
    rwa [h]
  · intro h
    exact supporting_line_intersection_unique hik
      (rayPoint_onSupportingLine _ _ _) h (rayPoint_onSupportingLine _ _ _) h₂

private noncomputable def gridRoot (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))

private theorem gridRoot_mul (p m : ℕ) (hp : 0 < p) (hm : 0 < m) :
    gridRoot (p * m) ^ p = gridRoot m := by
  rw [gridRoot, gridRoot, ← Complex.exp_nat_mul, Nat.cast_mul]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  congr 1
  field_simp

private def sineIndices {n : ℕ} (i j k : Fin n) : Fin 6 → ℤ :=
  let x : ℤ := i.val
  let y : ℤ := j.val
  let z : ℤ := k.val
  ![2 * (x + y - z), n - 2 * (x + y - z),
    2 * (y + z - x), n - 2 * (y + z - x),
    2 * (z + x - y), n - 2 * (z + x - y)]

private theorem euler_sine_pair (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) +
      Complex.exp (((Real.pi - x : ℝ) : ℂ) * Complex.I) =
      2 * (Real.sin x : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_sub, Real.sin_pi_sub,
    Complex.ofReal_neg]
  ring

private theorem gridRoot_sine_pair (n : ℕ) (hn : 0 < n) (b : ℤ) :
    gridRoot (2 * n) ^ (2 * b) + gridRoot (2 * n) ^ ((n : ℤ) - 2 * b) =
      2 * (Real.sin (2 * Real.pi * b / n) : ℂ) * Complex.I := by
  rw [gridRoot, ← Complex.exp_int_mul, ← Complex.exp_int_mul]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h₁ : ((2 * b : ℤ) : ℂ) * (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) =
      ((2 * Real.pi * b / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
  have h₂ : (((n : ℤ) - 2 * b : ℤ) : ℂ) *
      (2 * Real.pi * Complex.I / ((2 * n : ℕ) : ℂ)) =
      ((Real.pi - 2 * Real.pi * b / n : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [h₁, h₂, euler_sine_pair]

private theorem sum_gridRoot_sineIndices {n : ℕ} (hn : 0 < n) (i j k : Fin n) :
    (∑ t : Fin 6, gridRoot (2 * n) ^ sineIndices i j k t) =
      2 * (concurrenceSines (localAngle n i) (localAngle n j) (localAngle n k) : ℂ) *
        Complex.I := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, sineIndices,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  have ha (u v w : Fin n) : 2 * Real.pi * (((u.val : ℤ) + v.val - w.val : ℤ) : ℝ) / n =
      localAngle n u + localAngle n v - localAngle n w := by
    push_cast
    unfold localAngle
    ring
  rw [show ∀ a b c d e f : ℂ, a + (b + (c + (d + (e + f)))) =
    (a + b) + (c + d) + (e + f) by intros; ring,
    gridRoot_sine_pair n hn, gridRoot_sine_pair n hn, gridRoot_sine_pair n hn, ha, ha, ha]
  simp only [concurrenceSines, Complex.ofReal_add]
  ring

private theorem unitVector_eq_angle {x y : ℝ} :
    unitVector x = unitVector y ↔ ∃ l : ℤ, x = y + l * (2 * Real.pi) := by
  have heq :
      unitVector x = unitVector y ↔
        Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    constructor
    · intro h
      have hc : Real.cos x = Real.cos y := congrArg Prod.fst h
      have hs : Real.sin x = Real.sin y := congrArg Prod.snd h
      rw [hc, hs]
    · intro h
      apply Prod.ext
      · simpa only [unitVector, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          sub_zero, add_zero] using congrArg Complex.re h
      · simpa only [unitVector, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          mul_one, zero_add, add_zero] using congrArg Complex.im h
  rw [heq, Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    simpa [Complex.mul_im, Complex.add_im, Complex.mul_re, mul_assoc] using
      congrArg Complex.im hl
  · rintro ⟨l, hl⟩
    refine ⟨l, ?_⟩
    rw [hl]
    push_cast
    ring

private theorem start_chord (v w : Fin 3) :
    startPoint w - startPoint v =
      (2 * Real.sin ((radialAngle w - radialAngle v) / 2)) •
        unitVector ((radialAngle w + radialAngle v) / 2 + Real.pi / 2) := by
  change unitVector (radialAngle w) - unitVector (radialAngle v) = _
  let a := (radialAngle w + radialAngle v) / 2
  let b := (radialAngle w - radialAngle v) / 2
  change _ = (2 * Real.sin b) • unitVector (a + Real.pi / 2)
  have hw : radialAngle w = a + b := by dsimp [a, b]; ring
  have hv : radialAngle v = a - b := by dsimp [a, b]; ring
  rw [hw, hv]
  apply Prod.ext
  · change Real.cos (a + b) - Real.cos (a - b) =
      2 * Real.sin b * Real.cos (a + Real.pi / 2)
    rw [Real.cos_add_pi_div_two, Real.cos_add, Real.cos_sub]
    ring
  · change Real.sin (a + b) - Real.sin (a - b) =
      2 * Real.sin b * Real.sin (a + Real.pi / 2)
    rw [Real.sin_add_pi_div_two, Real.sin_add, Real.sin_sub]
    ring

private def sideDigit (v w : Fin 3) : ℕ :=
  if w.val = (v.val + 1) % 3 then 5 else 7

private theorem sideDigit_cases (v w : Fin 3) : sideDigit v w = 5 ∨ sideDigit v w = 7 := by
  unfold sideDigit
  split <;> simp

private theorem sideDigit_exists (v : Fin 3) :
    (∃ w : Fin 3, w ≠ v ∧ sideDigit v w = 5) ∧
      (∃ w : Fin 3, w ≠ v ∧ sideDigit v w = 7) := by
  revert v
  decide

private noncomputable def sideAngle (v w : Fin 3) : ℝ :=
  radialAngle v + 2 * Real.pi * (sideDigit v w : ℝ) / 12

private theorem side_angle_eq (v w : Fin 3) (hvw : v ≠ w) :
    if v.val < w.val then
      (radialAngle w + radialAngle v) / 2 + Real.pi / 2 = sideAngle v w
    else
      (radialAngle w + radialAngle v) / 2 + Real.pi / 2 + Real.pi = sideAngle v w := by
  have hcheck : ∀ (v w : Fin 3), v ≠ w →
      (if v.val < w.val then 2 * (w.val + v.val) + 3 else 2 * (w.val + v.val) + 9) =
        4 * v.val + sideDigit v w := by decide
  have hnum := hcheck v w hvw
  unfold sideAngle radialAngle
  split_ifs with h
  · simp only [h, if_true] at hnum
    have hreal : 2 * ((w.val : ℝ) + v.val) + 3 = 4 * (v.val : ℝ) + sideDigit v w := by
      exact_mod_cast hnum
    linarith only [congrArg (fun t : ℝ => t * Real.pi) hreal]
  · simp only [h, if_false] at hnum
    have hreal : 2 * ((w.val : ℝ) + v.val) + 9 = 4 * (v.val : ℝ) + sideDigit v w := by
      exact_mod_cast hnum
    linarith only [congrArg (fun t : ℝ => t * Real.pi) hreal]

private theorem positive_start_chord (v w : Fin 3) (hvw : v ≠ w) :
    ∃ t : ℝ, 0 < t ∧ startPoint w - startPoint v = t • unitVector (sideAngle v w) := by
  let b := (radialAngle w - radialAngle v) / 2
  let a := (radialAngle w + radialAngle v) / 2 + Real.pi / 2
  have ha : (if v.val < w.val then a else a + Real.pi) = sideAngle v w := by
    by_cases h : v.val < w.val <;> simpa only [h, if_true, if_false, a] using side_angle_eq v w hvw
  have hc : startPoint w - startPoint v = (2 * Real.sin b) • unitVector a := start_chord v w
  have hvlt : (v.val : ℝ) < 3 := by exact_mod_cast v.isLt
  have hwlt : (w.val : ℝ) < 3 := by exact_mod_cast w.isLt
  have hv0 : (0 : ℝ) ≤ v.val := by positivity
  have hw0 : (0 : ℝ) ≤ w.val := by positivity
  by_cases hvw' : v.val < w.val
  · have h : (v.val : ℝ) < w.val := by exact_mod_cast hvw'
    have hb0 : 0 < b := by
      dsimp [b, radialAngle]
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr h)]
    have hbπ : b < Real.pi := by
      dsimp [b, radialAngle]
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hwlt), mul_nonneg Real.pi_pos.le hv0]
    refine ⟨2 * Real.sin b, mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hb0 hbπ), ?_⟩
    simp only [hvw', if_true] at ha
    rwa [ha] at hc
  · have hlt : w.val < v.val :=
      lt_of_le_of_ne (Nat.le_of_not_gt hvw') (fun h => hvw (Fin.ext h.symm))
    have h : (w.val : ℝ) < v.val := by exact_mod_cast hlt
    have hb0 : 0 < -b := by
      dsimp [b, radialAngle]
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr h)]
    have hbπ : -b < Real.pi := by
      dsimp [b, radialAngle]
      nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hvlt), mul_nonneg Real.pi_pos.le hw0]
    refine ⟨2 * Real.sin (-b), mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi hb0 hbπ), ?_⟩
    simp only [hvw', if_false] at ha
    rw [← ha, hc, Real.sin_neg]
    have hflip : unitVector (a + Real.pi) = -(unitVector a) := by
      apply Prod.ext
      · exact Real.cos_add_pi a
      · exact Real.sin_add_pi a
    rw [hflip, mul_neg, neg_smul, smul_neg, neg_neg]

private theorem unitVector_smul_eq_of_pos {s t x y : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : s • unitVector x = t • unitVector y) : unitVector x = unitVector y := by
  have hnorm (c θ : ℝ) :
      (c • unitVector θ).1 ^ 2 + (c • unitVector θ).2 ^ 2 = c ^ 2 := by
    change (c * Real.cos θ) ^ 2 + (c * Real.sin θ) ^ 2 = c ^ 2
    calc
      _ = c ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  have hh := congrArg (fun p : Point => p.1 ^ 2 + p.2 ^ 2) h
  change (s • unitVector x).1 ^ 2 + (s • unitVector x).2 ^ 2 =
    (t • unitVector y).1 ^ 2 + (t • unitVector y).2 ^ 2 at hh
  rw [hnorm, hnorm] at hh
  have hst : s = t := by
    have hz : (s - t) * (s + t) = 0 := by linarith only [hh]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (add_pos hs ht).ne')
  rw [← hst] at h
  apply Prod.ext
  · exact mul_left_cancel₀ hs.ne' (congrArg Prod.fst h)
  · exact mul_left_cancel₀ hs.ne' (congrArg Prod.snd h)

private theorem ray_hits_start_iff {n : ℕ} (hn : 0 < n) (r : Ray n) (w : Fin 3)
    (hw : r.1 ≠ w) :
    (∃ t : ℝ, 0 < t ∧ rayPoint n r t = startPoint w) ↔
      12 * r.2.val = sideDigit r.1 w * n := by
  obtain ⟨s, hs, hside⟩ := positive_start_chord r.1 w hw
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hiR : (r.2.val : ℝ) < n := by exact_mod_cast r.2.isLt
  have hfrac0 : 0 ≤ (r.2.val : ℝ) / n := by positivity
  have hfrac1 : (r.2.val : ℝ) / n < 1 := (div_lt_one hnR).mpr hiR
  have hdigit : 0 < (sideDigit r.1 w : ℝ) / 12 ∧ (sideDigit r.1 w : ℝ) / 12 < 1 := by
    rcases sideDigit_cases r.1 w with h | h <;> rw [h] <;> norm_num
  constructor
  · rintro ⟨t, ht, hp⟩
    have he : t • direction n r = startPoint w - startPoint r.1 :=
      eq_sub_iff_add_eq.mpr (by simpa [rayPoint, add_comm] using hp)
    rw [hside, direction_angles] at he
    obtain ⟨l, hl⟩ := unitVector_eq_angle.mp (unitVector_smul_eq_of_pos ht hs he)
    have hfrac : (r.2.val : ℝ) / n = (sideDigit r.1 w : ℝ) / 12 + l := by
      apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
      dsimp [localAngle, sideAngle] at hl
      linear_combination hl
    have hlLow : (-1 : ℝ) < l := by linarith only [hfrac, hfrac0, hdigit.2]
    have hlHigh : (l : ℝ) < 1 := by linarith only [hfrac, hfrac1, hdigit.1]
    have hlLow' : (-1 : ℤ) < l := by exact_mod_cast hlLow
    have hlHigh' : l < 1 := by exact_mod_cast hlHigh
    have hl0 : l = 0 := by omega
    rw [hl0, Int.cast_zero, add_zero] at hfrac
    have hz := (div_eq_div_iff hnR.ne' (by norm_num : (12 : ℝ) ≠ 0)).mp hfrac
    rw [mul_comm (r.2.val : ℝ) 12] at hz
    exact_mod_cast hz
  · intro hz
    have hzR : (r.2.val : ℝ) * 12 = (sideDigit r.1 w : ℝ) * n := by
      rw [mul_comm (r.2.val : ℝ)]
      exact_mod_cast hz
    have hfrac := (div_eq_div_iff hnR.ne' (by norm_num : (12 : ℝ) ≠ 0)).mpr hzR
    have hangle : direction n r = unitVector (sideAngle r.1 w) := by
      rw [direction_angles]
      congr 1
      unfold localAngle sideAngle
      linear_combination (2 * Real.pi) * hfrac
    refine ⟨s, hs, ?_⟩
    rw [rayPoint, hangle, ← hside, add_sub_cancel]

private theorem ray_stops_iff {n : ℕ} (hn : 0 < n) (r : Ray n) :
    ¬ escapes n r ↔ 12 * r.2.val = 5 * n ∨ 12 * r.2.val = 7 * n := by
  classical
  unfold escapes
  push Not
  constructor
  · rintro ⟨w, t, hw, ht, hr⟩
    have he := (ray_hits_start_iff hn r w hw.symm).mp ⟨t, ht, hr⟩
    rcases sideDigit_cases r.1 w with h | h <;> rw [h] at he
    · exact Or.inl he
    · exact Or.inr he
  · intro he
    obtain ⟨⟨w₅, hw₅, h₅⟩, ⟨w₇, hw₇, h₇⟩⟩ := sideDigit_exists r.1
    rcases he with he | he
    · obtain ⟨t, ht, hp⟩ := (ray_hits_start_iff hn r w₅ hw₅.symm).mpr (by rwa [h₅])
      exact ⟨w₅, t, hw₅, ht, hp⟩
    · obtain ⟨t, ht, hp⟩ := (ray_hits_start_iff hn r w₇ hw₇.symm).mpr (by rwa [h₇])
      exact ⟨w₇, t, hw₇, ht, hp⟩

private theorem card_boundary_vertices {n : ℕ} (hn : 0 < n) :
    (boundaryVertices n).card = 3 * n - if 12 ∣ n then 6 else 0 := by
  classical
  by_cases hdiv : 12 ∣ n
  · obtain ⟨m, rfl⟩ := hdiv
    have hm : 0 < m := by omega
    let i₅ : Fin (12 * m) := ⟨5 * m, by omega⟩
    let i₇ : Fin (12 * m) := ⟨7 * m, by omega⟩
    let f : Fin 3 × Bool → Ray (12 * m) :=
      fun p => (p.1, if p.2 then i₇ else i₅)
    have hne : i₅ ≠ i₇ := by
      intro h
      have hval : 5 * m = 7 * m := congrArg Fin.val h
      omega
    have hf : Function.Injective f := by
      rintro ⟨v, b⟩ ⟨w, c⟩ h
      apply Prod.ext
      · change v = w
        exact congrArg (fun p : Ray (12 * m) => p.1) h
      · have hi := congrArg Prod.snd h
        cases b <;> cases c <;> simp_all [f, Ne.symm hne]
    let stop := (Finset.univ : Finset (Ray (12 * m))).filter fun r => ¬ escapes (12 * m) r
    have hstop : stop = Finset.univ.image f := by
      ext r
      simp only [stop, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        ray_stops_iff hn]
      constructor
      · rintro (h | h)
        · refine ⟨(r.1, false), ?_⟩
          apply Prod.ext
          · rfl
          · change i₅ = r.2
            apply Fin.ext
            change 5 * m = r.2.val
            omega
        · refine ⟨(r.1, true), ?_⟩
          apply Prod.ext
          · rfl
          · change i₇ = r.2
            apply Fin.ext
            change 7 * m = r.2.val
            omega
      · rintro ⟨⟨v, b⟩, rfl⟩
        cases b
        · left
          change 12 * (5 * m) = 5 * (12 * m)
          omega
        · right
          change 12 * (7 * m) = 7 * (12 * m)
          omega
    have hcard : stop.card = 6 := by
      rw [hstop, Finset.card_image_of_injective _ hf]
      decide
    have htotal : (boundaryVertices (12 * m)).card + stop.card = 3 * (12 * m) := by
      simpa only [boundaryVertices, stop, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin] using
        (Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Ray (12 * m)))) (escapes (12 * m)))
    rw [hcard] at htotal
    rw [if_pos ⟨m, rfl⟩]
    omega
  · rw [if_neg hdiv, Nat.sub_zero, boundaryVertices]
    rw [Finset.filter_eq_self.mpr]
    · simp
    · intro r _
      by_contra h
      have hdvd := (ray_stops_iff hn r).mp h
      apply hdiv
      rcases hdvd with he | he
      · exact (by decide : Nat.Coprime 12 5).dvd_of_dvd_mul_left ⟨r.2.val, he.symm⟩
      · exact (by decide : Nat.Coprime 12 7).dvd_of_dvd_mul_left ⟨r.2.val, he.symm⟩

end A338123

namespace A338123
open OMA.S_oeis_a338123 Polynomial

private theorem common_crossing_iff_cyclotomic {n : ℕ} {i j k : Fin n}
    (hn : 0 < n)
    (hij : determinant n (0, i) (1, j) ≠ 0)
    (hik : determinant n (0, i) (2, k) ≠ 0) :
    rayPoint n (0, i) (crossingParameter n (0, i) (1, j)) =
      rayPoint n (0, i) (crossingParameter n (0, i) (2, k)) ↔
      ∀ t : Fin 6, cyclotomic 30 ℚ ∣
        rootFiberPolynomial (2 * n) Finset.univ (sineIndices i j k) t := by
  have hm : 0 < 2 * n := Nat.mul_pos (by decide) hn
  have hp : 0 < 30 * (2 * n) := Nat.mul_pos (by decide) hm
  have hz : IsPrimitiveRoot (gridRoot (30 * (2 * n))) (30 * (2 * n)) :=
    Complex.isPrimitiveRoot_exp _ hp.ne'
  have h := short_grid_root_sum_iff hm hz (Finset.univ : Finset (Fin 6))
    (sineIndices i j k) (by simp)
  rw [gridRoot_mul 30 (2 * n) (by decide) hm, sum_gridRoot_sineIndices hn] at h
  simpa [common_crossing_iff_sines hij hik] using h

end A338123

namespace A338123
open OMA.S_oeis_a338123

private theorem sin_pos_on_turn {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2 * Real.pi) :
    0 < Real.sin x ↔ 0 < x ∧ x < Real.pi := by
  constructor
  · intro hs
    have h0 : 0 < x := by
      by_contra h
      have hz : x = 0 := by linarith
      simp [hz] at hs
    refine ⟨h0, ?_⟩
    by_contra h
    have hh := Real.sin_nonneg_of_nonneg_of_le_pi
      (show 0 ≤ x - Real.pi by linarith) (show x - Real.pi ≤ Real.pi by linarith)
    rw [show x = (x - Real.pi) + Real.pi by ring, Real.sin_add_pi] at hs
    linarith
  · rintro ⟨h0, hp⟩
    exact Real.sin_pos_of_pos_of_lt_pi h0 hp

private theorem sin_neg_on_turn {x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2 * Real.pi) :
    Real.sin x < 0 ↔ Real.pi < x := by
  constructor
  · intro hs
    by_contra h
    have hh := Real.sin_nonneg_of_nonneg_of_le_pi hx0 (le_of_not_gt h)
    linarith
  · intro h
    have hh := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < x - Real.pi by linarith) (show x - Real.pi < Real.pi by linarith)
    rw [show x = (x - Real.pi) + Real.pi by ring, Real.sin_add_pi]
    linarith

private theorem positive_sine_ratios_iff {x y : ℝ}
    (hx₀ : 0 ≤ x) (hx₂ : x < 2 * Real.pi) (hy₀ : 0 ≤ y) (hy₂ : y < 2 * Real.pi) :
    (0 < Real.sin y / Real.sin (y - x) ∧ 0 < Real.sin x / Real.sin (y - x)) ↔
      (0 < x ∧ x < y ∧ y < Real.pi) ∨ (Real.pi < y ∧ y < x ∧ x < 2 * Real.pi) := by
  simp only [div_pos_iff, sin_pos_on_turn hx₀ hx₂, sin_pos_on_turn hy₀ hy₂,
    sin_neg_on_turn hx₀ hx₂, sin_neg_on_turn hy₀ hy₂]
  constructor
  · rintro ⟨hy | hy, hx | hx⟩
    · refine Or.inl ⟨hx.1.1, ?_, hy.1.2⟩
      by_contra h
      have hh := Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (show y - x ≤ 0 by linarith [le_of_not_gt h])
        (show -Real.pi ≤ y - x by linarith [hx.1.2, hy.1.1])
      linarith [hy.2]
    · linarith [hy.2, hx.2]
    · linarith [hy.2, hx.2]
    · refine Or.inr ⟨hy.1, ?_, hx₂⟩
      by_contra h
      have hh := Real.sin_nonneg_of_nonneg_of_le_pi
        (show 0 ≤ y - x by linarith [le_of_not_gt h])
        (show y - x ≤ Real.pi by linarith [hy₂, hx.1])
      linarith [hy.2]
  · rintro (⟨hx, hxy, hy⟩ | ⟨hy, hyx, hx⟩)
    · have hd := Real.sin_pos_of_pos_of_lt_pi
        (show 0 < y - x by linarith) (show y - x < Real.pi by linarith)
      exact ⟨Or.inl ⟨⟨by linarith, hy⟩, hd⟩, Or.inl ⟨⟨hx, by linarith⟩, hd⟩⟩
    · have hd := Real.sin_neg_of_neg_of_neg_pi_lt
        (show y - x < 0 by linarith) (show -Real.pi < y - x by linarith)
      exact ⟨Or.inr ⟨hy, hd⟩, Or.inr ⟨by linarith, hd⟩⟩

private theorem positive_crossing_parameters_iff {n : ℕ} {r s : Ray n} {b x y L : ℝ}
    (hL : 0 < L) (hchord : startPoint s.1 - startPoint r.1 = L • unitVector b)
    (hr : direction n r = unitVector (b + x)) (hs : direction n s = unitVector (b + y))
    (hx₀ : 0 ≤ x) (hx₂ : x < 2 * Real.pi) (hy₀ : 0 ≤ y) (hy₂ : y < 2 * Real.pi) :
    (0 < crossingParameter n r s ∧ 0 < crossingParameter n s r) ↔
      (0 < x ∧ x < y ∧ y < Real.pi) ∨ (Real.pi < y ∧ y < x ∧ x < 2 * Real.pi) := by
  have hc (u v : ℝ) : cross (unitVector (b + u)) (unitVector (b + v)) =
      Real.sin (v - u) := by
    rw [cross, unitVector, unitVector, Real.sin_sub]
    have h := Real.sin_sub (b + v) (b + u)
    rw [show b + v - (b + u) = v - u by ring, Real.sin_sub] at h
    linear_combination -h
  have hscale (t : ℝ) (u v : Point) : cross (t • u) v = t * cross u v := by
    unfold cross
    change t * u.1 * v.2 - t * u.2 * v.1 = _
    ring
  have hdet : determinant n r s = Real.sin (y - x) := by rw [determinant, hr, hs, hc]
  have hdet' : determinant n s r = -Real.sin (y - x) := by
    rw [determinant, hs, hr, hc, show x - y = -(y - x) by ring, Real.sin_neg]
  have hb : unitVector b = unitVector (b + 0) := by rw [add_zero]
  have hh (v : ℝ) : cross (unitVector b) (unitVector (b + v)) = Real.sin v := by
    rw [hb, hc, sub_zero]
  have hab : startPoint r.1 - startPoint s.1 = (-L) • unitVector b := by
    rw [neg_smul, ← hchord]
    abel
  have hp : crossingParameter n r s = L * (Real.sin y / Real.sin (y - x)) := by
    rw [crossingParameter, hdet, hchord, hs, hscale, hh, mul_div_assoc]
  have hq : crossingParameter n s r = L * (Real.sin x / Real.sin (y - x)) := by
    rw [crossingParameter, hdet', hab, hr, hscale, hh, neg_mul, neg_div_neg_eq, mul_div_assoc]
  rw [hp, hq, mul_pos_iff_of_pos_left hL, mul_pos_iff_of_pos_left hL]
  exact positive_sine_ratios_iff hx₀ hx₂ hy₀ hy₂

end A338123

namespace A338123
open OMA.S_oeis_a338123

private def pairOffset {n : ℕ} (d : ℤ) (i : Fin n) : ℤ :=
  (12 * (i.val : ℤ) - d * n) % (12 * (n : ℤ))

private theorem pair_offset_bounds {n : ℕ} (hn : 0 < n) (d : ℤ) (i : Fin n) :
    0 ≤ pairOffset d i ∧ pairOffset d i < 12 * (n : ℤ) := by
  have hp : 0 < 12 * (n : ℤ) := by positivity
  exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩

private theorem pair_offset_angle {n : ℕ} (hn : 0 < n) (d : ℤ) (i : Fin n) :
    ∃ q : ℤ, localAngle n i - 2 * Real.pi * (d : ℝ) / 12 =
      (2 * Real.pi / (12 * n)) * (pairOffset d i : ℝ) + q * (2 * Real.pi) := by
  let k : ℤ := 12 * (i.val : ℤ) - d * n
  let m : ℤ := 12 * (n : ℤ)
  refine ⟨k / m, ?_⟩
  have he := Int.emod_add_mul_ediv k m
  have hreal := congrArg (fun z : ℤ => (z : ℝ)) he
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast at hreal
  change (pairOffset d i : ℝ) + ((12 * (n : ℤ) : ℤ) : ℝ) * (↑(k / m) : ℝ) =
    ((12 * (i.val : ℤ) - d * n : ℤ) : ℝ) at hreal
  push_cast at hreal
  calc
    _ = (2 * Real.pi / (12 * n)) * (12 * i.val - (d : ℝ) * n) := by
      unfold localAngle
      field_simp [hn'] <;> ring
    _ = (2 * Real.pi / (12 * n)) *
          ((pairOffset d i : ℝ) + 12 * n * (↑(k / m) : ℝ)) :=
      congrArg (fun t : ℝ => (2 * Real.pi / (12 * n)) * t) hreal.symm
    _ = _ := by field_simp [hn'] <;> ring

private theorem cyclic_pair_positive_iff {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    (0 < crossingParameter n (0, i) (1, j) ∧ 0 < crossingParameter n (1, j) (0, i)) ↔
      (0 < pairOffset 5 i ∧ pairOffset 5 i < pairOffset 1 j ∧
        pairOffset 1 j < 6 * (n : ℤ)) ∨
      (6 * (n : ℤ) < pairOffset 1 j ∧ pairOffset 1 j < pairOffset 5 i ∧
        pairOffset 5 i < 12 * (n : ℤ)) := by
  let B := 2 * Real.pi * 5 / 12
  let c := 2 * Real.pi / (12 * (n : ℝ))
  have hc : 0 < c := by positivity
  obtain ⟨L, hL, hchord⟩ := positive_start_chord (0 : Fin 3) 1 (by decide)
  have hB : sideAngle (0 : Fin 3) 1 = B := by norm_num [sideAngle, sideDigit, radialAngle, B]
  rw [hB] at hchord
  obtain ⟨u, hu⟩ := pair_offset_angle hn 5 i
  obtain ⟨v, hv⟩ := pair_offset_angle hn 1 j
  have hi : direction n (0, i) = unitVector (B + c * (pairOffset 5 i : ℝ)) := by
    rw [direction_angles, unitVector_eq_angle]
    refine ⟨u, ?_⟩
    change localAngle n i + radialAngle 0 = _
    norm_num [radialAngle] at hu ⊢
    dsimp [B, c]
    linarith only [hu]
  have hj : direction n (1, j) = unitVector (B + c * (pairOffset 1 j : ℝ)) := by
    rw [direction_angles, unitVector_eq_angle]
    refine ⟨v, ?_⟩
    change localAngle n j + radialAngle 1 = _
    norm_num [radialAngle] at hv ⊢
    dsimp [B, c]
    linarith only [hv]
  have hhalf : Real.pi = c * ((6 * (n : ℤ) : ℤ) : ℝ) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [c]
    push_cast
    field_simp <;> norm_num
  have hfull : 2 * Real.pi = c * ((12 * (n : ℤ) : ℤ) : ℝ) := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [c]
    push_cast
    field_simp
  have hcmp (a b : ℤ) : c * (a : ℝ) < c * (b : ℝ) ↔ a < b := by
    rw [mul_lt_mul_iff_of_pos_left hc]
    exact_mod_cast (Iff.rfl : a < b ↔ a < b)
  have hzero : (0 : ℝ) = c * (0 : ℤ) := by simp
  have hib := pair_offset_bounds hn 5 i
  have hjb := pair_offset_bounds hn 1 j
  have h := positive_crossing_parameters_iff (r := (0, i)) (s := (1, j)) hL hchord hi hj
    (mul_nonneg hc.le (by exact_mod_cast hib.1)) (hfull ▸ (hcmp _ _).mpr hib.2)
    (mul_nonneg hc.le (by exact_mod_cast hjb.1)) (hfull ▸ (hcmp _ _).mpr hjb.2)
  rw [h]
  rw [hfull, hhalf, hzero]
  simp only [hcmp]

end A338123

namespace A338123
open OMA.S_oeis_a338123

deriving instance DecidableEq for QuadraticRow

private def periodRow (r : ℕ) : QuadraticRow :=
  (quadraticRows.find? fun row => decide (r % row.modulus ∈ row.residues)).getD
    ⟨120, [], 0, 0⟩

private theorem periodRow_spec (r : Fin 120) :
    periodRow r.val ∈ quadraticRows ∧
      r.val % (periodRow r.val).modulus ∈ (periodRow r.val).residues := by
  revert r
  decide

private theorem row_modulus_dvd {row : QuadraticRow} (h : row ∈ quadraticRows) :
    row.modulus ∣ 120 := by
  simp only [quadraticRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private def shiftedRow (r k : ℕ) : QuadraticRow := periodRow ((r + (120 - k)) % 120)

private def shiftConstant (r k : ℕ) : ℤ :=
  3 * (k : ℤ) ^ 2 - (shiftedRow r k).linear * (k : ℤ) + (shiftedRow r k).constant

private theorem shift_identities (r : Fin 120) :
    (periodRow r.val).linear =
      -(shiftedRow r.val 4).linear + (shiftedRow r.val 12).linear +
      (shiftedRow r.val 16).linear + (shiftedRow r.val 60).linear +
      (shiftedRow r.val 64).linear - (shiftedRow r.val 72).linear -
      (shiftedRow r.val 76).linear ∧
    (periodRow r.val).constant =
      8640 - shiftConstant r.val 4 + shiftConstant r.val 12 +
      shiftConstant r.val 16 + shiftConstant r.val 60 +
      shiftConstant r.val 64 - shiftConstant r.val 72 - shiftConstant r.val 76 := by
  revert r
  decide

private theorem period_quad {n : ℕ} (h : quadraticTableHolds n) :
    4 * (a n : ℤ) = 3 * (n : ℤ) ^ 2 +
      (periodRow (n % 120)).linear * (n : ℤ) + (periodRow (n % 120)).constant := by
  have hr := periodRow_spec ⟨n % 120, Nat.mod_lt _ (by decide)⟩
  apply h _ hr.1
  rw [← Nat.mod_mod_of_dvd n (row_modulus_dvd hr.1)]
  exact hr.2

private theorem period_shift {n k : ℕ} (hk : k ≤ 120) (hkn : k ≤ n) :
    (n - k) % 120 = (n % 120 + (120 - k)) % 120 := by
  omega

private theorem shifted_quad {n k : ℕ} (hk : k ≤ 120) (hkn : k ≤ n)
    (h : quadraticTableHolds (n - k)) :
    4 * (a (n - k) : ℤ) =
      3 * ((n : ℤ) - (k : ℤ)) ^ 2 +
      (shiftedRow (n % 120) k).linear * ((n : ℤ) - (k : ℤ)) +
      (shiftedRow (n % 120) k).constant := by
  simpa only [period_shift hk hkn, Nat.cast_sub hkn, shiftedRow] using period_quad h

private theorem recurrence_of_quadratic
    (hq : ∀ n : ℕ, 3 ≤ n → quadraticTableHolds n) (n : ℕ) (hn : 78 < n) :
    (a n : ℤ) = 2160 - (a (n - 4) : ℤ) + (a (n - 12) : ℤ) +
      (a (n - 16) : ℤ) + (a (n - 60) : ℤ) + (a (n - 64) : ℤ) -
      (a (n - 72) : ℤ) - (a (n - 76) : ℤ) := by
  have h0 := period_quad (hq n (by omega))
  have h4 := shifted_quad (k := 4) (by decide) (by omega) (hq (n - 4) (by omega))
  have h12 := shifted_quad (k := 12) (by decide) (by omega) (hq (n - 12) (by omega))
  have h16 := shifted_quad (k := 16) (by decide) (by omega) (hq (n - 16) (by omega))
  have h60 := shifted_quad (k := 60) (by decide) (by omega) (hq (n - 60) (by omega))
  have h64 := shifted_quad (k := 64) (by decide) (by omega) (hq (n - 64) (by omega))
  have h72 := shifted_quad (k := 72) (by decide) (by omega) (hq (n - 72) (by omega))
  have h76 := shifted_quad (k := 76) (by decide) (by omega) (hq (n - 76) (by omega))
  obtain ⟨hlinear, hconstant⟩ := shift_identities ⟨n % 120, Nat.mod_lt _ (by decide)⟩
  change (periodRow (n % 120)).linear = _ at hlinear
  change (periodRow (n % 120)).constant = _ at hconstant
  simp only [shiftConstant] at hconstant
  have hRec :
      4 * ((a n : ℤ) - (2160 - (a (n - 4) : ℤ) + (a (n - 12) : ℤ) +
        (a (n - 16) : ℤ) + (a (n - 60) : ℤ) + (a (n - 64) : ℤ) -
        (a (n - 72) : ℤ) - (a (n - 76) : ℤ))) = 0 := by
    linear_combination h0 + h4 - h12 - h16 - h60 - h64 + h72 + h76 +
      (n : ℤ) * hlinear + hconstant
  omega

end A338123


namespace A338123

private def pairedRoot (z : Fin 3 → ℂ) (p : Fin 3 × Bool) : ℂ :=
  if p.2 then z p.1 else -star (z p.1)

private theorem pairedRoot_reflect (z : Fin 3 → ℂ) (i : Fin 3) (b : Bool) :
    pairedRoot z (i, !b) = -star (pairedRoot z (i, b)) := by
  cases b <;> simp [pairedRoot]

private theorem pairedRoot_unit (z : Fin 3 → ℂ)
    (hu : ∀ i, z i * star (z i) = 1) (i : Fin 3) (b : Bool) :
    pairedRoot z (i, b) * star (pairedRoot z (i, b)) = 1 := by
  cases b
  · simpa only [pairedRoot, Bool.false_eq_true, if_false, star_neg, star_star,
      neg_mul_neg] using (mul_comm _ _).trans (hu i)
  · simpa [pairedRoot] using hu i

private theorem three_unit_sum_cubes {a b c : ℂ}
    (ha : a * star a = 1) (hb : b * star b = 1) (hc : c * star c = 1)
    (hz : a + b + c = 0) : a ^ 3 = b ^ 3 ∧ b ^ 3 = c ^ 3 := by
  have hs := congrArg star hz
  simp only [star_add, star_zero] at hs
  have hp : a * b + b * c + c * a = 0 := by
    linear_combination a * b * c * hs - b * c * ha - a * c * hb - a * b * hc
  constructor
  · linear_combination (a ^ 2 - b ^ 2) * hz - (a - b) * hp
  · linear_combination (b ^ 2 - c ^ 2) * hz - (b - c) * hp

private theorem third_fin_three (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧ Finset.univ = ({i, j, k} : Finset (Fin 3)) := by
  revert i j
  decide

private theorem sum_three_named {α : Type*} [AddCommMonoid α] (g : Fin 3 → α)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hijk : Finset.univ = ({i, j, k} : Finset (Fin 3))) :
    ∑ v, g v = g i + g j + g k := by
  rw [hijk]
  simp [Finset.sum_insert, hij, hik, hjk, add_assoc]

private theorem sum_pairedRoot (z : Fin 3 → ℂ) :
    (∑ p : Fin 3 × Bool, pairedRoot z p) =
      ∑ i : Fin 3, (z i - star (z i)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [pairedRoot, sub_eq_add_neg]

private theorem no_cross_pair_cancellation (z : Fin 3 → ℂ)
    (hne : ∀ i, z i - star (z i) ≠ 0)
    (hz : ∑ p : Fin 3 × Bool, pairedRoot z p = 0)
    {i j : Fin 3} (hij : i ≠ j) (b c : Bool) :
    pairedRoot z (i, b) + pairedRoot z (j, c) ≠ 0 := by
  intro h
  have href : pairedRoot z (i, !b) + pairedRoot z (j, !c) = 0 := by
    rw [pairedRoot_reflect, pairedRoot_reflect, ← neg_add, ← star_add, h, star_zero, neg_zero]
  have hp (k : Fin 3) (d : Bool) :
      pairedRoot z (k, d) + pairedRoot z (k, !d) = z k - star (z k) := by
    cases d <;> simp [pairedRoot, sub_eq_add_neg, add_comm]
  obtain ⟨k, hik, hjk, hijk⟩ := third_fin_three i j hij
  rw [sum_pairedRoot, sum_three_named _ hij hik hjk hijk, ← hp i b, ← hp j c] at hz
  exact hne k (by linear_combination hz - h - href)

private theorem pairedRoot_cases (n : ℕ) (hn : 0 < n) (z : Fin 3 → ℂ)
    (hroot : ∀ i, z i ^ (2 * n) = 1) (hu : ∀ i, z i * star (z i) = 1)
    (hz : ∑ p : Fin 3 × Bool, pairedRoot z p = 0) :
    (∃ i, z i - star (z i) = 0) ∨ (∀ i, z i ^ 60 = 1) ∨
      ∃ b : Fin 3 → Bool,
        pairedRoot z (0, b 0) ^ 3 = pairedRoot z (1, b 1) ^ 3 ∧
        pairedRoot z (1, b 1) ^ 3 = pairedRoot z (2, b 2) ^ 3 ∧
        (∑ j, pairedRoot z (j, b j)) = 0 ∧
        (∀ i j : Fin 3, i ≠ j → pairedRoot z (i, b i) ≠ pairedRoot z (j, b j)) := by
  classical
  by_cases he : ∃ i, z i - star (z i) = 0
  · exact Or.inl he
  have hne : ∀ i, z i - star (z i) ≠ 0 := fun i hi => he ⟨i, hi⟩
  by_cases hs : ∀ i, z i ^ 60 = 1
  · exact Or.inr (Or.inl hs)
  push Not at hs
  obtain ⟨i, hi⟩ := hs
  let w := z i ^ 30
  have hw : w ^ 2 ≠ 1 := by simpa only [w, ← pow_mul] using hi
  let f := pairedRoot z
  have hfr (p : Fin 3 × Bool) : f p ^ (2 * n) = 1 := by
    rcases p with ⟨j, b⟩
    cases b
    · simp only [f, pairedRoot, Bool.false_eq_true, if_false]
      rw [pow_mul, neg_sq, ← pow_mul, ← star_pow, hroot, star_one]
    · exact hroot j
  have hfn (j : Fin 3) (b : Bool) : f (j, b) ≠ 0 := by
    intro h
    simpa [h, (show 2 * n ≠ 0 by omega)] using hfr (j, b)
  have hprod (j : Fin 3) : f (j, false) * f (j, true) = -1 := by
    change -star (z j) * z j = -1
    rw [neg_mul, mul_comm, hu]
  have hchoice (j : Fin 3) : ¬ (f (j, false) ^ 30 = w ∧ f (j, true) ^ 30 = w) := by
    rintro ⟨hf, ht⟩
    apply hw
    have hs : w ^ 2 = f (j, false) ^ 30 * f (j, true) ^ 30 := by
      rw [hf, ht, sq]
    rw [hs, ← mul_pow, hprod]
    norm_num
  let g (j : Fin 3) := (if f (j, false) ^ 30 = w then f (j, false) else 0) +
      (if f (j, true) ^ 30 = w then f (j, true) else 0)
  have hg : ∑ j, g j = 0 := by
    have h := (short_root_sum_iff_fibers (2 * n) (by omega) Finset.univ f
      (by simp) (fun p _ => hfr p)).mp hz w
    rw [Finset.sum_filter, Fintype.sum_prod_type] at h
    simpa [g, Fintype.sum_bool, add_comm] using h
  have hgi : g i ≠ 0 := by
    have hp : f (i, true) ^ 30 = w := rfl
    have hfalse : f (i, false) ^ 30 ≠ w := fun h => hchoice i ⟨h, hp⟩
    simpa only [g, hp, hfalse, if_false, if_true, zero_add] using hfn i true
  have hval (j : Fin 3) (hj : g j ≠ 0) : ∃ b : Bool, g j = f (j, b) := by
    by_cases h₁ : f (j, false) ^ 30 = w
    · have h₂ : f (j, true) ^ 30 ≠ w := fun h => hchoice j ⟨h₁, h⟩
      exact ⟨false, by simp [g, h₁, h₂]⟩
    · by_cases h₂ : f (j, true) ^ 30 = w
      · exact ⟨true, by simp [g, h₁, h₂]⟩
      · exact (hj (by simp [g, h₁, h₂])).elim
  have hgall (j : Fin 3) : g j ≠ 0 := by
    intro hj
    have hij : i ≠ j := fun h => hgi (h ▸ hj)
    obtain ⟨k, hik, hjk, hijk⟩ := third_fin_three i j hij
    have hsum : g i + g k = 0 := by
      simpa [sum_three_named _ hij hik hjk hijk, hj] using hg
    have hgk : g k ≠ 0 := fun hk => hgi (by simpa [hk] using hsum)
    obtain ⟨b, hb⟩ := hval i hgi
    obtain ⟨c, hc⟩ := hval k hgk
    exact no_cross_pair_cancellation z hne hz hik b c (by
      change f (i, b) + f (k, c) = 0
      rwa [← hb, ← hc])
  choose b hb using fun j => hval j (hgall j)
  have hsum : f (0, b 0) + f (1, b 1) + f (2, b 2) = 0 := by
    rw [← hb, ← hb, ← hb]
    exact (sum_three_named g (by decide) (by decide) (by decide) (by decide)).symm.trans hg
  have hunit (j : Fin 3) : f (j, b j) * star (f (j, b j)) = 1 :=
    pairedRoot_unit z hu j (b j)
  have hpow := three_unit_sum_cubes (hunit 0) (hunit 1) (hunit 2) hsum
  refine Or.inr (Or.inr ⟨b, hpow.1, hpow.2, ?_, ?_⟩)
  · rwa [sum_three_named _ (i := 0) (j := 1) (k := 2)
      (by decide) (by decide) (by decide) (by decide)]
  · intro j k hjk h
    change f (j, b j) = f (k, b k) at h
    obtain ⟨l, hjl, hkl, hjkl⟩ := third_fin_three j k hjk
    have hsum' := (sum_three_named g hjk hjl hkl hjkl).symm.trans hg
    rw [hb, hb, hb, ← h] at hsum'
    have hh : f (l, b l) = -2 * f (j, b j) := by linear_combination hsum'
    have hbad := hunit l
    rw [hh, star_mul] at hbad
    have hscale : -2 * f (j, b j) * (star (f (j, b j)) * star (-2)) =
        (-2 * star (-2)) * (f (j, b j) * star (f (j, b j))) := by ring
    rw [hscale, hunit, mul_one] at hbad
    norm_num at hbad

end A338123

namespace A338123
open OMA.S_oeis_a338123

private theorem sum_fin_three {α : Type*} [AddCommMonoid α] (g : Fin 3 → α) :
    ∑ i, g i = g 0 + g 1 + g 2 :=
  sum_three_named g (by decide) (by decide) (by decide) (by decide)

private noncomputable def phaseAngle (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (∑ j, x j) - 2 * x i

private def phaseIndex {n : ℕ} (a : Fin 3 → Fin n) (i : Fin 3) : ℤ :=
  (∑ j, (a j).val : ℤ) - 2 * (a i).val

private noncomputable def angleRoot (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

private theorem angleRoot_add (x y : ℝ) : angleRoot (x + y) = angleRoot x * angleRoot y := by
  simp only [angleRoot, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem angleRoot_unit (x : ℝ) : angleRoot x * star (angleRoot x) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, angleRoot,
    Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]

private theorem angleRoot_sub_conj (x : ℝ) :
    angleRoot x - star (angleRoot x) = 2 * (Real.sin x : ℂ) * Complex.I := by
  rw [angleRoot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem pairedRoot_angle (x : Fin 3 → ℝ) (i : Fin 3) (b : Bool) :
    pairedRoot (fun j => angleRoot (phaseAngle x j)) (i, b) =
      angleRoot (if b then phaseAngle x i else Real.pi - phaseAngle x i) := by
  cases b
  · change -star (angleRoot (phaseAngle x i)) = angleRoot (Real.pi - phaseAngle x i)
    simp only [angleRoot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Real.cos_pi_sub, Real.sin_pi_sub, Complex.ofReal_neg]
    ring
  · rfl

private theorem phaseAngle_grid {n : ℕ} (a : Fin 3 → Fin n) (i : Fin 3) :
    phaseAngle (fun j => localAngle n (a j)) i =
      2 * Real.pi * (phaseIndex a i : ℝ) / n := by
  simp only [phaseAngle, phaseIndex, sum_fin_three, localAngle]
  push_cast
  ring

private theorem angleRoot_grid {n : ℕ} (a : Fin 3 → Fin n) (i : Fin 3) :
    angleRoot (phaseAngle (fun j => localAngle n (a j)) i) = gridRoot n ^ phaseIndex a i := by
  rw [phaseAngle_grid, angleRoot, gridRoot, ← Complex.exp_int_mul]
  push_cast
  congr 1
  ring

private theorem angleRoot_sum_equiv (x : Fin 3 → ℝ) :
    (∑ p : Fin 3 × Bool, pairedRoot (fun j => angleRoot (phaseAngle x j)) p) = 0 ↔
      concurrenceSines (x 0) (x 1) (x 2) = 0 := by
  rw [sum_pairedRoot]
  simp_rw [angleRoot_sub_conj]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have h : (∑ i, Real.sin (phaseAngle x i)) = concurrenceSines (x 0) (x 1) (x 2) := by
    simp only [sum_fin_three, phaseAngle, concurrenceSines]
    rw [show x 0 + x 1 + x 2 - 2 * x 0 = x 1 + x 2 - x 0 by ring,
      show x 0 + x 1 + x 2 - 2 * x 1 = x 2 + x 0 - x 1 by ring,
      show x 0 + x 1 + x 2 - 2 * x 2 = x 0 + x 1 - x 2 by ring]
    ring
  rw [h]
  simp

private theorem pairedRoot_sum_of_choice_zero (z : Fin 3 → ℂ) (b : Fin 3 → Bool)
    (h : ∑ j, pairedRoot z (j, b j) = 0) : ∑ p : Fin 3 × Bool, pairedRoot z p = 0 := by
  have href : ∑ j, pairedRoot z (j, !(b j)) = 0 := by
    have h' := congrArg (starRingEnd ℂ) h
    rw [map_sum, map_zero] at h'
    simp only [pairedRoot_reflect, Finset.sum_neg_distrib, Complex.star_def, h', neg_zero]
  have hp (i : Fin 3) :
      pairedRoot z (i, b i) + pairedRoot z (i, !(b i)) = z i - star (z i) := by
    cases b i <;> simp [pairedRoot, sub_eq_add_neg, add_comm]
  rw [sum_pairedRoot, ← Finset.sum_congr rfl (fun i _ => hp i), Finset.sum_add_distrib, h, href,
    add_zero]

private theorem mixed_choice_unique (b : Fin 3 → Bool) (hb : ¬ ∀ i j, b i = b j) :
    ∃ m : Fin 3, ∀ j, j ≠ m → b j = !(b m) := by
  revert b
  decide

private theorem mixed_choice_slice (x : Fin 3 → ℝ) (b : Fin 3 → Bool)
    (h : ∑ j, pairedRoot (fun i => angleRoot (phaseAngle x i)) (j, b j) = 0)
    (hb : ¬ ∀ i j, b i = b j) :
    ∃ m : Fin 3, ∀ t : ℝ, let y := Function.update x m t
      concurrenceSines (y 0) (y 1) (y 2) = 0 := by
  classical
  obtain ⟨m, hm⟩ := mixed_choice_unique b hb
  refine ⟨m, fun t => ?_⟩
  let y := Function.update x m t
  change concurrenceSines (y 0) (y 1) (y 2) = 0
  apply (angleRoot_sum_equiv y).mp
  apply pairedRoot_sum_of_choice_zero _ b
  let δ := t - x m
  let s := if b m then -δ else δ
  have hs : (∑ j, y j) = (∑ j, x j) + δ := by
    have hmem : m ∈ (Finset.univ : Finset (Fin 3)) := Finset.mem_univ _
    rw [show y = Function.update x m t from rfl, Finset.sum_update_of_mem hmem,
      Finset.sdiff_singleton_eq_erase,
      ← Finset.sum_erase_add _ _ hmem]
    dsimp [δ]
    ring
  have hangle (j : Fin 3) :
      (if b j then phaseAngle y j else Real.pi - phaseAngle y j) =
        (if b j then phaseAngle x j else Real.pi - phaseAngle x j) + s := by
    by_cases hje : j = m
    · subst j
      have hy : y m = t := Function.update_self _ _ _
      cases hj : b m <;> simp [hj, s, phaseAngle, hy, hs, δ] <;> ring
    · have hy : y j = x j := Function.update_of_ne hje _ _
      have hbj := hm j hje
      cases hj : b m <;> simp [hj, hbj, s, phaseAngle, hy, hs, δ] <;> ring
  simp_rw [pairedRoot_angle, hangle, angleRoot_add, ← Finset.sum_mul]
  simp_rw [pairedRoot_angle] at h
  rw [h, zero_mul]

end A338123

namespace A338123
open OMA.S_oeis_a338123

private noncomputable def turnDirection (x : Fin 3 → ℝ) (i : Fin 3) : Point :=
  unitVector (x i + radialAngle i)

private noncomputable def turnResidual (x : Fin 3 → ℝ) (p : Point) (i : Fin 3) : ℝ :=
  cross (turnDirection x i) (p - startPoint i)

private theorem turnResidual_eq (x : Fin 3 → ℝ) (p : Point) (i : Fin 3) :
    turnResidual x p i = cross (turnDirection x i) p + Real.sin (x i) := by
  have hdiff (u v w : Point) : cross u (v - w) = cross u v - cross u w := by
    simp only [cross, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [turnResidual, hdiff, show startPoint i = unitVector (radialAngle i) from rfl,
    show cross (turnDirection x i) (unitVector (radialAngle i)) = -Real.sin (x i) by
      rw [turnDirection, cross_unitVector, show radialAngle i - (x i + radialAngle i) =
        -(x i) by ring, Real.sin_neg]]
  ring

private theorem turnResidual_identity (x : Fin 3 → ℝ) (p : Point) :
    (∑ i, cross (turnDirection x (i + 1)) (turnDirection x (i + 2)) * turnResidual x p i) =
      Real.sin (2 * Real.pi / 3) * concurrenceSines (x 0) (x 1) (x 2) := by
  let u := turnDirection x 0
  let v := turnDirection x 1
  let w := turnDirection x 2
  rw [sum_fin_three]
  change cross v w * turnResidual x p 0 + cross w u * turnResidual x p 1 +
    cross u v * turnResidual x p 2 = _
  simp only [turnResidual_eq]
  change cross v w * (cross u p + Real.sin (x 0)) +
    cross w u * (cross v p + Real.sin (x 1)) +
    cross u v * (cross w p + Real.sin (x 2)) = _
  have he : cross v w * Real.sin (x 0) + cross w u * Real.sin (x 1) +
      cross u v * Real.sin (x 2) =
        Real.sin (2 * Real.pi / 3) * concurrenceSines (x 0) (x 1) (x 2) := by
    have hu : u = unitVector (x 0) := by
      change unitVector (x 0 + radialAngle 0) = _
      norm_num [radialAngle]
    have hv : v = unitVector (x 1 + 2 * Real.pi / 3) := by
      change unitVector (x 1 + radialAngle 1) = _
      norm_num [radialAngle]
    have hw : w = unitVector (x 2 + 4 * Real.pi / 3) := by
      change unitVector (x 2 + radialAngle 2) = _
      unfold radialAngle
      norm_num
      congr 1
      ring
    rw [hu, hv, hw, cross_unitVector, cross_unitVector, cross_unitVector]
    linear_combination sine_identity (x 0) (x 1) (x 2)
  linear_combination cross_syzygy u v w p + he

private theorem no_concurrent_angle_slice (x : Fin 3 → ℝ) (p : Point)
    (hp : ∀ i, p ≠ startPoint i) (hres : ∀ i, turnResidual x p i = 0)
    (hdet : ∀ i, cross (turnDirection x (i + 1)) (turnDirection x (i + 2)) ≠ 0)
    (m : Fin 3) :
    ¬ ∀ t : ℝ, let y := Function.update x m t
      concurrenceSines (y 0) (y 1) (y 2) = 0 := by
  intro h
  have hm₁ : m + 1 ≠ m := (by decide : ∀ j : Fin 3, j + 1 ≠ j) m
  have hm₂ : m + 2 ≠ m := (by decide : ∀ j : Fin 3, j + 2 ≠ j) m
  have hall (t : ℝ) : turnResidual (Function.update x m t) p m = 0 := by
    let y := Function.update x m t
    have he := turnResidual_identity y p
    have hy (b : Fin 3) (hb : b ≠ m) : y b = x b := Function.update_of_ne hb _ _
    have hnz (b : Fin 3) (hb : b ≠ m) : turnResidual y p b = 0 := by
      simpa only [turnResidual, turnDirection, hy b hb] using hres b
    rw [h t, mul_zero, Finset.sum_eq_single m] at he
    · simp only [turnDirection, hy _ hm₁, hy _ hm₂] at he
      exact (mul_eq_zero.mp he).resolve_left (hdet m)
    · intro b _ hb
      rw [hnz b hb, mul_zero]
    · intro hm
      exact (hm (Finset.mem_univ _)).elim
  have hz := hall (-radialAngle m)
  have ho := hall (Real.pi / 2 - radialAngle m)
  simp only [turnResidual, turnDirection, Function.update_self, neg_add_cancel,
    sub_add_cancel, cross, unitVector, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two,
    Real.sin_pi_div_two, one_mul, zero_mul, sub_zero, zero_sub, neg_eq_zero,
    Prod.fst_sub, Prod.snd_sub, sub_eq_zero] at hz ho
  exact hp m (Prod.ext ho hz)

private theorem triangle_cases {n : ℕ} (hn : 0 < n) (a : Fin 3 → Fin n) (p : Point)
    (hp : ∀ i, p ≠ startPoint i)
    (hres : ∀ i, onSupportingLine n (i, a i) p)
    (hdet : ∀ i, determinant n (i + 1, a (i + 1)) (i + 2, a (i + 2)) ≠ 0)
    (hc : concurrenceSines (localAngle n (a 0)) (localAngle n (a 1))
      (localAngle n (a 2)) = 0) :
    (∃ i, (n : ℤ) ∣ 2 * phaseIndex a i) ∨
      (∀ i, (n : ℤ) ∣ 60 * phaseIndex a i) ∨
      (∀ i j, i ≠ j →
        ((n : ℤ) ∣ 6 * ((a i).val - (a j).val : ℤ)) ∧
        ¬ (n : ℤ) ∣ 2 * ((a i).val - (a j).val : ℤ)) := by
  classical
  let x (i : Fin 3) := localAngle n (a i)
  let z (i : Fin 3) := angleRoot (phaseAngle x i)
  have hprim : IsPrimitiveRoot (gridRoot n) n := Complex.isPrimitiveRoot_exp _ hn.ne'
  have hzgrid (i : Fin 3) : z i = gridRoot n ^ phaseIndex a i := angleRoot_grid a i
  have hzm (i : Fin 3) : z i ^ (2 * n) = 1 := by
    rw [hzgrid, ← zpow_natCast, ← zpow_mul]
    apply (hprim.zpow_eq_one_iff_dvd _).mpr
    refine ⟨phaseIndex a i * 2, ?_⟩
    push_cast
    ring
  have hpow (i : Fin 3) (m : ℕ) :
      z i ^ m = 1 ↔ (n : ℤ) ∣ (m : ℤ) * phaseIndex a i := by
    rw [hzgrid, ← zpow_natCast, ← zpow_mul, hprim.zpow_eq_one_iff_dvd, mul_comm]
  have hunit (i : Fin 3) : z i * star (z i) = 1 := angleRoot_unit _
  obtain ⟨i, hi⟩ | hf | ⟨b, hb₁, hb₂, hbzero, hbne⟩ :=
    pairedRoot_cases n hn z hzm hunit ((angleRoot_sum_equiv x).mpr hc)
  · left
    refine ⟨i, (hpow i 2).mp ?_⟩
    simpa only [sq, ← sub_eq_zero.mp hi] using hunit i
  · exact Or.inr (Or.inl (fun i => (hpow i 60).mp (hf i)))
  · have han (i : Fin 3) : turnDirection x i = direction n (i, a i) :=
      (direction_angles n (i, a i)).symm
    have hrr (i : Fin 3) : turnResidual x p i = 0 := by
      have hr := hres i
      unfold onSupportingLine at hr
      rw [turnResidual_eq, han, hr, cross_direction_start]
      change -Real.sin (x i) + Real.sin (x i) = 0
      ring
    have had (i : Fin 3) : cross (turnDirection x (i + 1)) (turnDirection x (i + 2)) ≠ 0 := by
      simpa only [han, determinant] using hdet i
    have hbconst : ∀ i j, b i = b j := by
      by_contra h
      obtain ⟨m, hm⟩ := mixed_choice_slice x b hbzero h
      exact no_concurrent_angle_slice x p hp hrr had m hm
    have hpairs (i : Fin 3) :
        pairedRoot z (i, b i) = pairedRoot z (i, b 0) := by rw [hbconst i 0]
    have hcube (i : Fin 3) :
        pairedRoot z (i, b i) ^ 3 = pairedRoot z (0, b 0) ^ 3 := by
      fin_cases i
      · rfl
      · exact hb₁.symm
      · exact (hb₁.trans hb₂).symm
    have hzCube (i j : Fin 3) : z i ^ 3 = z j ^ 3 := by
      have h := (hcube i).trans (hcube j).symm
      rw [hpairs, hpairs] at h
      cases hb : b 0
      · have h' : (-star (z i)) ^ 3 = (-star (z j)) ^ 3 := by simpa [hb, pairedRoot] using h
        have hs : star (z i) ^ 3 = star (z j) ^ 3 := by linear_combination -h'
        exact star_injective (by simpa only [star_pow] using hs)
      · simpa [hb, pairedRoot] using h
    have hzNe (i j : Fin 3) (hij : i ≠ j) : z i ≠ z j := by
      intro h
      apply hbne i j hij
      rw [hpairs, hpairs]
      simp only [pairedRoot, h]
    right
    right
    intro i j hij
    have hsub : phaseIndex a i - phaseIndex a j =
        -2 * ((a i).val - (a j).val : ℤ) := by unfold phaseIndex; ring
    have h₃ := hzCube i j
    rw [hzgrid, hzgrid, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_mul,
      root_zpow_eq_iff hn hprim, show phaseIndex a i * (↑(3 : ℕ) : ℤ) -
        phaseIndex a j * (↑(3 : ℕ) : ℤ) = 3 * (phaseIndex a i - phaseIndex a j) by norm_num; ring,
      hsub] at h₃
    have h₁ := hzNe i j hij
    rw [hzgrid, hzgrid, ne_eq, root_zpow_eq_iff hn hprim, hsub] at h₁
    exact ⟨by simpa only [show (3 : ℤ) * (-2 * _) = -(6 * _) by ring, dvd_neg] using h₃,
      by simpa only [neg_mul, dvd_neg] using h₁⟩

end A338123

namespace A338123
open OMA.S_oeis_a338123

private theorem unitVector_ne_zero (x : ℝ) : unitVector x ≠ 0 := by
  intro h
  have hx : Real.cos x = 0 := congrArg Prod.fst h
  have hy : Real.sin x = 0 := congrArg Prod.snd h
  have hh := Real.sin_sq_add_cos_sq x
  rw [hx, hy] at hh
  norm_num at hh

private theorem startPoint_injective : Function.Injective startPoint := by
  intro v w he
  by_contra h
  obtain ⟨s, hs, hsub⟩ := positive_start_chord v w h
  have hzero : s • unitVector (sideAngle v w) = 0 := by rw [← hsub, he, sub_self]
  exact (smul_ne_zero hs.ne' (unitVector_ne_zero _)) hzero

private theorem direction_same_start_injective {n : ℕ} (hn : 0 < n) (v : Fin 3) :
    Function.Injective (fun i : Fin n => direction n (v, i)) := by
  intro i j h
  simp only [direction_angles] at h
  obtain ⟨l, hl⟩ := unitVector_eq_angle.mp h
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hiR : (i.val : ℝ) < n := by exact_mod_cast i.isLt
  have hjR : (j.val : ℝ) < n := by exact_mod_cast j.isLt
  have hi0 : 0 ≤ (i.val : ℝ) / n := by positivity
  have hj0 : 0 ≤ (j.val : ℝ) / n := by positivity
  have hi1 := (div_lt_one hnR).mpr hiR
  have hj1 := (div_lt_one hnR).mpr hjR
  have hh : (i.val : ℝ) / n - (j.val : ℝ) / n = l := by
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    unfold localAngle at hl
    linear_combination hl
  have hlo : (-1 : ℤ) < l := by exact_mod_cast (show (-1 : ℝ) < l by linarith)
  have hhi : l < 1 := by exact_mod_cast (show (l : ℝ) < 1 by linarith)
  have he : l = 0 := by omega
  simp only [he, Int.cast_zero, sub_eq_zero] at hh
  have hv : (i.val : ℝ) = j.val := (div_left_inj' hnR.ne').mp hh
  exact Fin.ext (by exact_mod_cast hv)

private theorem ray_index_unique {n : ℕ} (hn : 0 < n) {v : Fin 3} {i j : Fin n}
    {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u)
    (h : rayPoint n (v, i) t = rayPoint n (v, j) u)
    (hv : rayPoint n (v, i) t ≠ startPoint v) : i = j := by
  have ht' : 0 < t := lt_of_le_of_ne ht (fun h' => hv (by simp [h'.symm, rayPoint]))
  have hu' : 0 < u := lt_of_le_of_ne hu (fun h' => hv (by rw [h]; simp [h'.symm, rayPoint]))
  have hsmul := add_left_cancel (show startPoint v + t • direction n (v, i) =
      startPoint v + u • direction n (v, j) from h)
  rw [direction_angles, direction_angles] at hsmul
  apply direction_same_start_injective hn v
  change direction n (v, i) = direction n (v, j)
  rw [direction_angles, direction_angles]
  exact unitVector_smul_eq_of_pos ht' hu' hsmul

private theorem determinant_swap (n : ℕ) (r s : Ray n) :
    determinant n s r = -determinant n r s := by
  unfold determinant cross
  ring

private theorem isCrossing_swap (n : ℕ) (r s : Ray n) :
    isCrossing n s r ↔ isCrossing n r s := by
  simp only [isCrossing, determinant_swap n r s, neg_ne_zero]
  tauto

private noncomputable def crossingPoint (n : ℕ) (r s : Ray n) : Point :=
  rayPoint n r (crossingParameter n r s)

private def properCrossing (n : ℕ) (r s : Ray n) : Prop :=
  isCrossing n r s ∧ ∀ v, crossingPoint n r s ≠ startPoint v

private theorem properCrossing_swap (n : ℕ) (r s : Ray n) :
    properCrossing n s r ↔ properCrossing n r s := by
  unfold properCrossing
  rw [isCrossing_swap n r s]
  constructor <;> rintro ⟨h, hp⟩ <;> refine ⟨h, ?_⟩
  · rw [show crossingPoint n r s = crossingPoint n s r from crossing_point_eq h.1]
    exact hp
  · rw [← show crossingPoint n r s = crossingPoint n s r from crossing_point_eq h.1]
    exact hp

private theorem same_start_crossingParameter {n : ℕ} (r s : Ray n) (h : r.1 = s.1) :
    crossingParameter n r s = 0 := by
  simp [crossingParameter, h, cross]

private theorem properCrossing_diff_start {n : ℕ} {r s : Ray n}
    (h : properCrossing n r s) : r.1 ≠ s.1 := by
  intro h'
  exact h.2 r.1 (by simp [crossingPoint, same_start_crossingParameter _ _ h', rayPoint])

private noncomputable def edgePairs (n : ℕ) (v w : Fin 3) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun r => properCrossing n (v, r.1) (w, r.2)

private noncomputable def edgePoints (n : ℕ) (v w : Fin 3) : Finset Point := by
  classical
  exact (edgePairs n v w).image fun r => crossingPoint n (v, r.1) (w, r.2)

private theorem mem_edgePairs {n : ℕ} {v w : Fin 3} {r : Fin n × Fin n} :
    r ∈ edgePairs n v w ↔ properCrossing n (v, r.1) (w, r.2) := by
  classical
  simp [edgePairs]

private theorem mem_edgePoints {n : ℕ} {v w : Fin 3} {p : Point} :
    p ∈ edgePoints n v w ↔
      ∃ i j : Fin n, properCrossing n (v, i) (w, j) ∧
        crossingPoint n (v, i) (w, j) = p := by
  classical
  simp [edgePoints, Finset.mem_image, Prod.exists, mem_edgePairs]

private theorem edgePoints_swap (n : ℕ) (v w : Fin 3) :
    edgePoints n w v = edgePoints n v w := by
  classical
  ext p
  simp only [mem_edgePoints, properCrossing_swap n (v, _) (w, _)]
  constructor
  · rintro ⟨j, i, h, hp⟩
    exact ⟨i, j, h, (crossing_point_eq h.1.1).trans hp⟩
  · rintro ⟨i, j, h, hp⟩
    exact ⟨j, i, h, (crossing_point_eq h.1.1).symm.trans hp⟩

private theorem crossing_injOn_edgePairs {n : ℕ} (hn : 0 < n) (v w : Fin 3) :
    Set.InjOn (fun r : Fin n × Fin n => crossingPoint n (v, r.1) (w, r.2))
      (edgePairs n v w) := by
  intro r hr s hs he
  have hr' := mem_edgePairs.mp hr
  have hs' := mem_edgePairs.mp hs
  change crossingPoint n (v, r.1) (w, r.2) = crossingPoint n (v, s.1) (w, s.2) at he
  have he' : crossingPoint n (w, r.2) (v, r.1) = crossingPoint n (w, s.2) (v, s.1) :=
    (crossing_point_eq hr'.1.1).symm.trans (he.trans (crossing_point_eq hs'.1.1))
  exact Prod.ext
    (ray_index_unique hn hr'.1.2.1.1 hs'.1.2.1.1 he (hr'.2 v))
    (ray_index_unique hn hr'.1.2.2.1 hs'.1.2.2.1 he'
      (fun hh => hr'.2 w ((crossing_point_eq hr'.1.1).trans hh)))

private theorem card_edgePoints {n : ℕ} (hn : 0 < n) (v w : Fin 3) :
    (edgePoints n v w).card = (edgePairs n v w).card := by
  classical
  exact Finset.card_image_of_injOn (crossing_injOn_edgePairs hn v w)

private theorem cyclic_pair_cases (v w : Fin 3) (h : v ≠ w) :
    (v = 0 ∧ w = 1) ∨ (v = 1 ∧ w = 2) ∨ (v = 2 ∧ w = 0) ∨
      (w = 0 ∧ v = 1) ∨ (w = 1 ∧ v = 2) ∨ (w = 2 ∧ v = 0) := by
  revert v w
  decide

private theorem finiteVertices_union_edges (n : ℕ) :
    finiteVertices n = (Finset.univ.image startPoint) ∪
      (edgePoints n 0 1 ∪ edgePoints n 1 2 ∪ edgePoints n 2 0) := by
  classical
  ext p
  simp only [finiteVertices, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (h | ⟨⟨⟨v, i⟩, ⟨w, j⟩⟩, h, hp⟩)
    · exact Or.inl h
    · by_cases hs : ∃ a, startPoint a = p
      · exact Or.inl hs
      · have hc : properCrossing n (v, i) (w, j) := ⟨h, fun a ha => hs ⟨a, ha.symm.trans hp⟩⟩
        have hmem : p ∈ edgePoints n v w := mem_edgePoints.mpr ⟨i, j, hc, hp⟩
        rcases cyclic_pair_cases v w (properCrossing_diff_start hc) with
          he | he | he | he | he | he <;> obtain ⟨rfl, rfl⟩ := he
        · exact Or.inr (Or.inl (Or.inl hmem))
        · exact Or.inr (Or.inl (Or.inr hmem))
        · exact Or.inr (Or.inr hmem)
        · rw [edgePoints_swap n 0 1] at hmem
          exact Or.inr (Or.inl (Or.inl hmem))
        · rw [edgePoints_swap n 1 2] at hmem
          exact Or.inr (Or.inl (Or.inr hmem))
        · rw [edgePoints_swap n 2 0] at hmem
          exact Or.inr (Or.inr hmem)
  · have h (v w : Fin 3) (hp : p ∈ edgePoints n v w) :
        ∃ r : Ray n × Ray n, isCrossing n r.1 r.2 ∧ crossingPoint n r.1 r.2 = p := by
      obtain ⟨i, j, h, he⟩ := mem_edgePoints.mp hp
      exact ⟨((v, i), (w, j)), h.1, he⟩
    rintro (hs | (h₁ | h₂) | h₃)
    · exact Or.inl hs
    · exact Or.inr (h _ _ h₁)
    · exact Or.inr (h _ _ h₂)
    · exact Or.inr (h _ _ h₃)

private theorem card_finiteVertices_union_edges (n : ℕ) :
    (finiteVertices n).card =
      3 + (edgePoints n 0 1 ∪ edgePoints n 1 2 ∪ edgePoints n 2 0).card := by
  classical
  have hd : Disjoint (Finset.univ.image startPoint)
      (edgePoints n 0 1 ∪ edgePoints n 1 2 ∪ edgePoints n 2 0) := by
    rw [Finset.disjoint_left]
    intro p hs he
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hs
    have hempty (i j : Fin 3) : startPoint v ∉ edgePoints n i j := by
      intro hv
      obtain ⟨a, b, h, hh⟩ := mem_edgePoints.mp hv
      exact h.2 v hh
    simp only [Finset.mem_union, hempty, or_self] at he
  rw [finiteVertices_union_edges, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ startPoint_injective]
  simp

end A338123

namespace A338123
open OMA.S_oeis_a338123

private def positivePair {n : ℕ} (i j : Fin n) : Prop :=
  (0 < pairOffset 5 i ∧ pairOffset 5 i < pairOffset 1 j ∧ pairOffset 1 j < 6 * (n : ℤ)) ∨
  (6 * (n : ℤ) < pairOffset 1 j ∧ pairOffset 1 j < pairOffset 5 i ∧
    pairOffset 5 i < 12 * (n : ℤ))

private def strictPair {n : ℕ} (i j : Fin n) : Prop :=
  positivePair i j ∧
    (12 * i.val = 7 * n → 5 * n < 12 * j.val) ∧
    (12 * j.val = 5 * n → 12 * i.val < 7 * n)

private theorem direction_ne_zero (n : ℕ) (r : Ray n) : direction n r ≠ 0 := by
  rw [direction_angles]
  exact unitVector_ne_zero _

private theorem rayPoint_at_zero (n : ℕ) (r : Ray n) : rayPoint n r 0 = startPoint r.1 := by
  simp [rayPoint]

private theorem properCrossing_iff_top {n : ℕ} {r s : Ray n} :
    properCrossing n r s ↔
      (0 < crossingParameter n r s ∧ 0 < crossingParameter n s r) ∧
      (∀ v t, v ≠ r.1 → 0 < t → rayPoint n r t = startPoint v →
        crossingParameter n r s < t) ∧
      (∀ v t, v ≠ s.1 → 0 < t → rayPoint n s t = startPoint v →
        crossingParameter n s r < t) := by
  constructor
  · intro h
    have he := crossing_point_eq h.1.1
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · exact lt_of_le_of_ne h.1.2.1.1 (fun hz => h.2 r.1 (by
        change rayPoint n r (crossingParameter n r s) = _
        rw [← hz, rayPoint_at_zero]))
    · exact lt_of_le_of_ne h.1.2.2.1 (fun hz => h.2 s.1 (by
        change rayPoint n r (crossingParameter n r s) = _
        rw [he, ← hz, rayPoint_at_zero]))
    · intro v t hv ht hhit
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun hl => h.1.2.1.2 v t hv ht hl hhit)
      · intro heq
        apply h.2 v
        change rayPoint n r (crossingParameter n r s) = _
        rwa [heq]
    · intro v t hv ht hhit
      apply lt_of_le_of_ne
      · exact le_of_not_gt (fun hl => h.1.2.2.2 v t hv ht hl hhit)
      · intro heq
        apply h.2 v
        change rayPoint n r (crossingParameter n r s) = _
        rwa [he, heq]
  · rintro ⟨⟨hr, hs⟩, hc, hd⟩
    have hdet : determinant n r s ≠ 0 := by
      intro h
      simp [crossingParameter, h] at hr
    refine ⟨⟨hdet, ⟨hr.le, ?_⟩, ⟨hs.le, ?_⟩⟩, ?_⟩
    · intro v t hv ht hlt hhit
      exact (not_lt_of_ge hlt.le) (hc v t hv ht hhit)
    · intro v t hv ht hlt hhit
      exact (not_lt_of_ge hlt.le) (hd v t hv ht hhit)
    · intro v hv
      change rayPoint n r (crossingParameter n r s) = startPoint v at hv
      by_cases hvr : v = r.1
      · rw [hvr, rayPoint, add_eq_left] at hv
        exact smul_ne_zero hr.ne' (direction_ne_zero _ _) hv
      · exact (lt_irrefl _) (hc v _ hvr hr hv)

private theorem crossingParameter_sub_hit {n : ℕ} {r s : Ray n} {v : Fin 3} {t : ℝ}
    (hdet : determinant n r s ≠ 0) (hhit : rayPoint n r t = startPoint v) :
    crossingParameter n r s - t =
      cross (startPoint s.1 - startPoint v) (direction n s) / determinant n r s := by
  unfold crossingParameter
  apply (eq_div_iff hdet).mpr
  rw [sub_mul, div_mul_cancel₀ _ hdet, ← hhit]
  have h₁ : (t • direction n r).1 = t * (direction n r).1 := rfl
  have h₂ : (t • direction n r).2 = t * (direction n r).2 := rfl
  simp only [determinant, rayPoint, cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
    h₁, h₂]
  ring

private theorem cross_opposite_chord {v w : Fin 3} (hvw : v ≠ w) {n : ℕ} (i : Fin n) :
    ∃ L : ℝ, 0 < L ∧ cross (startPoint v - startPoint w) (direction n (v, i)) =
      -L * Real.sin (localAngle n i - 2 * Real.pi * (sideDigit v w : ℝ) / 12) := by
  obtain ⟨L, hL, hchord⟩ := positive_start_chord v w hvw
  refine ⟨L, hL, ?_⟩
  have hh : startPoint v - startPoint w = (-L) • unitVector (sideAngle v w) := by
    rw [neg_smul, ← hchord]
    abel
  have hscale (t : ℝ) (u z : Point) : cross (t • u) z = t * cross u z := by
    unfold cross
    change t * u.1 * z.2 - t * u.2 * z.1 = _
    ring
  rw [hh, hscale, direction_angles, cross_unitVector]
  change -L * Real.sin (localAngle n i + radialAngle v - sideAngle v w) = _
  congr 2
  unfold sideAngle
  ring

private theorem pairOffset_eq_of_index {n : ℕ} (_hn : 0 < n) (d c : ℤ) (i : Fin n)
    (he : 12 * (i.val : ℤ) = d * n + c) (h₀ : 0 ≤ c) (h₁ : c < 12 * (n : ℤ)) :
    pairOffset d i = c := by
  unfold pairOffset
  rw [he, add_sub_cancel_left, Int.emod_eq_of_lt h₀ h₁]

private theorem pairOffset_unwrapped {n : ℕ} (_hn : 0 < n) (d : ℤ) (i : Fin n)
    (hd₀ : 0 ≤ d * (n : ℤ)) (hd₁ : d * (n : ℤ) ≤ 12 * (n : ℤ))
    (hcut : pairOffset d i < 12 * (n : ℤ) - d * n) :
    pairOffset d i = 12 * (i.val : ℤ) - d * n := by
  have hi₀ : 0 ≤ (i.val : ℤ) := by positivity
  have hi₁ : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  by_cases h : 0 ≤ 12 * (i.val : ℤ) - d * n
  · exact Int.emod_eq_of_lt h (by omega)
  · exfalso
    change (12 * (i.val : ℤ) - d * n) % (12 * (n : ℤ)) <
      12 * (n : ℤ) - d * n at hcut
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at hcut
    omega

private theorem pair_left_range {n : ℕ} (hn : 0 < n) {i j : Fin n}
    (h : positivePair i j) (hi : 12 * i.val = 7 * n) :
    3 * n < 12 * j.val ∧ 12 * j.val < 7 * n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hi' : 12 * (i.val : ℤ) = 5 * (n : ℤ) + 2 * (n : ℤ) := by
    have hiZ : 12 * (i.val : ℤ) = 7 * (n : ℤ) := by exact_mod_cast hi
    omega
  have hx := pairOffset_eq_of_index hn 5 (2 * (n : ℤ)) i hi' (by omega) (by omega)
  unfold positivePair at h
  rw [hx] at h
  have hy : 2 * (n : ℤ) < pairOffset 1 j ∧ pairOffset 1 j < 6 * (n : ℤ) := by omega
  rw [pairOffset_unwrapped hn 1 j (by omega) (by omega) (by omega)] at hy
  exact ⟨by exact_mod_cast (show 3 * (n : ℤ) < 12 * (j.val : ℤ) by omega),
    by exact_mod_cast (show 12 * (j.val : ℤ) < 7 * (n : ℤ) by omega)⟩

private theorem pair_right_range {n : ℕ} (hn : 0 < n) {i j : Fin n}
    (h : positivePair i j) (hj : 12 * j.val = 5 * n) :
    5 * n < 12 * i.val ∧ 12 * i.val < 9 * n := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hj' : 12 * (j.val : ℤ) = 1 * (n : ℤ) + 4 * (n : ℤ) := by
    have hjZ : 12 * (j.val : ℤ) = 5 * (n : ℤ) := by exact_mod_cast hj
    omega
  have hy := pairOffset_eq_of_index hn 1 (4 * (n : ℤ)) j hj' (by omega) (by omega)
  unfold positivePair at h
  rw [hy] at h
  have hx : 0 < pairOffset 5 i ∧ pairOffset 5 i < 4 * (n : ℤ) := by omega
  rw [pairOffset_unwrapped hn 5 i (by omega) (by omega) (by omega)] at hx
  exact ⟨by exact_mod_cast (show 5 * (n : ℤ) < 12 * (i.val : ℤ) by omega),
    by exact_mod_cast (show 12 * (i.val : ℤ) < 9 * (n : ℤ) by omega)⟩

private theorem localAngle_lt_index {n : ℕ} (hn : 0 < n) (i : Fin n) (d : ℕ) :
    (localAngle n i < 2 * Real.pi * (d : ℝ) / 12 ↔ 12 * i.val < d * n) ∧
    (2 * Real.pi * (d : ℝ) / 12 < localAngle n i ↔ d * n < 12 * i.val) ∧
    (localAngle n i = 2 * Real.pi * (d : ℝ) / 12 ↔ 12 * i.val = d * n) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hL : (0 : ℝ) < 2 * Real.pi := by positivity
  have hre : 2 * Real.pi * (d : ℝ) / 12 = (2 * Real.pi) * ((d : ℝ) / 12) := by ring
  rw [localAngle, mul_div_assoc, hre, mul_lt_mul_iff_of_pos_left hL, mul_lt_mul_iff_of_pos_left hL,
    mul_right_inj' hL.ne', div_lt_div_iff₀ hnR (by norm_num),
    div_lt_div_iff₀ (by norm_num) hnR, div_eq_div_iff hnR.ne' (by norm_num)]
  norm_num only [mul_comm (i.val : ℝ)]
  exact ⟨by exact_mod_cast (Iff.rfl : (12 : ℝ) * i.val < (d : ℝ) * n ↔ _),
    by exact_mod_cast (Iff.rfl : (d : ℝ) * n < (12 : ℝ) * i.val ↔ _),
    by exact_mod_cast (Iff.rfl : (12 : ℝ) * i.val = (d : ℝ) * n ↔ _)⟩

private theorem sin_sign_small {x : ℝ} (hlo : -Real.pi < x) (hhi : x < Real.pi) :
    (0 < Real.sin x ↔ 0 < x) ∧ (Real.sin x < 0 ↔ x < 0) := by
  have hp : 0 < x → 0 < Real.sin x := fun hx => Real.sin_pos_of_pos_of_lt_pi hx hhi
  have hn : x < 0 → Real.sin x < 0 := fun hx => Real.sin_neg_of_neg_of_neg_pi_lt hx hlo
  rcases lt_trichotomy x 0 with h | rfl | h
  · have h' := hn h
    constructor <;> constructor <;> intro hh <;> linarith
  · simp
  · have h' := hp h
    constructor <;> constructor <;> intro hh <;> linarith

private theorem cyclic_det {n : ℕ} (i j : Fin n) :
    determinant n (0, i) (1, j) =
      Real.sin (localAngle n j + 2 * Real.pi / 3 - localAngle n i) := by
  rw [determinant, direction_angles, direction_angles, cross_unitVector]
  change Real.sin (localAngle n j + radialAngle 1 - (localAngle n i + radialAngle 0)) = _
  norm_num [radialAngle]

private theorem left_stopping_cut {n : ℕ} (hn : 0 < n) {i j : Fin n} {t : ℝ}
    (h : positivePair i j) (hi : 12 * i.val = 7 * n)
    (hhit : rayPoint n (0, i) t = startPoint 2) :
    crossingParameter n (0, i) (1, j) < t ↔ 5 * n < 12 * j.val := by
  have hl := pair_left_range hn h hi
  have hi' := (localAngle_lt_index hn i 7).2.2.mpr hi
  have hj₀ := (localAngle_lt_index hn j 3).2.1.mpr hl.1
  have hj₁ := (localAngle_lt_index hn j 7).1.mpr hl.2
  have hπ := Real.pi_pos
  have hD : 0 < determinant n (0, i) (1, j) := by
    rw [cyclic_det, hi']
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨L, hL, hc⟩ := cross_opposite_chord (by decide : (1 : Fin 3) ≠ 2) j
  have hside : sideDigit 1 2 = 5 := by decide
  rw [hside] at hc
  change cross (startPoint 1 - startPoint 2) (direction n (1, j)) =
    -L * Real.sin (localAngle n j - 2 * Real.pi * (5 : ℝ) / 12) at hc
  have hc' := crossingParameter_sub_hit (s := (1, j)) hD.ne' hhit
  change crossingParameter n (0, i) (1, j) - t =
    cross (startPoint 1 - startPoint 2) (direction n (1, j)) / determinant n (0, i) (1, j) at hc'
  rw [← sub_neg, hc', hc, div_lt_iff₀ hD, zero_mul, neg_mul, neg_lt_zero,
    mul_pos_iff_of_pos_left hL,
    (sin_sign_small (by linarith only [hj₀, hπ]) (by linarith only [hj₁, hπ])).1, sub_pos]
  exact (localAngle_lt_index hn j 5).2.1

private theorem right_stopping_cut {n : ℕ} (hn : 0 < n) {i j : Fin n} {t : ℝ}
    (h : positivePair i j) (hj : 12 * j.val = 5 * n)
    (hhit : rayPoint n (1, j) t = startPoint 2) :
    crossingParameter n (1, j) (0, i) < t ↔ 12 * i.val < 7 * n := by
  have hl := pair_right_range hn h hj
  have hj' := (localAngle_lt_index hn j 5).2.2.mpr hj
  have hi₀ := (localAngle_lt_index hn i 5).2.1.mpr hl.1
  have hi₁ := (localAngle_lt_index hn i 9).1.mpr hl.2
  have hπ := Real.pi_pos
  have hD : determinant n (1, j) (0, i) < 0 := by
    rw [determinant_swap n (0, i) (1, j), neg_lt_zero, cyclic_det, hj']
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  obtain ⟨L, hL, hc⟩ := cross_opposite_chord (by decide : (0 : Fin 3) ≠ 2) i
  have hside : sideDigit 0 2 = 7 := by decide
  rw [hside] at hc
  change cross (startPoint 0 - startPoint 2) (direction n (0, i)) =
    -L * Real.sin (localAngle n i - 2 * Real.pi * (7 : ℝ) / 12) at hc
  have hc' := crossingParameter_sub_hit (s := (0, i)) hD.ne hhit
  change crossingParameter n (1, j) (0, i) - t =
    cross (startPoint 0 - startPoint 2) (direction n (0, i)) / determinant n (1, j) (0, i) at hc'
  rw [← sub_neg, hc', hc, div_lt_iff_of_neg hD, zero_mul, neg_mul, neg_pos,
    ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hL, neg_pos,
    (sin_sign_small (by linarith only [hi₀, hπ]) (by linarith only [hi₁, hπ])).2, sub_neg]
  exact (localAngle_lt_index hn i 7).1

private theorem properCrossing_pair_iff {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    properCrossing n (0, i) (1, j) ↔ strictPair i j := by
  rw [properCrossing_iff_top, cyclic_pair_positive_iff hn]
  change (positivePair i j ∧ _ ∧ _) ↔ _
  constructor
  · rintro ⟨hpos, hl, hr⟩
    refine ⟨hpos, fun hi => ?_, fun hj => ?_⟩
    · obtain ⟨t, ht, hhit⟩ := (ray_hits_start_iff hn (0, i) 2
        (by change (0 : Fin 3) ≠ 2; decide)).mpr hi
      exact (left_stopping_cut hn hpos hi hhit).mp (hl 2 t (by change (2 : Fin 3) ≠ 0; decide) ht hhit)
    · obtain ⟨t, ht, hhit⟩ := (ray_hits_start_iff hn (1, j) 2
        (by change (1 : Fin 3) ≠ 2; decide)).mpr hj
      exact (right_stopping_cut hn hpos hj hhit).mp (hr 2 t (by change (2 : Fin 3) ≠ 1; decide) ht hhit)
  · rintro ⟨hpos, hl, hr⟩
    have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
    refine ⟨hpos, ?_, ?_⟩
    · intro v t hv ht hhit
      have hh := (ray_hits_start_iff hn (0, i) v hv.symm).mp ⟨t, ht, hhit⟩
      fin_cases v
      · exact (hv rfl).elim
      · exfalso
        change 12 * i.val = 5 * n at hh
        have hhZ : 12 * (i.val : ℤ) = 5 * (n : ℤ) + 0 := by exact_mod_cast hh
        have hx := pairOffset_eq_of_index hn 5 0 i hhZ (by omega) (by omega)
        unfold positivePair at hpos
        rw [hx] at hpos
        omega
      · exact (left_stopping_cut hn hpos hh hhit).mpr (hl hh)
    · intro v t hv ht hhit
      have hh := (ray_hits_start_iff hn (1, j) v hv.symm).mp ⟨t, ht, hhit⟩
      fin_cases v
      · exfalso
        change 12 * j.val = 7 * n at hh
        have hhZ : 12 * (j.val : ℤ) = 1 * (n : ℤ) + 6 * (n : ℤ) := by
          have hhZ : 12 * (j.val : ℤ) = 7 * (n : ℤ) := by exact_mod_cast hh
          omega
        have hx := pairOffset_eq_of_index hn 1 (6 * (n : ℤ)) j hhZ (by omega) (by omega)
        unfold positivePair at hpos
        rw [hx] at hpos
        omega
      · exact (hv rfl).elim
      · exact (right_stopping_cut hn hpos hh hhit).mpr (hr hh)

end A338123

namespace A338123
open OMA.S_oeis_a338123

private noncomputable def rotatePoint (θ : ℝ) (p : Point) : Point :=
  (Real.cos θ * p.1 - Real.sin θ * p.2, Real.sin θ * p.1 + Real.cos θ * p.2)

private theorem rotatePoint_add_smul (θ : ℝ) (p q : Point) (t : ℝ) :
    rotatePoint θ (p + t • q) = rotatePoint θ p + t • rotatePoint θ q := by
  apply Prod.ext
  · change Real.cos θ * (p.1 + t * q.1) - Real.sin θ * (p.2 + t * q.2) =
      Real.cos θ * p.1 - Real.sin θ * p.2 + t * (Real.cos θ * q.1 - Real.sin θ * q.2)
    ring
  · change Real.sin θ * (p.1 + t * q.1) + Real.cos θ * (p.2 + t * q.2) =
      Real.sin θ * p.1 + Real.cos θ * p.2 + t * (Real.sin θ * q.1 + Real.cos θ * q.2)
    ring

private theorem rotatePoint_sub (θ : ℝ) (p q : Point) :
    rotatePoint θ (p - q) = rotatePoint θ p - rotatePoint θ q := by
  simpa only [neg_one_smul, sub_eq_add_neg] using rotatePoint_add_smul θ p q (-1)

private theorem rotatePoint_cross (θ : ℝ) (p q : Point) :
    cross (rotatePoint θ p) (rotatePoint θ q) = cross p q := by
  simp only [cross, rotatePoint]
  linear_combination (p.1 * q.2 - p.2 * q.1) * Real.sin_sq_add_cos_sq θ

private theorem rotatePoint_injective (θ : ℝ) : Function.Injective (rotatePoint θ) := by
  intro p q he
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [rotatePoint] at h₁ h₂
  apply Prod.ext
  · linear_combination Real.cos θ * h₁ + Real.sin θ * h₂ -
      (p.1 - q.1) * Real.sin_sq_add_cos_sq θ
  · linear_combination -Real.sin θ * h₁ + Real.cos θ * h₂ -
      (p.2 - q.2) * Real.sin_sq_add_cos_sq θ

private theorem rotatePoint_unitVector (θ x : ℝ) :
    rotatePoint θ (unitVector x) = unitVector (x + θ) := by
  apply Prod.ext
  · simp only [rotatePoint, unitVector, Real.cos_add]
    ring
  · simp only [rotatePoint, unitVector, Real.sin_add]
    ring

private noncomputable def rotateThird : Point → Point := rotatePoint (2 * Real.pi / 3)

private def shiftRay {n : ℕ} (r : Ray n) : Ray n := (r.1 + 1, r.2)

private theorem radial_shift (v : Fin 3) :
    radialAngle v + 2 * Real.pi / 3 =
      radialAngle (v + 1) + ((if v = 2 then 1 else 0 : ℤ) : ℝ) * (2 * Real.pi) := by
  have h₀ : (0 : Fin 3) + 1 = 1 := by decide
  have h₁ : (1 : Fin 3) + 1 = 2 := by decide
  have h₂ : (2 : Fin 3) + 1 = 0 := by decide
  have h₀' : (0 : Fin 3) ≠ 2 := by decide
  have h₁' : (1 : Fin 3) ≠ 2 := by decide
  fin_cases v
  · change radialAngle 0 + _ = radialAngle (0 + 1) + ((if (0 : Fin 3) = 2 then 1 else 0 : ℤ) : ℝ) * _
    norm_num [h₀, h₀', radialAngle]
  · change radialAngle 1 + _ = radialAngle (1 + 1) + ((if (1 : Fin 3) = 2 then 1 else 0 : ℤ) : ℝ) * _
    norm_num [h₁, h₁', radialAngle] <;> ring
  · change radialAngle 2 + _ = radialAngle (2 + 1) + ((if (2 : Fin 3) = 2 then 1 else 0 : ℤ) : ℝ) * _
    norm_num [h₂, radialAngle] <;> ring

private theorem rotateThird_start (v : Fin 3) :
    rotateThird (startPoint v) = startPoint (v + 1) := by
  change rotatePoint (2 * Real.pi / 3) (unitVector (radialAngle v)) =
    unitVector (radialAngle (v + 1))
  rw [rotatePoint_unitVector, unitVector_eq_angle]
  exact ⟨_, radial_shift v⟩

private theorem rotateThird_direction (n : ℕ) (r : Ray n) :
    rotateThird (direction n r) = direction n (shiftRay r) := by
  simp only [direction_angles, rotateThird, rotatePoint_unitVector, unitVector_eq_angle]
  refine ⟨if r.1 = 2 then 1 else 0, ?_⟩
  change localAngle n r.2 + radialAngle r.1 + 2 * Real.pi / 3 =
    localAngle n r.2 + radialAngle (r.1 + 1) + _ * (2 * Real.pi)
  linear_combination radial_shift r.1

private theorem rotateThird_rayPoint (n : ℕ) (r : Ray n) (t : ℝ) :
    rotateThird (rayPoint n r t) = rayPoint n (shiftRay r) t := by
  unfold rayPoint
  have h := rotatePoint_add_smul (2 * Real.pi / 3) (startPoint r.1) (direction n r) t
  change rotateThird _ = rotateThird _ + t • rotateThird _ at h
  rw [h, rotateThird_start, rotateThird_direction]
  rfl

private theorem rotateThird_determinant (n : ℕ) (r s : Ray n) :
    determinant n (shiftRay r) (shiftRay s) = determinant n r s := by
  unfold determinant
  rw [← rotateThird_direction, ← rotateThird_direction]
  exact rotatePoint_cross _ _ _

private theorem rotateThird_parameter (n : ℕ) (r s : Ray n) :
    crossingParameter n (shiftRay r) (shiftRay s) = crossingParameter n r s := by
  unfold crossingParameter
  rw [rotateThird_determinant]
  change cross (startPoint (s.1 + 1) - startPoint (r.1 + 1)) (direction n (shiftRay s)) /
    determinant n r s = _
  rw [← rotateThird_start, ← rotateThird_start, ← rotateThird_direction]
  unfold rotateThird
  rw [← rotatePoint_sub, rotatePoint_cross]

private theorem rotateThird_crossingPoint (n : ℕ) (r s : Ray n) :
    rotateThird (crossingPoint n r s) = crossingPoint n (shiftRay r) (shiftRay s) := by
  simp only [crossingPoint, rotateThird_rayPoint, rotateThird_parameter]

private theorem rotateThird_stopped (n : ℕ) (r : Ray n) (t : ℝ) :
    onStoppedRay n (shiftRay r) t ↔ onStoppedRay n r t := by
  constructor
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun v u hv hu hut hhit => ?_⟩
    have hneq : v + 1 ≠ (shiftRay r).1 := by
      intro he
      exact hv (add_right_cancel he)
    apply h (v + 1) u hneq hu hut
    rw [← rotateThird_rayPoint, hhit, rotateThird_start]
  · rintro ⟨ht, h⟩
    refine ⟨ht, fun v u hv hu hut hhit => ?_⟩
    let w := v - 1
    have hw : w + 1 = v := sub_add_cancel _ _
    have hneq : w ≠ r.1 := by
      intro he
      exact hv (hw.symm.trans (congrArg (· + 1) he))
    apply h w u hneq hu hut
    apply rotatePoint_injective (2 * Real.pi / 3)
    change rotateThird _ = rotateThird _
    rwa [rotateThird_rayPoint, rotateThird_start, hw]

private theorem rotateThird_properCrossing (n : ℕ) (r s : Ray n) :
    properCrossing n (shiftRay r) (shiftRay s) ↔ properCrossing n r s := by
  have he : isCrossing n (shiftRay r) (shiftRay s) ↔ isCrossing n r s := by
    simp only [isCrossing, rotateThird_determinant, rotateThird_parameter, rotateThird_stopped]
  rw [properCrossing, properCrossing, he, ← rotateThird_crossingPoint]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨h, fun v hv => hp (v + 1) ?_⟩
    rw [hv, rotateThird_start]
  · rintro ⟨h, hp⟩
    refine ⟨h, fun v hv => hp (v - 1) ?_⟩
    apply rotatePoint_injective (2 * Real.pi / 3)
    change rotateThird _ = rotateThird _
    rwa [rotateThird_start, sub_add_cancel]

private theorem edgePairs_shift_eq (n : ℕ) (v w : Fin 3) :
    edgePairs n (v + 1) (w + 1) = edgePairs n v w := by
  classical
  ext r
  simp only [mem_edgePairs]
  exact rotateThird_properCrossing n (v, r.1) (w, r.2)

private theorem edgePoints_shift_eq (n : ℕ) (v w : Fin 3) :
    (edgePoints n v w).image rotateThird = edgePoints n (v + 1) (w + 1) := by
  classical
  unfold edgePoints
  rw [edgePairs_shift_eq, Finset.image_image]
  congr 1
  funext r
  exact rotateThird_crossingPoint n (v, r.1) (w, r.2)

end A338123

namespace A338123
open OMA.S_oeis_a338123

private theorem cyclic_strictPair {n : ℕ} (hn : 0 < n) (v : Fin 3) (i j : Fin n) :
    properCrossing n (v, i) (v + 1, j) ↔ strictPair i j := by
  have h₀ := properCrossing_pair_iff hn i j
  have h₁ := rotateThird_properCrossing n (0, i) (1, j)
  have h₂ := rotateThird_properCrossing n (1, i) (2, j)
  fin_cases v
  · exact h₀
  · exact h₁.trans h₀
  · exact h₂.trans (h₁.trans h₀)

private noncomputable def strictPairs (n : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun r => strictPair r.1 r.2

private noncomputable def concurrentTriples (n : ℕ) (allPairs : Bool) :
    Finset (Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun r =>
    strictPair r.1 r.2.1 ∧ strictPair r.2.1 r.2.2 ∧
      (allPairs = true → strictPair r.2.2 r.1) ∧
      concurrenceSines (localAngle n r.1) (localAngle n r.2.1) (localAngle n r.2.2) = 0

private theorem crossingPoint_support_left {n : ℕ} (r s : Ray n) :
    onSupportingLine n r (crossingPoint n r s) :=
  rayPoint_onSupportingLine _ _ _

private theorem crossingPoint_support_right {n : ℕ} {r s : Ray n}
    (hd : determinant n r s ≠ 0) : onSupportingLine n s (crossingPoint n r s) := by
  change onSupportingLine n s (rayPoint n r (crossingParameter n r s))
  rw [crossing_point_eq hd]
  exact rayPoint_onSupportingLine _ _ _

private theorem common_pair12_iff {n : ℕ} {i j k : Fin n}
    (h₀ : determinant n (0, i) (1, j) ≠ 0) (h₁ : determinant n (1, j) (2, k) ≠ 0) :
    crossingPoint n (0, i) (1, j) = crossingPoint n (1, j) (2, k) ↔
      concurrenceSines (localAngle n i) (localAngle n j) (localAngle n k) = 0 := by
  rw [← crossing_third_line h₀]
  change _ ↔ onSupportingLine n (2, k) (crossingPoint n (0, i) (1, j))
  constructor
  · intro h
    rw [h]
    exact crossingPoint_support_right h₁
  · intro h
    exact supporting_line_intersection_unique h₁ (crossingPoint_support_right h₀) h
      (crossingPoint_support_left _ _) (crossingPoint_support_right h₁)

private theorem common_pair20_of_sines {n : ℕ} {i j k : Fin n}
    (h₀ : determinant n (0, i) (1, j) ≠ 0) (h₁ : determinant n (2, k) (0, i) ≠ 0)
    (h : concurrenceSines (localAngle n i) (localAngle n j) (localAngle n k) = 0) :
    crossingPoint n (0, i) (1, j) = crossingPoint n (2, k) (0, i) := by
  have h₁' : determinant n (0, i) (2, k) ≠ 0 := by
    rwa [determinant_swap n (2, k) (0, i), neg_ne_zero]
  exact ((common_crossing_iff_sines h₀ h₁').mpr h).trans (crossing_point_eq h₁')

private theorem crossings_index_match {n : ℕ} (hn : 0 < n) {v w w' : Fin 3}
    {i j k l : Fin n}
    (h₀ : properCrossing n (v, i) (w, j)) (h₁ : properCrossing n (v, k) (w', l))
    (he : crossingPoint n (v, i) (w, j) = crossingPoint n (v, k) (w', l)) : i = k :=
  ray_index_unique hn h₀.1.2.1.1 h₁.1.2.1.1 he (h₀.2 v)

private theorem mem_concurrentTriples {n : ℕ} (hn : 0 < n) (allPairs : Bool)
    (r : Fin n × Fin n × Fin n) :
    r ∈ concurrentTriples n allPairs ↔
      properCrossing n (0, r.1) (1, r.2.1) ∧
      properCrossing n (1, r.2.1) (2, r.2.2) ∧
      (allPairs = true → properCrossing n (2, r.2.2) (0, r.1)) ∧
      concurrenceSines (localAngle n r.1) (localAngle n r.2.1) (localAngle n r.2.2) = 0 := by
  simp only [concurrentTriples, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr (cyclic_strictPair hn 0 _ _).symm
    (and_congr (cyclic_strictPair hn 1 _ _).symm
      (and_congr (imp_congr_right fun _ => (cyclic_strictPair hn 2 _ _).symm) Iff.rfl))

private theorem concurrentTriples_image {n : ℕ} (hn : 0 < n) (allPairs : Bool) :
    (concurrentTriples n allPairs).image (fun r => crossingPoint n (0, r.1) (1, r.2.1)) =
      if allPairs then edgePoints n 0 1 ∩ edgePoints n 1 2 ∩ edgePoints n 2 0
      else edgePoints n 0 1 ∩ edgePoints n 1 2 := by
  classical
  ext p
  have hcond : (p ∈ if allPairs then edgePoints n 0 1 ∩ edgePoints n 1 2 ∩ edgePoints n 2 0
      else edgePoints n 0 1 ∩ edgePoints n 1 2) ↔
      p ∈ edgePoints n 0 1 ∧ p ∈ edgePoints n 1 2 ∧ (allPairs = true → p ∈ edgePoints n 2 0) := by
    cases allPairs <;> simp [Finset.mem_inter]
  rw [hcond, Finset.mem_image]
  constructor
  · rintro ⟨⟨i, j, k⟩, hr, hp⟩
    obtain ⟨h₀, h₁, h₂, hc⟩ := (mem_concurrentTriples hn allPairs _).mp hr
    have he := (common_pair12_iff h₀.1.1 h₁.1.1).mpr hc
    refine ⟨mem_edgePoints.mpr ⟨i, j, h₀, hp⟩,
      mem_edgePoints.mpr ⟨j, k, h₁, he.symm.trans hp⟩, fun ha => ?_⟩
    exact mem_edgePoints.mpr ⟨k, i, h₂ ha, (common_pair20_of_sines h₀.1.1 (h₂ ha).1.1 hc).symm.trans hp⟩
  · rintro ⟨hp₀, hp₁, hp₂⟩
    obtain ⟨i, j, h₀, he₀⟩ := mem_edgePoints.mp hp₀
    obtain ⟨j', k, h₁, he₁⟩ := mem_edgePoints.mp hp₁
    have hswap (r s : Ray n) (h : properCrossing n r s) :
        crossingPoint n r s = crossingPoint n s r := crossing_point_eq h.1.1
    have hje := crossings_index_match hn ((properCrossing_swap _ _ _).mpr h₀) h₁
      ((hswap _ _ h₀).symm.trans (he₀.trans he₁.symm))
    subst j'
    have hc := (common_pair12_iff h₀.1.1 h₁.1.1).mp (he₀.trans he₁.symm)
    refine ⟨(i, j, k), (mem_concurrentTriples hn allPairs _).mpr ⟨h₀, h₁, fun ha => ?_, hc⟩, he₀⟩
    obtain ⟨k', i', h₂, he₂⟩ := mem_edgePoints.mp (hp₂ ha)
    have hie := crossings_index_match hn h₀ ((properCrossing_swap _ _ _).mpr h₂)
      (he₀.trans (he₂.symm.trans (hswap _ _ h₂)))
    have hke := crossings_index_match hn ((properCrossing_swap _ _ _).mpr h₁) h₂
      ((hswap _ _ h₁).symm.trans (he₁.trans he₂.symm))
    subst i'
    subst k'
    exact h₂

private theorem concurrentTriples_injOn {n : ℕ} (hn : 0 < n) (allPairs : Bool) :
    Set.InjOn (fun r : Fin n × Fin n × Fin n => crossingPoint n (0, r.1) (1, r.2.1))
      (concurrentTriples n allPairs) := by
  intro r hr s hs he
  change r ∈ concurrentTriples n allPairs at hr
  change s ∈ concurrentTriples n allPairs at hs
  change crossingPoint n (0, r.1) (1, r.2.1) = crossingPoint n (0, s.1) (1, s.2.1) at he
  obtain ⟨hr₀, hr₁, _, hrc⟩ := (mem_concurrentTriples hn allPairs r).mp hr
  obtain ⟨hs₀, hs₁, _, hsc⟩ := (mem_concurrentTriples hn allPairs s).mp hs
  have hrp := (common_pair12_iff hr₀.1.1 hr₁.1.1).mpr hrc
  have hsp := (common_pair12_iff hs₀.1.1 hs₁.1.1).mpr hsc
  have he' := hrp.symm.trans (he.trans hsp)
  apply Prod.ext (crossings_index_match hn hr₀ hs₀ he)
  apply Prod.ext (crossings_index_match hn hr₁ hs₁ he')
  exact crossings_index_match hn ((properCrossing_swap _ _ _).mpr hr₁)
    ((properCrossing_swap _ _ _).mpr hs₁) ((crossing_point_eq hr₁.1.1).symm.trans
      (he'.trans (crossing_point_eq hs₁.1.1)))

private theorem card_concurrentTriples {n : ℕ} (hn : 0 < n) (allPairs : Bool) :
    (if allPairs then edgePoints n 0 1 ∩ edgePoints n 1 2 ∩ edgePoints n 2 0
    else edgePoints n 0 1 ∩ edgePoints n 1 2).card = (concurrentTriples n allPairs).card := by
  classical
  rw [← concurrentTriples_image hn, Finset.card_image_of_injOn (concurrentTriples_injOn hn allPairs)]

private theorem card_union_three {α : Type*} [DecidableEq α] (A B C : Finset α) :
    ((A ∪ B ∪ C).card : ℤ) =
      A.card + (B.card : ℤ) + C.card - (A ∩ B).card - (B ∩ C).card - (C ∩ A).card +
        (A ∩ B ∩ C).card := by
  have h₁ : ((A ∪ B).card : ℤ) + (A ∩ B).card = A.card + (B.card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter A B
  have h₂ : ((A ∪ B ∪ C).card : ℤ) + ((A ∪ B) ∩ C).card = (A ∪ B).card + (C.card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter (A ∪ B) C
  have h₃ : (((A ∩ C) ∪ (B ∩ C)).card : ℤ) + ((A ∩ C) ∩ (B ∩ C)).card =
      (A ∩ C).card + ((B ∩ C).card : ℤ) := by
    exact_mod_cast Finset.card_union_add_card_inter (A ∩ C) (B ∩ C)
  have hd : (A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C) := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_union]
    tauto
  have ht : (A ∩ C) ∩ (B ∩ C) = A ∩ B ∩ C := by
    ext p
    simp only [Finset.mem_inter]
    tauto
  rw [hd] at h₂
  rw [ht] at h₃
  rw [Finset.inter_comm A C] at h₃ h₂
  linear_combination h₁ + h₂ - h₃

private theorem finiteVertices_arithmetic {n : ℕ} (hn : 0 < n) :
    ((finiteVertices n).card : ℤ) = 3 + 3 * ((strictPairs n).card : ℤ) -
      3 * ((concurrentTriples n false).card : ℤ) + ((concurrentTriples n true).card : ℤ) := by
  classical
  let A := edgePoints n 0 1
  let B := edgePoints n 1 2
  let C := edgePoints n 2 0
  have hA : A.image rotateThird = B := edgePoints_shift_eq n 0 1
  have hB : B.image rotateThird = C := edgePoints_shift_eq n 1 2
  have hC : C.image rotateThird = A := edgePoints_shift_eq n 2 0
  have hinj : Function.Injective rotateThird := rotatePoint_injective _
  have hBA : B.card = A.card := by rw [← hA, Finset.card_image_of_injective _ hinj]
  have hCB : C.card = B.card := by rw [← hB, Finset.card_image_of_injective _ hinj]
  have hBC : (B ∩ C).card = (A ∩ B).card := by
    calc
      _ = (A.image rotateThird ∩ B.image rotateThird).card := by rw [hA, hB]
      _ = _ := by rw [← Finset.image_inter _ _ hinj, Finset.card_image_of_injective _ hinj]
  have hCA : (C ∩ A).card = (B ∩ C).card := by
    calc
      _ = (B.image rotateThird ∩ C.image rotateThird).card := by rw [hB, hC]
      _ = _ := by rw [← Finset.image_inter _ _ hinj, Finset.card_image_of_injective _ hinj]
  have hP : edgePairs n 0 1 = strictPairs n := by
    ext r
    simpa only [strictPairs, mem_edgePairs, Finset.mem_filter, Finset.mem_univ, true_and] using
      properCrossing_pair_iff hn r.1 r.2
  have hA' : A.card = (strictPairs n).card := (card_edgePoints hn 0 1).trans (congrArg Finset.card hP)
  have hU : (A ∩ B).card = (concurrentTriples n false).card := card_concurrentTriples hn false
  have hT : (A ∩ B ∩ C).card = (concurrentTriples n true).card := card_concurrentTriples hn true
  rw [card_finiteVertices_union_edges, Nat.cast_add, Nat.cast_ofNat]
  change 3 + ((A ∪ B ∪ C).card : ℤ) = _
  rw [card_union_three, hCB, hBA, hCA, hBC, hA', hU, hT]
  ring

end A338123

namespace A338123
open OMA.S_oeis_a338123

private theorem positivePair_left_nonstop {n : ℕ} (hn : 0 < n) {i j : Fin n}
    (h : positivePair i j) : 12 * i.val ≠ 5 * n := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  intro hi
  have hiZ : 12 * (i.val : ℤ) = 5 * (n : ℤ) + 0 := by exact_mod_cast hi
  have he := pairOffset_eq_of_index hn 5 0 i hiZ (by omega) (by omega)
  unfold positivePair at h
  rw [he] at h
  omega

private theorem positivePair_right_nonstop {n : ℕ} (hn : 0 < n) {i j : Fin n}
    (h : positivePair i j) : 12 * j.val ≠ 7 * n := by
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  intro hj
  have hjZ : 12 * (j.val : ℤ) = 1 * (n : ℤ) + 6 * (n : ℤ) := by
    have hh : 12 * (j.val : ℤ) = 7 * (n : ℤ) := by exact_mod_cast hj
    omega
  have he := pairOffset_eq_of_index hn 1 (6 * (n : ℤ)) j hjZ (by omega) (by omega)
  unfold positivePair at h
  rw [he] at h
  omega

private theorem cyclic_strictPairs_iff {n : ℕ} (hn : 0 < n) (i j k : Fin n) :
    (strictPair i j ∧ strictPair j k ∧ strictPair k i) ↔
      (positivePair i j ∧ positivePair j k ∧ positivePair k i) := by
  constructor
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨h₀.1, h₁.1, h₂.1⟩
  · rintro ⟨h₀, h₁, h₂⟩
    exact ⟨⟨h₀, fun h => (positivePair_right_nonstop hn h₂ h).elim,
                 fun h => (positivePair_left_nonstop hn h₁ h).elim⟩,
           ⟨h₁, fun h => (positivePair_right_nonstop hn h₀ h).elim,
                 fun h => (positivePair_left_nonstop hn h₂ h).elim⟩,
           ⟨h₂, fun h => (positivePair_right_nonstop hn h₁ h).elim,
                 fun h => (positivePair_left_nonstop hn h₀ h).elim⟩⟩

private theorem mem_concurrentTriples_true_arithmetic {n : ℕ} (hn : 0 < n)
    (r : Fin n × Fin n × Fin n) :
    r ∈ concurrentTriples n true ↔
      (positivePair r.1 r.2.1 ∧ positivePair r.2.1 r.2.2 ∧ positivePair r.2.2 r.1) ∧
      concurrenceSines (localAngle n r.1) (localAngle n r.2.1) (localAngle n r.2.2) = 0 := by
  classical
  simp only [concurrentTriples, Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  rw [← cyclic_strictPairs_iff hn]
  tauto

private theorem concurrentTriples_true_cases {n : ℕ} (hn : 0 < n)
    (r : Fin n × Fin n × Fin n) (hr : r ∈ concurrentTriples n true) :
    let a : Fin 3 → Fin n := ![r.1, r.2.1, r.2.2]
    (∃ i, (n : ℤ) ∣ 2 * phaseIndex a i) ∨
      (∀ i, (n : ℤ) ∣ 60 * phaseIndex a i) ∨
      (∀ i j, i ≠ j →
        ((n : ℤ) ∣ 6 * ((a i).val - (a j).val : ℤ)) ∧
        ¬ (n : ℤ) ∣ 2 * ((a i).val - (a j).val : ℤ)) := by
  obtain ⟨h₀, h₁, h₂', hsin⟩ := (mem_concurrentTriples hn true r).mp hr
  have h₂ := h₂' rfl
  let a : Fin 3 → Fin n := ![r.1, r.2.1, r.2.2]
  let p := crossingPoint n (0, r.1) (1, r.2.1)
  have he : p = crossingPoint n (1, r.2.1) (2, r.2.2) :=
    (common_pair12_iff h₀.1.1 h₁.1.1).mpr hsin
  apply triangle_cases hn a p h₀.2 ?_ ?_ hsin
  · intro i
    fin_cases i
    · exact crossingPoint_support_left _ _
    · exact crossingPoint_support_right h₀.1.1
    · rw [he]
      exact crossingPoint_support_right h₁.1.1
  · intro i
    fin_cases i
    · exact h₁.1.1
    · exact h₂.1.1
    · exact h₀.1.1

end A338123

namespace A338123

private def offsetRank {n : ℕ} (c : ℤ) (i : Fin n) : ℤ :=
  ((i.val : ℤ) + c / 12) % n

private theorem offsetRank_nonneg {n : ℕ} (hn : 0 < n) (c : ℤ) (i : Fin n) :
    0 ≤ offsetRank c i :=
  Int.emod_nonneg _ (by exact_mod_cast hn.ne')

private theorem offsetRank_lt {n : ℕ} (hn : 0 < n) (c : ℤ) (i : Fin n) :
    offsetRank c i < n :=
  Int.emod_lt_of_pos _ (by exact_mod_cast hn)

private theorem offsetRank_existsUnique {n : ℕ} (hn : 0 < n) (c r : ℤ)
    (hr₀ : 0 ≤ r) (hr₁ : r < n) : ∃! i : Fin n, offsetRank c i = r := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  let t := (r - c / 12) % (n : ℤ)
  have ht₀ : 0 ≤ t := Int.emod_nonneg _ hn'.ne'
  have ht₁ : t < n := Int.emod_lt_of_pos _ hn'
  let i : Fin n := ⟨t.toNat, by omega⟩
  have hi : offsetRank c i = r := by
    have hival : (i.val : ℤ) = t := Int.toNat_of_nonneg ht₀
    rw [offsetRank, hival]
    dsimp [t]
    rw [Int.emod_add_emod, sub_add_cancel, Int.emod_eq_of_lt hr₀ hr₁]
  refine ⟨i, hi, fun j hj => ?_⟩
  apply Fin.ext
  have hj₁ : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  have he := congrArg (fun x : ℤ => (x - c / 12) % (n : ℤ)) hj
  change ((((j.val : ℤ) + c / 12) % n - c / 12) % n) = t at he
  rw [sub_eq_add_neg, Int.emod_add_emod, add_neg_cancel_right,
    Int.emod_eq_of_lt (by positivity) hj₁] at he
  change j.val = t.toNat
  omega

private theorem offsetRank_split {n : ℕ} (hn : 0 < n) (c : ℤ) (i : Fin n) :
    (12 * (i.val : ℤ) + c) % (12 * (n : ℤ)) = 12 * offsetRank c i + c % 12 := by
  let q := ((i.val : ℤ) + c / 12) / (n : ℤ)
  have hc := Int.emod_add_mul_ediv c 12
  have hq := Int.emod_add_mul_ediv ((i.val : ℤ) + c / 12) (n : ℤ)
  have h : 12 * (i.val : ℤ) + c =
      (12 * offsetRank c i + c % 12) + (12 * (n : ℤ)) * q := by
    change ((i.val : ℤ) + c / 12) % n + (n : ℤ) * q = (i.val : ℤ) + c / 12 at hq
    unfold offsetRank
    linear_combination -hc - 12 * hq
  calc
    _ = (12 * offsetRank c i + c % 12) % (12 * (n : ℤ)) := by
      rw [h, Int.add_mul_emod_self_left]
    _ = _ := by
      apply Int.emod_eq_of_lt
      · have := offsetRank_nonneg hn c i
        have := Int.emod_nonneg c (by decide : (12 : ℤ) ≠ 0)
        omega
      · have := offsetRank_lt hn c i
        have := Int.emod_lt_of_pos c (by decide : (0 : ℤ) < 12)
        omega

private theorem shifted_offset {n : ℕ} (d o : ℤ) (i : Fin n) :
    (pairOffset d i - o - 1) % (12 * (n : ℤ)) =
      (12 * (i.val : ℤ) + (-d * (n : ℤ) - o - 1)) % (12 * (n : ℤ)) := by
  rw [show pairOffset d i - o - 1 = pairOffset d i + (-o - 1) by ring,
    pairOffset, Int.emod_add_emod]
  congr 1
  ring

private theorem offset_window {M o W x : ℤ}
    (ho : 0 ≤ o) (hoW : o + W ≤ M) (hx : 0 ≤ x ∧ x < M) :
    (o < x ∧ x < o + W) ↔ (x - o - 1) % M < W - 1 := by
  by_cases h : o < x
  · have he : (x - o - 1) % M = x - o - 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [he]
    omega
  · by_cases hW : 0 < W
    · have he : (x - o - 1) % M = x - o - 1 + M := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [he]
      omega
    · have hp : 0 < M := by omega
      have := Int.emod_nonneg (x - o - 1) hp.ne'
      omega

private theorem ordered_offsets_rank {n : ℕ} (hn : 0 < n) (d e o : ℤ) (i j : Fin n)
    (ho : 0 ≤ o) (hoW : o + 6 * (n : ℤ) ≤ 12 * (n : ℤ)) :
    let c := -d * (n : ℤ) - o - 1
    let b := -e * (n : ℤ) - o - 1
    (o < pairOffset d i ∧ pairOffset d i < pairOffset e j ∧
        pairOffset e j < o + 6 * (n : ℤ)) ↔
      12 * offsetRank c i + c % 12 < 12 * offsetRank b j + b % 12 ∧
        12 * offsetRank b j + b % 12 < 6 * (n : ℤ) - 1 := by
  dsimp only
  simp only [← offsetRank_split hn, ← shifted_offset]
  let M := 12 * (n : ℤ)
  let W := 6 * (n : ℤ)
  let x := pairOffset d i
  let y := pairOffset e j
  have hM : 0 < M := by dsimp [M]; positivity
  have hx : 0 ≤ x ∧ x < M := ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
  have hy : 0 ≤ y ∧ y < M := ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩
  change (o < x ∧ x < y ∧ y < o + W) ↔
    (x - o - 1) % M < (y - o - 1) % M ∧ (y - o - 1) % M < W - 1
  have hex (h : o < x) : (x - o - 1) % M = x - o - 1 := Int.emod_eq_of_lt (by omega) (by omega)
  have hey (h : o < y) : (y - o - 1) % M = y - o - 1 := Int.emod_eq_of_lt (by omega) (by omega)
  constructor
  · rintro ⟨hl, hm, hr⟩
    rw [hex hl, hey (hl.trans hm)]
    omega
  · rintro ⟨hm, hh⟩
    have hyt := (offset_window ho hoW hy).mpr hh
    have hxt := (offset_window ho hoW hx).mpr (hm.trans hh)
    rw [hex hxt.1, hey hyt.1] at hm
    exact ⟨hxt.1, by omega, hyt.2⟩

private theorem ordered_ranks_iff {n : ℕ} (c b : ℤ) (i j : Fin n) :
    (12 * offsetRank c i + c % 12 < 12 * offsetRank b j + b % 12 ∧
      12 * offsetRank b j + b % 12 < 6 * (n : ℤ) - 1) ↔
    ((offsetRank c i < offsetRank b j ∨
        (offsetRank c i = offsetRank b j ∧ c % 12 < b % 12)) ∧
      offsetRank b j < (6 * (n : ℤ) + 10 - b % 12) / 12) := by
  have hc₀ := Int.emod_nonneg c (by decide : (12 : ℤ) ≠ 0)
  have hc₁ := Int.emod_lt_of_pos c (by decide : (0 : ℤ) < 12)
  have hb₀ := Int.emod_nonneg b (by decide : (12 : ℤ) ≠ 0)
  have hb₁ := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 12)
  omega

private noncomputable def rankTriangle (m : ℕ) (p : Prop) : Finset (Fin m × Fin m) := by
  classical
  exact Finset.univ.filter fun r => r.1 < r.2 ∨ (r.1 = r.2 ∧ p)

private theorem card_ordered_offsets_rank {n : ℕ} (hn : 0 < n) (d e o : ℤ)
    (ho : 0 ≤ o) (hoW : o + 6 * (n : ℤ) ≤ 12 * (n : ℤ)) :
    let c := -d * (n : ℤ) - o - 1
    let b := -e * (n : ℤ) - o - 1
    let m := ((6 * (n : ℤ) + 10 - b % 12) / 12).toNat
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun r => o < pairOffset d r.1 ∧ pairOffset d r.1 < pairOffset e r.2 ∧
        pairOffset e r.2 < o + 6 * (n : ℤ))).card =
      (rankTriangle m (c % 12 < b % 12)).card := by
  classical
  let c := -d * (n : ℤ) - o - 1
  let b := -e * (n : ℤ) - o - 1
  let m := ((6 * (n : ℤ) + 10 - b % 12) / 12).toNat
  have h₀ : 0 ≤ (6 * (n : ℤ) + 10 - b % 12) / 12 := by
    have := Int.emod_lt_of_pos b (by decide : (0 : ℤ) < 12)
    omega
  have hmn : m ≤ n := by
    have := Int.emod_nonneg b (by decide : (12 : ℤ) ≠ 0)
    dsimp [m]
    omega
  let src := (Finset.univ : Finset (Fin n × Fin n)).filter fun r =>
    o < pairOffset d r.1 ∧ pairOffset d r.1 < pairOffset e r.2 ∧
      pairOffset e r.2 < o + 6 * (n : ℤ)
  change src.card = (rankTriangle m (c % 12 < b % 12)).card
  have hm (r : Fin n × Fin n) :
      r ∈ src ↔
      ((offsetRank c r.1 < offsetRank b r.2 ∨
        (offsetRank c r.1 = offsetRank b r.2 ∧ c % 12 < b % 12)) ∧
        offsetRank b r.2 < (m : ℤ)) := by
    simp only [src, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ordered_offsets_rank hn d e o r.1 r.2 ho hoW).trans
      (by simpa only [m, Int.toNat_of_nonneg h₀] using ordered_ranks_iff c b r.1 r.2)
  let toFin (v : ℤ) (_hv₀ : 0 ≤ v) (hv : v < (m : ℤ)) : Fin m :=
    ⟨v.toNat, by omega⟩
  have toFin_val (v : ℤ) (hv₀ : 0 ≤ v) (hv : v < (m : ℤ)) :
      ((toFin v hv₀ hv).val : ℤ) = v := Int.toNat_of_nonneg hv₀
  have hleft (r : Fin n × Fin n) (hr : r ∈ src) : offsetRank c r.1 < (m : ℤ) := by
    have hh := (hm r).mp hr
    omega
  let f (r : Fin n × Fin n) (hr : r ∈ src) :=
    (toFin _ (offsetRank_nonneg hn c r.1) (hleft r hr),
     toFin _ (offsetRank_nonneg hn b r.2) ((hm r).mp hr).2)
  have hf₀ (r : Fin n × Fin n) (hr : r ∈ src) : ((f r hr).1.val : ℤ) = offsetRank c r.1 :=
    toFin_val _ (offsetRank_nonneg hn c r.1) (hleft r hr)
  have hf₁ (r : Fin n × Fin n) (hr : r ∈ src) : ((f r hr).2.val : ℤ) = offsetRank b r.2 :=
    toFin_val _ (offsetRank_nonneg hn b r.2) ((hm r).mp hr).2
  have hmem (u : Fin m × Fin m) :
      u ∈ rankTriangle m (c % 12 < b % 12) ↔
        ((u.1.val : ℤ) < u.2.val ∨
          ((u.1.val : ℤ) = u.2.val ∧ c % 12 < b % 12)) := by
    simp only [rankTriangle, Finset.mem_filter, Finset.mem_univ, true_and, Int.ofNat_lt,
      Int.natCast_inj, Fin.lt_def, Fin.val_inj]
  refine Finset.card_bij f (fun r hr => ?_) (fun r hr s hs he => ?_) (fun u hu => ?_)
  · rw [hmem, hf₀ r hr, hf₁ r hr]
    exact ((hm r).mp hr).1
  · have he₀ := congrArg (fun p : Fin m × Fin m => (p.1.val : ℤ)) he
    have he₁ := congrArg (fun p : Fin m × Fin m => (p.2.val : ℤ)) he
    change ((f r hr).1.val : ℤ) = (f s hs).1.val at he₀
    change ((f r hr).2.val : ℤ) = (f s hs).2.val at he₁
    rw [hf₀ r hr, hf₀ s hs] at he₀
    rw [hf₁ r hr, hf₁ s hs] at he₁
    obtain ⟨i, _, hi⟩ := offsetRank_existsUnique hn c _ (offsetRank_nonneg hn c s.1)
      (offsetRank_lt hn c s.1)
    obtain ⟨j, _, hj⟩ := offsetRank_existsUnique hn b _ (offsetRank_nonneg hn b s.2)
      (offsetRank_lt hn b s.2)
    exact Prod.ext ((hi r.1 he₀).trans (hi s.1 rfl).symm)
      ((hj r.2 he₁).trans (hj s.2 rfl).symm)
  · have hu₀ : (u.1.val : ℤ) < n := by exact_mod_cast u.1.isLt.trans_le hmn
    have hu₁ : (u.2.val : ℤ) < n := by exact_mod_cast u.2.isLt.trans_le hmn
    obtain ⟨i, hi, _⟩ := offsetRank_existsUnique hn c (u.1.val : ℤ) (by positivity) hu₀
    obtain ⟨j, hj, _⟩ := offsetRank_existsUnique hn b (u.2.val : ℤ) (by positivity) hu₁
    have hr : (i, j) ∈ src := by
      rw [hm]
      change ((offsetRank c i < offsetRank b j ∨
        (offsetRank c i = offsetRank b j ∧ c % 12 < b % 12)) ∧ offsetRank b j < _)
      rw [hi, hj]
      exact ⟨(hmem u).mp hu, by exact_mod_cast u.2.isLt⟩
    refine ⟨(i, j), hr, Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · have he := (hf₀ (i, j) hr).trans hi
      exact_mod_cast he
    · have he := (hf₁ (i, j) hr).trans hj
      exact_mod_cast he

private theorem twice_card_rankTriangle (m : ℕ) (p : Prop) [Decidable p] :
    2 * ((rankTriangle m p).card : ℤ) =
      (m : ℤ) * ((m : ℤ) - 1) + (if p then 2 * (m : ℤ) else 0) := by
  classical
  let T := (Finset.univ : Finset (Fin m × Fin m)).filter fun r => r.1 < r.2
  let U := (Finset.univ : Finset (Fin m × Fin m)).filter fun r => r.2 < r.1
  let D := (Finset.univ : Finset (Fin m × Fin m)).filter fun r => r.1 = r.2
  have htu : T.card = U.card := by
    refine Finset.card_bij (fun r _ => r.swap) ?_ ?_ ?_
    · simp [T, U]
    · intro r _ s _ h
      exact congrArg Prod.swap h
    · intro r hr
      refine ⟨r.swap, ?_, rfl⟩
      simpa [T, U] using hr
  have hd : D.card = m := by
    have h : (Finset.univ : Finset (Fin m)).card = m := by simp
    refine Eq.trans ?_ h
    symm
    refine Finset.card_bij (fun i _ => (i, i)) (fun _ _ => by simp [D]) ?_ ?_
    · exact fun i _ j _ h => congrArg Prod.fst h
    · rintro ⟨i, j⟩ hr
      have he : i = j := by simpa [D] using hr
      subst j
      exact ⟨i, Finset.mem_univ _, rfl⟩
  have htu_disj : Disjoint T U := by
    rw [Finset.disjoint_left]
    intro r hr hs
    have h₀ : r.1 < r.2 := by simpa [T] using hr
    have h₁ : r.2 < r.1 := by simpa [U] using hs
    exact (lt_asymm h₀ h₁)
  have hdiv : Disjoint (T ∪ U) D := by
    rw [Finset.disjoint_left]
    intro r hr hs
    have h₀ : r.1 < r.2 ∨ r.2 < r.1 := by simpa [T, U] using hr
    have hh : r.1 = r.2 := by simpa [D] using hs
    simpa [hh] using h₀
  have hs : T ∪ U ∪ D = Finset.univ := by
    ext r
    simp only [T, U, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy r.1 r.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hT : T.card + T.card + m = m * m := by
    have h := congrArg Finset.card hs
    rw [Finset.card_union_of_disjoint hdiv, Finset.card_union_of_disjoint htu_disj, ← htu, hd,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
    exact h
  have hT' : (T.card : ℤ) + (T.card : ℤ) + (m : ℤ) = (m : ℤ) * (m : ℤ) := by
    exact_mod_cast hT
  by_cases hp : p
  · have ht : rankTriangle m p = T ∪ D := by
      ext r
      simp [rankTriangle, T, D, hp]
    have htd : Disjoint T D := by
      rw [Finset.disjoint_left]
      intro r hr hs
      have hl : r.1 < r.2 := by simpa [T] using hr
      have he : r.1 = r.2 := by simpa [D] using hs
      simpa [he] using hl
    rw [ht, Finset.card_union_of_disjoint htd, hd, Nat.cast_add, if_pos hp]
    linarith only [hT']
  · have ht : rankTriangle m p = T := by
      ext r
      simp [rankTriangle, T, hp]
    rw [ht, if_neg hp]
    linarith only [hT']

end A338123

namespace A338123
open OMA.S_oeis_a338123

private theorem pairOffset_piecewise {n : ℕ} (hn : 0 < n) (d : ℤ) (i : Fin n)
    (hd₀ : 0 ≤ d * (n : ℤ)) (hd₁ : d * (n : ℤ) ≤ 12 * (n : ℤ)) :
    pairOffset d i =
      if d * (n : ℤ) ≤ 12 * (i.val : ℤ) then 12 * (i.val : ℤ) - d * (n : ℤ)
      else 12 * (i.val : ℤ) - d * (n : ℤ) + 12 * (n : ℤ) := by
  have hi₀ : 0 ≤ (i.val : ℤ) := by positivity
  have hi₁ : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  unfold pairOffset
  split_ifs with h
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

private def linearPair (n x y : ℤ) : Prop :=
  (5*n < x ∧ x < y + 4*n ∧ y < 7*n ∧ n ≤ y) ∨
  (5*n ≤ x ∧ 7*n < y ∧ y + 4*n < x) ∨
  (x < 5*n ∧ 7*n < y ∧ y < x + 8*n) ∨
  (x < 5*n ∧ y < n ∧ y + 4*n < x)

private theorem positivePair_linear {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    positivePair i j ↔ linearPair n (12 * (i.val : ℤ)) (12 * (j.val : ℤ)) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hi₀ : 0 ≤ (i.val : ℤ) := by positivity
  have hj₀ : 0 ≤ (j.val : ℤ) := by positivity
  have hi₁ : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  have hj₁ : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  unfold positivePair linearPair
  rw [pairOffset_piecewise hn 5 i (by omega) (by omega),
    pairOffset_piecewise hn 1 j (by omega) (by omega)]
  split_ifs <;> omega

private theorem linearPair_scale (n x y d : ℤ) (hd : 0 < d) :
    linearPair (d*n) (d*x) (d*y) ↔ linearPair n x y := by
  unfold linearPair
  simp only [mul_left_comm 5 d, mul_left_comm 4 d, mul_left_comm 7 d, mul_left_comm 8 d,
    ← mul_add, mul_lt_mul_iff_right₀ hd, mul_le_mul_iff_right₀ hd]

private theorem card_index_interval {n : ℕ} {l u : ℤ} (hl : 0 ≤ l) (hu : u ≤ n) :
    ∀ p : Fin n → Prop, (∀ i, p i ↔ l ≤ (i.val : ℤ) ∧ (i.val : ℤ) < u) →
      ∀ [DecidablePred p], (Finset.univ.filter p).card = (u-l).toNat := by
  intro p hp _
  let m := (u-l).toNat
  have hm₀ (j : Fin m) : l + (j.val : ℤ) < u := by
    have := j.isLt
    omega
  let f (j : Fin m) : Fin n := ⟨(l + (j.val : ℤ)).toNat, by have := hm₀ j; omega⟩
  have hf (j : Fin m) : ((f j).val : ℤ) = l + (j.val : ℤ) :=
    Int.toNat_of_nonneg (by omega)
  change _ = m
  rw [← Fintype.card_fin m, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun j _ => f j) ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp, hf]
    exact ⟨by omega, hm₀ j⟩
  · intro j _ k _ h
    have he := congrArg (fun i : Fin n => (i.val : ℤ)) h
    rw [hf, hf] at he
    exact Fin.ext (by omega)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp] at hi
    let j : Fin m := ⟨((i.val : ℤ)-l).toNat, by omega⟩
    refine ⟨j, Finset.mem_univ _, Fin.ext ?_⟩
    have he := hf j
    have hj : (j.val : ℤ) = (i.val : ℤ) - l := Int.toNat_of_nonneg (by omega)
    omega

private theorem twice_card_ordered_offsets {n : ℕ} (hn : 0 < n) (d e o : ℤ)
    (ho : 0 ≤ o) (hoW : o + 6 * (n : ℤ) ≤ 12 * (n : ℤ)) :
    let c := -d * (n : ℤ) - o - 1
    let b := -e * (n : ℤ) - o - 1
    let m := (6 * (n : ℤ) + 10 - b % 12) / 12
    2 * (((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun r => o < pairOffset d r.1 ∧ pairOffset d r.1 < pairOffset e r.2 ∧
        pairOffset e r.2 < o + 6 * (n : ℤ))).card : ℤ) =
      m * (m - 1) + (if c % 12 < b % 12 then 2*m else 0) := by
  dsimp only
  rw [card_ordered_offsets_rank hn d e o ho hoW, twice_card_rankTriangle]
  rw [Int.toNat_of_nonneg]
  have hh := Int.emod_lt_of_pos (-e * (n : ℤ) - o - 1) (by decide : (0 : ℤ) < 12)
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  omega

private def orderedPairFormula (n d e o : ℤ) : ℤ :=
  let c := -d * n - o - 1
  let b := -e * n - o - 1
  let m := (6*n + 10 - b % 12) / 12
  m * (m - 1) + (if c % 12 < b % 12 then 2*m else 0)

private noncomputable def positivePairs (n : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun r => positivePair r.1 r.2

private theorem twice_card_positivePairs {n : ℕ} (hn : 0 < n) :
    2 * ((positivePairs n).card : ℤ) =
      orderedPairFormula n 5 1 0 + orderedPairFormula n 1 5 (6 * (n : ℤ)) := by
  classical
  let A := (Finset.univ : Finset (Fin n × Fin n)).filter fun r =>
    0 < pairOffset 5 r.1 ∧ pairOffset 5 r.1 < pairOffset 1 r.2 ∧ pairOffset 1 r.2 < 6 * (n : ℤ)
  let B := (Finset.univ : Finset (Fin n × Fin n)).filter fun r =>
    6 * (n : ℤ) < pairOffset 1 r.1 ∧ pairOffset 1 r.1 < pairOffset 5 r.2 ∧
      pairOffset 5 r.2 < 6 * (n : ℤ) + 6 * (n : ℤ)
  have hA : 2*(A.card : ℤ) = orderedPairFormula n 5 1 0 := by
    simpa only [A, orderedPairFormula, zero_add] using
      twice_card_ordered_offsets hn 5 1 0 le_rfl (by omega)
  have hB : 2*(B.card : ℤ) = orderedPairFormula n 1 5 (6*(n : ℤ)) :=
    twice_card_ordered_offsets hn 1 5 _ (by positivity) (by omega)
  let sw : Fin n × Fin n ↪ Fin n × Fin n :=
    ⟨Prod.swap, fun _ _ he => congrArg Prod.swap he⟩
  have he : positivePairs n = A ∪ B.map sw := by
    ext r
    simp only [positivePairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_map, A, B]
    unfold positivePair
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right
        refine ⟨r.swap, ?_, rfl⟩
        rcases h with ⟨h₁,h₂,h₃⟩
        exact ⟨h₁,h₂, by change pairOffset 5 r.1 < _; omega⟩
    · rintro (h | ⟨s, hs, rfl⟩)
      · exact Or.inl h
      · right
        rcases hs with ⟨h₁,h₂,h₃⟩
        change 6 * (n : ℤ) < pairOffset 1 s.1 ∧ pairOffset 1 s.1 < pairOffset 5 s.2 ∧ pairOffset 5 s.2 < 12 * (n : ℤ)
        exact ⟨h₁,h₂, by omega⟩
  have hd : Disjoint A (B.map sw) := by
    rw [Finset.disjoint_left]
    intro r hr hs
    simp only [Finset.mem_map] at hs
    obtain ⟨s, hs, rfl⟩ := hs
    simp only [A, B, sw, Function.Embedding.coeFn_mk, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hr hs
    change 0 < pairOffset 5 s.2 ∧ pairOffset 5 s.2 < pairOffset 1 s.1 ∧ _ at hr
    omega
  rw [he, Finset.card_union_of_disjoint hd, Finset.card_map, Nat.cast_add]
  omega

private noncomputable def leftCut (n : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun r => 12 * r.1.val = 7*n ∧ 3*n < 12*r.2.val ∧ 12*r.2.val ≤ 5*n

private noncomputable def rightCut (n : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun r => 12 * r.2.val = 5*n ∧ 7*n < 12*r.1.val ∧ 12*r.1.val < 9*n

set_option maxHeartbeats 2000000 in
private theorem positivePairs_partition {n : ℕ} (hn : 0 < n) :
    positivePairs n = strictPairs n ∪ leftCut n ∪ rightCut n := by
  classical
  ext r
  obtain ⟨i,j⟩ := r
  simp only [positivePairs, strictPairs, leftCut, rightCut, Finset.mem_union,
    Finset.mem_filter, Finset.mem_univ, true_and]
  change positivePair i j ↔ (strictPair i j ∨ _) ∨ _
  have hl := fun h hp => pair_left_range hn (i := i) (j := j) hp h
  have hr := fun h hp => pair_right_range hn (i := i) (j := j) hp h
  constructor
  · intro hp
    by_cases hi : 12*i.val = 7*n
    · by_cases hj : 5*n < 12*j.val
      · exact Or.inl (Or.inl ⟨hp, fun _ => hj, by omega⟩)
      · exact Or.inl (Or.inr ⟨hi, (hl hi hp).1, by omega⟩)
    · by_cases hj : 12*j.val = 5*n
      · by_cases hk : 12*i.val < 7*n
        · exact Or.inl (Or.inl ⟨hp, by omega, fun _ => hk⟩)
        · exact Or.inr ⟨hj, by omega, (hr hj hp).2⟩
      · exact Or.inl (Or.inl ⟨hp, by omega, by omega⟩)
  · rintro ((h | ⟨hi,hj,hk⟩) | ⟨hi,hj,hk⟩)
    · exact h.1
    · apply (positivePair_linear hn i j).mpr
      have hn' : (0 : ℤ) < n := by exact_mod_cast hn
      have hi' : 12*(i.val : ℤ) = 7*n := by exact_mod_cast hi
      have hj' : 3*(n : ℤ) < 12*(j.val : ℤ) := by exact_mod_cast hj
      have hk' : 12*(j.val : ℤ) ≤ 5*n := by exact_mod_cast hk
      unfold linearPair
      omega
    · apply (positivePair_linear hn i j).mpr
      have hn' : (0 : ℤ) < n := by exact_mod_cast hn
      have hi' : 12*(j.val : ℤ) = 5*n := by exact_mod_cast hi
      have hj' : 7*(n : ℤ) < 12*(i.val : ℤ) := by exact_mod_cast hj
      have hk' : 12*(i.val : ℤ) < 9*n := by exact_mod_cast hk
      unfold linearPair
      omega

private theorem card_positivePairs_partition {n : ℕ} (hn : 0 < n) :
    (positivePairs n).card = (strictPairs n).card + (leftCut n).card + (rightCut n).card := by
  classical
  have h₁ : Disjoint (strictPairs n) (leftCut n) := by
    rw [Finset.disjoint_left]
    intro r h h'
    simp only [strictPairs, leftCut, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    exact (not_lt_of_ge h'.2.2) ((show strictPair r.1 r.2 from h).2.1 h'.1)
  have h₂ : Disjoint (strictPairs n ∪ leftCut n) (rightCut n) := by
    rw [Finset.disjoint_left]
    intro r h h'
    simp only [strictPairs, leftCut, rightCut, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at h h'
    rcases h with h | h
    · exact (not_lt_of_ge h'.2.1.le) ((show strictPair r.1 r.2 from h).2.2 h'.1)
    · exact h'.2.1.ne' h.1
  rw [positivePairs_partition hn, Finset.card_union_of_disjoint h₂, Finset.card_union_of_disjoint h₁]

private theorem card_pairCuts {n : ℕ} (hn : 0 < n) :
    ((leftCut n).card : ℤ) + (rightCut n).card =
      if 12 ∣ n then (n : ℤ) / 3 - 1 else 0 := by
  classical
  by_cases hd : 12 ∣ n
  · obtain ⟨q, rfl⟩ := hd
    have hp : 0 < q := by omega
    let i : Fin (12*q) := ⟨7*q, by omega⟩
    let j : Fin (12*q) := ⟨5*q, by omega⟩
    let A := (Finset.univ : Finset (Fin (12*q))).filter fun r => 3*q < r.val ∧ r.val ≤ 5*q
    let B := (Finset.univ : Finset (Fin (12*q))).filter fun r => 7*q < r.val ∧ r.val < 9*q
    have a : A.card = 2*q := by
      dsimp [A]
      convert (card_index_interval (l := 3*(q : ℤ)+1) (u := 5*(q : ℤ)+1)
        (by omega) (by omega) (fun r : Fin (12*q) => 3*q < r.val ∧ r.val ≤ 5*q)
        (fun r => by omega)) using 1 <;> omega
    have b : B.card = 2*q-1 := by
      dsimp [B]
      convert (card_index_interval (l := 7*(q : ℤ)+1) (u := 9*(q : ℤ))
        (by omega) (by omega) (fun r : Fin (12*q) => 7*q < r.val ∧ r.val < 9*q)
        (fun r => by omega)) using 1 <;> omega
    have ha : A.card = (leftCut (12*q)).card := by
      refine Finset.card_bij (fun r _ => (i,r)) ?_ ?_ ?_
      · intro r hr
        simp only [A, leftCut, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        change 12*(7*q) = 7*(12*q) ∧ _ ∧ _
        omega
      · exact fun r _ s _ h => congrArg Prod.snd h
      · rintro ⟨x,y⟩ h
        simp only [leftCut, Finset.mem_filter, Finset.mem_univ, true_and] at h
        refine ⟨y, ?_, Prod.ext (Fin.ext ?_) rfl⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · change 7*q = x.val
          omega
    have hb : B.card = (rightCut (12*q)).card := by
      refine Finset.card_bij (fun r _ => (r,j)) ?_ ?_ ?_
      · intro r hr
        simp only [B, rightCut, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        change 12*(5*q) = 5*(12*q) ∧ _ ∧ _
        omega
      · exact fun r _ s _ h => congrArg Prod.fst h
      · rintro ⟨x,y⟩ h
        simp only [rightCut, Finset.mem_filter, Finset.mem_univ, true_and] at h
        refine ⟨x, ?_, Prod.ext rfl (Fin.ext ?_)⟩
        · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · change 5*q = y.val
          omega
    rw [if_pos (dvd_mul_right 12 q), ← ha, ← hb, a, b]
    omega
  · have ha : leftCut n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r h
      simp only [leftCut, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hd (by omega)
    have hb : rightCut n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r h
      simp only [rightCut, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hd (by omega)
    simp [ha, hb, hd]

private theorem twice_card_strictPairs {n : ℕ} (hn : 0 < n) :
    2 * ((strictPairs n).card : ℤ) =
      orderedPairFormula n 5 1 0 + orderedPairFormula n 1 5 (6*(n : ℤ)) -
        (if 12 ∣ n then 2*((n : ℤ)/3-1) else 0) := by
  have h := twice_card_positivePairs hn
  rw [card_positivePairs_partition hn, Nat.cast_add, Nat.cast_add] at h
  have hc := card_pairCuts hn
  split_ifs at hc ⊢ <;> omega

private theorem rayPoint_parameter_inj (n : ℕ) (r : Ray n) :
    Function.Injective (rayPoint n r) := by
  intro t u h
  have hh : (t-u) • direction n r = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_right (direction_ne_zero n r))

private theorem parallel_common_chord {n : ℕ} {r s : Ray n} {t u : ℝ}
    (h : rayPoint n r t = rayPoint n s u) (hd : determinant n r s = 0) :
    cross (startPoint r.1 - startPoint s.1) (direction n r) = 0 := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (startPoint r.1).1 + t*(direction n r).1 =
    (startPoint s.1).1 + u*(direction n s).1 at h₁
  change (startPoint r.1).2 + t*(direction n r).2 =
    (startPoint s.1).2 + u*(direction n s).2 at h₂
  unfold determinant cross at hd
  simp only [cross, Prod.fst_sub, Prod.snd_sub]
  linear_combination (direction n r).2*h₁ - (direction n r).1*h₂ - u*hd

private theorem chord_sine_zero {n : ℕ} (hn : 0 < n) {i : Fin n} (d : ℕ)
    (hd : Real.sin (localAngle n i - 2 * Real.pi * (d : ℝ) / 12) = 0) :
    ∃ t : ℤ, 12*(i.val : ℤ) = d*(n : ℤ) + 6*t*(n : ℤ) := by
  obtain ⟨t, ht⟩ := Real.sin_eq_zero_iff.mp hd
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : 12*(i.val : ℝ) = (d : ℝ)*(n : ℝ) + 6*(t : ℝ)*(n : ℝ) := by
    unfold localAngle at ht
    have hp := Real.pi_ne_zero
    field_simp [hnR] at ht
    linear_combination -ht / 2
  exact ⟨t, by exact_mod_cast he⟩

private theorem bounded_chord_digit {n : ℤ} (hn : 0 < n) (x t : ℤ)
    (hx₀ : 0 ≤ x) (hx₁ : x < 12*n) :
    (x = 7*n + 6*t*n → x = n ∨ x = 7*n) ∧
    (x = 5*n + 6*t*n → x = 5*n ∨ x = 11*n) := by
  constructor <;> intro h
  · have h₀ : -1 ≤ t := by
      by_contra! hl
      have := mul_le_mul_of_nonneg_right (show 6*t ≤ -12 by omega) hn.le
      omega
    have h₁ : t ≤ 0 := by
      by_contra! hl
      have := mul_le_mul_of_nonneg_right (show 6 ≤ 6*t by omega) hn.le
      omega
    interval_cases t <;> simp_all <;> omega
  · have h₀ : 0 ≤ t := by
      by_contra! hl
      have := mul_le_mul_of_nonneg_right (show 6*t ≤ -6 by omega) hn.le
      omega
    have h₁ : t ≤ 1 := by
      by_contra! hl
      have := mul_le_mul_of_nonneg_right (show 12 ≤ 6*t by omega) hn.le
      omega
    interval_cases t <;> simp_all <;> omega

private theorem common_parallel_digits {n : ℕ} (hn : 0 < n) {i j k : Fin n}
    (h₀ : strictPair i j) (h₁ : strictPair j k)
    (he : crossingPoint n (0, i) (1, j) = crossingPoint n (2, k) (1, j))
    (hd : determinant n (2, k) (0, i) = 0) :
    12*i.val = 7*n ∧ 12*k.val = 5*n := by
  have hd' : determinant n (0, i) (2, k) = 0 := by
    rw [determinant_swap, hd, neg_zero]
  have hci := parallel_common_chord he hd'
  have hck := parallel_common_chord he.symm hd
  have hz₀ : (0 : Fin 3) ≠ 2 := by decide
  have hz₁ : (2 : Fin 3) ≠ 0 := by decide
  obtain ⟨L, hL, hL'⟩ := cross_opposite_chord hz₀ i
  obtain ⟨M, hM, hM'⟩ := cross_opposite_chord hz₁ k
  change cross (startPoint 0 - startPoint 2) (direction n (0,i)) = 0 at hci
  change cross (startPoint 2 - startPoint 0) (direction n (2,k)) = 0 at hck
  rw [hL'] at hci
  rw [hM'] at hck
  have hsi := (mul_eq_zero.mp hci).resolve_left (neg_ne_zero.mpr hL.ne')
  have hsk := (mul_eq_zero.mp hck).resolve_left (neg_ne_zero.mpr hM.ne')
  change Real.sin (localAngle n i - 2 * Real.pi * ((7 : ℕ) : ℝ) / 12) = 0 at hsi
  change Real.sin (localAngle n k - 2 * Real.pi * ((5 : ℕ) : ℝ) / 12) = 0 at hsk
  obtain ⟨ti, hti⟩ := chord_sine_zero hn 7 hsi
  obtain ⟨tk, htk⟩ := chord_sine_zero hn 5 hsk
  push_cast at hti htk
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hi₁ : (i.val : ℤ) < n := by exact_mod_cast i.isLt
  have hj₁ : (j.val : ℤ) < n := by exact_mod_cast j.isLt
  have hk₁ : (k.val : ℤ) < n := by exact_mod_cast k.isLt
  have hi₀ : 0 ≤ (i.val : ℤ) := by positivity
  have hj₀ : 0 ≤ (j.val : ℤ) := by positivity
  have hk₀ : 0 ≤ (k.val : ℤ) := by positivity
  have hi := (bounded_chord_digit hn' _ ti (by omega) (by omega)).1 hti
  have hk := (bounded_chord_digit hn' _ tk (by omega) (by omega)).2 htk
  have hp₀ := (positivePair_linear hn i j).mp h₀.1
  have hp₁ := (positivePair_linear hn j k).mp h₁.1
  have hcut (h : 12*(k.val : ℤ) = 5*(n : ℤ)) : 12*(j.val : ℤ) < 7*(n : ℤ) := by
    exact_mod_cast h₁.2.2 (by exact_mod_cast h)
  have hcut' (h : 12*(i.val : ℤ) = 7*(n : ℤ)) : 5*(n : ℤ) < 12*(j.val : ℤ) := by
    exact_mod_cast h₀.2.1 (by exact_mod_cast h)
  unfold linearPair at hp₀ hp₁
  rcases hi with hi | hi <;> rcases hk with hk | hk
  · have := hcut hk
    omega
  · omega
  · exact ⟨by exact_mod_cast hi, by exact_mod_cast hk⟩
  · have := hcut' hi
    omega

private theorem strictPair_third_of_det {n : ℕ} (hn : 0 < n) {i j k : Fin n}
    (h₀ : strictPair i j) (h₁ : strictPair j k)
    (hs : concurrenceSines (localAngle n i) (localAngle n j) (localAngle n k) = 0)
    (hd : determinant n (2,k) (0,i) ≠ 0) : strictPair k i := by
  have hp₀ := (cyclic_strictPair hn 0 i j).mpr h₀
  have hp₁ := (cyclic_strictPair hn 1 j k).mpr h₁
  apply (cyclic_strictPair hn 2 k i).mp
  have he := (common_pair20_of_sines hp₀.1.1 hd hs).symm
  have hf := (common_pair12_iff hp₀.1.1 hp₁.1.1).mpr hs
  have hk := crossing_point_eq hp₁.1.1
  have hi := crossing_point_eq hd
  have htk : crossingParameter n (2,k) (0,i) = crossingParameter n (2,k) (1,j) :=
    rayPoint_parameter_inj _ _ (he.trans (hf.trans hk))
  have hti : crossingParameter n (0,i) (2,k) = crossingParameter n (0,i) (1,j) :=
    rayPoint_parameter_inj _ _ (hi.symm.trans he)
  exact ⟨⟨hd, htk ▸ hp₁.1.2.2, hti ▸ hp₀.1.2.1⟩, fun v hv => hp₀.2 v (he.symm.trans hv)⟩

private noncomputable def collinearTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun r =>
    12*r.1.val = 7*n ∧ 12*r.2.2.val = 5*n ∧ 5*n < 12*r.2.1.val ∧ 12*r.2.1.val < 7*n

private theorem collinearTriples_partition {n : ℕ} (hn : 0 < n) :
    concurrentTriples n false = concurrentTriples n true ∪ collinearTriples n := by
  classical
  ext r
  obtain ⟨i,j,k⟩ := r
  rw [Finset.mem_union, mem_concurrentTriples hn, mem_concurrentTriples hn]
  simp only [Bool.false_eq_true, false_implies, Bool.true_eq, true_implies, true_and,
    collinearTriples, Finset.mem_filter, Finset.mem_univ]
  constructor
  · rintro ⟨hp₀, hp₁, hs⟩
    have h₀ := (cyclic_strictPair hn 0 i j).mp hp₀
    have h₁ := (cyclic_strictPair hn 1 j k).mp hp₁
    by_cases hd : determinant n (2,k) (0,i) = 0
    · right
      have he := (common_pair12_iff hp₀.1.1 hp₁.1.1).mpr hs
      obtain ⟨hi,hk⟩ := common_parallel_digits hn h₀ h₁
        (he.trans (crossing_point_eq hp₁.1.1)) hd
      exact ⟨hi, hk, h₀.2.1 hi, h₁.2.2 hk⟩
    · exact Or.inl ⟨hp₀, hp₁, (cyclic_strictPair hn 2 k i).mpr
        (strictPair_third_of_det hn h₀ h₁ hs hd), hs⟩
  · rintro (⟨hp₀,hp₁,_,hs⟩ | ⟨hi,hk,hjl,hjh⟩)
    · exact ⟨hp₀,hp₁,hs⟩
    · have hn' : (0 : ℤ) < n := by exact_mod_cast hn
      have hi' : 12*(i.val : ℤ) = 7*n := by exact_mod_cast hi
      have hk' : 12*(k.val : ℤ) = 5*n := by exact_mod_cast hk
      have hjl' : 5*(n : ℤ) < 12*(j.val : ℤ) := by exact_mod_cast hjl
      have hjh' : 12*(j.val : ℤ) < 7*(n : ℤ) := by exact_mod_cast hjh
      have h₀ : strictPair i j := ⟨(positivePair_linear hn i j).mpr (by unfold linearPair; omega),
        fun _ => hjl, by omega⟩
      have h₁ : strictPair j k := ⟨(positivePair_linear hn j k).mpr (by unfold linearPair; omega),
        by omega, fun _ => hjh⟩
      refine ⟨(cyclic_strictPair hn 0 i j).mpr h₀, (cyclic_strictPair hn 1 j k).mpr h₁, ?_⟩
      have hxi := (localAngle_lt_index hn i 7).2.2.mpr hi
      have hxk := (localAngle_lt_index hn k 5).2.2.mpr hk
      let y := localAngle n j
      have ha : localAngle n i + y - localAngle n k = y + Real.pi/3 := by rw [hxi,hxk]; norm_num; ring
      have hb : y + localAngle n k - localAngle n i = y - Real.pi/3 := by rw [hxi,hxk]; norm_num; ring
      have hc : localAngle n k + localAngle n i - y = 2*Real.pi - y := by rw [hxi,hxk]; norm_num; ring
      change Real.sin (localAngle n i + y - localAngle n k) +
        Real.sin (y + localAngle n k - localAngle n i) +
        Real.sin (localAngle n k + localAngle n i - y) = 0
      rw [ha, hb, hc, Real.sin_add, Real.sin_sub, Real.sin_sub,
        Real.cos_pi_div_three, Real.sin_two_pi, Real.cos_two_pi]
      ring

private theorem card_collinearTriples {n : ℕ} (hn : 0 < n) :
    ((collinearTriples n).card : ℤ) = if 12 ∣ n then (n : ℤ)/6 - 1 else 0 := by
  classical
  by_cases hd : 12 ∣ n
  · obtain ⟨q,rfl⟩ := hd
    have hq : 0 < q := by omega
    let i : Fin (12*q) := ⟨7*q, by omega⟩
    let k : Fin (12*q) := ⟨5*q, by omega⟩
    let A := (Finset.univ : Finset (Fin (12*q))).filter fun j => 5*q < j.val ∧ j.val < 7*q
    have ha : A.card = 2*q-1 := by
      dsimp [A]
      convert (card_index_interval (l := 5*(q : ℤ)+1) (u := 7*(q : ℤ))
        (by omega) (by omega) (fun j : Fin (12*q) => 5*q < j.val ∧ j.val < 7*q)
        (fun j => by omega)) using 1 <;> omega
    have hall : A.card = (collinearTriples (12*q)).card := by
      refine Finset.card_bij (fun j _ => (i,j,k)) ?_ ?_ ?_
      · intro j hj
        simp only [A, collinearTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        change 12*(7*q) = 7*(12*q) ∧ 12*(5*q) = 5*(12*q) ∧ _ ∧ _
        omega
      · exact fun j _ j' _ h => congrArg (fun r : Fin (12*q) × Fin (12*q) × Fin (12*q) => r.2.1) h
      · rintro ⟨x,y,z⟩ h
        simp only [collinearTriples, Finset.mem_filter, Finset.mem_univ, true_and] at h
        refine ⟨y, ?_, Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))⟩
        · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · change 7*q = x.val
          omega
        · change 5*q = z.val
          omega
    rw [if_pos (dvd_mul_right 12 q), ← hall, ha]
    omega
  · have h : collinearTriples n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro r h
      simp only [collinearTriples, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hd (by omega)
    simp [h, hd]

private theorem card_concurrentTriples_partition {n : ℕ} (hn : 0 < n) :
    ((concurrentTriples n false).card : ℤ) =
      (concurrentTriples n true).card + (if 12 ∣ n then (n : ℤ)/6 - 1 else 0) := by
  classical
  have hd : Disjoint (concurrentTriples n true) (collinearTriples n) := by
    rw [Finset.disjoint_left]
    intro r h hr
    have hp := ((mem_concurrentTriples_true_arithmetic hn r).mp h).1.2.2
    simp only [collinearTriples, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact positivePair_left_nonstop hn hp hr.2.1
  rw [collinearTriples_partition hn, Finset.card_union_of_disjoint hd, Nat.cast_add, card_collinearTriples hn]

-- Arithmetic descriptions of the two concurrence families.
noncomputable def gridAngle (n : ℕ) (i : ℤ) : ℝ :=
  2 * Real.pi * (i : ℝ) / (n : ℝ)

theorem gridAngle_sin_zero {n : ℕ} (hn : 0 < n) (i : ℤ) :
    Real.sin (gridAngle n i) = 0 ↔ (n : ℤ) ∣ 2*i := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have he : (2 : ℝ)*(i : ℝ) = (n : ℝ)*(k : ℝ) := by
      unfold gridAngle at hk
      field_simp [hn'] at hk
      linear_combination -hk
    exact_mod_cast he
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have he : (2 : ℝ)*(i : ℝ) = (n : ℝ)*(k : ℝ) := by exact_mod_cast hk
    unfold gridAngle
    field_simp [hn']
    linear_combination -he

def linearCycle (n i j k : ℤ) : Prop :=
  linearPair n (12*i) (12*j) ∧ linearPair n (12*j) (12*k) ∧ linearPair n (12*k) (12*i)

def mirrorCondition (n i j k : ℤ) : Prop :=
  n ∣ 2*(j+k-i)

def triangleGap (n i j : ℤ) : Prop :=
  (n ∣ 6*(j-i)) ∧ ¬ (n ∣ 2*(j-i))

def triangleCondition (n i j k : ℤ) : Prop :=
  triangleGap n i j ∧ triangleGap n i k ∧ triangleGap n j k

theorem triangleGap_symm {n i j : ℤ} (h : triangleGap n i j) :
    triangleGap n j i := by
  unfold triangleGap at *
  rw [show 6*(i-j) = -(6*(j-i)) by ring, show 2*(i-j) = -(2*(j-i)) by ring,
    dvd_neg, dvd_neg]
  exact h

noncomputable def tripleFilter {n : ℕ} (p : Fin n × Fin n × Fin n → Prop) :
    Finset (Fin n × Fin n × Fin n) := by
  classical
  exact Finset.univ.filter p

theorem mem_tripleFilter {n : ℕ} (p : Fin n × Fin n × Fin n → Prop)
    (r : Fin n × Fin n × Fin n) : r ∈ tripleFilter p ↔ p r := by
  classical
  simp only [tripleFilter, Finset.mem_filter, Finset.mem_univ, true_and]

theorem tripleFilter_card_rotate {n : ℕ} (p : Fin n × Fin n × Fin n → Prop) :
    (tripleFilter (fun r => p (r.2.1,r.2.2,r.1))).card = (tripleFilter p).card := by
  refine Finset.card_bij (fun r _ => (r.2.1,r.2.2,r.1)) ?_ ?_ ?_
  · intro r h
    exact (mem_tripleFilter p _).mpr
      ((mem_tripleFilter (fun r => p (r.2.1,r.2.2,r.1)) r).mp h)
  · rintro ⟨i,j,k⟩ _ ⟨i',j',k'⟩ _ h
    simp only [Prod.mk.injEq] at h ⊢
    tauto
  · rintro ⟨i,j,k⟩ h
    exact ⟨(k,i,j), (mem_tripleFilter _ _).mpr ((mem_tripleFilter _ _).mp h), rfl⟩

-- The pair inequalities subdivide the mirror family into intervals.
theorem gridAngle_cos_zero {n : ℕ} (hn : 0 < n) (i : ℤ) :
    Real.cos (gridAngle n i) = 0 ↔ ∃ k : ℤ, 4*i = (2*k+1)*(n : ℤ) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have he : (4 : ℝ)*(i : ℝ) = (2*(k : ℝ)+1)*(n : ℝ) := by
      unfold gridAngle at hk
      field_simp [hn'] at hk
      linear_combination hk
    exact_mod_cast he
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have he : (4 : ℝ)*(i : ℝ) = (2*(k : ℝ)+1)*(n : ℝ) := by exact_mod_cast hk
    unfold gridAngle
    field_simp [hn']
    linear_combination he

theorem concurrenceSines_grid {n : ℕ} (i j k : Fin n) :
    concurrenceSines (localAngle n i) (localAngle n j) (localAngle n k) =
      Real.sin (gridAngle n ((j.val : ℤ)+k.val-i.val)) +
      2 * Real.sin (gridAngle n i.val) * Real.cos (gridAngle n ((k.val : ℤ)-j.val)) := by
  let x := localAngle n i
  let y := localAngle n j
  let z := localAngle n k
  have h₁ : gridAngle n ((j.val : ℤ)+k.val-i.val) = y+z-x := by
    dsimp [gridAngle, localAngle, x, y, z]
    push_cast
    ring
  have h₂ : gridAngle n ((k.val : ℤ)-j.val) = z-y := by
    dsimp [gridAngle, localAngle, z, y]
    push_cast
    ring
  change concurrenceSines x y z = _ + 2*Real.sin x*_
  rw [h₁,h₂]
  unfold concurrenceSines
  rw [show x+y-z = x-(z-y) by ring, show z+x-y = x+(z-y) by ring,
    Real.sin_sub, Real.sin_add]
  ring

def mirrorAxis (n i j k : ℤ) : Prop :=
  (i = 0 ∧ j+k = n ∧ 7*n < 12*j ∧ 12*j < 8*n) ∨
  (2*i = n ∧ j+k = n ∧ 2*n < 12*j ∧ 12*j < 5*n) ∨
  (2*i = n ∧ j+k = n ∧ 5*n < 12*j ∧ 12*j < 7*n)

def mirrorQuarter (n i j k : ℤ) : Prop :=
  (4*(j-k) = n ∧ i = j+k-n ∧ 15*n ≤ 24*j ∧ 12*j < 10*n ∧ 12*j ≠ 8*n) ∨
  (4*(k-j) = n ∧ 2*i = 2*(j+k)-n ∧ 4*n < 12*j ∧ 12*j < 5*n) ∨
  (4*(j-k) = n ∧ i = j+k ∧ 5*n < 12*j ∧ 24*j < 15*n ∧ 12*j ≠ 7*n)

set_option maxHeartbeats 4000000 in
theorem mirror_axis_iff (n i j k : ℤ) (hn : 0 < n)
    (hi : 0 ≤ i ∧ i < n) (hj : 0 ≤ j ∧ j < n) (hk : 0 ≤ k ∧ k < n) :
    (linearCycle n i j k ∧ mirrorCondition n i j k ∧ n ∣ 2*i) ↔ mirrorAxis n i j k := by
  unfold mirrorCondition mirrorAxis linearCycle linearPair
  have hdvd : n ∣ 2*i ↔ i = 0 ∨ 2*i = n := by
    constructor
    · rintro ⟨q,h⟩
      have hq₀ : 0 ≤ q := by
        by_contra! hh
        have := mul_neg_of_pos_of_neg hn hh
        omega
      have hq₁ : q < 2 := by
        by_contra! hh
        have := mul_le_mul_of_nonneg_left hh hn.le
        omega
      interval_cases q <;> simp_all <;> omega
    · rintro (rfl | h)
      · simp
      · exact ⟨1, by omega⟩
  rw [hdvd]
  constructor
  · rintro ⟨⟨ha,hb,hc⟩,⟨q,hq⟩,hi'⟩
    have hq₀ : -1 ≤ q := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_left (show q ≤ -2 by omega) hn.le
      omega
    have hq₁ : q ≤ 3 := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_left (show 4 ≤ q by omega) hn.le
      omega
    rcases hi' with rfl | hi'
    · have hj' : 7*n < 12*j ∧ 12*j < 8*n := by
        clear hb hc
        rcases ha with ha | ha | ha | ha <;> omega
      have hk' : 4*n < 12*k ∧ 12*k < 5*n := by
        clear ha hb
        rcases hc with hc | hc | hc | hc <;> omega
      clear ha hb hc
      left
      interval_cases q <;> norm_num at hq <;> omega
    · have hj' : 2*n < 12*j ∧ 12*j < 7*n := by
        clear hb hc
        rcases ha with ha | ha | ha | ha <;> omega
      have hk' : 5*n < 12*k ∧ 12*k < 10*n := by
        clear ha hb
        rcases hc with hc | hc | hc | hc <;> omega
      clear ha hc
      have hs : j+k = n := by
        interval_cases q <;> norm_num at hq <;> omega
      have hne : 12*j ≠ 5*n := by
        rcases hb with hb | hb | hb | hb <;> omega
      right
      omega
  · rintro (h | h | h)
    · exact ⟨⟨Or.inr (Or.inr (Or.inl (by omega))), Or.inl (by omega),
        Or.inr (Or.inr (Or.inr (by omega)))⟩, ⟨2, by omega⟩, Or.inl h.1⟩
    · exact ⟨⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega))),
        Or.inl (by omega)⟩, ⟨1, by omega⟩, Or.inr h.1⟩
    · exact ⟨⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩,
        ⟨1, by omega⟩, Or.inr h.1⟩

set_option maxHeartbeats 4000000 in
theorem mirror_quarter_iff (n i j k : ℤ) (hn : 0 < n)
    (hi : 0 ≤ i ∧ i < n) (hj : 0 ≤ j ∧ j < n) (hk : 0 ≤ k ∧ k < n) :
    (linearCycle n i j k ∧ mirrorCondition n i j k ∧
      (∃ t : ℤ, 4*(k-j) = (2*t+1)*n)) ↔ mirrorQuarter n i j k := by
  unfold mirrorCondition mirrorQuarter linearCycle linearPair
  constructor
  · rintro ⟨⟨ha,hb,hc⟩,⟨q,hq⟩,t,ht⟩
    have hq₀ : -1 ≤ q := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_left (show q ≤ -2 by omega) hn.le
      omega
    have hq₁ : q ≤ 3 := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_left (show 4 ≤ q by omega) hn.le
      omega
    have ht₀ : -2 ≤ t := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_right (show 2*t+1 ≤ -5 by omega) hn.le
      omega
    have ht₁ : t ≤ 1 := by
      by_contra! hh
      have := mul_le_mul_of_nonneg_right (show 5 ≤ 2*t+1 by omega) hn.le
      omega
    interval_cases t
    · norm_num at ht
      clear ha hc
      rcases hb with hb | hb | hb | hb <;> omega
    · norm_num at ht
      have h₁ : 5*n < 12*j ∧ 12*k < 7*n := by
        clear ha hc
        rcases hb with hb | hb | hb | hb <;> omega
      clear hb
      interval_cases q
      · norm_num at hq
        clear ha hc
        omega
      · norm_num at hq
        right
        right
        clear hc
        rcases ha with ha | ha | ha | ha <;> omega
      · norm_num at hq
        clear hc
        rcases ha with ha | ha | ha | ha <;> omega
      · norm_num at hq
        left
        clear ha
        rcases hc with hc | hc | hc | hc <;> omega
      · norm_num at hq
        clear ha hc
        omega
    · norm_num at ht
      have h₁ : 4*n < 12*j ∧ 12*j < 5*n := by
        clear ha hc
        rcases hb with hb | hb | hb | hb <;> omega
      clear hb hc
      interval_cases q
      · norm_num at hq
        clear ha
        omega
      · norm_num at hq
        rcases ha with ha | ha | ha | ha <;> omega
      · norm_num at hq
        right
        left
        clear ha
        omega
      · norm_num at hq
        rcases ha with ha | ha | ha | ha <;> omega
      · norm_num at hq
        clear ha
        omega
    · norm_num at ht
      clear ha hc
      rcases hb with hb | hb | hb | hb <;> omega
  · rintro (h | h | h)
    · refine ⟨⟨Or.inr (Or.inr (Or.inl (by omega))), Or.inl (by omega), ?_⟩,
        ⟨2, by omega⟩, ⟨-1, by omega⟩⟩
      by_cases he : 12*j < 8*n
      · exact Or.inr (Or.inr (Or.inr (by omega)))
      · exact Or.inl (by omega)
    · exact ⟨⟨Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega))), Or.inl (by omega)⟩,
        ⟨1, by omega⟩, ⟨0, by omega⟩⟩
    · refine ⟨⟨?_, Or.inl (by omega), Or.inr (Or.inr (Or.inl (by omega)))⟩,
        ⟨0, by omega⟩, ⟨-1, by omega⟩⟩
      by_cases he : 12*j < 7*n
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))

theorem mem_mirrorTriples {n : ℕ} (hn : 0 < n) (r : Fin n × Fin n × Fin n) :
    (r ∈ concurrentTriples n true ∧ mirrorCondition n r.1.val r.2.1.val r.2.2.val) ↔
      mirrorAxis n r.1.val r.2.1.val r.2.2.val ∨
      mirrorQuarter n r.1.val r.2.1.val r.2.2.val := by
  obtain ⟨i,j,k⟩ := r
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hi : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < n := ⟨by positivity, by exact_mod_cast i.isLt⟩
  have hj : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < n := ⟨by positivity, by exact_mod_cast j.isLt⟩
  have hk : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < n := ⟨by positivity, by exact_mod_cast k.isLt⟩
  rw [mem_concurrentTriples_true_arithmetic hn, positivePair_linear hn,
    positivePair_linear hn, positivePair_linear hn]
  change (linearCycle n i.val j.val k.val ∧ _ = 0) ∧ mirrorCondition n i.val j.val k.val ↔ _
  rw [← mirror_axis_iff _ _ _ _ hn' hi hj hk, ← mirror_quarter_iff _ _ _ _ hn' hi hj hk,
    concurrenceSines_grid]
  have he : mirrorCondition n i.val j.val k.val →
      Real.sin (gridAngle n ((j.val : ℤ)+k.val-i.val)) = 0 := (gridAngle_sin_zero hn _).mpr
  constructor
  · rintro ⟨⟨hc,hs⟩,hm⟩
    rw [he hm, zero_add, mul_eq_zero, mul_eq_zero] at hs
    rcases hs with (h | h) | h
    · norm_num at h
    · exact Or.inl ⟨hc,hm,(gridAngle_sin_zero hn _).mp h⟩
    · exact Or.inr ⟨hc,hm,(gridAngle_cos_zero hn _).mp h⟩
  · rintro (⟨hc,hm,hh⟩ | ⟨hc,hm,hh⟩)
    · exact ⟨⟨hc,by rw [he hm, (gridAngle_sin_zero hn _).mpr hh]; ring⟩,hm⟩
    · exact ⟨⟨hc,by rw [he hm, (gridAngle_cos_zero hn _).mpr hh]; ring⟩,hm⟩

def middleTriangle (n i j k : ℤ) : Prop :=
  6*(i-j) = n ∧ 6*(k-i) = n ∧ 5*n < 12*i ∧ 12*i < 7*n

theorem triangleGap_quotient {n i j : ℤ} (hn : 0 < n)
    (hi : 0 ≤ i ∧ i < n) (hj : 0 ≤ j ∧ j < n)
    (h : triangleGap n i j) :
    ∃ q : ℤ, -5 ≤ q ∧ q ≤ 5 ∧ q % 3 ≠ 0 ∧ 6*(j-i) = q*n := by
  obtain ⟨⟨q,hq₀⟩,hnd⟩ := h
  have hq : 6*(j-i) = q*n := by simpa only [mul_comm] using hq₀
  refine ⟨q, ?_, ?_, ?_, hq⟩
  · by_contra! hl
    have := mul_le_mul_of_nonneg_right (show q ≤ -6 by omega) hn.le
    omega
  · by_contra! hl
    have := mul_le_mul_of_nonneg_right (show 6 ≤ q by omega) hn.le
    omega
  · intro hh
    apply hnd
    refine ⟨q/3, ?_⟩
    have hq' : q = 3*(q/3) := by omega
    rw [hq'] at hq
    rw [show 3*(q/3)*n = 3*(n*(q/3)) by ring] at hq
    omega

theorem triangle_pair_gap {n i j : ℤ} (hn : 0 < n)
    (hi : 0 ≤ i ∧ i < n) (hj : 0 ≤ j ∧ j < n)
    (hp : linearPair n (12*i) (12*j)) (h : triangleGap n i j) :
    6*(j-i) = -n ∨ 6*(j-i) = 2*n := by
  obtain ⟨q,hql,hqh,hqm,hq⟩ := triangleGap_quotient hn hi hj h
  clear h
  unfold linearPair at hp
  interval_cases q <;> try norm_num at hqm hq
  all_goals omega

theorem triangle_pair_bounds {n i j : ℤ} (hn : 0 < n)
    (hp : linearPair n (12*i) (12*j)) (hg : 6*(j-i) = -n) :
    5*n < 12*i ∧ 12*j < 7*n := by
  unfold linearPair at hp
  omega

set_option maxHeartbeats 4000000 in
theorem triangle_condition_iff (n i j k : ℤ) (hn : 0 < n)
    (hi : 0 ≤ i ∧ i < n) (hj : 0 ≤ j ∧ j < n) (hk : 0 ≤ k ∧ k < n) :
    (linearCycle n i j k ∧ triangleCondition n i j k) ↔
      middleTriangle n i j k ∨ middleTriangle n j k i ∨ middleTriangle n k i j := by
  constructor
  · rintro ⟨⟨ha,hb,hc⟩,h₁,h₂,h₃⟩
    rcases triangle_pair_gap hn hi hj ha h₁ with h₁' | h₁' <;>
      rcases triangle_pair_gap hn hj hk hb h₃ with h₃' | h₃' <;>
      rcases triangle_pair_gap hn hk hi hc (triangleGap_symm h₂) with h₂' | h₂'
    all_goals
      first
      | omega
      | exact Or.inr (Or.inl ⟨by omega, by omega,
          (triangle_pair_bounds hn hb h₃').1, (triangle_pair_bounds hn ha h₁').2⟩)
      | exact Or.inl ⟨by omega, by omega,
          (triangle_pair_bounds hn ha h₁').1, (triangle_pair_bounds hn hc h₂').2⟩
      | exact Or.inr (Or.inr ⟨by omega, by omega,
          (triangle_pair_bounds hn hc h₂').1, (triangle_pair_bounds hn hb h₃').2⟩)
  · intro h
    have hg (x y : ℤ) (hp : 6*(y-x) = n ∨ 6*(y-x) = -n ∨
        6*(y-x) = 2*n ∨ 6*(y-x) = -2*n) : triangleGap n x y := by
      constructor
      · rcases hp with hp | hp | hp | hp
        · exact ⟨1, by omega⟩
        · exact ⟨-1, by omega⟩
        · exact ⟨2, by omega⟩
        · exact ⟨-2, by omega⟩
      · rintro ⟨t,ht⟩
        have h₀ : -1 ≤ t := by
          by_contra! hh
          have := mul_le_mul_of_nonneg_left (show t ≤ -2 by omega) hn.le
          omega
        have h₁ : t ≤ 1 := by
          by_contra! hh
          have := mul_le_mul_of_nonneg_left (show 2 ≤ t by omega) hn.le
          omega
        interval_cases t <;> simp only [mul_zero, mul_one, mul_neg] at ht <;> omega
    unfold middleTriangle at h
    unfold linearCycle linearPair triangleCondition
    exact ⟨⟨by omega,by omega,by omega⟩,hg i j (by omega),hg i k (by omega),hg j k (by omega)⟩

theorem middleTriangle_concurrent {n : ℕ} (hn : 0 < n) (i j k : Fin n)
    (h : middleTriangle n i.val j.val k.val) :
    concurrenceSines (localAngle n i) (localAngle n j) (localAngle n k) = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ha : (6 : ℝ)*((i.val : ℝ)-j.val) = n := by exact_mod_cast h.1
  have hb : (6 : ℝ)*((k.val : ℝ)-i.val) = n := by exact_mod_cast h.2.1
  have hj' : localAngle n i - localAngle n j = Real.pi/3 := by
    unfold localAngle
    rw [← sub_div]
    apply (div_eq_div_iff hn' (by norm_num : (3 : ℝ) ≠ 0)).2
    linear_combination Real.pi * ha
  have hk' : localAngle n k - localAngle n i = Real.pi/3 := by
    unfold localAngle
    rw [← sub_div]
    apply (div_eq_div_iff hn' (by norm_num : (3 : ℝ) ≠ 0)).2
    linear_combination Real.pi * hb
  have hj : localAngle n j = localAngle n i - Real.pi/3 := by linarith
  have hk : localAngle n k = localAngle n i + Real.pi/3 := by linarith
  let x := localAngle n i
  unfold concurrenceSines
  rw [hj,hk]
  change Real.sin (x+(x-Real.pi/3)-(x+Real.pi/3)) +
    Real.sin (x-Real.pi/3+(x+Real.pi/3)-x) +
    Real.sin (x+Real.pi/3+x-(x-Real.pi/3)) = 0
  rw [show x+(x-Real.pi/3)-(x+Real.pi/3) = x-(2*Real.pi/3) by ring,
    show x-Real.pi/3+(x+Real.pi/3)-x = x by ring,
    show x+Real.pi/3+x-(x-Real.pi/3) = x+(2*Real.pi/3) by ring,
    Real.sin_sub, Real.sin_add,
    show 2*Real.pi/3 = Real.pi-Real.pi/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

theorem concurrenceSines_cycle (x y z : ℝ) :
    concurrenceSines x y z = concurrenceSines y z x := by
  unfold concurrenceSines
  ring

theorem mem_triangleTriples {n : ℕ} (hn : 0 < n) (r : Fin n × Fin n × Fin n) :
    (r ∈ concurrentTriples n true ∧ triangleCondition n r.1.val r.2.1.val r.2.2.val) ↔
      middleTriangle n r.1.val r.2.1.val r.2.2.val ∨
      middleTriangle n r.2.1.val r.2.2.val r.1.val ∨
      middleTriangle n r.2.2.val r.1.val r.2.1.val := by
  obtain ⟨i,j,k⟩ := r
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hi : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < n := ⟨by positivity, by exact_mod_cast i.isLt⟩
  have hj : 0 ≤ (j.val : ℤ) ∧ (j.val : ℤ) < n := ⟨by positivity, by exact_mod_cast j.isLt⟩
  have hk : 0 ≤ (k.val : ℤ) ∧ (k.val : ℤ) < n := ⟨by positivity, by exact_mod_cast k.isLt⟩
  rw [mem_concurrentTriples_true_arithmetic hn, positivePair_linear hn,
    positivePair_linear hn, positivePair_linear hn]
  change (linearCycle n i.val j.val k.val ∧ _ = 0) ∧ triangleCondition n i.val j.val k.val ↔ _
  have he := triangle_condition_iff _ _ _ _ hn' hi hj hk
  constructor
  · rintro ⟨⟨hc,_⟩,ht⟩
    exact he.mp ⟨hc,ht⟩
  · intro h
    obtain ⟨hc,ht⟩ := he.mpr h
    refine ⟨⟨hc,?_⟩,ht⟩
    rcases h with h | h | h
    · exact middleTriangle_concurrent hn _ _ _ h
    · rw [concurrenceSines_cycle]
      exact middleTriangle_concurrent hn _ _ _ h
    · rw [concurrenceSines_cycle, concurrenceSines_cycle]
      exact middleTriangle_concurrent hn _ _ _ h

-- Parametrize a family by the free index in its interval.
theorem card_affine_fiber {n : ℕ} (p : Fin n × Fin n × Fin n → Prop)
    (l u : ℤ) (f g : ℤ → ℤ) (hl : 0 ≤ l) (hu : u ≤ n)
    (hpt : ∀ i j k : Fin n, p (i,j,k) ↔
      (i.val : ℤ) = f j.val ∧ (k.val : ℤ) = g j.val ∧ l ≤ (j.val : ℤ) ∧ (j.val : ℤ) < u)
    (hb : ∀ y : ℤ, l ≤ y → y < u → (0 ≤ f y ∧ f y < n) ∧ (0 ≤ g y ∧ g y < n))
    [DecidablePred p] :
    ((Finset.univ.filter p).card : ℤ) = max 0 (u-l) := by
  let A := (Finset.univ : Finset (Fin n)).filter fun j => l ≤ (j.val : ℤ) ∧ (j.val : ℤ) < u
  have hA : A.card = (u-l).toNat :=
    card_index_interval hl hu _ (fun _ => Iff.rfl)
  have hu₀ (j : Fin n) (hj : j ∈ A) : l ≤ (j.val : ℤ) ∧ (j.val : ℤ) < u := by
    simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using hj
  let i (j : Fin n) (hj : j ∈ A) : Fin n :=
    ⟨(f j.val).toNat, by have := (hb j.val (hu₀ j hj).1 (hu₀ j hj).2).1; omega⟩
  let k (j : Fin n) (hj : j ∈ A) : Fin n :=
    ⟨(g j.val).toNat, by have := (hb j.val (hu₀ j hj).1 (hu₀ j hj).2).2; omega⟩
  have hi (j : Fin n) (hj : j ∈ A) : ((i j hj).val : ℤ) = f j.val :=
    Int.toNat_of_nonneg (hb j.val (hu₀ j hj).1 (hu₀ j hj).2).1.1
  have hk (j : Fin n) (hj : j ∈ A) : ((k j hj).val : ℤ) = g j.val :=
    Int.toNat_of_nonneg (hb j.val (hu₀ j hj).1 (hu₀ j hj).2).2.1
  have he : A.card = (Finset.univ.filter p).card := by
    refine Finset.card_bij (fun j hj => (i j hj,j,k j hj)) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hpt _ _ _).mpr ⟨hi j hj,hk j hj,hu₀ j hj⟩
    · exact fun j _ j' _ h => congrArg (fun r : Fin n × Fin n × Fin n => r.2.1) h
    · rintro ⟨x,y,z⟩ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpt] at h
      have hy : y ∈ A := by
        simpa only [A, Finset.mem_filter, Finset.mem_univ, true_and] using h.2.2
      refine ⟨y,hy,Prod.ext (Fin.ext ?_) (Prod.ext rfl (Fin.ext ?_))⟩
      · exact_mod_cast (hi y hy).trans h.1.symm
      · exact_mod_cast (hk y hy).trans h.2.1.symm
  rw [← he, hA]
  omega

theorem tripleFilter_card_or {n : ℕ} (p q : Fin n × Fin n × Fin n → Prop)
    (h : ∀ r, p r → ¬ q r) :
    ((tripleFilter (fun r => p r ∨ q r)).card : ℤ) =
      (tripleFilter p).card + ((tripleFilter q).card : ℤ) := by
  classical
  have he : tripleFilter (fun r => p r ∨ q r) = tripleFilter p ∪ tripleFilter q := by
    ext r
    simp only [mem_tripleFilter, Finset.mem_union]
  rw [he, Finset.card_union_of_disjoint, Nat.cast_add]
  rw [Finset.disjoint_left]
  intro r
  simp only [mem_tripleFilter]
  exact h r

theorem card_mirror_fiber {n : ℕ} (p : Fin n × Fin n × Fin n → Prop)
    (l u : ℤ) (f g : ℤ → ℤ) (hl : 0 ≤ l) (hu : u ≤ n) (hlu : l ≤ u)
    (hpt : ∀ i j k : Fin n, p (i,j,k) ↔
      (i.val : ℤ) = f j.val ∧ (k.val : ℤ) = g j.val ∧ l ≤ (j.val : ℤ) ∧ (j.val : ℤ) < u)
    (hb : ∀ y : ℤ, l ≤ y → y < u → (0 ≤ f y ∧ f y < n) ∧ (0 ≤ g y ∧ g y < n)) :
    ((tripleFilter p).card : ℤ) = u-l := by
  classical
  rw [← max_eq_right (sub_nonneg.mpr hlu)]
  exact card_affine_fiber p l u f g hl hu hpt hb

theorem tripleFilter_card_false {n : ℕ} (p : Fin n × Fin n × Fin n → Prop)
    (h : ∀ r, ¬ p r) : ((tripleFilter p).card : ℤ) = 0 := by
  have he : tripleFilter p = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    (fun r hr => h r ((mem_tripleFilter _ _).mp hr))
  simp [he]

def mirrorFormula (n : ℤ) : ℤ :=
  ((8*n+11)/12-(7*n/12+1)) +
  (if 2 ∣ n then ((5*n+11)/12-(2*n/12+1)) + ((7*n+11)/12-(5*n/12+1)) else 0) +
  (if 4 ∣ n then ((8*n+11)/12-(15*n/24+1)) + ((10*n+11)/12-(8*n/12+1)) + ((3*n+7)/8-(4*n/12+1)) + ((5*n+11)/12-(3*n/8+1)) + ((7*n+11)/12-(5*n/12+1)) + ((15*n+23)/24-(7*n/12+1)) else 0)

def mirrorFiber0 {n : ℕ} (r : Fin n × Fin n × Fin n) : Prop :=
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  i = 0 ∧ j+k = n ∧ 7*n < 12*j ∧ 12*j < 8*n
def mirrorFiber1 {n : ℕ} (r : Fin n × Fin n × Fin n) : Prop :=
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  2*i = n ∧ j+k = n ∧ 2*n < 12*j ∧ 12*j < 5*n
def mirrorFiber2 {n : ℕ} (r : Fin n × Fin n × Fin n) : Prop :=
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  2*i = n ∧ j+k = n ∧ 5*n < 12*j ∧ 12*j < 7*n
def mirrorFiber3 {n : ℕ} (r : Fin n × Fin n × Fin n) : Prop :=
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  4*(j-k) = n ∧ i = j+k-n ∧ 15*n < 24*j ∧ 12*j < 8*n
def mirrorFiber4 {n : ℕ} (r : Fin n × Fin n × Fin n) : Prop :=
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  4*(j-k) = n ∧ i = j+k-n ∧ 8*n < 12*j ∧ 12*j < 10*n
def mirrorFiber5 {n : ℕ} (r : Fin n × Fin n × Fin n) : Prop :=
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  4*(k-j) = n ∧ 2*i = 2*(j+k)-n ∧ 4*n < 12*j ∧ 8*j < 3*n
def mirrorFiber6 {n : ℕ} (r : Fin n × Fin n × Fin n) : Prop :=
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  4*(k-j) = n ∧ 2*i = 2*(j+k)-n ∧ 3*n < 8*j ∧ 12*j < 5*n
def mirrorFiber7 {n : ℕ} (r : Fin n × Fin n × Fin n) : Prop :=
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  4*(j-k) = n ∧ i = j+k ∧ 5*n < 12*j ∧ 12*j < 7*n
def mirrorFiber8 {n : ℕ} (r : Fin n × Fin n × Fin n) : Prop :=
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  4*(j-k) = n ∧ i = j+k ∧ 7*n < 12*j ∧ 24*j < 15*n

theorem mirror_fiber_partition {n : ℕ} (hn : 0 < n) (r : Fin n × Fin n × Fin n) :
    (r ∈ concurrentTriples n true ∧ mirrorCondition n r.1.val r.2.1.val r.2.2.val) ↔
      mirrorFiber0 r ∨ mirrorFiber1 r ∨ mirrorFiber2 r ∨ mirrorFiber3 r ∨ mirrorFiber4 r ∨ mirrorFiber5 r ∨ mirrorFiber6 r ∨ mirrorFiber7 r ∨ mirrorFiber8 r := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [mem_mirrorTriples hn]
  simp only [mirrorAxis,mirrorQuarter,mirrorFiber0,mirrorFiber1,mirrorFiber2,mirrorFiber3,mirrorFiber4,mirrorFiber5,mirrorFiber6,mirrorFiber7,mirrorFiber8]
  constructor
  · rintro ((h | h | h) | (h | h | h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · by_cases he : 15*(n : ℤ) = 24*(r.2.1.val : ℤ)
      · exact Or.inl (by omega)
      · right; right; right
        by_cases hb : 12*(r.2.1.val : ℤ) < 8*n
        · left; omega
        · right; left; omega
    · by_cases he : 3*(n : ℤ) = 8*(r.2.1.val : ℤ)
      · exact Or.inr (Or.inl (by omega))
      · right; right; right; right; right
        by_cases hb : 8*(r.2.1.val : ℤ) < 3*n
        · left; omega
        · right; left; omega
    · right; right; right; right; right; right; right
      by_cases hb : 12*(r.2.1.val : ℤ) < 7*n
      · left; omega
      · right; omega
  · rintro (h | h | h | h | h | h | h | h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · exact Or.inl (Or.inr (Or.inr h))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))
    · exact Or.inr (Or.inr (Or.inr (by omega)))

theorem card_mirrorFiber0 {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (mirrorFiber0 (n := n))).card : ℤ) = ((8*(n : ℤ)+11)/12) - (7*(n : ℤ)/12+1) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  apply card_mirror_fiber mirrorFiber0 (7*(n : ℤ)/12+1) ((8*(n : ℤ)+11)/12) (fun y => 0) (fun y => (n : ℤ)-y)
  · omega
  · omega
  · omega
  · intro i j k
    dsimp [mirrorFiber0]
    omega
  · intro y hyl hyu

    omega

theorem card_mirrorFiber1 {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (mirrorFiber1 (n := n))).card : ℤ) = if 2 ∣ (n : ℤ) then ((5*(n : ℤ)+11)/12) - (2*(n : ℤ)/12+1) else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  split_ifs with hd
  · have hd' := Int.emod_eq_zero_of_dvd hd
    apply card_mirror_fiber mirrorFiber1 (2*(n : ℤ)/12+1) ((5*(n : ℤ)+11)/12) (fun y => (n : ℤ)/2) (fun y => (n : ℤ)-y)
    · omega
    · omega
    · omega
    · intro i j k
      dsimp [mirrorFiber1]
      omega
    · intro y hyl hyu

      omega
  · apply tripleFilter_card_false
    intro r hr
    dsimp [mirrorFiber1] at hr
    exact hd (by omega)

theorem card_mirrorFiber2 {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (mirrorFiber2 (n := n))).card : ℤ) = if 2 ∣ (n : ℤ) then ((7*(n : ℤ)+11)/12) - (5*(n : ℤ)/12+1) else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  split_ifs with hd
  · have hd' := Int.emod_eq_zero_of_dvd hd
    apply card_mirror_fiber mirrorFiber2 (5*(n : ℤ)/12+1) ((7*(n : ℤ)+11)/12) (fun y => (n : ℤ)/2) (fun y => (n : ℤ)-y)
    · omega
    · omega
    · omega
    · intro i j k
      dsimp [mirrorFiber2]
      omega
    · intro y hyl hyu

      omega
  · apply tripleFilter_card_false
    intro r hr
    dsimp [mirrorFiber2] at hr
    exact hd (by omega)

theorem card_mirrorFiber3 {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (mirrorFiber3 (n := n))).card : ℤ) = if 4 ∣ (n : ℤ) then ((8*(n : ℤ)+11)/12) - (15*(n : ℤ)/24+1) else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  split_ifs with hd
  · have hd' := Int.emod_eq_zero_of_dvd hd
    apply card_mirror_fiber mirrorFiber3 (15*(n : ℤ)/24+1) ((8*(n : ℤ)+11)/12) (fun y => 2*y-5*((n : ℤ)/4)) (fun y => y-(n : ℤ)/4)
    · omega
    · omega
    · omega
    · intro i j k
      dsimp [mirrorFiber3]
      omega
    · intro y hyl hyu

      omega
  · apply tripleFilter_card_false
    intro r hr
    dsimp [mirrorFiber3] at hr
    exact hd (by omega)

theorem card_mirrorFiber4 {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (mirrorFiber4 (n := n))).card : ℤ) = if 4 ∣ (n : ℤ) then ((10*(n : ℤ)+11)/12) - (8*(n : ℤ)/12+1) else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  split_ifs with hd
  · have hd' := Int.emod_eq_zero_of_dvd hd
    apply card_mirror_fiber mirrorFiber4 (8*(n : ℤ)/12+1) ((10*(n : ℤ)+11)/12) (fun y => 2*y-5*((n : ℤ)/4)) (fun y => y-(n : ℤ)/4)
    · omega
    · omega
    · omega
    · intro i j k
      dsimp [mirrorFiber4]
      omega
    · intro y hyl hyu

      omega
  · apply tripleFilter_card_false
    intro r hr
    dsimp [mirrorFiber4] at hr
    exact hd (by omega)

theorem card_mirrorFiber5 {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (mirrorFiber5 (n := n))).card : ℤ) = if 4 ∣ (n : ℤ) then ((3*(n : ℤ)+7)/8) - (4*(n : ℤ)/12+1) else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  split_ifs with hd
  · have hd' := Int.emod_eq_zero_of_dvd hd
    apply card_mirror_fiber mirrorFiber5 (4*(n : ℤ)/12+1) ((3*(n : ℤ)+7)/8) (fun y => 2*y-(n : ℤ)/4) (fun y => y+(n : ℤ)/4)
    · omega
    · omega
    · omega
    · intro i j k
      dsimp [mirrorFiber5]
      omega
    · intro y hyl hyu

      omega
  · apply tripleFilter_card_false
    intro r hr
    dsimp [mirrorFiber5] at hr
    exact hd (by omega)

theorem card_mirrorFiber6 {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (mirrorFiber6 (n := n))).card : ℤ) = if 4 ∣ (n : ℤ) then ((5*(n : ℤ)+11)/12) - (3*(n : ℤ)/8+1) else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  split_ifs with hd
  · have hd' := Int.emod_eq_zero_of_dvd hd
    apply card_mirror_fiber mirrorFiber6 (3*(n : ℤ)/8+1) ((5*(n : ℤ)+11)/12) (fun y => 2*y-(n : ℤ)/4) (fun y => y+(n : ℤ)/4)
    · omega
    · omega
    · omega
    · intro i j k
      dsimp [mirrorFiber6]
      omega
    · intro y hyl hyu

      omega
  · apply tripleFilter_card_false
    intro r hr
    dsimp [mirrorFiber6] at hr
    exact hd (by omega)

theorem card_mirrorFiber7 {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (mirrorFiber7 (n := n))).card : ℤ) = if 4 ∣ (n : ℤ) then ((7*(n : ℤ)+11)/12) - (5*(n : ℤ)/12+1) else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  split_ifs with hd
  · have hd' := Int.emod_eq_zero_of_dvd hd
    apply card_mirror_fiber mirrorFiber7 (5*(n : ℤ)/12+1) ((7*(n : ℤ)+11)/12) (fun y => 2*y-(n : ℤ)/4) (fun y => y-(n : ℤ)/4)
    · omega
    · omega
    · omega
    · intro i j k
      dsimp [mirrorFiber7]
      omega
    · intro y hyl hyu

      omega
  · apply tripleFilter_card_false
    intro r hr
    dsimp [mirrorFiber7] at hr
    exact hd (by omega)

theorem card_mirrorFiber8 {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (mirrorFiber8 (n := n))).card : ℤ) = if 4 ∣ (n : ℤ) then ((15*(n : ℤ)+23)/24) - (7*(n : ℤ)/12+1) else 0 := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  split_ifs with hd
  · have hd' := Int.emod_eq_zero_of_dvd hd
    apply card_mirror_fiber mirrorFiber8 (7*(n : ℤ)/12+1) ((15*(n : ℤ)+23)/24) (fun y => 2*y-(n : ℤ)/4) (fun y => y-(n : ℤ)/4)
    · omega
    · omega
    · omega
    · intro i j k
      dsimp [mirrorFiber8]
      omega
    · intro y hyl hyu

      omega
  · apply tripleFilter_card_false
    intro r hr
    dsimp [mirrorFiber8] at hr
    exact hd (by omega)

set_option maxHeartbeats 12000000 in
theorem card_mirrorTriples {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (fun r => r ∈ concurrentTriples n true ∧
      mirrorCondition n r.1.val r.2.1.val r.2.2.val)).card : ℤ) = mirrorFormula n := by
  classical
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have he : tripleFilter (fun r => r ∈ concurrentTriples n true ∧
      mirrorCondition n r.1.val r.2.1.val r.2.2.val) =
        tripleFilter (fun r => mirrorFiber0 r ∨ mirrorFiber1 r ∨ mirrorFiber2 r ∨ mirrorFiber3 r ∨ mirrorFiber4 r ∨ mirrorFiber5 r ∨ mirrorFiber6 r ∨ mirrorFiber7 r ∨ mirrorFiber8 r) := by
    ext r
    simp only [mem_tripleFilter]
    exact mirror_fiber_partition hn r
  rw [he]
  rw [tripleFilter_card_or mirrorFiber0 (fun r => mirrorFiber1 r ∨ mirrorFiber2 r ∨ mirrorFiber3 r ∨ mirrorFiber4 r ∨ mirrorFiber5 r ∨ mirrorFiber6 r ∨ mirrorFiber7 r ∨ mirrorFiber8 r) (by
    intro r hp hq
    simp only [mirrorFiber0, mirrorFiber1, mirrorFiber2, mirrorFiber3, mirrorFiber4, mirrorFiber5, mirrorFiber6, mirrorFiber7, mirrorFiber8] at hp hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;> omega)]
  rw [tripleFilter_card_or mirrorFiber1 (fun r => mirrorFiber2 r ∨ mirrorFiber3 r ∨ mirrorFiber4 r ∨ mirrorFiber5 r ∨ mirrorFiber6 r ∨ mirrorFiber7 r ∨ mirrorFiber8 r) (by
    intro r hp hq
    simp only [mirrorFiber1, mirrorFiber2, mirrorFiber3, mirrorFiber4, mirrorFiber5, mirrorFiber6, mirrorFiber7, mirrorFiber8] at hp hq
    rcases hq with hq | hq | hq | hq | hq | hq | hq <;> omega)]
  rw [tripleFilter_card_or mirrorFiber2 (fun r => mirrorFiber3 r ∨ mirrorFiber4 r ∨ mirrorFiber5 r ∨ mirrorFiber6 r ∨ mirrorFiber7 r ∨ mirrorFiber8 r) (by
    intro r hp hq
    simp only [mirrorFiber2, mirrorFiber3, mirrorFiber4, mirrorFiber5, mirrorFiber6, mirrorFiber7, mirrorFiber8] at hp hq
    rcases hq with hq | hq | hq | hq | hq | hq <;> omega)]
  rw [tripleFilter_card_or mirrorFiber3 (fun r => mirrorFiber4 r ∨ mirrorFiber5 r ∨ mirrorFiber6 r ∨ mirrorFiber7 r ∨ mirrorFiber8 r) (by
    intro r hp hq
    simp only [mirrorFiber3, mirrorFiber4, mirrorFiber5, mirrorFiber6, mirrorFiber7, mirrorFiber8] at hp hq
    rcases hq with hq | hq | hq | hq | hq <;> omega)]
  rw [tripleFilter_card_or mirrorFiber4 (fun r => mirrorFiber5 r ∨ mirrorFiber6 r ∨ mirrorFiber7 r ∨ mirrorFiber8 r) (by
    intro r hp hq
    simp only [mirrorFiber4, mirrorFiber5, mirrorFiber6, mirrorFiber7, mirrorFiber8] at hp hq
    rcases hq with hq | hq | hq | hq <;> omega)]
  rw [tripleFilter_card_or mirrorFiber5 (fun r => mirrorFiber6 r ∨ mirrorFiber7 r ∨ mirrorFiber8 r) (by
    intro r hp hq
    simp only [mirrorFiber5, mirrorFiber6, mirrorFiber7, mirrorFiber8] at hp hq
    rcases hq with hq | hq | hq <;> omega)]
  rw [tripleFilter_card_or mirrorFiber6 (fun r => mirrorFiber7 r ∨ mirrorFiber8 r) (by
    intro r hp hq
    simp only [mirrorFiber6, mirrorFiber7, mirrorFiber8] at hp hq
    rcases hq with hq | hq <;> omega)]
  rw [tripleFilter_card_or mirrorFiber7 (fun r => mirrorFiber8 r) (by
    intro r hp hq
    simp only [mirrorFiber7, mirrorFiber8] at hp hq
    omega)]
  rw [card_mirrorFiber0 hn, card_mirrorFiber1 hn, card_mirrorFiber2 hn, card_mirrorFiber3 hn, card_mirrorFiber4 hn, card_mirrorFiber5 hn, card_mirrorFiber6 hn, card_mirrorFiber7 hn, card_mirrorFiber8 hn]
  unfold mirrorFormula
  split_ifs <;> ring

def triangleFormula (n : ℤ) : ℤ :=
  if 6 ∣ n then 3 * ((7*n+11)/12 - (5*n/12+1)) else 0

theorem card_triangleTriples {n : ℕ} (hn : 0 < n) :
    ((tripleFilter (fun r => r ∈ concurrentTriples n true ∧
      triangleCondition n r.1.val r.2.1.val r.2.2.val)).card : ℤ) = triangleFormula n := by
  let p (r : Fin n × Fin n × Fin n) :=
    middleTriangle n r.1.val r.2.1.val r.2.2.val
  let q (r : Fin n × Fin n × Fin n) := p (r.2.1,r.2.2,r.1)
  let s (r : Fin n × Fin n × Fin n) := q (r.2.1,r.2.2,r.1)
  have he : tripleFilter (fun r => r ∈ concurrentTriples n true ∧
      triangleCondition n r.1.val r.2.1.val r.2.2.val) =
      tripleFilter (fun r => p r ∨ q r ∨ s r) := by
    ext r
    simp only [mem_tripleFilter]
    exact mem_triangleTriples hn r
  have h₁ : ∀ r, p r → ¬ (q r ∨ s r) := by
    intro r hp hq
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    simp only [p,q,s,middleTriangle] at hp hq
    omega
  have h₂ : ∀ r, q r → ¬ s r := by
    intro r hq hs
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    simp only [p,q,s,middleTriangle] at hq hs
    omega
  have hqp : (tripleFilter q).card = (tripleFilter p).card := tripleFilter_card_rotate p
  have hsq : (tripleFilter s).card = (tripleFilter q).card := tripleFilter_card_rotate q
  rw [he, tripleFilter_card_or p (fun r => q r ∨ s r) h₁, tripleFilter_card_or q s h₂,
    hsq, hqp]
  have h : ((tripleFilter q).card : ℤ) =
      if 6 ∣ (n : ℤ) then (7*(n : ℤ)+11)/12 - (5*(n : ℤ)/12+1) else 0 := by
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    split_ifs with hd
    · have hd' := Int.emod_eq_zero_of_dvd hd
      apply card_mirror_fiber q (5*(n : ℤ)/12+1) ((7*(n : ℤ)+11)/12)
        (fun y => y+n/6) (fun y => y-n/6)
      · omega
      · omega
      · omega
      · intro i j k
        dsimp [q,p,middleTriangle]
        omega
      · intro y hyl hyu
        omega
    · apply tripleFilter_card_false
      intro r hr
      dsimp [q,p,middleTriangle] at hr
      exact hd (by omega)
  rw [← hqp, h]
  unfold triangleFormula
  split_ifs <;> ring

-- Subtract the family indicators. The remaining weight is supported on the 120-point grid.
def phaseGrid (n i j k : ℤ) : Prop :=
  (n ∣ 60*(j+k-i)) ∧ (n ∣ 60*(k+i-j)) ∧ (n ∣ 60*(i+j-k))

instance (n i j k : ℤ) : Decidable (mirrorCondition n i j k) := by
  unfold mirrorCondition
  infer_instance

instance (n i j k : ℤ) : Decidable (triangleCondition n i j k) := by
  unfold triangleCondition triangleGap
  infer_instance

instance (n i j k : ℤ) : Decidable (phaseGrid n i j k) := by
  unfold phaseGrid
  infer_instance

theorem phaseGrid_rotate {n i j k : ℤ} :
    phaseGrid n j k i ↔ phaseGrid n i j k := by
  unfold phaseGrid
  tauto

theorem triangleCondition_rotate {n i j k : ℤ} :
    triangleCondition n j k i ↔ triangleCondition n i j k := by
  constructor
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨triangleGap_symm h₂, triangleGap_symm h₃, h₁⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨h₃, triangleGap_symm h₁, triangleGap_symm h₂⟩

theorem phaseGrid_of_small_phases {n i j k c : ℤ} (hc : c ∣ 60)
    (h₁ : n ∣ c*(j+k-i)) (h₂ : n ∣ c*(k+i-j)) (h₃ : n ∣ c*(i+j-k)) :
    phaseGrid n i j k := by
  obtain ⟨l,hl⟩ := hc
  refine ⟨?_,?_,?_⟩
  · rw [hl, mul_comm c l, mul_assoc]
    exact dvd_mul_of_dvd_right h₁ _
  · rw [hl, mul_comm c l, mul_assoc]
    exact dvd_mul_of_dvd_right h₂ _
  · rw [hl, mul_comm c l, mul_assoc]
    exact dvd_mul_of_dvd_right h₃ _

theorem phaseGrid_of_mirror_triangle {n i j k : ℤ}
    (hm : mirrorCondition n i j k) (ht : triangleCondition n i j k) :
    phaseGrid n i j k := by
  have hx := dvd_mul_of_dvd_right hm (3 : ℤ)
  have hy := dvd_mul_of_dvd_right ht.1.1 (2 : ℤ)
  have hz := dvd_mul_of_dvd_right ht.2.1.1 (2 : ℤ)
  refine phaseGrid_of_small_phases (by decide : (6 : ℤ) ∣ 60) ?_ ?_ ?_
  · rw [show 6*(j+k-i) = 3*(2*(j+k-i)) by ring]
    exact hx
  · rw [show 6*(k+i-j) = 3*(2*(j+k-i)) - 2*(6*(j-i)) by ring]
    exact dvd_sub hx hy
  · rw [show 6*(i+j-k) = 3*(2*(j+k-i)) - 2*(6*(k-i)) by ring]
    exact dvd_sub hx hz

theorem phaseGrid_coordinates {n i j k : ℤ} (h : phaseGrid n i j k) :
    (n ∣ 120*i) ∧ (n ∣ 120*j) ∧ (n ∣ 120*k) := by
  refine ⟨?_,?_,?_⟩
  · rw [show 120*i = 60*(k+i-j) + 60*(i+j-k) by ring]
    exact dvd_add h.2.1 h.2.2
  · rw [show 120*j = 60*(i+j-k) + 60*(j+k-i) by ring]
    exact dvd_add h.2.2 h.1
  · rw [show 120*k = 60*(j+k-i) + 60*(k+i-j) by ring]
    exact dvd_add h.1 h.2.1

theorem transverse_phase_cases {n : ℕ} (hn : 0 < n)
    (r : Fin n × Fin n × Fin n) (hr : r ∈ concurrentTriples n true) :
    (mirrorCondition n r.1.val r.2.1.val r.2.2.val ∨
      mirrorCondition n r.2.1.val r.2.2.val r.1.val ∨
      mirrorCondition n r.2.2.val r.1.val r.2.1.val) ∨
    phaseGrid n r.1.val r.2.1.val r.2.2.val ∨
    triangleCondition n r.1.val r.2.1.val r.2.2.val := by
  let i : ℤ := r.1.val
  let j : ℤ := r.2.1.val
  let k : ℤ := r.2.2.val
  let a : Fin 3 → Fin n := ![r.1, r.2.1, r.2.2]
  have a₀ : a 0 = r.1 := rfl
  have a₁ : a 1 = r.2.1 := rfl
  have a₂ : a 2 = r.2.2 := rfl
  have h₀ : phaseIndex a 0 = j+k-i := by
    simp only [phaseIndex, sum_fin_three, a₀, a₁, a₂, i,j,k]
    ring
  have h₁ : phaseIndex a 1 = k+i-j := by
    simp only [phaseIndex, sum_fin_three, a₀, a₁, a₂, i,j,k]
    ring
  have h₂ : phaseIndex a 2 = i+j-k := by
    simp only [phaseIndex, sum_fin_three, a₀, a₁, a₂, i,j,k]
    ring
  obtain ⟨m,hm⟩ | hg | ht := concurrentTriples_true_cases hn r hr
  · change (n : ℤ) ∣ 2*phaseIndex a m at hm
    left
    fin_cases m
    · change (n : ℤ) ∣ 2*phaseIndex a 0 at hm
      rw [h₀] at hm
      exact Or.inl hm
    · change (n : ℤ) ∣ 2*phaseIndex a 1 at hm
      rw [h₁] at hm
      exact Or.inr (Or.inl hm)
    · change (n : ℤ) ∣ 2*phaseIndex a 2 at hm
      rw [h₂] at hm
      exact Or.inr (Or.inr hm)
  · right
    left
    exact ⟨h₀ ▸ hg 0, h₁ ▸ hg 1, h₂ ▸ hg 2⟩
  · right
    right
    change triangleGap n i j ∧ triangleGap n i k ∧ triangleGap n j k
    exact ⟨ht 1 0 (by decide), ht 2 0 (by decide), ht 2 1 (by decide)⟩

theorem phase_sine_sum {n : ℕ} (r : Fin n × Fin n × Fin n) :
    concurrenceSines (localAngle n r.1) (localAngle n r.2.1) (localAngle n r.2.2) =
        Real.sin (gridAngle n ((r.2.1.val : ℤ)+r.2.2.val-r.1.val)) +
        Real.sin (gridAngle n ((r.2.2.val : ℤ)+r.1.val-r.2.1.val)) +
        Real.sin (gridAngle n ((r.1.val : ℤ)+r.2.1.val-r.2.2.val)) := by
  unfold concurrenceSines localAngle gridAngle
  push_cast
  rw [show (2*Real.pi*(r.1.val : ℝ)/n+2*Real.pi*r.2.1.val/n-2*Real.pi*r.2.2.val/n) =
      2*Real.pi*((r.1.val : ℝ)+r.2.1.val-r.2.2.val)/n by ring,
    show (2*Real.pi*(r.2.1.val : ℝ)/n+2*Real.pi*r.2.2.val/n-2*Real.pi*r.1.val/n) =
      2*Real.pi*((r.2.1.val : ℝ)+r.2.2.val-r.1.val)/n by ring,
    show (2*Real.pi*(r.2.2.val : ℝ)/n+2*Real.pi*r.1.val/n-2*Real.pi*r.2.1.val/n) =
      2*Real.pi*((r.2.2.val : ℝ)+r.1.val-r.2.1.val)/n by ring]
  ring

theorem phaseGrid_of_two_mirrors {n : ℕ} (hn : 0 < n)
    (r : Fin n × Fin n × Fin n) (hr : r ∈ concurrentTriples n true)
    (h : (mirrorCondition n r.1.val r.2.1.val r.2.2.val ∧
        mirrorCondition n r.2.1.val r.2.2.val r.1.val) ∨
      (mirrorCondition n r.1.val r.2.1.val r.2.2.val ∧
        mirrorCondition n r.2.2.val r.1.val r.2.1.val) ∨
      (mirrorCondition n r.2.1.val r.2.2.val r.1.val ∧
        mirrorCondition n r.2.2.val r.1.val r.2.1.val)) :
    phaseGrid n r.1.val r.2.1.val r.2.2.val := by
  have hs := ((mem_concurrentTriples_true_arithmetic hn r).mp hr).2
  rw [phase_sine_sum] at hs
  apply phaseGrid_of_small_phases (by decide : (2 : ℤ) ∣ 60)
  all_goals
    rw [← gridAngle_sin_zero hn]
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;>
      unfold mirrorCondition at h₁ h₂ <;>
      rw [← gridAngle_sin_zero hn] at h₁ h₂ <;> linarith

theorem transverse_weight_outside_grid {n : ℕ} (hn : 0 < n)
    (r : Fin n × Fin n × Fin n) (hr : r ∈ concurrentTriples n true)
    (hg : ¬ phaseGrid n r.1.val r.2.1.val r.2.2.val) :
    (1 : ℤ) = (if mirrorCondition n r.1.val r.2.1.val r.2.2.val then 1 else 0) +
      (if mirrorCondition n r.2.1.val r.2.2.val r.1.val then 1 else 0) +
      (if mirrorCondition n r.2.2.val r.1.val r.2.1.val then 1 else 0) +
      (if triangleCondition n r.1.val r.2.1.val r.2.2.val then 1 else 0) := by
  have hcase := transverse_phase_cases hn r hr
  have hMM := fun h => hg (phaseGrid_of_two_mirrors hn r hr h)
  have hMT₁ := fun ha hb => hg (phaseGrid_of_mirror_triangle ha hb)
  have hMT₂ := fun ha hb => hg (phaseGrid_rotate.mp
    (phaseGrid_of_mirror_triangle ha (triangleCondition_rotate.mpr hb)))
  have hMT₃ := fun ha hb => hg (phaseGrid_rotate.mp (phaseGrid_rotate.mp
    (phaseGrid_of_mirror_triangle ha (triangleCondition_rotate.mpr
      (triangleCondition_rotate.mpr hb)))))
  split_ifs <;> first | rfl | exfalso; tauto

def scaleGridIndex {n : ℕ} (hn : 0 < n) (i : Fin n) : Fin 120 :=
  ⟨120*i.val/n, (Nat.div_lt_iff_lt_mul hn).2 (by omega)⟩

theorem scaleGridIndex_mul {n : ℕ} (hn : 0 < n) (i : Fin n)
    (hi : (n : ℤ) ∣ 120*(i.val : ℤ)) :
    (n : ℤ)*(scaleGridIndex hn i).val = 120*(i.val : ℤ) := by
  have hi' : n ∣ 120*i.val := by exact_mod_cast hi
  exact_mod_cast (show n*(120*i.val/n) = 120*i.val by
    rw [Nat.mul_comm, Nat.div_mul_cancel hi'])

def liftGridIndex (n : ℕ) (hn : 0 < n) (i : Fin 120) : Fin n :=
  ⟨n*i.val/120, (Nat.div_lt_iff_lt_mul (by decide)).2
    (Nat.mul_lt_mul_of_pos_left i.isLt hn)⟩

theorem liftGridIndex_mul (n : ℕ) (hn : 0 < n) (i : Fin 120)
    (hi : (120 : ℤ) ∣ (n : ℤ)*(i.val : ℤ)) :
    (120 : ℤ)*(liftGridIndex n hn i).val = (n : ℤ)*(i.val : ℤ) := by
  have hi' : 120 ∣ n*i.val := by exact_mod_cast hi
  exact_mod_cast (show 120*(n*i.val/120) = n*i.val by
    rw [Nat.mul_comm, Nat.div_mul_cancel hi'])

theorem scale_liftGridIndex (n : ℕ) (hn : 0 < n) (i : Fin 120)
    (hi : (120 : ℤ) ∣ (n : ℤ)*(i.val : ℤ)) :
    scaleGridIndex hn (liftGridIndex n hn i) = i := by
  have h := liftGridIndex_mul n hn i hi
  have h' : 120*(liftGridIndex n hn i).val = n*i.val := by exact_mod_cast h
  apply Fin.ext
  change 120*(liftGridIndex n hn i).val/n = i.val
  rw [h', Nat.mul_comm, Nat.mul_div_cancel _ hn]



def transverseWeight (n : ℕ) (r : Fin n × Fin n × Fin n) : ℤ :=
  1 - (if mirrorCondition n r.1.val r.2.1.val r.2.2.val then 1 else 0) -
    (if mirrorCondition n r.2.1.val r.2.2.val r.1.val then 1 else 0) -
    (if mirrorCondition n r.2.2.val r.1.val r.2.1.val then 1 else 0) -
    (if triangleCondition n r.1.val r.2.1.val r.2.2.val then 1 else 0)

theorem transverseWeight_zero {n : ℕ} (hn : 0 < n) (r : Fin n × Fin n × Fin n)
    (hr : r ∈ concurrentTriples n true) (hg : ¬ phaseGrid n r.1.val r.2.1.val r.2.2.val) :
    transverseWeight n r = 0 := by
  have h := transverse_weight_outside_grid hn r hr hg
  unfold transverseWeight
  linarith only [h]

theorem transverse_rotate {n : ℕ} (hn : 0 < n) (r : Fin n × Fin n × Fin n) :
    (r.2.1,r.2.2,r.1) ∈ concurrentTriples n true ↔ r ∈ concurrentTriples n true := by
  rw [mem_concurrentTriples_true_arithmetic hn, mem_concurrentTriples_true_arithmetic hn]
  change (_ ∧ _ ∧ _) ∧
    concurrenceSines (localAngle n r.2.1) (localAngle n r.2.2) (localAngle n r.1) = 0 ↔ _
  have h (x y z : ℝ) : concurrenceSines y z x = concurrenceSines x y z := by
    unfold concurrenceSines
    ring
  rw [h]
  tauto

theorem sum_transverseWeight {n : ℕ} (hn : 0 < n) :
    (∑ r ∈ concurrentTriples n true, transverseWeight n r) =
      ((concurrentTriples n true).card : ℤ) -
        3 * ((tripleFilter (fun r => r ∈ concurrentTriples n true ∧
          mirrorCondition n r.1.val r.2.1.val r.2.2.val)).card : ℤ) -
        ((tripleFilter (fun r => r ∈ concurrentTriples n true ∧
          triangleCondition n r.1.val r.2.1.val r.2.2.val)).card : ℤ) := by
  classical
  let T := concurrentTriples n true
  let p (r : Fin n × Fin n × Fin n) := mirrorCondition n r.1.val r.2.1.val r.2.2.val
  let q (r : Fin n × Fin n × Fin n) := p (r.2.1,r.2.2,r.1)
  let s (r : Fin n × Fin n × Fin n) := q (r.2.1,r.2.2,r.1)
  let t (r : Fin n × Fin n × Fin n) := triangleCondition n r.1.val r.2.1.val r.2.2.val
  have hf (u : Fin n × Fin n × Fin n → Prop) [DecidablePred u] :
      T.filter u = tripleFilter (fun r => r ∈ T ∧ u r) := by
    ext r
    simp only [Finset.mem_filter,mem_tripleFilter]
  have hg (u : Fin n × Fin n × Fin n → Prop) :
      (tripleFilter (fun r => r ∈ T ∧ u (r.2.1,r.2.2,r.1))).card =
        (tripleFilter (fun r => r ∈ T ∧ u r)).card := by
    have he : tripleFilter (fun r => r ∈ T ∧ u (r.2.1,r.2.2,r.1)) =
        tripleFilter (fun r => (r.2.1,r.2.2,r.1) ∈ T ∧ u (r.2.1,r.2.2,r.1)) := by
      ext r
      simp only [mem_tripleFilter, T, transverse_rotate hn r]
    rw [he]
    exact tripleFilter_card_rotate (fun r => r ∈ T ∧ u r)
  have hpq : (tripleFilter (fun r => r ∈ T ∧ q r)).card =
      (tripleFilter (fun r => r ∈ T ∧ p r)).card := hg p
  have hqs : (tripleFilter (fun r => r ∈ T ∧ s r)).card =
      (tripleFilter (fun r => r ∈ T ∧ q r)).card := hg q
  have he : (∑ r ∈ T, transverseWeight n r) =
      (∑ _ ∈ T, (1 : ℤ)) -
      (∑ r ∈ T, if p r then 1 else 0) -
      (∑ r ∈ T, if q r then 1 else 0) -
      (∑ r ∈ T, if s r then 1 else 0) -
      (∑ r ∈ T, if t r then 1 else 0) := by
    simp only [← Finset.sum_sub_distrib]
    rfl
  have hboole (u : Fin n × Fin n × Fin n → Prop) [DecidablePred u] :
      (∑ r ∈ T, if u r then (1 : ℤ) else 0) =
        ((tripleFilter (fun r => r ∈ T ∧ u r)).card : ℤ) := by
    rw [Finset.sum_boole u T, hf u]
  change (∑ r ∈ T, transverseWeight n r) = _
  rw [he, hboole p, hboole q, hboole s, hboole t, hqs, hpq]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  dsimp [T,p,t]
  ring

theorem dvd_scale_coordinate {n m x y : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (h : m*x = n*y) : n ∣ x ↔ m ∣ y := by
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q,mul_left_cancel₀ hn ?_⟩
    rw [← h,hq]
    ring
  · rintro ⟨q,hq⟩
    refine ⟨q,mul_left_cancel₀ hm ?_⟩
    rw [h,hq]
    ring

theorem pair_scale_coordinate {n x y x' y' : ℤ} (hn : 0 < n)
    (hx : 120*x = n*x') (hy : 120*y = n*y') :
    linearPair n (12*x) (12*y) ↔ linearPair 120 (12*x') (12*y') := by
  have h := linearPair_scale n (12*x) (12*y) 120 (by decide)
  rw [mul_comm 120 n,
    show 120*(12*x) = n*(12*x') by linear_combination 12*hx,
    show 120*(12*y) = n*(12*y') by linear_combination 12*hy] at h
  exact h.symm.trans (linearPair_scale 120 (12*x') (12*y') n hn)

theorem localAngle_scale_eq {n : ℕ} (hn : 0 < n) (x : Fin n) (y : Fin 120)
    (h : (120 : ℤ)*x.val = (n : ℤ)*y.val) : localAngle n x = localAngle 120 y := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h' : (120 : ℝ)*x.val = (n : ℝ)*y.val := by exact_mod_cast h
  unfold localAngle
  push_cast
  apply (div_eq_div_iff hn' (by norm_num : (120 : ℝ) ≠ 0)).2
  linear_combination (2*Real.pi) * h'

theorem grid_transfer {n : ℕ} (hn : 0 < n)
    (r : Fin n × Fin n × Fin n) (s : Fin 120 × Fin 120 × Fin 120)
    (hi : (120 : ℤ)*r.1.val = (n : ℤ)*s.1.val)
    (hj : (120 : ℤ)*r.2.1.val = (n : ℤ)*s.2.1.val)
    (hk : (120 : ℤ)*r.2.2.val = (n : ℤ)*s.2.2.val) :
    (r ∈ concurrentTriples n true ↔ s ∈ concurrentTriples 120 true) ∧
    (phaseGrid n r.1.val r.2.1.val r.2.2.val ↔ phaseGrid 120 s.1.val s.2.1.val s.2.2.val) ∧
    transverseWeight n r = transverseWeight 120 s := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hd {x y : ℤ} (h : 120*x = (n : ℤ)*y) : (n : ℤ) ∣ x ↔ (120 : ℤ) ∣ y :=
    dvd_scale_coordinate hn'.ne' (by decide) h
  have ha : (120 : ℤ)*(r.2.1.val+r.2.2.val-r.1.val) =
      (n : ℤ)*(s.2.1.val+s.2.2.val-s.1.val) := by linear_combination hj+hk-hi
  have hb : (120 : ℤ)*(r.2.2.val+r.1.val-r.2.1.val) =
      (n : ℤ)*(s.2.2.val+s.1.val-s.2.1.val) := by linear_combination hk+hi-hj
  have hc : (120 : ℤ)*(r.1.val+r.2.1.val-r.2.2.val) =
      (n : ℤ)*(s.1.val+s.2.1.val-s.2.2.val) := by linear_combination hi+hj-hk
  have hscale (d : ℤ) {x y : ℤ} (h : 120*x = (n : ℤ)*y) :
      (n : ℤ) ∣ d*x ↔ (120 : ℤ) ∣ d*y :=
    hd (by linear_combination d*h)
  have hgap (x y : Fin n) (x' y' : Fin 120)
      (hx : (120 : ℤ)*x.val = (n : ℤ)*x'.val)
      (hy : (120 : ℤ)*y.val = (n : ℤ)*y'.val) :
      triangleGap n x.val y.val ↔ triangleGap 120 x'.val y'.val := by
    have h : (120 : ℤ)*(y.val-x.val) = (n : ℤ)*(y'.val-x'.val) := by
      linear_combination hy-hx
    simp only [triangleGap,hscale 6 h,hscale 2 h]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_concurrentTriples_true_arithmetic hn, mem_concurrentTriples_true_arithmetic (by decide : 0 < 120)]
    simp only [positivePair_linear hn, positivePair_linear (by decide : 0 < 120),
      pair_scale_coordinate hn' hi hj, pair_scale_coordinate hn' hj hk, pair_scale_coordinate hn' hk hi, Nat.cast_ofNat,
      localAngle_scale_eq hn _ _ hi, localAngle_scale_eq hn _ _ hj, localAngle_scale_eq hn _ _ hk]
  · simp only [phaseGrid,hscale 60 ha,hscale 60 hb,hscale 60 hc]
  · have ht : triangleCondition n r.1.val r.2.1.val r.2.2.val ↔
        triangleCondition 120 s.1.val s.2.1.val s.2.2.val := by
      exact and_congr (hgap _ _ _ _ hi hj)
        (and_congr (hgap _ _ _ _ hi hk) (hgap _ _ _ _ hj hk))
    simp only [transverseWeight,ht,mirrorCondition,Nat.cast_ofNat,hscale 2 ha,hscale 2 hb,hscale 2 hc]

-- Relate the modular test to concurrence, and certify the listed sine identities exactly.
open Polynomial

theorem cyclotomic_sixty (R : Type*) [CommRing R] [IsDomain R] :
    cyclotomic 60 R = X^16 + X^14 - X^10 - X^8 - X^6 + X^2 + 1 := by
  let p : R[X] := X^8 - X^7 + X^5 - X^4 + X^3 - X + 1
  have h15 : cyclotomic 15 R = p := by
    have h := cyclotomic_expand_eq_cyclotomic_mul
      (by decide : Nat.Prime 5) (by decide : ¬ (5 : ℕ) ∣ 3) R
    change expand R 5 (cyclotomic 3 R) = cyclotomic 15 R * cyclotomic 3 R at h
    apply mul_right_cancel₀ (cyclotomic_ne_zero 3 R)
    rw [← h, cyclotomic_three]
    simp only [map_add, map_pow, map_one, expand_X, p]
    ring
  let q : R[X] := X^8 + X^7 - X^5 - X^4 - X^3 + X + 1
  have h30 : cyclotomic 30 R = q := by
    have h := cyclotomic_expand_eq_cyclotomic_mul
      (by decide : Nat.Prime 2) (by decide : ¬ (2 : ℕ) ∣ 15) R
    change expand R 2 (cyclotomic 15 R) = cyclotomic 30 R * cyclotomic 15 R at h
    apply mul_right_cancel₀ (cyclotomic_ne_zero 15 R)
    rw [← h, h15]
    simp only [p,q,map_add,map_sub,map_pow,map_one,expand_X]
    ring
  have h := cyclotomic_expand_eq_cyclotomic
    (by decide : Nat.Prime 2) (by decide : (2 : ℕ) ∣ 30) R
  change expand R 2 (cyclotomic 30 R) = cyclotomic 60 R at h
  rw [← h,h30]
  simp only [q,map_add,map_sub,map_pow,map_one,expand_X]
  ring

noncomputable def phasePolynomial (a : Fin 60) : ℤ[X] :=
  X ^ a.val - X ^ ((-((a.val : ℤ))) % 60).toNat

def phaseScalar (a : Fin 60) : ℤ :=
  (2 : ℤ) ^ a.val - 2 ^ ((-((a.val : ℤ))) % 60).toNat

theorem eval_phasePolynomial (a : Fin 60) :
    (phasePolynomial a).eval 2 = phaseScalar a := by
  simp only [phasePolynomial,phaseScalar,eval_sub,eval_pow,eval_X]

theorem phaseScalar_cyclotomic_dvd {a b c : Fin 60}
    (h : aeval (gridRoot 60) ((phasePolynomial a + phasePolynomial b + phasePolynomial c).map
      (Int.castRingHom ℚ)) = 0) :
    (cyclotomic 60 ℤ).eval 2 ∣ phaseScalar a + phaseScalar b + phaseScalar c := by
  have hprim : IsPrimitiveRoot (gridRoot 60) 60 := Complex.isPrimitiveRoot_exp _ (by decide)
  have hd := minpoly.dvd ℚ _ h
  rw [← cyclotomic_eq_minpoly_rat hprim (by decide), ← map_cyclotomic_int] at hd
  have hz := (map_dvd_map (Int.castRingHom ℚ) Int.cast_injective (cyclotomic.monic 60 ℤ)).mp hd
  obtain ⟨p,hp⟩ := hz
  refine ⟨p.eval 2, ?_⟩
  have he := congrArg (Polynomial.eval 2) hp
  simpa only [eval_add,eval_mul,eval_phasePolynomial] using he

theorem phase_modulus : (cyclotomic 60 ℤ).eval 2 = 80581 := by
  rw [cyclotomic_sixty]
  norm_num


theorem phaseCode_spec (a : Fin 60) : (phaseScalar a) % 80581 = (gridCode a.val : ℤ) := by
  revert a
  decide +kernel

theorem gridRoot_angle_eq (n : ℕ) (x : ℤ) :
    gridRoot n ^ x = angleRoot (gridAngle n x) := by
  rw [angleRoot, gridAngle, gridRoot, ← Complex.exp_int_mul]
  push_cast
  congr 1
  ring

theorem gridAngle_neg (n : ℕ) (x : ℤ) : gridAngle n (-x) = -gridAngle n x := by
  unfold gridAngle
  push_cast
  ring

theorem phasePolynomial_eval_grid (x : ℤ) (a : Fin 60) (hx : x % 60 = a.val) :
    aeval (gridRoot 60) ((phasePolynomial a).map (Int.castRingHom ℚ)) =
      2 * (Real.sin (gridAngle 60 x) : ℂ) * Complex.I := by
  have hprim : IsPrimitiveRoot (gridRoot 60) 60 := Complex.isPrimitiveRoot_exp _ (by decide)
  have ea : gridRoot 60 ^ x = gridRoot 60 ^ a.val := by
    have h := root_zpow_reduce (by decide) hprim x
    change gridRoot 60 ^ x = gridRoot 60 ^ (x % (60 : ℤ)).toNat at h
    simpa only [hx, Int.toNat_natCast] using h
  have hneg : (-x) % 60 = (-(a.val : ℤ)) % 60 := by omega
  have eb := root_zpow_reduce (by decide) hprim (-x)
  change gridRoot 60 ^ (-x) = gridRoot 60 ^ ((-x) % (60 : ℤ)).toNat at eb
  rw [hneg] at eb
  simp only [phasePolynomial, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    map_sub, map_pow, aeval_X]
  rw [← ea, ← eb, gridRoot_angle_eq, gridRoot_angle_eq, gridAngle_neg]
  simp only [angleRoot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem phasePolynomial_eval_fin (i j k : Fin 120) (h : (i.val+j.val+k.val)%2 = 0) :
    aeval (gridRoot 60) ((phasePolynomial (gridPhase i.val j.val k.val)).map (Int.castRingHom ℚ)) =
      2 * (Real.sin (gridAngle 120 ((j.val : ℤ)+k.val-i.val)) : ℂ) * Complex.I := by
  let x : ℤ := ((j.val : ℤ)+k.val-i.val)/2
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  have hx : x % 60 = (gridPhase i.val j.val k.val).val := by
    dsimp [x,gridPhase]
    omega
  have he : 2*x = (j.val : ℤ)+k.val-i.val := by
    dsimp [x]
    omega
  rw [phasePolynomial_eval_grid x _ hx]
  have ha : gridAngle 60 x = gridAngle 120 ((j.val : ℤ)+k.val-i.val) := by
    unfold gridAngle
    rw [← he]
    push_cast
    ring
  rw [ha]

noncomputable def gridSumPolynomial (a b c : Fin 60) : ℤ[X] :=
  phasePolynomial a + phasePolynomial b + phasePolynomial c

theorem gridPolynomial_concurrence (i j k : Fin 120) (hp : (i.val+j.val+k.val)%2 = 0) :
    aeval (gridRoot 60) ((gridSumPolynomial (gridPhase i.val j.val k.val)
      (gridPhase j.val k.val i.val) (gridPhase k.val i.val j.val)).map (Int.castRingHom ℚ)) = 0 ↔
      concurrenceSines (localAngle 120 i) (localAngle 120 j) (localAngle 120 k) = 0 := by
  simp only [gridSumPolynomial, Polynomial.map_add, map_add]
  rw [phasePolynomial_eval_fin i j k hp, phasePolynomial_eval_fin j k i (by omega),
    phasePolynomial_eval_fin k i j (by omega), phase_sine_sum (i,j,k)]
  simp only [Prod.fst,Prod.snd]
  rw [show ∀ a b c : ℂ, 2*a*Complex.I + 2*b*Complex.I + 2*c*Complex.I =
      2*(a+b+c)*Complex.I by intros; ring]
  simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Complex.I_ne_zero, or_false,
    ← Complex.ofReal_add, Complex.ofReal_eq_zero]

theorem gridPolynomial_code {a b c : Fin 60}
    (h : aeval (gridRoot 60) ((gridSumPolynomial a b c).map (Int.castRingHom ℚ)) = 0) :
    (gridCode a.val + gridCode b.val + gridCode c.val) % 80581 = 0 := by
  have hd := phaseScalar_cyclotomic_dvd h
  rw [phase_modulus] at hd
  have hz := Int.emod_eq_zero_of_dvd hd
  rw [Int.add_emod, Int.add_emod (phaseScalar a), phaseCode_spec a, phaseCode_spec b,
    phaseCode_spec c] at hz
  have hz' : ((gridCode a.val : ℤ) + gridCode b.val + gridCode c.val) % 80581 = 0 := by omega
  exact_mod_cast hz' 

def gridOrderPhases (a b c : Fin 60) : Fin 60 × Fin 60 × Fin 60 :=
  if a ≤ b then
    if b ≤ c then (a,b,c) else if a ≤ c then (a,c,b) else (c,a,b)
  else
    if a ≤ c then (b,a,c) else if b ≤ c then (b,c,a) else (c,b,a)

theorem gridOrderPhases_sum (a b c : Fin 60) :
    gridSumPolynomial (gridOrderPhases a b c).1 (gridOrderPhases a b c).2.1
      (gridOrderPhases a b c).2.2 = gridSumPolynomial a b c := by
  unfold gridOrderPhases
  split_ifs <;> unfold gridSumPolynomial <;> ring

def gridSineSupport : List (Fin 60 × Fin 60 × Fin 60) :=
  [(0, 0, 30), (3, 5, 39), (3, 25, 51), (5, 27, 51), (9, 33, 55), (9, 35, 57), (10, 30, 50), (21, 33, 35), (21, 55, 57), (25, 27, 39), (30, 30, 30)]

theorem gridPoly0 : cyclotomic 60 ℤ ∣ gridSumPolynomial 0 0 30 := by
  refine ⟨0, ?_⟩
  rw [cyclotomic_sixty]
  change X^0 - X^0 + (X^0 - X^0) + (X^30 - X^30) = _
  ring

theorem gridPoly1 : cyclotomic 60 ℤ ∣ gridSumPolynomial 3 5 39 := by
  refine ⟨(1 : ℤ[X]) * X^3 + (1 : ℤ[X]) * X^9 + (1 : ℤ[X]) * X^13 + (1 : ℤ[X]) * X^19 + (-1 : ℤ[X]) * X^21 + (1 : ℤ[X]) * X^23 + (-1 : ℤ[X]) * X^25 + (-1 : ℤ[X]) * X^31 + (-1 : ℤ[X]) * X^35 + (-1 : ℤ[X]) * X^41, ?_⟩
  rw [cyclotomic_sixty]
  change X^3 - X^57 + (X^5 - X^55) + (X^39 - X^21) = _
  ring

theorem gridPoly2 : cyclotomic 60 ℤ ∣ gridSumPolynomial 3 25 51 := by
  refine ⟨(1 : ℤ[X]) * X^3 + (-1 : ℤ[X]) * X^5 + (1 : ℤ[X]) * X^7 + (-1 : ℤ[X]) * X^9 + (1 : ℤ[X]) * X^11 + (-1 : ℤ[X]) * X^15 + (1 : ℤ[X]) * X^17 + (-1 : ℤ[X]) * X^19 + (1 : ℤ[X]) * X^21 + (-1 : ℤ[X]) * X^23 + (1 : ℤ[X]) * X^25 + (-1 : ℤ[X]) * X^27 + (1 : ℤ[X]) * X^29 + (-1 : ℤ[X]) * X^33 + (1 : ℤ[X]) * X^35 + (-1 : ℤ[X]) * X^37 + (1 : ℤ[X]) * X^39 + (-1 : ℤ[X]) * X^41, ?_⟩
  rw [cyclotomic_sixty]
  change X^3 - X^57 + (X^25 - X^35) + (X^51 - X^9) = _
  ring

theorem gridPoly3 : cyclotomic 60 ℤ ∣ gridSumPolynomial 5 27 51 := by
  refine ⟨(1 : ℤ[X]) * X^5 + (-1 : ℤ[X]) * X^7 + (1 : ℤ[X]) * X^11 + (-1 : ℤ[X]) * X^13 + (1 : ℤ[X]) * X^15 + (-1 : ℤ[X]) * X^17 + (1 : ℤ[X]) * X^21 + (-1 : ℤ[X]) * X^23 + (1 : ℤ[X]) * X^27 + (-1 : ℤ[X]) * X^29 + (1 : ℤ[X]) * X^31 + (-1 : ℤ[X]) * X^33 + (1 : ℤ[X]) * X^37 + (-1 : ℤ[X]) * X^39, ?_⟩
  rw [cyclotomic_sixty]
  change X^5 - X^55 + (X^27 - X^33) + (X^51 - X^9) = _
  ring

theorem gridPoly4 : cyclotomic 60 ℤ ∣ gridSumPolynomial 9 33 55 := by
  refine ⟨(-1 : ℤ[X]) * X^5 + (1 : ℤ[X]) * X^7 + (-1 : ℤ[X]) * X^11 + (1 : ℤ[X]) * X^13 + (-1 : ℤ[X]) * X^15 + (1 : ℤ[X]) * X^17 + (-1 : ℤ[X]) * X^21 + (1 : ℤ[X]) * X^23 + (-1 : ℤ[X]) * X^27 + (1 : ℤ[X]) * X^29 + (-1 : ℤ[X]) * X^31 + (1 : ℤ[X]) * X^33 + (-1 : ℤ[X]) * X^37 + (1 : ℤ[X]) * X^39, ?_⟩
  rw [cyclotomic_sixty]
  change X^9 - X^51 + (X^33 - X^27) + (X^55 - X^5) = _
  ring

theorem gridPoly5 : cyclotomic 60 ℤ ∣ gridSumPolynomial 9 35 57 := by
  refine ⟨(-1 : ℤ[X]) * X^3 + (1 : ℤ[X]) * X^5 + (-1 : ℤ[X]) * X^7 + (1 : ℤ[X]) * X^9 + (-1 : ℤ[X]) * X^11 + (1 : ℤ[X]) * X^15 + (-1 : ℤ[X]) * X^17 + (1 : ℤ[X]) * X^19 + (-1 : ℤ[X]) * X^21 + (1 : ℤ[X]) * X^23 + (-1 : ℤ[X]) * X^25 + (1 : ℤ[X]) * X^27 + (-1 : ℤ[X]) * X^29 + (1 : ℤ[X]) * X^33 + (-1 : ℤ[X]) * X^35 + (1 : ℤ[X]) * X^37 + (-1 : ℤ[X]) * X^39 + (1 : ℤ[X]) * X^41, ?_⟩
  rw [cyclotomic_sixty]
  change X^9 - X^51 + (X^35 - X^25) + (X^57 - X^3) = _
  ring

theorem gridPoly6 : cyclotomic 60 ℤ ∣ gridSumPolynomial 10 30 50 := by
  refine ⟨0, ?_⟩
  rw [cyclotomic_sixty]
  change X^10 - X^50 + (X^30 - X^30) + (X^50 - X^10) = _
  ring

theorem gridPoly7 : cyclotomic 60 ℤ ∣ gridSumPolynomial 21 33 35 := by
  refine ⟨(1 : ℤ[X]) * X^21 + (-1 : ℤ[X]) * X^23, ?_⟩
  rw [cyclotomic_sixty]
  change X^21 - X^39 + (X^33 - X^27) + (X^35 - X^25) = _
  ring

theorem gridPoly8 : cyclotomic 60 ℤ ∣ gridSumPolynomial 21 55 57 := by
  refine ⟨(-1 : ℤ[X]) * X^3 + (-1 : ℤ[X]) * X^9 + (-1 : ℤ[X]) * X^13 + (-1 : ℤ[X]) * X^19 + (1 : ℤ[X]) * X^21 + (-1 : ℤ[X]) * X^23 + (1 : ℤ[X]) * X^25 + (1 : ℤ[X]) * X^31 + (1 : ℤ[X]) * X^35 + (1 : ℤ[X]) * X^41, ?_⟩
  rw [cyclotomic_sixty]
  change X^21 - X^39 + (X^55 - X^5) + (X^57 - X^3) = _
  ring

theorem gridPoly9 : cyclotomic 60 ℤ ∣ gridSumPolynomial 25 27 39 := by
  refine ⟨(-1 : ℤ[X]) * X^21 + (1 : ℤ[X]) * X^23, ?_⟩
  rw [cyclotomic_sixty]
  change X^25 - X^35 + (X^27 - X^33) + (X^39 - X^21) = _
  ring

theorem gridPoly10 : cyclotomic 60 ℤ ∣ gridSumPolynomial 30 30 30 := by
  refine ⟨0, ?_⟩
  rw [cyclotomic_sixty]
  change X^30 - X^30 + (X^30 - X^30) + (X^30 - X^30) = _
  ring


theorem gridSineSupport_dvd (a b c : Fin 60) (h : (a,b,c) ∈ gridSineSupport) :
    cyclotomic 60 ℤ ∣ gridSumPolynomial a b c := by
  simp only [gridSineSupport,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact gridPoly0
  · exact gridPoly1
  · exact gridPoly2
  · exact gridPoly3
  · exact gridPoly4
  · exact gridPoly5
  · exact gridPoly6
  · exact gridPoly7
  · exact gridPoly8
  · exact gridPoly9
  · exact gridPoly10

theorem gridPolynomial_zero {a b c : Fin 60} (h : gridOrderPhases a b c ∈ gridSineSupport) :
    aeval (gridRoot 60) ((gridSumPolynomial a b c).map (Int.castRingHom ℚ)) = 0 := by
  obtain ⟨q,hq⟩ := gridSineSupport_dvd _ _ _ h
  change gridSumPolynomial (gridOrderPhases a b c).1 (gridOrderPhases a b c).2.1
    (gridOrderPhases a b c).2.2 = cyclotomic 60 ℤ * q at hq
  rw [gridOrderPhases_sum] at hq
  have hc : aeval (gridRoot 60) ((cyclotomic 60 ℤ).map (Int.castRingHom ℚ)) = 0 := by
    rw [map_cyclotomic_int, cyclotomic_eq_minpoly_rat
      (Complex.isPrimitiveRoot_exp _ (by decide) : IsPrimitiveRoot (gridRoot 60) 60) (by decide)]
    exact minpoly.aeval ℚ _
  rw [hq, Polynomial.map_mul, map_mul, hc, zero_mul]

theorem gridCross_spec (i j : Fin 120) : gridCross i.val j.val ↔ positivePair i j := by
  rw [positivePair_linear (by decide : 0 < 120)]
  unfold gridCross linearPair
  norm_num
  omega

theorem gridGap_spec (i j : ℕ) :
    triangleGap 120 i j ↔ i%20 = j%20 ∧ i%60 ≠ j%60 := by
  unfold triangleGap
  simp only [Int.dvd_iff_emod_eq_zero]
  omega

theorem gridPhaseGrid_spec (i j k : Fin 120) :
    phaseGrid 120 i.val j.val k.val ↔ (i.val+j.val+k.val)%2 = 0 := by
  unfold phaseGrid
  simp only [Int.dvd_iff_emod_eq_zero]
  omega

theorem gridMirror_spec (i j k : Fin 120) :
    mirrorCondition 120 i.val j.val k.val ↔ (j.val+k.val+120-i.val)%60 = 0 := by
  unfold mirrorCondition
  simp only [Int.dvd_iff_emod_eq_zero]
  have := i.isLt
  omega

theorem gridWeight_spec (i j k : Fin 120) :
    gridWeight i.val j.val k.val = transverseWeight 120 (i,j,k) := by
  have ht : triangleCondition 120 i.val j.val k.val ↔ gridTriangle i.val j.val k.val = true := by
    simp only [triangleCondition, gridGap_spec, gridTriangle, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₅,h₆⟩⟩
      exact ⟨⟨⟨⟨h₁,h₃⟩,h₂⟩,h₄⟩,h₆⟩
    · rintro ⟨⟨⟨⟨h₁,h₃⟩,h₂⟩,h₄⟩,h₆⟩
      exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,⟨h₁.symm.trans h₃,h₆⟩⟩
  simp only [gridWeight,transverseWeight,Prod.fst,Prod.snd,Nat.cast_ofNat,
    gridMirror_spec i j k,gridMirror_spec j k i,gridMirror_spec k i j,ht]

set_option maxRecDepth 5000 in
theorem gridComputed_of_concurrent (i j k : Fin 120)
    (h : (i,j,k) ∈ concurrentTriples 120 true) (hp : phaseGrid 120 i.val j.val k.val) :
    gridComputed i.val j.val k.val = transverseWeight 120 (i,j,k) := by
  have he := (gridPhaseGrid_spec i j k).mp hp
  have h' := (mem_concurrentTriples_true_arithmetic (by decide : 0 < 120) (i,j,k)).mp h
  obtain ⟨⟨h₁,h₂,h₃⟩,hs⟩ := h'
  have hcode := gridPolynomial_code ((gridPolynomial_concurrence i j k he).mpr hs)
  dsimp only [gridPhase] at hcode
  unfold gridComputed
  rw [if_pos ⟨(gridCross_spec i j).mpr h₁,(gridCross_spec j k).mpr h₂,(gridCross_spec k i).mpr h₃,he⟩]
  dsimp only
  rw [if_pos hcode, gridWeight_spec]

def validGridSupport (r : ℕ × ℕ × ℕ × ℤ) : Prop :=
  r.1 < 120 ∧ r.2.1 < 120 ∧ r.2.2.1 < 120 ∧
  gridCross r.1 r.2.1 ∧ gridCross r.2.1 r.2.2.1 ∧ gridCross r.2.2.1 r.1 ∧
  (r.1 + r.2.1 + r.2.2.1)%2 = 0 ∧
  gridOrderPhases (gridPhase r.1 r.2.1 r.2.2.1) (gridPhase r.2.1 r.2.2.1 r.1)
      (gridPhase r.2.2.1 r.1 r.2.1) ∈ gridSineSupport ∧
  gridWeight r.1 r.2.1 r.2.2.1 = r.2.2.2 ∧ r.2.2.2 ≠ 0

instance (r : ℕ × ℕ × ℕ × ℤ) : Decidable (validGridSupport r) := by
  unfold validGridSupport
  infer_instance

theorem gridSupport_valid (r : ℕ × ℕ × ℕ × ℤ) (hr : r ∈ gridSupport) :
    validGridSupport r := by
  have h : gridSupport.all (fun r => decide (validGridSupport r)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

set_option maxRecDepth 5000 in
theorem gridSupport_concurrent {a b c : ℕ} {w : ℤ} (h : (a,b,c,w) ∈ gridSupport) :
    ∃ i j k : Fin 120, i.val = a ∧ j.val = b ∧ k.val = c ∧
      (i,j,k) ∈ concurrentTriples 120 true ∧ phaseGrid 120 i.val j.val k.val ∧
      transverseWeight 120 (i,j,k) = w ∧ w ≠ 0 := by
  obtain ⟨hi,hj,hk,hij,hjk,hki,hp,hs,hw,hnz⟩ := gridSupport_valid (a,b,c,w) h
  let i : Fin 120 := ⟨a,hi⟩
  let j : Fin 120 := ⟨b,hj⟩
  let k : Fin 120 := ⟨c,hk⟩
  refine ⟨i,j,k,rfl,rfl,rfl,?_, (gridPhaseGrid_spec i j k).mpr hp,
    (gridWeight_spec i j k).symm.trans hw, hnz⟩
  apply (mem_concurrentTriples_true_arithmetic (by decide : 0 < 120) (i,j,k)).mpr
  exact ⟨⟨(gridCross_spec i j).mp hij,(gridCross_spec j k).mp hjk,(gridCross_spec k i).mp hki⟩,
    (gridPolynomial_concurrence i j k hp).mp (gridPolynomial_zero hs)⟩

-- Scale the grid in both directions and sum the weights of the entries that lift.
def gridEligible (n : ℤ) (x : ℕ × ℕ × ℕ × ℤ) : Prop :=
  (120 : ℤ) ∣ n * x.1 ∧ (120 : ℤ) ∣ n * x.2.1 ∧ (120 : ℤ) ∣ n * x.2.2.1

instance (n : ℤ) (x : ℕ × ℕ × ℕ × ℤ) : Decidable (gridEligible n x) := by
  unfold gridEligible
  infer_instance

set_option maxRecDepth 5000 in
theorem sum_grid_bijection {n : ℕ} (hn : 0 < n) :
    (∑ r ∈ concurrentTriples n true, transverseWeight n r) =
      ∑ x ∈ gridSupport.toFinset.filter (gridEligible n), x.2.2.2 := by
  let T := (concurrentTriples n true).filter (fun r =>
    phaseGrid n r.1.val r.2.1.val r.2.2.val ∧ transverseWeight n r ≠ 0)
  have hrestrict : ∑ r ∈ T, transverseWeight n r =
      ∑ r ∈ concurrentTriples n true, transverseWeight n r := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr ht
    by_cases hg : phaseGrid n r.1.val r.2.1.val r.2.2.val
    · by_contra hw
      exact ht (Finset.mem_filter.mpr ⟨hr,hg,hw⟩)
    · exact transverseWeight_zero hn r hr hg
  rw [← hrestrict]
  let S (r : Fin n × Fin n × Fin n) :=
    (scaleGridIndex hn r.1, scaleGridIndex hn r.2.1, scaleGridIndex hn r.2.2)
  let F (r : Fin n × Fin n × Fin n) :=
    ((S r).1.val,(S r).2.1.val,(S r).2.2.val,transverseWeight n r)
  have hscale (r : Fin n × Fin n × Fin n) (hr : r ∈ T) :
      (120 : ℤ)*r.1.val = (n : ℤ)*(S r).1.val ∧
      (120 : ℤ)*r.2.1.val = (n : ℤ)*(S r).2.1.val ∧
      (120 : ℤ)*r.2.2.val = (n : ℤ)*(S r).2.2.val := by
    obtain ⟨hi,hj,hk⟩ := phaseGrid_coordinates (Finset.mem_filter.mp hr).2.1
    exact ⟨(scaleGridIndex_mul hn _ hi).symm,(scaleGridIndex_mul hn _ hj).symm,
      (scaleGridIndex_mul hn _ hk).symm⟩
  refine Finset.sum_bij (fun r _ => F r) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro r hr
    obtain ⟨hi,hj,hk⟩ := hscale r hr
    obtain ⟨hc,hg,hw⟩ := Finset.mem_filter.mp hr
    obtain ⟨hc',hg',hw'⟩ := grid_transfer hn r (S r) hi hj hk
    have hcomp := (gridComputed_of_concurrent (S r).1 (S r).2.1 (S r).2.2
      (hc'.mp hc) (hg'.mp hg)).trans hw'.symm
    have hm := gridComputed_complete (S r).1 (S r).2.1 (S r).2.2 (by rwa [hcomp])
    rw [hcomp] at hm
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hm,
      ⟨⟨r.1.val,hi.symm⟩,⟨r.2.1.val,hj.symm⟩,⟨r.2.2.val,hk.symm⟩⟩⟩
  · intro r hr s hs h
    obtain ⟨hi,hj,hk⟩ := hscale r hr
    obtain ⟨hi',hj',hk'⟩ := hscale s hs
    have ei : (S r).1.val = (S s).1.val := congrArg Prod.fst h
    have ej : (S r).2.1.val = (S s).2.1.val := congrArg (fun x => x.2.1) h
    have ek : (S r).2.2.val = (S s).2.2.val := congrArg (fun x => x.2.2.1) h
    rw [ei] at hi
    rw [ej] at hj
    rw [ek] at hk
    exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · rintro ⟨a,b,c,w⟩ hx
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hx
    obtain ⟨i,j,k,hi,hj,hk,hc,hp,hw,hnz⟩ := gridSupport_concurrent (List.mem_toFinset.mp hm)
    have ei : (120 : ℤ) ∣ (n : ℤ)*i.val := by rw [hi]; exact he.1
    have ej : (120 : ℤ) ∣ (n : ℤ)*j.val := by rw [hj]; exact he.2.1
    have ek : (120 : ℤ) ∣ (n : ℤ)*k.val := by rw [hk]; exact he.2.2
    let r := (liftGridIndex n hn i,liftGridIndex n hn j,liftGridIndex n hn k)
    obtain ⟨hc',hp',hw'⟩ := grid_transfer hn r (i,j,k)
      (liftGridIndex_mul n hn i ei) (liftGridIndex_mul n hn j ej) (liftGridIndex_mul n hn k ek)
    have hr : r ∈ T := Finset.mem_filter.mpr ⟨hc'.mpr hc,hp'.mpr hp,by rwa [hw',hw]⟩
    refine ⟨r,hr,?_⟩
    change ((scaleGridIndex hn (liftGridIndex n hn i)).val,
      (scaleGridIndex hn (liftGridIndex n hn j)).val,
      (scaleGridIndex hn (liftGridIndex n hn k)).val,transverseWeight n r) = (a,b,c,w)
    rw [scale_liftGridIndex n hn i ei,scale_liftGridIndex n hn j ej,
      scale_liftGridIndex n hn k ek,hi,hj,hk,hw',hw]

def tripleCorrection (n : ℤ) : ℤ :=
  -(if 2 ∣ n then 2 else 0) - (if 4 ∣ n then 6 else 0) -
    (if 6 ∣ n then 3 else 0) + (if 60 ∣ n then 48 else 0)

theorem gridEligible_periodic (n : ℤ) (x : ℕ × ℕ × ℕ × ℤ) :
    gridEligible (n%120) x ↔ gridEligible n x := by
  unfold gridEligible
  simp only [Int.dvd_iff_emod_eq_zero, Int.mul_emod, Int.emod_emod]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem gridSum_residue (a : Fin 120) :
    (gridSupport.map (fun x => if gridEligible a.val x then x.2.2.2 else 0)).sum =
      tripleCorrection a.val := by
  revert a
  decide +kernel

theorem grid_weight_count (n : ℤ) :
    (∑ x ∈ gridSupport.toFinset.filter (gridEligible n), x.2.2.2) = tripleCorrection n := by
  rw [Finset.sum_filter, List.sum_toFinset _ (by decide +kernel : gridSupport.Nodup)]
  let a : Fin 120 := ⟨(n%120).toNat, by omega⟩
  have ha : (a.val : ℤ) = n%120 := by dsimp [a]; omega
  have h := gridSum_residue a
  rw [ha] at h
  simp only [gridEligible_periodic] at h
  rw [h]
  unfold tripleCorrection
  have h₂ : (2 : ℤ) ∣ n%120 ↔ 2 ∣ n := by omega
  have h₄ : (4 : ℤ) ∣ n%120 ↔ 4 ∣ n := by omega
  have h₆ : (6 : ℤ) ∣ n%120 ↔ 6 ∣ n := by omega
  have h₆₀ : (60 : ℤ) ∣ n%120 ↔ 60 ∣ n := by omega
  simp only [h₂,h₄,h₆,h₆₀]

private def pairMass (n : ℤ) : ℤ :=
  orderedPairFormula n 5 1 0 + orderedPairFormula n 1 5 (6*n)

private def pairRank₁ (n : ℤ) : ℤ := (6*n+10-(-n-1)%12)/12

private def pairRank₂ (n : ℤ) : ℤ := (6*n+10-(-11*n-1)%12)/12

private def pairSlope (n : ℤ) : ℤ :=
  60*(2*pairRank₁ n-1) + 60*(2*pairRank₂ n-1) +
    (if (-5*n-1)%12 < (-n-1)%12 then 120 else 0) +
    (if (-7*n-1)%12 < (-11*n-1)%12 then 120 else 0)

private theorem pairMass_shift (q r : ℤ) :
    pairMass (120*q+r) = pairMass r + 7200*q^2 + q*pairSlope r := by
  unfold pairMass orderedPairFormula pairSlope pairRank₁ pairRank₂
  dsimp only
  have hc₁ : (-5*(120*q+r)-0-1)%12 = (-5*r-1)%12 := by omega
  have hb₁ : (-1*(120*q+r)-0-1)%12 = (-r-1)%12 := by omega
  have hc₂ : (-1*(120*q+r)-6*(120*q+r)-1)%12 = (-7*r-1)%12 := by omega
  have hb₂ : (-5*(120*q+r)-6*(120*q+r)-1)%12 = (-11*r-1)%12 := by omega
  rw [hc₁,hb₁,hc₂,hb₂]
  have hm₁ : (6*(120*q+r)+10-(-r-1)%12)/12 = 60*q+(6*r+10-(-r-1)%12)/12 := by omega
  have hm₂ : (6*(120*q+r)+10-(-11*r-1)%12)/12 = 60*q+(6*r+10-(-11*r-1)%12)/12 := by omega
  rw [hm₁,hm₂]
  simp only [sub_zero, neg_one_mul]
  rw [show -5*r-6*r-1 = -11*r-1 by ring, show -r-6*r-1 = -7*r-1 by ring]
  split_ifs <;> ring

private def divShift (q r a b d : ℤ) : Prop :=
  (a*(120*q+r)+b)/d = (a*r+b)/d + (a*120/d)*q

private theorem floorShift (q r : ℤ) :
    divShift q r 8 11 12 ∧ divShift q r 7 0 12 ∧
    divShift q r 5 11 12 ∧ divShift q r 2 0 12 ∧
    divShift q r 7 11 12 ∧ divShift q r 5 0 12 ∧
    divShift q r 15 0 24 ∧ divShift q r 10 11 12 ∧
    divShift q r 8 0 12 ∧ divShift q r 3 7 8 ∧
    divShift q r 4 0 12 ∧ divShift q r 3 0 8 ∧
    divShift q r 15 23 24 := by
  unfold divShift
  norm_num
  repeat' constructor <;> omega

private def mirrorSlope (n : ℤ) : ℤ :=
  10 + (if 2 ∣ n then 50 else 0) + (if 4 ∣ n then 60 else 0)

private theorem mirrorFormula_shift (q r : ℤ) :
    mirrorFormula (120*q+r) = mirrorFormula r + q*mirrorSlope r := by
  obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l,m⟩ := floorShift q r
  unfold divShift at a b c d e f g h i j k l m
  norm_num at a b c d e f g h i j k l m
  unfold mirrorFormula mirrorSlope
  have hd₂ : 2 ∣ 120*q+r ↔ 2 ∣ r := by omega
  have hd₄ : 4 ∣ 120*q+r ↔ 4 ∣ r := by omega
  simp only [hd₂,hd₄,a,b,c,d,e,f,g,h,i,j,k,l,m]
  split_ifs <;> ring

private def triangleSlope (n : ℤ) : ℤ := if 6 ∣ n then 60 else 0

private theorem triangleFormula_shift (q r : ℤ) :
    triangleFormula (120*q+r) = triangleFormula r + q*triangleSlope r := by
  unfold triangleFormula triangleSlope
  have hd₆ : 6 ∣ 120*q+r ↔ 6 ∣ r := by omega
  obtain ⟨_,_,_,_,a,b,_⟩ := floorShift q r
  unfold divShift at a b
  norm_num at a b
  simp only [hd₆,a,b]
  split_ifs <;> ring

private theorem tripleCorrection_shift (q r : ℤ) :
    tripleCorrection (120*q+r) = tripleCorrection r := by
  unfold tripleCorrection
  have hd₂ : 2 ∣ 120*q+r ↔ 2 ∣ r := by omega
  have hd₄ : 4 ∣ 120*q+r ↔ 4 ∣ r := by omega
  have hd₆ : 6 ∣ 120*q+r ↔ 6 ∣ r := by omega
  have hd₆₀ : 60 ∣ 120*q+r ↔ 60 ∣ r := by omega
  simp only [hd₂,hd₄,hd₆,hd₆₀]

private def stopMass (n : ℤ) : ℤ := if 12 ∣ n then 2*(n/3-1) else 0
private def defectMass (n : ℤ) : ℤ := if 12 ∣ n then n/6-1 else 0
private def boundaryMass (n : ℤ) : ℤ := if 12 ∣ n then 24 else 0

private def interiorFormula (n : ℤ) : ℤ :=
  12 + 6*(pairMass n-stopMass n) -
    8*(3*mirrorFormula n+triangleFormula n+tripleCorrection n) - 12*defectMass n -
    boundaryMass n

private def interiorSlope (n : ℤ) : ℤ :=
  6*pairSlope n - 8*(3*mirrorSlope n+triangleSlope n) - (if 12 ∣ n then 720 else 0)

private theorem interiorFormula_shift (q r : ℤ) :
    interiorFormula (120*q+r) = interiorFormula r + 43200*q^2 + q*interiorSlope r := by
  unfold interiorFormula interiorSlope stopMass defectMass boundaryMass
  rw [pairMass_shift, mirrorFormula_shift, triangleFormula_shift, tripleCorrection_shift]
  have hd₁₂ : 12 ∣ 120*q+r ↔ 12 ∣ r := by omega
  simp only [hd₁₂]
  have h₃ : (120*q+r)/3 = 40*q+r/3 := by omega
  have h₆ : (120*q+r)/6 = 20*q+r/6 := by omega
  rw [h₃,h₆]
  split_ifs <;> ring

set_option maxHeartbeats 6000000 in
private theorem interiorFormula_residue (r : Fin 120) :
    interiorFormula r.val = 3*(r.val : ℤ)^2 +
      ((periodRow r.val).linear-12)*(r.val : ℤ) + (periodRow r.val).constant ∧
    interiorSlope r.val = 720*(r.val : ℤ)+120*((periodRow r.val).linear-12) := by
  revert r
  decide

set_option maxHeartbeats 6000000 in
private theorem row_matches_period (r : Fin 120) :
    ∀ i : Fin quadraticRows.length,
      r.val % (quadraticRows.get i).modulus ∈ (quadraticRows.get i).residues →
        quadraticRows.get i = periodRow r.val := by
  revert r
  decide

private theorem interiorFormula_table (n : ℕ) (row : QuadraticRow)
    (hrow : row ∈ quadraticRows) (hres : n % row.modulus ∈ row.residues) :
    interiorFormula n = 3*(n : ℤ)^2 + (row.linear-12)*(n : ℤ) + row.constant := by
  let r : Fin 120 := ⟨n%120, Nat.mod_lt _ (by decide)⟩
  obtain ⟨i,hi⟩ := List.get_of_mem hrow
  have hr : row = periodRow r.val := by
    rw [← hi, row_matches_period r i]
    rw [hi]
    change (n % 120) % row.modulus ∈ row.residues
    simpa only [Nat.mod_mod_of_dvd n (row_modulus_dvd hrow)] using hres
  have hn : (n : ℤ) = 120*((n/120 : ℕ) : ℤ)+(r.val : ℤ) := by
    exact_mod_cast (show n = 120*(n/120)+r.val by dsimp [r]; omega)
  have hf := interiorFormula_residue r
  rw [hr, hn, interiorFormula_shift, hf.1, hf.2]
  ring

private theorem card_transverseTriples {n : ℕ} (hn : 0 < n) :
    ((concurrentTriples n true).card : ℤ) =
      3 * mirrorFormula n + triangleFormula n + tripleCorrection n := by
  have h := sum_transverseWeight hn
  rw [sum_grid_bijection hn, grid_weight_count, card_mirrorTriples hn,
    card_triangleTriples hn] at h
  linarith only [h]

private theorem interior_vertex_count (n : ℕ) (hn : 3 ≤ n)
    (row : QuadraticRow) (hrow : row ∈ quadraticRows)
    (hres : n % row.modulus ∈ row.residues) :
    4 * ((finiteVertices n).card : ℤ) =
      3 * (n : ℤ) ^ 2 + (row.linear - 12) * (n : ℤ) + row.constant +
        (if 12 ∣ n then 24 else 0) := by
  have hp := twice_card_strictPairs (by omega : 0 < n)
  have hq := card_concurrentTriples_partition (by omega : 0 < n)
  have ht := card_transverseTriples (by omega : 0 < n)
  have hv := finiteVertices_arithmetic (by omega : 0 < n)
  have ha := interiorFormula_table n row hrow hres
  have hd : (12 : ℤ) ∣ (n : ℤ) ↔ (12 : ℕ) ∣ n := by exact_mod_cast (Iff.rfl : 12 ∣ n ↔ 12 ∣ n)
  unfold interiorFormula stopMass defectMass boundaryMass pairMass at ha
  simp only [hd] at ha
  linear_combination 4*hv + 6*hp - 12*hq - 8*ht + ha

private theorem quadratic_count (n : ℕ) (hn : 3 ≤ n) : quadraticTableHolds n := by
  intro row hrow hres
  have hi := interior_vertex_count n hn row hrow hres
  unfold a
  rw [if_pos hn, card_boundary_vertices (by omega), Nat.cast_add]
  by_cases hd : 12 ∣ n
  · simp only [if_pos hd] at hi ⊢
    rw [Nat.cast_sub (by omega : 6 ≤ 3 * n)]
    push_cast
    linear_combination hi
  · simp only [if_neg hd, Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat] at hi ⊢
    linear_combination hi

end A338123

open OMA.S_oeis_a338123 in
theorem OMA.solution : type_of% @OMA.S_oeis_a338123.main := by
  exact ⟨A338123.recurrence_of_quadratic A338123.quadratic_count,
    fun n hn _ => A338123.quadratic_count n hn⟩
