import Mathlib

/-!
# Wolfram's axiom completeness

Thomas asked this question at https://mathoverflow.net/questions/188717.

The three Sheffer axioms of Boolean logic can be derived from Wolfram's single
NAND equation `((a.b).c).(a.((a.c).a)) = c`.

The first paragraph calls the dot NAND and asks for proofs of Boolean axioms
from this equation. Accordingly, `Term.nand` represents the formal dot and
`Derives` starts from every substitution instance of the displayed equation.
Variables are indexed by natural numbers. The inference rules are those of
equational logic, as noted in Emil Jeřábek's comment
https://mathoverflow.net/questions/188717#comment472122_188717.

For the first paragraph's reference to the usual Boolean axioms, the conclusion
uses the three Sheffer axioms that Wolfram derives on pp. 810–811, the proof
pointed to in the thread. The equations are listed at
https://reference.wolfram.com/language/ref/FindEquationalProof.html
and the book's derivation is available at
https://datarepository.wolframcloud.com/resources/Proof-of-Wolframs-Axiom-for-Boolean-Algebra.

Not stated here: Boolean soundness of the displayed equation. The question
asks for derivations from the equation.

Controls: Exhaustively evaluated the premise and the three target equations
on all binary operation tables of sizes 1, 2, and 3. The premise held on the
singleton table and the two relabeled NAND tables of size 2, and on no table
of size 3. All tables satisfying the premise also satisfied the three targets.
-/

namespace OMA.S_mo_188717

inductive Term where
  | var : ℕ → Term
  | nand : Term → Term → Term

def Term.subst (σ : ℕ → Term) : Term → Term
  | .var n => σ n
  | .nand a b => .nand (a.subst σ) (b.subst σ)

open Term

/-- Equational derivability from Wolfram's NAND equation. -/
inductive Derives : Term → Term → Prop where
  | wolfram (a b c : Term) :
      Derives (nand (nand (nand a b) c) (nand a (nand (nand a c) a))) c
  | refl (a : Term) : Derives a a
  | symm {a b : Term} : Derives a b → Derives b a
  | trans {a b c : Term} : Derives a b → Derives b c → Derives a c
  | congr {a b c d : Term} : Derives a b → Derives c d → Derives (nand a c) (nand b d)
  | subst {a b : Term} (σ : ℕ → Term) :
      Derives a b → Derives (a.subst σ) (b.subst σ)

theorem main :
    let a := var 0
    let b := var 1
    let c := var 2
    Derives (nand (nand a a) (nand a a)) a ∧
      Derives (nand a (nand b (nand b b))) (nand a a) ∧
      Derives (nand (nand a (nand b c)) (nand a (nand b c)))
        (nand (nand (nand b b) a) (nand (nand c c) a)) := by
  sorry

end OMA.S_mo_188717
