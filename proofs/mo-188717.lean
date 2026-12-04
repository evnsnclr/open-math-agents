import OMAStatements.S_mo_188717

-- Crux (Wolfram's Lemma 42):
--   ∀ a b : Term, Derives (nand b a) (nand a b).
--
-- The proof follows the derivation on pp. 810–811 of A New Kind of Science.
-- https://www.wolframscience.com/nksonline/page-810
-- The lemma numbers and the order of rewrites follow the published proof.
-- Each transitivity step joins a cited rewrite to the rest of the chain.

open OMA.S_mo_188717 Term

private theorem congrLeft {a b c : Term} (h : Derives a b) :
    Derives (nand a c) (nand b c) :=
  Derives.congr h (Derives.refl c)

private theorem congrRight {a b c : Term} (h : Derives b c) :
    Derives (nand a b) (nand a c) :=
  Derives.congr (Derives.refl a) h

private theorem lemma1 (a : Term) :
    Derives (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a) a))) a := by
  refine Derives.trans (congrLeft (Derives.symm (Derives.wolfram (nand (nand a a) a) (nand a (nand
    (nand a a) a)) _))) ?_
  refine Derives.trans (congrLeft (congrRight (congrRight (congrLeft (Derives.wolfram _ _ _))))) ?_
  refine Derives.trans (congrLeft (congrRight (Derives.wolfram _ _ _))) ?_
  refine Derives.trans (congrLeft (congrLeft (congrLeft (Derives.wolfram _ _ _)))) ?_
  exact Derives.wolfram _ _ _

private theorem lemma2 (a : Term) :
    Derives (nand (nand a a) (nand (nand a (nand (nand a a) a)) a)) a := by
  refine Derives.trans (congrRight (congrRight (Derives.symm (Derives.wolfram a (nand (nand a a) a)
    _)))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrRight (Derives.symm (lemma1 _))))))
    ?_
  refine Derives.trans (congrLeft (Derives.congr (Derives.symm (lemma1 _)) (Derives.symm (lemma1
    _)))) ?_
  refine Derives.trans (Derives.wolfram _ _ _) ?_
  exact lemma1 _

private theorem lemma3 (a b : Term) :
    Derives (nand (nand a b) (nand (nand a a) (nand (nand (nand a a) b) (nand a a)))) b := by
  refine Derives.trans (congrLeft (congrLeft (Derives.symm (lemma2 _)))) ?_
  exact Derives.wolfram _ _ _

private theorem lemma4 (a b d : Term) :
    Derives (nand (nand (nand a (nand (nand a b) a)) d) (nand b (nand (nand b d) b))) d := by
  let c := var 0
  refine Derives.trans (congrRight (congrRight (congrRight (Derives.symm (Derives.wolfram a c _)))))
    ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (Derives.symm (Derives.wolfram
    a c _)))))) ?_
  refine Derives.trans (congrRight (congrLeft (Derives.symm (Derives.wolfram a c _)))) ?_
  refine Derives.trans (congrLeft (congrLeft (Derives.symm (lemma3 (nand (nand a c) b) _)))) ?_
  exact Derives.wolfram _ _ _

private theorem lemma5 (a : Term) :
    Derives (nand (nand a (nand (nand a a) a)) (nand (nand a (nand (nand a a) a)) a)) a := by
  refine Derives.trans (congrRight (congrRight (Derives.symm (Derives.wolfram a (nand (nand a a) a)
    _)))) ?_
  refine Derives.trans (congrLeft (Derives.symm (Derives.wolfram (nand (nand a a) a) (nand (nand
    (nand (nand a a) a) (nand a (nand (nand a a) a))) (nand (nand a a) a)) _))) ?_
  refine Derives.trans (congrLeft (congrRight (congrRight (congrLeft (Derives.wolfram _ _ _))))) ?_
  refine Derives.trans (congrLeft (congrRight (Derives.wolfram _ _ _))) ?_
  refine Derives.trans (congrLeft (congrLeft (congrRight (Derives.symm (Derives.wolfram (nand (nand
    a a) a) (nand (nand (nand (nand a a) a) (nand a (nand (nand a a) a))) (nand (nand a a) a))
    _))))) ?_
  exact lemma4 _ _ _

private theorem lemma6 (a : Term) :
    Derives (nand (nand a (nand (nand a a) a)) (nand a (nand a (nand (nand a a) a)))) (nand (nand a
      (nand (nand a a) a)) (nand a (nand (nand a (nand (nand a a) a)) (nand (nand a (nand (nand a a)
      a)) (nand (nand a (nand (nand a a) a)) a))))) := by
  refine Derives.trans (congrRight (congrLeft (Derives.symm (lemma1 _)))) ?_
  refine Derives.trans (Derives.symm (Derives.wolfram (nand (nand a (nand (nand a a) a)) (nand (nand
    a (nand (nand a a) a)) a)) (nand a (nand (nand a a) a)) _)) ?_
  refine Derives.trans (congrLeft (Derives.wolfram _ _ _)) ?_
  refine Derives.trans (congrRight (congrLeft (lemma5 _))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (lemma5 _))))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrRight (congrRight (congrLeft (lemma1
    _))))))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrRight (congrRight (congrLeft
    (Derives.symm (lemma1 _)))))))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (Derives.symm (lemma4 a a
    _)))))) ?_
  exact congrRight (congrRight (congrLeft (Derives.wolfram _ _ _)))

private theorem lemma7 (a : Term) :
    Derives (nand (nand a (nand (nand a a) a)) (nand a (nand a (nand (nand a a) a)))) (nand (nand a
      a) (nand (nand (nand a a) (nand a (nand (nand a a) a))) (nand a a))) := by
  refine Derives.trans (lemma6 _) ?_
  refine Derives.trans (congrRight (congrRight (congrRight (lemma5 _)))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (Derives.symm (Derives.wolfram (nand a a)
    a _))))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (Derives.wolfram _ _ _))))) ?_
  refine Derives.trans (congrLeft (Derives.symm (lemma3 a _))) ?_
  exact Derives.wolfram _ _ _

private theorem lemma8 (a : Term) :
    Derives (nand (nand (nand a a) (nand (nand (nand a a) (nand a (nand (nand a a) a))) (nand a a)))
      (nand (nand a a) (nand (nand (nand a a) (nand a (nand (nand a a) a))) (nand a a)))) (nand a
      (nand (nand a a) a)) := by
  refine Derives.trans (Derives.congr (Derives.symm (lemma7 _)) (Derives.symm (lemma7 _))) ?_
  refine Derives.trans (Derives.congr (congrRight (congrLeft (Derives.symm (lemma1 _)))) (congrRight
    (congrLeft (Derives.symm (lemma1 _))))) ?_
  exact lemma1 _

private theorem lemma9 (a : Term) :
    Derives (nand (nand a (nand (nand a a) a)) (nand a (nand a (nand (nand a a) a)))) (nand (nand a
      (nand (nand (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a) a))) (nand (nand a
      (nand (nand a a) a)) (nand (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a) a)))
      (nand a (nand (nand a a) a))))) (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a)
      a))))) (nand a (nand (nand (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a) a)))
      (nand (nand a (nand (nand a a) a)) (nand (nand (nand a (nand (nand a a) a)) (nand a (nand
      (nand a a) a))) (nand a (nand (nand a a) a))))) (nand (nand a (nand (nand a a) a)) (nand a
      (nand (nand a a) a)))))) := by
  refine Derives.trans (congrRight (congrLeft (Derives.symm (lemma1 _)))) ?_
  refine Derives.trans (Derives.symm (lemma8 _)) ?_
  exact Derives.congr (congrLeft (lemma1 _)) (congrLeft (lemma1 _))

private theorem lemma10 (a : Term) :
    Derives (nand (nand a a) (nand (nand (nand a a) (nand a (nand (nand a a) a))) (nand a a))) (nand
      (nand a (nand (nand a (nand (nand a (nand (nand a a) a)) (nand (nand (nand a (nand (nand a a)
      a)) (nand a (nand (nand a a) a))) (nand a (nand (nand a a) a))))) (nand (nand a (nand (nand a
      a) a)) (nand a (nand (nand a a) a))))) (nand a (nand (nand a (nand (nand a (nand (nand a a)
      a)) (nand (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a) a))) (nand a (nand (nand
      a a) a))))) (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a) a)))))) := by
  refine Derives.trans (Derives.symm (lemma7 _)) ?_
  refine Derives.trans (lemma9 _) ?_
  exact Derives.congr (congrRight (congrLeft (congrLeft (lemma1 _)))) (congrRight (congrLeft
    (congrLeft (lemma1 _))))

private theorem lemma11 (a : Term) :
    Derives (nand (nand a a) (nand (nand (nand a a) (nand a (nand (nand a a) a))) (nand a a))) (nand
      (nand a (nand (nand a (nand (nand a a) (nand (nand (nand a a) (nand a (nand (nand a a) a)))
      (nand a a)))) (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a) a))))) (nand a (nand
      (nand a (nand (nand a a) (nand (nand (nand a a) (nand a (nand (nand a a) a))) (nand a a))))
      (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a) a)))))) := by
  refine Derives.trans (lemma10 _) ?_
  refine Derives.trans (Derives.congr (congrRight (congrLeft (congrRight (congrRight (congrLeft
    (lemma1 _)))))) (congrRight (congrLeft (congrRight (congrRight (congrLeft (lemma1 _))))))) ?_
  exact Derives.congr (congrRight (congrLeft (congrRight (lemma7 _)))) (congrRight (congrLeft
    (congrRight (lemma7 _))))

private theorem lemma12 (a : Term) :
    Derives (nand (nand a a) (nand (nand (nand a a) (nand a (nand (nand a a) a))) (nand a a))) (nand
      (nand a (nand (nand a (nand (nand a a) a)) a)) (nand a (nand (nand a (nand (nand a a) a)) a)))
      := by
  refine Derives.trans (lemma11 _) ?_
  refine Derives.trans (Derives.congr (congrRight (congrLeft (congrLeft (Derives.symm
    (Derives.wolfram a a _))))) (congrRight (congrLeft (congrLeft (Derives.symm (Derives.wolfram a a
    _)))))) ?_
  refine Derives.trans (Derives.congr (congrRight (congrLeft (Derives.wolfram _ _ _))) (congrRight
    (congrLeft (Derives.wolfram _ _ _)))) ?_
  exact Derives.congr (congrRight (congrRight (lemma1 _))) (congrRight (congrRight (lemma1 _)))

private theorem lemma13 (a : Term) :
    Derives (nand (nand a (nand (nand a a) a)) (nand a (nand a (nand (nand a a) a)))) (nand (nand a
      (nand (nand a (nand (nand a a) a)) a)) (nand a (nand (nand a (nand (nand a a) a)) a))) := by
  refine Derives.trans (lemma7 _) ?_
  exact lemma12 _

private theorem lemma14 (a : Term) :
    Derives (nand (nand a (nand (nand a (nand (nand a a) a)) a)) (nand a (nand (nand a (nand (nand a
      a) a)) a))) (nand (nand a (nand (nand a a) a)) (nand (nand a (nand a (nand (nand a a) a)))
      (nand (nand a (nand (nand a a) a)) (nand (nand (nand (nand a a) a) (nand a (nand (nand a a)
      a))) (nand a (nand (nand a a) a)))))) := by
  refine Derives.trans (Derives.symm (lemma13 _)) ?_
  refine Derives.trans (congrRight (congrLeft (Derives.symm (lemma1 _)))) ?_
  refine Derives.trans (Derives.symm (Derives.wolfram (nand (nand (nand (nand a a) a) (nand (nand
    (nand (nand a a) a) (nand a (nand (nand a a) a))) (nand (nand a a) a))) (nand a (nand (nand a a)
    a))) (nand a (nand (nand a a) a)) _)) ?_
  refine Derives.trans (congrLeft (congrLeft (congrLeft (congrRight (Derives.symm (Derives.wolfram
    (nand (nand a a) a) (nand (nand (nand (nand a a) a) (nand a (nand (nand a a) a))) (nand (nand a
    a) a)) _)))))) ?_
  refine Derives.trans (congrLeft (lemma4 _ _ _)) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (lemma4 _ _ _)))) ?_
  refine Derives.trans (congrRight (congrLeft (congrLeft (congrRight (congrLeft (Derives.wolfram _ _
    _)))))) ?_
  refine Derives.trans (congrRight (congrLeft (congrLeft (Derives.wolfram _ _ _)))) ?_
  exact congrRight (congrRight (congrRight (congrLeft (congrRight (congrLeft (Derives.wolfram _ _
    _))))))

private theorem lemma15 (a : Term) :
    Derives (nand (nand a (nand (nand a (nand (nand a a) a)) a)) (nand a (nand (nand a (nand (nand a
      a) a)) a))) (nand (nand a (nand (nand a a) a)) (nand (nand a (nand a (nand (nand a a) a)))
      (nand (nand a (nand (nand a (nand (nand a a) a)) a)) (nand a (nand (nand a (nand (nand a a)
      a)) a))))) := by
  refine Derives.trans (lemma14 _) ?_
  refine Derives.trans (congrRight (congrRight (congrRight (congrLeft (Derives.wolfram _ _ _))))) ?_
  exact congrRight (congrRight (lemma13 _))

private theorem lemma16 (a : Term) :
    Derives (nand (nand a (nand (nand a (nand (nand a a) a)) a)) (nand a (nand (nand a (nand (nand a
      a) a)) a))) (nand (nand a (nand (nand a a) a)) (nand a (nand (nand a a) a))) := by
  refine Derives.trans (lemma15 _) ?_
  refine Derives.trans (congrRight (congrRight (Derives.symm (lemma12 _)))) ?_
  exact congrRight (lemma3 _ _)

private theorem lemma17 (a : Term) :
    Derives (nand (nand a (nand (nand a a) a)) (nand a (nand a (nand (nand a a) a)))) a := by
  refine Derives.trans (lemma13 _) ?_
  refine Derives.trans (lemma16 _) ?_
  exact lemma1 _

private theorem lemma18 (a : Term) :
    Derives (nand a (nand (nand a a) a)) (nand a a) := by
  refine Derives.trans (Derives.symm (lemma1 _)) ?_
  refine Derives.trans (Derives.symm (lemma16 _)) ?_
  refine Derives.trans (Derives.congr (congrRight (congrLeft (congrRight (congrLeft (lemma1 _)))))
    (congrRight (congrLeft (congrRight (congrLeft (lemma1 _)))))) ?_
  refine Derives.trans (Derives.congr (congrRight (congrLeft (lemma17 _))) (congrRight (congrLeft
    (lemma17 _)))) ?_
  exact Derives.congr (lemma17 _) (lemma17 _)

private theorem lemma19 (a : Term) :
    Derives (nand (nand a a) (nand a (nand a a))) a := by
  refine Derives.trans (congrRight (congrRight (Derives.symm (lemma18 _)))) ?_
  refine Derives.trans (congrLeft (Derives.symm (lemma18 _))) ?_
  exact lemma17 _

private theorem lemma20 (a : Term) :
    Derives (nand a (nand a (nand (nand a (nand (nand a a) a)) a))) (nand (nand a (nand (nand a a)
      a)) a) := by
  refine Derives.trans (congrRight (congrRight (congrLeft (congrRight (congrLeft (Derives.symm
    (lemma18 _))))))) ?_
  refine Derives.trans (congrLeft (Derives.symm (lemma2 _))) ?_
  exact Derives.wolfram _ _ _

private theorem lemma21 (a : Term) :
    Derives (nand a (nand a a)) (nand (nand a (nand (nand a a) a)) a) := by
  refine Derives.trans (congrRight (Derives.symm (lemma18 _))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (Derives.symm (lemma18 _))))) ?_
  exact lemma20 _

private theorem lemma22 (a : Term) :
    Derives (nand (nand a a) (nand a a)) a := by
  refine Derives.trans (Derives.congr (Derives.symm (lemma18 _)) (Derives.symm (lemma18 _))) ?_
  exact lemma1 _

private theorem sheffer1 (a : Term) :
    Derives (nand (nand a a) (nand a a)) a := by
  exact lemma22 _

private theorem lemma23 (a : Term) :
    Derives (nand (nand a a) a) (nand a (nand a a)) := by
  refine Derives.trans (congrLeft (Derives.symm (lemma18 _))) ?_
  exact Derives.symm (lemma21 _)

private theorem lemma24 (a b : Term) :
    Derives (nand (nand (nand a b) a) (nand a a)) a := by
  refine Derives.trans (congrRight (Derives.symm (lemma18 _))) ?_
  exact Derives.wolfram _ _ _

private theorem lemma25 (a b : Term) :
    Derives (nand a (nand (nand a (nand (nand a b) (nand a b))) a)) (nand (nand (nand a b) (nand a
      b)) (nand (nand a b) (nand (nand (nand a b) (nand a b)) (nand a b)))) := by
  refine Derives.trans (Derives.symm (Derives.wolfram (nand a b) (nand (nand a b) (nand a b)) _)) ?_
  refine Derives.trans (congrLeft (Derives.wolfram _ _ _)) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (Derives.symm (lemma19 _))))))
    ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (congrRight (congrLeft
    (Derives.symm (Derives.wolfram a b _)))))))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (Derives.symm (lemma24 _ (nand
    a (nand (nand a (nand a b)) a)))))))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (congrLeft (Derives.wolfram _ _
    _)))))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (congrRight (Derives.congr
    (congrRight (congrLeft (Derives.wolfram _ _ _))) (congrRight (congrLeft (Derives.wolfram _ _
    _))))))))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrLeft (congrRight (Derives.congr
    (lemma19 _) (lemma19 _))))))) ?_
  exact congrRight (congrRight (congrLeft (Derives.wolfram _ _ _)))

private theorem lemma26 (a b : Term) :
    Derives (nand a (nand (nand a (nand (nand a b) (nand a b))) a)) (nand (nand (nand a b) (nand a
      b)) (nand (nand a b) (nand a b))) := by
  refine Derives.trans (lemma25 _ _) ?_
  refine Derives.trans (congrRight (Derives.symm (Derives.wolfram (nand (nand a b) (nand a b)) (nand
    a b) _))) ?_
  refine Derives.trans (congrRight (congrLeft (Derives.wolfram _ _ _))) ?_
  refine Derives.trans (congrRight (congrRight (lemma12 _))) ?_
  refine Derives.trans (congrRight (congrRight (lemma16 _))) ?_
  exact congrRight (congrRight (lemma1 _))

private theorem lemma27 (a b : Term) :
    Derives (nand a (nand (nand a (nand (nand a b) (nand a b))) a)) (nand a b) := by
  refine Derives.trans (lemma26 _ _) ?_
  exact lemma22 _

private theorem lemma28 (a b : Term) :
    Derives a (nand (nand (nand a b) a) (nand (nand (nand (nand a b) a) (nand a a)) (nand (nand a b)
      a))) := by
  refine Derives.trans (Derives.symm (lemma24 _ b)) ?_
  refine Derives.trans (Derives.symm (lemma27 _ _)) ?_
  exact congrRight (congrLeft (congrRight (Derives.congr (lemma24 _ _) (lemma24 _ _))))

private theorem lemma29 (a b : Term) :
    Derives (nand (nand (nand a b) a) (nand a (nand (nand a b) a))) a := by
  refine Derives.trans (congrRight (congrLeft (Derives.symm (lemma24 _ b)))) ?_
  exact Derives.symm (lemma28 _ _)

private theorem lemma30 (a b : Term) :
    Derives (nand (nand a b) (nand a a)) a := by
  refine Derives.trans (congrLeft (Derives.symm (lemma27 _ _))) ?_
  refine Derives.trans (congrRight (Derives.congr (Derives.symm (lemma29 _ (nand (nand a b) (nand a
    b)))) (Derives.symm (lemma29 _ (nand (nand a b) (nand a b)))))) ?_
  refine Derives.trans (congrRight (Derives.congr (congrRight (congrLeft (Derives.symm (lemma29 _
    (nand (nand a b) (nand a b)))))) (congrRight (congrLeft (Derives.symm (lemma29 _ (nand (nand a
    b) (nand a b)))))))) ?_
  refine Derives.trans (congrLeft (Derives.symm (Derives.wolfram (nand (nand a (nand (nand a b)
    (nand a b))) a) (nand (nand (nand (nand a (nand (nand a b) (nand a b))) a) (nand a (nand (nand a
    (nand (nand a b) (nand a b))) a))) (nand (nand a (nand (nand a b) (nand a b))) a)) _))) ?_
  refine Derives.trans (lemma24 _ _) ?_
  refine Derives.trans (congrRight (congrLeft (lemma29 _ _))) ?_
  exact lemma29 _ _

private theorem lemma31 (a b : Term) :
    Derives (nand b (nand (nand a b) (nand a b))) (nand a b) := by
  refine Derives.trans (congrLeft (Derives.symm (lemma3 a _))) ?_
  exact lemma30 _ _

private theorem lemma32 (a b : Term) :
    Derives (nand a (nand (nand a b) (nand a b))) (nand a b) := by
  refine Derives.trans (congrLeft (Derives.symm (lemma30 _ b))) ?_
  exact lemma30 _ _

private theorem lemma33 (a b : Term) :
    Derives (nand a (nand (nand a b) a)) (nand a b) := by
  refine Derives.trans (congrRight (congrLeft (Derives.symm (lemma32 _ _)))) ?_
  exact lemma27 _ _

private theorem lemma34 (a b c : Term) :
    Derives (nand (nand (nand a b) c) (nand b c)) c := by
  refine Derives.trans (congrRight (Derives.symm (lemma33 _ _))) ?_
  refine Derives.trans (congrLeft (congrLeft (Derives.symm (lemma33 _ _)))) ?_
  exact lemma4 _ _ _

private theorem lemma35 (a b : Term) :
    Derives (nand b a) (nand a (nand (nand b a) a)) := by
  refine Derives.trans (Derives.symm (lemma31 _ _)) ?_
  refine Derives.trans (Derives.symm (lemma33 _ _)) ?_
  exact congrRight (congrLeft (lemma31 _ _))

private theorem lemma36 (a b : Term) :
    Derives (nand b (nand b (nand a b))) (nand a b) := by
  refine Derives.trans (congrRight (congrRight (Derives.symm (lemma33 _ _)))) ?_
  refine Derives.trans (congrRight (Derives.symm (lemma33 _ _))) ?_
  refine Derives.trans (congrLeft (Derives.symm (Derives.wolfram a (nand (nand a b) a) _))) ?_
  refine Derives.trans (congrLeft (congrLeft (congrRight (Derives.symm (Derives.wolfram a (nand
    (nand a b) a) _))))) ?_
  refine Derives.trans (lemma4 _ _ _) ?_
  exact lemma33 _ _

private theorem lemma37 (a b : Term) :
    Derives (nand (nand a b) a) (nand a (nand a b)) := by
  refine Derives.trans (Derives.symm (lemma36 _ _)) ?_
  exact congrRight (lemma33 _ _)

private theorem lemma38 (a b : Term) :
    Derives (nand (nand b a) a) (nand a (nand b a)) := by
  refine Derives.trans (Derives.symm (lemma36 _ _)) ?_
  exact congrRight (Derives.symm (lemma35 _ _))

private theorem lemma39 (a b : Term) :
    Derives (nand (nand b b) (nand b (nand a b))) b := by
  refine Derives.trans (congrRight (Derives.symm (lemma38 _ _))) ?_
  refine Derives.trans (congrRight (Derives.symm (lemma33 _ _))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (congrRight (Derives.symm (lemma3 a
    _)))))) ?_
  refine Derives.trans (congrLeft (Derives.congr (Derives.symm (lemma3 a _)) (Derives.symm (lemma3 a
    _)))) ?_
  refine Derives.trans (Derives.wolfram _ _ _) ?_
  exact lemma3 _ _

private theorem lemma40 (a b : Term) :
    Derives a (nand (nand a a) (nand b a)) := by
  refine Derives.trans (Derives.symm (lemma39 (nand b a) _)) ?_
  refine Derives.trans (congrRight (congrRight (lemma38 _ _))) ?_
  exact congrRight (lemma36 _ _)

private theorem lemma41 (a b : Term) :
    Derives a (nand (nand a a) (nand a b)) := by
  refine Derives.trans (Derives.symm (lemma39 (nand a b) _)) ?_
  exact congrRight (lemma33 _ _)

private theorem nand_comm (a b : Term) :
    Derives (nand b a) (nand a b) := by
  refine Derives.trans (congrRight (lemma41 _ b)) ?_
  refine Derives.trans (congrRight (congrRight (Derives.symm (lemma33 _ _)))) ?_
  refine Derives.trans (congrRight (Derives.symm (lemma33 _ _))) ?_
  refine Derives.trans (congrLeft (Derives.symm (Derives.wolfram a a _))) ?_
  refine Derives.trans (Derives.wolfram _ _ _) ?_
  exact lemma33 _ _

private theorem lemma43 (a b c : Term) :
    Derives (nand (nand a c) (nand (nand a b) c)) c := by
  refine Derives.trans (nand_comm _ _) ?_
  refine Derives.trans (congrRight (Derives.symm (lemma33 _ _))) ?_
  exact Derives.wolfram _ _ _

private theorem lemma44 (a b c : Term) :
    Derives (nand (nand b c) (nand (nand a b) c)) c := by
  refine Derives.trans (nand_comm _ _) ?_
  exact lemma34 _ _ _

private theorem lemma45 (a b c : Term) :
    Derives (nand (nand b a) (nand (nand a c) b)) b := by
  refine Derives.trans (congrLeft (nand_comm _ _)) ?_
  exact lemma43 _ _ _

private theorem lemma46 (a b c : Term) :
    Derives (nand (nand b a) (nand a (nand b c))) a := by
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  exact lemma43 _ _ _

private theorem lemma47 (a b c : Term) :
    Derives (nand b c) (nand c (nand (nand a b) (nand b c))) := by
  refine Derives.trans (Derives.symm (lemma46 _ (nand a b) c)) ?_
  refine Derives.trans (congrRight (lemma44 _ _ _)) ?_
  exact nand_comm _ _

private theorem lemma48 (a b c : Term) :
    Derives (nand a b) (nand (nand (nand a b) (nand c a)) b) := by
  refine Derives.trans (Derives.symm (lemma45 (nand c a) _ b)) ?_
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  exact congrRight (lemma44 _ _ _)

private theorem lemma49 (a b c : Term) :
    Derives (nand b (nand (nand a b) (nand c a))) (nand a b) := by
  refine Derives.trans (nand_comm _ _) ?_
  exact Derives.symm (lemma48 _ _ _)

private theorem lemma50 (a b c : Term) :
    Derives (nand (nand a b) c) (nand c (nand a (nand (nand a b) c))) := by
  refine Derives.trans (Derives.symm (lemma43 a c _)) ?_
  refine Derives.trans (congrRight (lemma43 _ _ _)) ?_
  exact nand_comm _ _

private theorem lemma51 (a b : Term) :
    Derives (nand a (nand b (nand a b))) (nand a a) := by
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  refine Derives.trans (nand_comm _ _) ?_
  refine Derives.trans (lemma50 _ _ _) ?_
  refine Derives.trans (congrRight (congrLeft (nand_comm _ _))) ?_
  exact congrRight (lemma44 _ _ _)

private theorem lemma52 (a b : Term) :
    Derives (nand (nand b a) (nand a b)) (nand (nand a b) (nand a b)) := by
  refine Derives.trans (lemma50 _ _ _) ?_
  exact congrRight (Derives.symm (lemma47 _ _ _))

private theorem lemma53 (a b : Term) :
    Derives (nand (nand a a) (nand (nand b a) (nand b a))) (nand a (nand a a)) := by
  refine Derives.trans (congrRight (congrRight (Derives.symm (lemma44 (nand (nand a a) (nand b a))
    (nand a a) _)))) ?_
  refine Derives.trans (congrRight (Derives.symm (lemma50 _ _ _))) ?_
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  refine Derives.trans (congrRight (congrRight (nand_comm _ _))) ?_
  refine Derives.trans (congrRight (congrRight (congrRight (Derives.symm (lemma40 _ _))))) ?_
  refine Derives.trans (congrRight (congrRight (nand_comm _ _))) ?_
  exact Derives.symm (lemma47 _ _ _)

private theorem lemma54 (a b : Term) :
    Derives (nand (nand (nand a b) (nand a b)) (nand (nand a b) (nand a b))) (nand (nand (nand a b)
      (nand b a)) (nand (nand a b) (nand a b))) := by
  refine Derives.trans (Derives.congr (Derives.symm (lemma52 _ _)) (Derives.symm (lemma52 _ _))) ?_
  refine Derives.trans (Derives.symm (lemma52 _ _)) ?_
  exact congrRight (lemma52 _ _)

private theorem lemma55 (a b : Term) :
    Derives (nand a b) (nand (nand (nand b a) (nand b a)) (nand (nand a b) (nand a b))) := by
  refine Derives.trans (Derives.symm (lemma22 _)) ?_
  refine Derives.trans (lemma54 _ _) ?_
  exact congrLeft (lemma52 _ _)

private theorem lemma56 (a b : Term) :
    Derives (nand a (nand b (nand b b))) (nand a a) := by
  refine Derives.trans (congrRight (Derives.symm (lemma53 _ a))) ?_
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  refine Derives.trans (congrRight (congrRight (Derives.congr (lemma40 _ a) (lemma40 _ a)))) ?_
  refine Derives.trans (congrRight (lemma53 _ _)) ?_
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  refine Derives.trans (congrRight (congrRight (Derives.symm (lemma32 _ _)))) ?_
  exact lemma51 _ _

private theorem sheffer2 (a b : Term) :
    Derives (nand a (nand b (nand b b))) (nand a a) := by
  exact lemma56 _ _

private theorem lemma57 (a b c d : Term) :
    Derives (nand (nand (nand a a) (nand (nand (nand a b) (nand a b)) c)) (nand (nand a a) (nand
      (nand (nand a b) (nand a b)) c))) (nand a (nand d (nand d d))) := by
  refine Derives.trans (Derives.congr (congrRight (congrLeft (Derives.symm (lemma56 _ d))))
    (congrRight (congrLeft (Derives.symm (lemma56 _ d))))) ?_
  refine Derives.trans (Derives.congr (congrLeft (Derives.symm (lemma56 _ d))) (congrLeft
    (Derives.symm (lemma56 _ d)))) ?_
  refine Derives.trans (Derives.symm (lemma56 _ d)) ?_
  refine Derives.trans (nand_comm _ _) ?_
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  refine Derives.trans (nand_comm _ _) ?_
  refine Derives.trans (congrRight (Derives.symm (lemma46 _ (nand a b) (nand d (nand d d))))) ?_
  refine Derives.trans (congrLeft (congrRight (Derives.symm (lemma33 _ _)))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (Derives.symm (Derives.wolfram a b _)))))
    ?_
  refine Derives.trans (Derives.wolfram _ _ _) ?_
  exact lemma33 _ _

private theorem lemma58 (b c d : Term) :
    Derives (nand (nand b b) (nand (nand (nand b c) (nand b c)) d)) (nand (nand b b) (nand b b)) :=
      by
  let a := var 0
  refine Derives.trans (Derives.symm (lemma22 _)) ?_
  refine Derives.trans (Derives.congr (lemma57 _ _ _ a) (lemma57 _ _ _ a)) ?_
  exact Derives.congr (lemma56 _ _) (lemma56 _ _)

private theorem lemma59 (a b c : Term) :
    Derives (nand (nand a a) (nand (nand (nand a b) (nand a b)) c)) a := by
  refine Derives.trans (lemma58 _ _ _) ?_
  exact lemma22 _

private theorem lemma60 (a b d : Term) :
    Derives a (nand (nand a a) (nand d (nand (nand b a) (nand b a)))) := by
  let c := var 0
  let e := var 0
  refine Derives.trans (Derives.symm (lemma59 _ (nand (nand b a) (nand c b)) (nand (nand d (nand
    (nand a (nand (nand b a) (nand c b))) (nand a (nand (nand b a) (nand c b))))) (nand e d)))) ?_
  refine Derives.trans (congrRight (lemma49 _ _ _)) ?_
  exact congrRight (congrRight (Derives.congr (lemma49 _ _ _) (lemma49 _ _ _)))

private theorem lemma61 (a b c : Term) :
    Derives (nand c (nand (nand a c) (nand (nand (nand a b) c) (nand (nand a b) c)))) (nand a c) :=
      by
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  refine Derives.trans (nand_comm _ _) ?_
  refine Derives.trans (congrRight (Derives.symm (lemma46 _ (nand a b) c))) ?_
  refine Derives.trans (congrLeft (congrRight (Derives.symm (lemma33 _ _)))) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (Derives.symm (Derives.wolfram a b _)))))
    ?_
  refine Derives.trans (Derives.wolfram _ _ _) ?_
  exact lemma33 _ _

private theorem lemma62 (a b : Term) :
    Derives (nand (nand a a) b) (nand b (nand a b)) := by
  let c := var 0
  let d := var 0
  refine Derives.trans (Derives.symm (lemma61 _ (nand (nand (nand a c) (nand a c)) d) _)) ?_
  refine Derives.trans (congrRight (congrRight (Derives.congr (congrLeft (lemma59 _ _ _)) (congrLeft
    (lemma59 _ _ _))))) ?_
  refine Derives.trans (congrRight (lemma50 _ _ _)) ?_
  refine Derives.trans (congrRight (congrRight (congrLeft (Derives.congr (Derives.symm (lemma45 b _
    c)) (Derives.symm (lemma45 b _ c)))))) ?_
  exact congrRight (lemma59 _ _ _)

private theorem lemma63 (a b : Term) :
    Derives (nand a (nand a b)) (nand (nand b b) a) := by
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  exact Derives.symm (lemma62 _ _)

private theorem lemma64 (a b c : Term) :
    Derives (nand a (nand b c)) (nand (nand (nand a (nand b c)) c) a) := by
  refine Derives.trans (Derives.symm (lemma45 c _ a)) ?_
  refine Derives.trans (congrRight (congrRight (nand_comm _ _))) ?_
  exact congrRight (lemma44 _ _ _)

private theorem lemma65 (a b c : Term) :
    Derives (nand a (nand b c)) (nand a (nand c (nand a (nand b c)))) := by
  refine Derives.trans (lemma64 _ _ _) ?_
  refine Derives.trans (nand_comm _ _) ?_
  exact congrRight (nand_comm _ _)

private theorem lemma66 (a b c : Term) :
    Derives (nand a c) (nand (nand (nand a c) (nand a c)) (nand (nand c a) b)) := by
  refine Derives.trans (Derives.symm (lemma59 _ (nand c a) b)) ?_
  refine Derives.trans (congrRight (congrLeft (Derives.congr (lemma52 _ _) (lemma52 _ _)))) ?_
  exact congrRight (congrLeft (lemma22 _))

private theorem lemma67 (a b c : Term) :
    Derives (nand (nand a b) (nand a b)) (nand (nand a b) (nand (nand (nand b a) (nand b a)) c)) :=
      by
  refine Derives.trans (Derives.symm (lemma59 _ (nand (nand b a) (nand b a)) c)) ?_
  refine Derives.trans (congrRight (congrLeft (Derives.congr (Derives.symm (lemma55 _ _))
    (Derives.symm (lemma55 _ _))))) ?_
  exact congrLeft (lemma22 _)

private theorem lemma68 (a b c : Term) :
    Derives (nand a (nand (nand (nand b c) (nand b a)) (nand (nand b c) (nand b a)))) (nand (nand b
      b) a) := by
  refine Derives.trans (nand_comm _ _) ?_
  refine Derives.trans (Derives.symm (lemma63 _ _)) ?_
  refine Derives.trans (congrRight (congrRight (congrRight (Derives.symm (lemma33 _ _))))) ?_
  refine Derives.trans (congrRight (congrRight (Derives.symm (lemma33 _ _)))) ?_
  refine Derives.trans (congrRight (congrLeft (Derives.symm (Derives.wolfram b c _)))) ?_
  refine Derives.trans (congrRight (Derives.wolfram _ _ _)) ?_
  refine Derives.trans (congrRight (lemma33 _ _)) ?_
  exact Derives.symm (lemma62 _ _)

private theorem lemma69 (a b c : Term) :
    Derives (nand (nand b c) a) (nand a (nand (nand (nand c b) (nand (nand (nand b c) (nand b c))
      a)) (nand (nand c b) (nand (nand (nand b c) (nand b c)) a)))) := by
  refine Derives.trans (congrLeft (Derives.symm (lemma22 _))) ?_
  refine Derives.trans (Derives.symm (lemma68 _ _ (nand (nand c b) (nand c b)))) ?_
  exact congrRight (Derives.congr (congrLeft (Derives.symm (lemma55 _ _))) (congrLeft (Derives.symm
    (lemma55 _ _))))

private theorem lemma70 (a b c : Term) :
    Derives (nand (nand b c) a) (nand a (nand c b)) := by
  refine Derives.trans (lemma69 _ _ _) ?_
  refine Derives.trans (congrRight (Derives.congr (Derives.symm (lemma67 _ _ _)) (Derives.symm
    (lemma67 _ _ _)))) ?_
  exact congrRight (lemma22 _)

private theorem lemma71 (a b c : Term) :
    Derives (nand (nand (nand b c) (nand b c)) a) (nand a (nand (nand c b) (nand c b))) := by
  refine Derives.trans (Derives.symm (lemma68 _ _ (nand c b))) ?_
  refine Derives.trans (congrRight (Derives.congr (congrLeft (lemma52 _ _)) (congrLeft (lemma52 _
    _)))) ?_
  exact congrRight (Derives.congr (Derives.symm (lemma66 _ _ _)) (Derives.symm (lemma66 _ _ _)))

private theorem lemma72 (a b c : Term) :
    Derives (nand (nand b a) (nand (nand (nand b c) a) (nand (nand b c) a))) (nand (nand b a) (nand
      (nand a a) (nand (nand b a) (nand (nand (nand b c) a) (nand (nand b c) a))))) := by
  refine Derives.trans (Derives.symm (lemma3 a _)) ?_
  refine Derives.trans (congrRight (lemma33 _ _)) ?_
  exact congrLeft (lemma61 _ _ _)

private theorem lemma73 (a b c : Term) :
    Derives (nand (nand b a) (nand (nand (nand b c) a) (nand (nand b c) a))) (nand (nand b b) a) :=
      by
  refine Derives.trans (lemma72 _ _ _) ?_
  refine Derives.trans (congrRight (Derives.symm (lemma60 _ _ _))) ?_
  refine Derives.trans (lemma70 _ _ _) ?_
  exact lemma63 _ _

private theorem lemma74 (a b c : Term) :
    Derives (nand (nand a a) c) (nand (nand (nand (nand a b) c) (nand (nand a b) c)) (nand a a)) :=
      by
  refine Derives.trans (Derives.symm (lemma73 _ _ b)) ?_
  refine Derives.trans (lemma50 _ _ _) ?_
  refine Derives.trans (congrRight (congrRight (lemma73 _ _ _))) ?_
  refine Derives.trans (congrRight (congrLeft (Derives.symm (lemma22 _)))) ?_
  exact congrRight (Derives.symm (lemma41 _ _))

private theorem lemma75 (a b c : Term) :
    Derives (nand (nand a a) (nand (nand c (nand a b)) (nand c (nand a b)))) (nand (nand a a) c) :=
      by
  refine Derives.trans (Derives.symm (lemma71 _ _ _)) ?_
  exact Derives.symm (lemma74 _ _ _)

private theorem lemma76 (a b c : Term) :
    Derives (nand (nand b (nand a c)) (nand a a)) (nand (nand a a) (nand (nand a a) b)) := by
  refine Derives.trans (congrLeft (Derives.symm (lemma22 _))) ?_
  refine Derives.trans (Derives.symm (lemma63 _ _)) ?_
  exact congrRight (lemma75 _ _ _)

private theorem lemma77 (a b c : Term) :
    Derives (nand (nand (nand a b) (nand a b)) (nand c a)) (nand (nand (nand a b) (nand a b)) (nand
      c c)) := by
  refine Derives.trans (Derives.symm (lemma75 _ c _)) ?_
  exact congrRight (Derives.congr (lemma45 _ _ _) (lemma45 _ _ _))

private theorem lemma78 (a b c : Term) :
    Derives (nand (nand (nand b c) (nand b c)) a) (nand c (nand (nand b a) (nand b a))) := by
  refine Derives.trans (congrRight (Derives.symm (lemma45 b _ c))) ?_
  refine Derives.trans (Derives.symm (lemma70 _ _ _)) ?_
  refine Derives.trans (congrLeft (Derives.symm (lemma22 _))) ?_
  refine Derives.trans (Derives.symm (lemma63 _ _)) ?_
  refine Derives.trans (Derives.symm (lemma76 _ _ (nand a b))) ?_
  refine Derives.trans (lemma70 _ _ _) ?_
  refine Derives.trans (congrRight (lemma73 _ _ _)) ?_
  refine Derives.trans (lemma63 _ _) ?_
  refine Derives.trans (congrRight (Derives.congr (lemma47 a _ _) (lemma47 a _ _))) ?_
  refine Derives.trans (lemma75 _ _ _) ?_
  exact lemma71 _ _ _

private theorem lemma79 (a b c : Term) :
    Derives (nand a (nand c (nand (nand a b) (nand a b)))) (nand (nand b c) a) := by
  refine Derives.trans (congrRight (congrRight (Derives.congr (nand_comm _ _) (nand_comm _ _)))) ?_
  refine Derives.trans (congrRight (Derives.symm (lemma78 _ _ _))) ?_
  refine Derives.trans (Derives.symm (lemma62 _ _)) ?_
  exact congrLeft (lemma22 _)

private theorem lemma80 (a b c : Term) :
    Derives (nand a (nand (nand b a) c)) (nand (nand (nand b b) c) a) := by
  refine Derives.trans (Derives.symm (lemma70 _ _ _)) ?_
  refine Derives.trans (Derives.symm (lemma79 _ _ _)) ?_
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  refine Derives.trans (congrRight (lemma77 _ _ _)) ?_
  refine Derives.trans (congrRight (lemma78 _ _ _)) ?_
  exact lemma79 _ _ _

private theorem lemma81 (a b c : Term) :
    Derives (nand (nand (nand c a) (nand a b)) (nand (nand c a) (nand a b))) (nand (nand (nand b b)
      (nand c a)) a) := by
  refine Derives.trans (lemma40 _ (nand a a)) ?_
  refine Derives.trans (congrRight (lemma75 _ _ _)) ?_
  refine Derives.trans (congrLeft (lemma22 _)) ?_
  refine Derives.trans (lemma70 _ _ _) ?_
  refine Derives.trans (congrLeft (Derives.symm (lemma40 _ _))) ?_
  refine Derives.trans (Derives.symm (lemma70 _ _ _)) ?_
  refine Derives.trans (Derives.symm (lemma79 _ _ _)) ?_
  refine Derives.trans (congrRight (lemma70 _ _ _)) ?_
  refine Derives.trans (congrRight (lemma77 _ _ _)) ?_
  refine Derives.trans (congrRight (lemma78 _ _ _)) ?_
  exact lemma79 _ _ _

private theorem sheffer3 (a b c : Term) :
    Derives (nand (nand (nand b b) a) (nand (nand c c) a)) (nand (nand a (nand b c)) (nand a (nand b
      c))) := by
  refine Derives.trans (congrRight (nand_comm _ _)) ?_
  refine Derives.trans (nand_comm _ _) ?_
  refine Derives.trans (congrLeft (congrLeft (Derives.symm (lemma22 _)))) ?_
  refine Derives.trans (Derives.symm (lemma80 _ _ _)) ?_
  refine Derives.trans (Derives.symm (lemma70 _ _ _)) ?_
  refine Derives.trans (Derives.symm (lemma81 _ _ _)) ?_
  refine Derives.trans (Derives.congr (congrLeft (Derives.symm (lemma40 _ _))) (congrLeft
    (Derives.symm (lemma40 _ _)))) ?_
  refine Derives.trans (Derives.congr (lemma80 _ _ _) (lemma80 _ _ _)) ?_
  refine Derives.trans (Derives.congr (congrLeft (nand_comm _ _)) (congrLeft (nand_comm _ _))) ?_
  refine Derives.trans (Derives.congr (congrLeft (lemma40 _ (nand b b))) (congrLeft (lemma40 _ (nand
    b b)))) ?_
  refine Derives.trans (Derives.congr (congrLeft (congrRight (Derives.symm (lemma60 _ _ _))))
    (congrLeft (congrRight (Derives.symm (lemma60 _ _ _))))) ?_
  refine Derives.trans (Derives.congr (congrLeft (nand_comm _ _)) (congrLeft (nand_comm _ _))) ?_
  refine Derives.trans (Derives.congr (congrLeft (Derives.symm (lemma78 _ _ _))) (congrLeft
    (Derives.symm (lemma78 _ _ _)))) ?_
  refine Derives.trans (Derives.congr (congrLeft (congrRight (Derives.congr (congrRight (lemma40 _
    c)) (congrRight (lemma40 _ c))))) (congrLeft (congrRight (Derives.congr (congrRight (lemma40 _
    c)) (congrRight (lemma40 _ c)))))) ?_
  refine Derives.trans (Derives.congr (congrLeft (congrRight (Derives.congr (lemma65 _ _ _) (lemma65
    _ _ _)))) (congrLeft (congrRight (Derives.congr (lemma65 _ _ _) (lemma65 _ _ _))))) ?_
  refine Derives.trans (Derives.congr (congrLeft (lemma75 _ _ _)) (congrLeft (lemma75 _ _ _))) ?_
  refine Derives.trans (Derives.congr (congrLeft (lemma78 _ _ _)) (congrLeft (lemma78 _ _ _))) ?_
  refine Derives.trans (Derives.congr (congrLeft (lemma31 _ _)) (congrLeft (lemma31 _ _))) ?_
  exact Derives.congr (lemma70 _ _ _) (lemma70 _ _ _)

theorem OMA.solution : type_of% @OMA.S_mo_188717.main := by
  exact ⟨sheffer1 (var 0), sheffer2 (var 0) (var 1),
    Derives.symm (sheffer3 (var 0) (var 1) (var 2))⟩
