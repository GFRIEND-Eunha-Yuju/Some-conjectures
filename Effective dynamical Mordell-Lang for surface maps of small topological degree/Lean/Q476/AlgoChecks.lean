import Q476.AlgoImplication
import Q476.AlgoVectorFormula
import Q476.AlgoMidpoint
import Q476.AlgoPeriodic

/-! Verify a proposed triple or endpoint witness family by ruling out a
geometric counterexample. All source polynomials lie in the base field. -/

namespace Q476.Algo

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {d : ℕ}

def exceptionFormula (target : List (PolyExpr (Fin d) K))
    (projected : List (List (PolyExpr (Fin d) K))) : DNF (Fin d) K :=
  (target :: projected).map fun equations => ⟨equations, []⟩

theorem exceptionFormula_iff (target : List (PolyExpr (Fin d) K))
    (projected : List (List (PolyExpr (Fin d) K))) (p : NormalPoint K d) :
    DNF.Holds (exceptionFormula target projected) p.val ↔
      exceptionHit Subtype.val target projected p = true := by
  simp [exceptionFormula, DNF.Holds, Clause.Holds, exceptionHit, hit, unionHit]

namespace VectorCert

def tripleTest (charts : List (Fin d → PolyExpr (Fin d) K)) (S E : DNF (Fin d) K)
    (k b m : ℕ) (ps : List (Form K 2 d)) : Bool :=
  verifyImplication (startsIn charts (k+k) (DNF.inter S (DNF.compl E)))
    (formula ![fun i => (0, i), fun i => (Fin.last (k+k), i)]
      (fun i => (⟨k, by omega⟩, i)) ps m (4*b+2))

theorem tripleTest_sound (charts : List (Fin d → PolyExpr (Fin d) K))
    (S E : DNF (Fin d) K) (k b m : ℕ) (ps : List (Form K 2 d))
    (ok : tripleTest charts S E k b m ps = true)
    (p q r : NormalPoint K d) (onS : DNF.Holds S p.val)
    (one : partialIterate (projectiveStep charts) k p = some q)
    (two : partialIterate (projectiveStep charts) k q = some r)
    (outside : ¬ DNF.Holds E p.val) :
    ∃ v ∈ ps, Works v ![p.val, r.val] q.val m (4*b+2) := by
  obtain ⟨z, path, hp, hq, hr⟩ := pathFormula_midpoint charts k p q r one two
  have source : DNF.Holds (startsIn charts (k+k) (DNF.inter S (DNF.compl E))) z := by
    rw [startsIn, DNF.holds_inter, DNF.holds_rename, hp, DNF.holds_inter, DNF.holds_compl]
    exact ⟨path, onS, outside⟩
  unfold tripleTest at ok
  have valid := verifyImplication_sound _ _ ok z source
  rw [formula_iff] at valid
  have inputs : (fun i : Fin 2 => fun j : Fin d =>
      z (![fun a : Fin d => ((0 : Fin (k+k+1)), a), fun a => (Fin.last (k+k), a)] i j)) =
      ![p.val, r.val] := by
    funext i
    fin_cases i
    · exact hp
    · exact hr
  rw [inputs, hq] at valid
  exact valid

def pairTest (charts : List (Fin d → PolyExpr (Fin d) K)) (S E : DNF (Fin d) K)
    (length m : ℕ) (ps : List (Form K 1 d)) : Bool :=
  verifyImplication (DNF.inter (startsIn charts length S)
    (DNF.rename (fun i => (Fin.last length, i)) E))
    (formula ![fun i => (0, i)] (fun i => (Fin.last length, i)) ps m 1)

theorem pairTest_sound (charts : List (Fin d → PolyExpr (Fin d) K))
    (S E : DNF (Fin d) K) (length m : ℕ) (ps : List (Form K 1 d))
    (ok : pairTest charts S E length m ps = true)
    (p q : NormalPoint K d) (onS : DNF.Holds S p.val)
    (run : partialIterate (projectiveStep charts) length p = some q)
    (inside : DNF.Holds E q.val) :
    ∃ v ∈ ps, Works v ![p.val] q.val m 1 := by
  obtain ⟨z, path, hp, hq⟩ := (pathFormula_iff charts length p q).mpr run
  have source : DNF.Holds (DNF.inter (startsIn charts length S)
      (DNF.rename (fun i => (Fin.last length, i)) E)) z := by
    rw [DNF.holds_inter, startsIn, DNF.holds_inter, DNF.holds_rename,
      DNF.holds_rename, hp, hq]
    exact ⟨⟨path, onS⟩, inside⟩
  unfold pairTest at ok
  have valid := verifyImplication_sound _ _ ok z source
  rw [formula_iff] at valid
  have inputs : (fun i : Fin 1 => fun j : Fin d =>
      z (![fun a : Fin d => ((0 : Fin (length+1)), a)] i j)) = ![p.val] := by
    funext i
    fin_cases i
    exact hp
  rw [inputs, hq] at valid
  exact valid

end VectorCert
end Q476.Algo
