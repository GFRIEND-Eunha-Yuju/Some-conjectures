import Q476.AlgoChecks
import Q476.AlgoPathBaseChange
import Q476.AlgoVectorBaseChange

/-! Geometric completeness for the two universal vector tests.
Use the actual path assignment in the extension, including its middle tuple. -/

namespace Q476.Algo.VectorCert

variable {K L : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K]
  [Field L] [DecidableEq L] [Algebra K L] [IsAlgClosed L] {d : ℕ}

theorem tripleTest_complete (charts : List (Fin d → PolyExpr (Fin d) K))
    (S E : DNF (Fin d) K) (k b m : ℕ) (ps : List (Form K 2 d))
    (h : ∀ p q r : NormalPoint L d,
      DNF.Holds (DNF.baseChange (algebraMap K L) S) p.val →
      partialIterate (projectiveStep (charts.map (mapChart (algebraMap K L)))) k p = some q →
      partialIterate (projectiveStep (charts.map (mapChart (algebraMap K L)))) k q = some r →
      ¬ DNF.Holds (DNF.baseChange (algebraMap K L) E) p.val →
      ∃ v ∈ ps, Works (mapChart (algebraMap K L) v) ![p.val, r.val] q.val m (4*b+2)) :
    tripleTest charts S E k b m ps = true := by
  rw [tripleTest, verifyImplication_geometric_iff (L := L)]
  intro z source
  rw [startsIn, DNF.baseChange_inter, baseChange_pathFormula, DNF.baseChange_rename,
    DNF.baseChange_inter, DNF.baseChange_compl, DNF.holds_inter, DNF.holds_rename,
    DNF.holds_inter, DNF.holds_compl] at source
  obtain ⟨path, onS, outside⟩ := source
  obtain ⟨p, q, r, hp, hq, hr, one, two⟩ :=
    pathFormula_midpoint_points (charts.map (mapChart (algebraMap K L))) k z path
  rw [hp] at onS outside
  obtain ⟨v, hv, works⟩ := h p q r onS one two outside
  have inputs : (fun i : Fin 2 => fun j : Fin d =>
      z (![fun a : Fin d => ((0 : Fin (k+k+1)), a), fun a => (Fin.last (k+k), a)] i j)) =
      ![p.val, r.val] := by
    funext i
    fin_cases i
    · exact hp
    · exact hr
  rw [baseChange_formula, formula_iff, inputs, hq]
  exact ⟨mapChart (algebraMap K L) v, List.mem_map.mpr ⟨v, hv, rfl⟩, works⟩

theorem pairTest_complete (charts : List (Fin d → PolyExpr (Fin d) K))
    (S E : DNF (Fin d) K) (length m : ℕ) (ps : List (Form K 1 d))
    (h : ∀ p q : NormalPoint L d,
      DNF.Holds (DNF.baseChange (algebraMap K L) S) p.val →
      partialIterate (projectiveStep (charts.map (mapChart (algebraMap K L)))) length p = some q →
      DNF.Holds (DNF.baseChange (algebraMap K L) E) q.val →
      ∃ v ∈ ps, Works (mapChart (algebraMap K L) v) ![p.val] q.val m 1) :
    pairTest charts S E length m ps = true := by
  rw [pairTest, verifyImplication_geometric_iff (L := L)]
  intro z source
  rw [DNF.baseChange_inter, startsIn, DNF.baseChange_inter, baseChange_pathFormula,
    DNF.baseChange_rename, DNF.baseChange_rename, DNF.holds_inter, DNF.holds_inter,
    DNF.holds_rename, DNF.holds_rename] at source
  obtain ⟨⟨path, onS⟩, inside⟩ := source
  obtain ⟨p, q, hp, hq, run⟩ :=
    pathFormula_points (charts.map (mapChart (algebraMap K L))) length z path
  rw [hp] at onS
  rw [hq] at inside
  obtain ⟨v, hv, works⟩ := h p q onS run inside
  have inputs : (fun i : Fin 1 => fun j : Fin d =>
      z (![fun a : Fin d => ((0 : Fin (length+1)), a)] i j)) = ![p.val] := by
    funext i
    fin_cases i
    exact hp
  rw [baseChange_formula, formula_iff, inputs, hq]
  exact ⟨mapChart (algebraMap K L) v, List.mem_map.mpr ⟨v, hv, rfl⟩, works⟩

end Q476.Algo.VectorCert
