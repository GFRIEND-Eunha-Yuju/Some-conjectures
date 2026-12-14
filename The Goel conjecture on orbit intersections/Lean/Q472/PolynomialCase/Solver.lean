import Q472.PolynomialCase.Reduction
import Q472.Univariate.MatrixDecision

/-!
Decision for two rational polynomial orbits in coefficient-vector form.
The algorithm takes the two coefficient arrays. For positive degrees the
independence proofs justify the terminating rational reader searches.
Degree zero includes the zero vector and uses index zero throughout.
-/

namespace Q472.PolynomialCase.Solver

open Q472.Univariate.MatrixDecision

variable {r D E : ℕ}

def reader (c : Fin (D + 1) → Fin r → ℚ)
    (hc : 1 ≤ D → LinearIndependent ℚ c) : Fin r → ℚ :=
  if h : 1 ≤ D then weights c h (hc h) else fun _ => 0

def read (w x : Fin r → ℚ) : ℚ := ∑ j, w j * x j

theorem representative (c : Fin (D + 1) → Fin r → ℚ)
    (hc : 1 ≤ D → LinearIndependent ℚ c) (n : ℕ) :
    ∃ i : ℕ, left c i = left c n ∧ read (reader c hc) (left c i) = (i : ℚ) := by
  by_cases h : 1 ≤ D
  · refine ⟨n, rfl, ?_⟩
    rw [reader, dif_pos h]
    have hr := read_correct c h (hc h) (n : ℚ)
    rw [← left_eq] at hr
    exact hr
  · have hD : D = 0 := by omega
    subst D
    refine ⟨0, ?_, ?_⟩
    · funext j
      simp [left]
    · simp [reader, read]

variable (c : Fin (D + 1) → Fin r → ℚ) (d : Fin (E + 1) → Fin r → ℚ)
    (hc : 1 ≤ D → LinearIndependent ℚ c) (hd : 1 ≤ E → LinearIndependent ℚ d)

/-- Both orbits use nonnegative integer parameters. No cutoffs, periods
or choices of nonvanishing coordinates are required as additional input. -/
def run : Bool :=
  Reduction.run (left c) (left d) (fun t => read (reader d hd) (left c t))
    (fun t => read (reader c hc) (left d t)) D E

theorem run_iff :
    run c d hc hd = true ↔ ∃ n m : ℕ, left c n = left d m := by
  have hcdeg : ∀ i, Composition.HasDegree (fun t => left c t i) D :=
    Composition.vector_degree c
  have hddeg : ∀ i, Composition.HasDegree (fun t => left d t i) E :=
    Composition.vector_degree d
  refine Reduction.run_iff (left c) (left d) (fun t => read (reader d hd) (left c t))
    (fun t => read (reader c hc) (left d t)) D E hcdeg hddeg
    (Composition.readout hcdeg (reader d hd)) (Composition.readout hddeg (reader c hc)) ?_
  intro n m he
  obtain ⟨i, hi, hri⟩ := representative c hc n
  obtain ⟨j, hj, hrj⟩ := representative d hd m
  have hij : left c i = left d j := hi.trans (he.trans hj.symm)
  exact ⟨i, j, hij, (congrArg (read (reader d hd)) hij).trans hrj,
    (congrArg (read (reader c hc)) hij.symm).trans hri⟩

theorem orbit_iff (x y : ℕ → Fin r → ℚ)
    (hx : ∀ n : ℕ, x n = left c n) (hy : ∀ m : ℕ, y m = left d m) :
    run c d hc hd = true ↔ ∃ n m : ℕ, x n = y m := by
  simp only [run_iff, hx, hy]

end Q472.PolynomialCase.Solver
