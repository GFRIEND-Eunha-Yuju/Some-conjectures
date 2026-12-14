import Q476.AlgoRationalStep
import Q476.AlgoLocalDivision

namespace Q476.Algo.LocalCharts
open MvPolynomial

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

/-- Graph of the rational map on its maximal domain, evaluated by a tuple
in the coordinate ring proportional to the original generic tuple. -/
def GraphAt (p q : NormalPoint K d) : Prop :=
  ∃ v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* K,
    (∀ A, v (coordinateMap E A) = eval p.val A) ∧
      Represents (classes (coordinateMap E) F) v q

def Trajectory (P : NormalPoint K d) (x : ℕ → NormalPoint K d) : Prop :=
  x 0 = P ∧ ∀ i, GraphAt E F (x i) (x (i+1))

theorem trajectory_value (h : InputValid E F) (P : NormalPoint K d)
    (x : ℕ → NormalPoint K d) (hx : Trajectory E F P x) (m : ℕ) :
    partialIterate (rationalStep E F h) m P = some (x m) := by
  induction m with
  | zero => exact congrArg some hx.1.symm
  | succ m ih =>
    rw [partialIterate_add, ih, Option.bind_some, partialIterate_one]
    exact (rationalStep_iff E F h _ _).mpr (hx.2 m)

theorem trajectory_iff (h : InputValid E F) (P : NormalPoint K d) :
    (∃ x, Trajectory E F P x) ↔ OrbitDefined (rationalStep E F h) P := by
  constructor
  · rintro ⟨x, hx⟩ m
    rw [trajectory_value E F h P x hx m]
    rfl
  · intro legal
    exact ⟨orbitPoint _ P legal, rfl, fun i =>
      (rationalStep_iff E F h _ _).mp (orbitPoint_next _ P legal i)⟩

theorem hits_iff (h : InputValid E F) (P : NormalPoint K d)
    (x : ℕ → NormalPoint K d) (hx : Trajectory E F P x)
    (target : List (PolyExpr (Fin d) K)) (m : ℕ) :
    (∃ Q, partialIterate (rationalStep E F h) m P = some Q ∧
        ∀ q ∈ target.map PolyExpr.toMv, eval Q.val q = 0) ↔
    ∀ q ∈ target, eval (x m).val q.toMv = 0 := by
  rw [trajectory_value E F h P x hx m]
  simp

end Q476.Algo.LocalCharts

