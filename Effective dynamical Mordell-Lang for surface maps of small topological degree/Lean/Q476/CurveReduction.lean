import Q476.CurveLift
import Q476.AlgoOutput

/-! A checked periodic curve supplies its normalization, projections,
a test for the whole curve, and a solver for each proper pullback.
The solver is called only when that pullback is finite. -/

namespace Q476.CurveReduction

open Q476.Algo

universe u₁ u₂

variable {X : Type u₁}

structure Data (x : ℕ → X) (hit : X → Bool) (i j : ℕ) where
  Y : Type u₂
  g : X → Option X
  u : Y → Y
  π : ℕ → Y → X
  Q : Y
  projection : CurveLift.ProjectionData g u π j
  orbit : ∀ n, g (x n) = some (x (n + 1))
  start : π 0 Q = x i
  whole : ℕ → Bool
  allHit : ∀ r < j, whole r = true → ∀ z, hit (π r z) = true
  proper : ∀ r < j, whole r ≠ true → Set.Finite {z | hit (π r z) = true}
  solveFinite : ∀ r < j, Set.Finite {z | hit (π r z) = true} →
    {a : List (ℕ × ℕ) // ∀ m, Covers a m ↔ hit (π r (u^[m] Q)) = true}

def Data.answer {x : ℕ → X} {hit : X → Bool} {i j : ℕ}
    (data : Data x hit i j) (r : ℕ) (hr : r < j) :
    {a : List (ℕ × ℕ) // ∀ m, Covers a m ↔ hit (x (i + r + j * m)) = true} := by
  have project : ∀ m, x (i + r + j * m) = data.π r (data.u^[m] data.Q) := by
    intro m
    rw [Nat.add_right_comm i r (j * m)]
    exact data.projection.project data.orbit data.start m hr.le
  if h : data.whole r = true then
    refine ⟨allTimes, ?_⟩
    intro m
    rw [project]
    exact iff_of_true (covers_allTimes m) (data.allHit r hr h _)
  else
    let finite := data.solveFinite r hr (data.proper r hr h)
    refine ⟨finite.val, ?_⟩
    intro m
    rw [project]
    exact finite.property m

def solver (x : ℕ → X) (hit : X → Bool) (curveCheck : ℕ → ℕ → Bool)
    (data : ∀ i j, 0 < j → curveCheck i j = true → Data x hit i j) :
    ∀ i j, 0 < j → curveCheck i j = true → ∀ r : ℕ, r < j → List (ℕ × ℕ) :=
  fun i j hj hc r hr => ((data i j hj hc).answer r hr).val

theorem curveSafe (x : ℕ → X) (hit : X → Bool) (curveCheck : ℕ → ℕ → Bool)
    (data : ∀ i j, 0 < j → curveCheck i j = true → Data x hit i j)
    (i j : ℕ) (hj : 0 < j) (hc : curveCheck i j = true)
    (r : ℕ) (hr : r < j) (m : ℕ) :
    Covers (solver x hit curveCheck data i j hj hc r hr) m ↔
      hit (x (i + r + j * m)) = true :=
  ((data i j hj hc).answer r hr).property m

end Q476.CurveReduction
