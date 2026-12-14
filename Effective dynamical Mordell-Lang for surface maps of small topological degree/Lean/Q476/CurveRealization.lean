import Q476.CurveModels
import Q476.CurveNormalization

/-! Construct the curve input from normalized morphisms and height or
coordinate tests. No finite-target solver is supplied by the caller. -/

namespace Q476.CurveRealization

open AlgebraicGeometry CategoryTheory Q476.CurveModels

universe uX uY uC

variable {X : Type uX} {x : ℕ → X} {hit : X → Bool} {i j : ℕ}

structure Presentation (x : ℕ → X) (hit : X → Bool) (i j : ℕ) where
  Y : Type uY
  equality : DecidableEq Y
  g : X → Option X
  u : Y → Y
  π : ℕ → Y → X
  Q : Y
  projection : CurveLift.ProjectionData g u π j
  orbit : ∀ n, g (x n) = some (x (n + 1))
  start : π 0 Q = x i
  C : Scheme.{uC}
  S : Scheme.{uC}
  integral : AlgebraicGeometry.IsIntegral C
  noetherian : AlgebraicGeometry.IsNoetherian C
  dim : topologicalKrullDim C ≤ 1
  points : Y ↪ C
  maps : ℕ → (C ⟶ S)
  V : Set S
  closed : IsClosed V
  compatible : ∀ r < j, ∀ z, hit (π r z) = true ↔ maps r (points z) ∈ V
  genericTest : letI := integral; ∀ r, Decidable (maps r (genericPoint C) ∈ V)
  classify : ∀ r < j, Set.Finite {z | hit (π r z) = true} →
    Model u Q (fun z => hit (π r z))

def Presentation.toData (p : Presentation x hit i j) :
    CurveReduction.Data x hit i j := by
  letI := p.equality
  letI := p.integral
  letI := p.noetherian
  exact CurveNormalization.ofNormalization p.projection p.orbit p.start
    p.dim p.points p.maps p.V p.closed p.compatible p.genericTest
    (fun r hr finite => (p.classify r hr finite).solve)

def Presentation.answer (p : Presentation x hit i j) (r : ℕ) (hr : r < j) :
    {a : List (ℕ × ℕ) // ∀ m, Algo.Covers a m ↔ hit (x (i + r + j * m)) = true} :=
  p.toData.answer r hr

theorem curveSafe (curveCheck : ℕ → ℕ → Bool)
    (data : ∀ a b, 0 < b → curveCheck a b = true → Presentation x hit a b)
    (hj : 0 < j) (hc : curveCheck i j = true)
    (r : ℕ) (hr : r < j) (m : ℕ) :
    Algo.Covers (CurveReduction.solver x hit curveCheck
      (fun a b hb ha => (data a b hb ha).toData) i j hj hc r hr) m ↔
        hit (x (i + r + j * m)) = true :=
  ((data i j hj hc).toData.answer r hr).property m

end Q476.CurveRealization
