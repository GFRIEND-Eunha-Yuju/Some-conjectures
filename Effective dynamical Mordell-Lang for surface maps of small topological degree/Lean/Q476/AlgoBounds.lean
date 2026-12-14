import Q476.AlgoRounded
import Q476.AlgoCurve
import Q476.GrowthTransport

/-! Replace the real comparison oracles by integer comparisons. -/

namespace Q476.Algo

open Q476.Growth

universe u v

variable {X : Type u}

/-- Numerical inputs. Only bounds on the errors are needed, not their exact values. -/
structure NumericalTests (X : Type*) where
  b : ℕ
  length : ℕ
  recurrenceBound : ℕ
  endpointBound : ℕ
  exceptional : X → Bool
  code : X → ℕ

/-- A return certificate must carry its normalization and finite-target solver. -/
structure ReturnTests (x : ℕ → X) (hit : X → Bool) where
  check : ℕ → ℕ → Bool
  data : ∀ i j, 0 < j → check i j = true → CurveReduction.Data.{u,v} x hit i j

variable {x : ℕ → X} {hit : X → Bool}

def NumericalTests.curveTests (t : NumericalTests X) (returns : ReturnTests x hit) :
    CurveTests x hit where
  length := t.length
  point := integerPoint x t.exceptional t.code (threshold t.b t.recurrenceBound t.endpointBound)
  edge := integerEdge x t.code t.b
  curveCheck := returns.check
  data := returns.data

/-- Original real-valued estimates, before rounding. -/
structure RealEstimates (t : NumericalTests X) (returns : ReturnTests x hit) where
  height : X → ℝ
  D : ℕ
  M : ℝ
  C : ℝ
  B : ℝ
  K : ℝ
  d : ℕ
  component : Fin d → ℕ → Prop
  positive : 0 < D
  nonneg : ∀ p, 0 ≤ height p
  hb : 1 ≤ t.b
  hM : (D : ℝ) * M ≤ t.recurrenceBound
  hC : (D : ℝ) * C ≤ t.endpointBound
  recurrence : ∀ i : ℕ, ¬ (t.exceptional (x i) = true) →
    (4*(t.b : ℝ)+2)*height (x (i+1)) - M ≤ height (x (i+2)) + t.b*height (x i)
  cover : ∀ i : ℕ, t.exceptional (x i) = true → ∃ c : Fin d, component c i
  detect : Function.Injective x → ∀ c : Fin d, ∀ j : ℕ, 0 < j →
    {i : ℕ | component c i ∧ component c (i+j)}.Infinite →
    ∃ i : ℕ, returns.check i j = true
  northcott : ∀ u : ℝ, {p : X | height p ≤ u}.Finite
  hK : 1 ≤ K
  bound : ∀ i : ℕ, height (x (i+1)) ≤ K*(height (x i)+1)
  hL : 0 < t.length
  hB : 0 ≤ B
  hgap : B+1 ≤ (2*(t.b : ℝ))^t.length
  endpoint : ∀ i : ℕ, t.exceptional (x (i+t.length)) = true →
    height (x (i+t.length)) ≤ B*height (x i)+C

structure RealBounds (t : NumericalTests X) (returns : ReturnTests x hit)
    extends RealEstimates t returns where
  approximation : ∀ p, (D : ℝ) * height p ≤ (t.code p : ℝ) * Real.log 2 ∧
    (t.code p : ℝ) * Real.log 2 ≤ (D : ℝ) * height p + 2
  inside : ∀ i, hit (x i) = true → t.exceptional (x i) = true

theorem RealBounds.rounded {t : NumericalTests X} {returns : ReturnTests x hit}
    (h : RealBounds t returns) :
    Nonempty (ResidueBounds x hit (t.curveTests returns).tests) := by
  have hb : (1 : ℝ) ≤ t.b := by exact_mod_cast h.hb
  have ht := threshold_spec t.b t.recurrenceBound t.endpointBound h.D h.M h.C h.hM h.hC
  let roundedHeight : X → ℝ := fun p => (t.code p : ℝ) * Real.log 2
  have approx : ∀ p, (h.D : ℝ) * h.height p ≤ roundedHeight p ∧
      roundedHeight p ≤ (h.D : ℝ) * h.height p + 2 := h.approximation
  refine ⟨{
    height := roundedHeight
    E := fun i => t.exceptional (x i) = true
    b := t.b
    T := (threshold t.b t.recurrenceBound t.endpointBound : ℝ) * Real.log 2
    M := (h.D : ℝ) * h.M + 2 * (4 * (t.b : ℝ) + 2)
    K := h.K * ((h.D : ℝ) + 1) + 2
    B := h.B
    C := (h.D : ℝ) * h.C + 2
    d := h.d
    component := h.component
    hb := hb
    hT := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    hM := ht.1
    recurrence := fun i hi => transport_recurrence approx hb (h.recurrence i hi)
    cover := h.cover
    detect := h.detect
    northcott := transport_northcott approx h.positive h.northcott
    hK := ?_
    bound := fun i => transport_upper approx h.hK (h.nonneg (x i)) (h.bound i)
    point_iff := integerPoint_iff x t.exceptional t.code
      (threshold t.b t.recurrenceBound t.endpointBound)
    edge_iff := integerEdge_iff x t.code t.b
    hC := ht.2
    hL := h.hL
    hgap := h.hgap
    endpoint := fun i hi => transport_endpoint approx h.hB (h.endpoint i hi)
    inside := h.inside
  }⟩
  have hK := zero_le_one.trans h.hK
  have hpos : 0 ≤ h.K * ((h.D : ℝ) + 1) := by positivity
  linarith only [hpos]

end Q476.Algo
