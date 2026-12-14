import Q476.AlgoBounds
import Q476.AlgoInput
import Q476.AlgoCode

/-! Assembly from a finite atlas, equations, and rational height enclosures. -/

namespace Q476.Algo

variable {X σ R : Type*} [CommSemiring R] [DecidableEq R] {d : ℕ}

/-- Data evaluated by the program, with a proof that each height enclosure
converges to a positive value at least one. -/
structure AtlasInput (X σ R : Type*) [CommSemiring R] (d : ℕ) where
  coords : X → σ → R
  decode : {v : Fin d → R // v ≠ 0} → X
  charts : List (Fin d → PolyExpr σ R)
  P : X
  target : List (PolyExpr σ R)
  projected : List (List (PolyExpr σ R))
  b : ℕ
  length : ℕ
  recurrenceBound : ℕ
  endpointBound : ℕ
  interval : X → RatInterval
  encloses : ∀ p, ∃ H : ℝ, 1 ≤ H ∧ (interval p).Encloses H

namespace AtlasInput

variable (a : AtlasInput X σ R d)

theorem halting (p : X) : ∃ n, (a.interval p).upper n ≤ 2 * (a.interval p).lower n := by
  obtain ⟨H, large, enclosed⟩ := a.encloses p
  exact enclosed.halting large

def numerical : NumericalTests X where
  b := a.b
  length := a.length
  recurrenceBound := a.recurrenceBound
  endpointBound := a.endpointBound
  exceptional := exceptionHit a.coords a.target a.projected
  code := fun p => heightCode (a.interval p) (a.halting p)

def orbit (legal : OrbitDefined (atlasStep a.coords a.decode a.charts) a.P) : ℕ → X :=
  orbitPoint (atlasStep a.coords a.decode a.charts) a.P legal

/-- No comparison or termination assumption on a growth test occurs here. -/
def Estimates {x : ℕ → X} (returns : ReturnTests x (hit a.coords a.target)) : Prop :=
  ∃ h : RealEstimates a.numerical returns,
    ∀ p, (a.interval p).Encloses (Real.exp ((h.D : ℝ) * h.height p))

theorem valid {x : ℕ → X} (returns : ReturnTests x (hit a.coords a.target))
    (h : a.Estimates returns) :
    Nonempty (ResidueBounds x (hit a.coords a.target)
      (a.numerical.curveTests returns).tests) := by
  obtain ⟨bounds, correct⟩ := h
  have cert : RealBounds a.numerical returns := {
    toRealEstimates := bounds
    approximation := fun p => heightCode_spec (a.interval p) (a.halting p)
      bounds.D (bounds.height p) (bounds.nonneg p) (correct p)
    inside := fun i => target_le_exception a.coords a.target a.projected (x i)
  }
  exact cert.rounded

variable [DecidableEq X]

/-- The only comparisons in the growth window use natural numbers. -/
def solve (legal : OrbitDefined (atlasStep a.coords a.decode a.charts) a.P)
    (k : ℕ)
    (returns : ∀ r : Fin k, ReturnTests (fun m => a.orbit legal (k*m+r.val))
      (hit a.coords a.target))
    (bounds : ∀ r, a.Estimates (returns r)) : List (ℕ × ℕ) :=
  solveSurface k (a.orbit legal) (hit a.coords a.target)
    (fun r => (a.numerical.curveTests (returns r)).tests)
    (fun r => (a.numerical.curveTests (returns r)).valid (a.valid (returns r) (bounds r)))

theorem solve_correct (legal : OrbitDefined (atlasStep a.coords a.decode a.charts) a.P)
    (k : ℕ)
    (returns : ∀ r : Fin k, ReturnTests (fun m => a.orbit legal (k*m+r.val))
      (hit a.coords a.target))
    (bounds : ∀ r, a.Estimates (returns r)) (hk : 0 < k) (n : ℕ) :
    Covers (a.solve legal k returns bounds) n ↔ hit a.coords a.target (a.orbit legal n) = true :=
  solveSurface_from_curves k (a.orbit legal) (hit a.coords a.target)
    (fun r => a.numerical.curveTests (returns r))
    (fun r => a.valid (returns r) (bounds r)) hk
    (orbitPoint_step (atlasStep a.coords a.decode a.charts) a.P legal) n

/-- The atlas may be undefined away from the legal orbit. The answer is
stated for the given partial map and the original polynomial equations. -/
theorem solve_correct_for_map (f : X → Option X) (legal : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit a.coords a.decode a.charts f a.P) (k : ℕ)
    (returns : ∀ r : Fin k, ReturnTests (fun m => a.orbit
      (atlasOrbit_defined a.coords a.decode a.charts f a.P legal atlas) (k*m+r.val))
      (hit a.coords a.target))
    (bounds : ∀ r, a.Estimates (returns r)) (hk : 0 < k)
    (equations : List (MvPolynomial σ R)) (eqs : a.target.map PolyExpr.toMv = equations)
    (n : ℕ) :
    Covers (a.solve (atlasOrbit_defined a.coords a.decode a.charts f a.P legal atlas)
      k returns bounds) n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧ ∀ p ∈ equations, MvPolynomial.eval (a.coords Q) p = 0 :=
  (a.solve_correct (atlasOrbit_defined a.coords a.decode a.charts f a.P legal atlas)
    k returns bounds hk n).trans
    (atlasOrbit_hit_iff a.coords a.decode a.charts f a.P legal atlas a.target equations eqs n)

end AtlasInput
end Q476.Algo
