import Q476.AlgoExecutable
import Q476.AlgoNormalHeight
import Q476.AlgoPlaces

/-! Number field coordinates, integer ideal norms and certified approximations
at the embeddings are the computational inputs to the height tests. -/

namespace Q476.Algo

open NumberField

structure ProjectiveInput (K : Type*) [Field K] [NumberField K] (d : ℕ) where
  P : NormalPoint K d
  charts : List (Fin d → PolyExpr (Fin d) K)
  homogeneous : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n
  target : List (PolyExpr (Fin d) K)
  projected : List (List (PolyExpr (Fin d) K))
  rank : ℕ
  rank_eq : rank = Module.finrank ℚ K
  sizes : NormalPoint K d → Fin rank → Fin d → RatInterval
  norm : NormalPoint K d → ℕ
  correct : ∀ p : NormalPoint K d, ∃ (e : Fin rank ≃ (K →+* ℂ)) (y : Fin d → 𝓞 K) (c : K),
    y ≠ 0 ∧ c ≠ 0 ∧ (fun j => (y j : K)) = c • p.val ∧
    (∀ i j, (sizes p i j).Encloses ‖e i (y j : K)‖) ∧
    norm p = (Ideal.span (Set.range y)).absNorm
  b : ℕ
  degree : ℕ
  tripleCoeff : ℕ
  pairCoeff : ℕ
  hb : 1 ≤ b
  triplePos : 0 < tripleCoeff
  pairPos : 0 < pairCoeff

variable {K : Type*} [Field K] [NumberField K] {d : ℕ}

namespace ProjectiveInput

variable (a : ProjectiveInput K d)

def interval (p : NormalPoint K d) : RatInterval :=
  heightInterval (List.finRange d) (a.sizes p) (a.norm p : ℚ)⁻¹

theorem enclosure (p : NormalPoint K d) :
    (a.interval p).Encloses (Real.exp ((a.rank : ℝ) * normalHeight p)) := by
  obtain ⟨e, y, c, hy, hc, scale, sizes, norm⟩ := a.correct p
  have cert := heightInterval_integral_encloses p.val (normalPoint_ne_zero p)
    y hy c hc scale (List.finRange d) (by simp) e (a.sizes p) sizes (a.norm p) norm
  rw [a.rank_eq, normalHeight_eq]
  exact cert

theorem positive_rank : 0 < a.rank := by
  rw [a.rank_eq, ← NumberField.totalWeight_eq_finrank]
  exact NumberField.totalWeight_pos K

variable [DecidableEq K]

def atlas : AtlasInput (NormalPoint K d) (Fin d) K d where
  coords := Subtype.val
  decode := decode
  charts := a.charts
  P := a.P
  target := a.target
  projected := a.projected
  b := a.b
  length := a.degree + 1
  recurrenceBound := a.rank * a.tripleCoeff
  endpointBound := a.rank * a.pairCoeff
  interval := a.interval
  encloses := by
    intro p
    refine ⟨_, ?_, a.enclosure p⟩
    rw [a.rank_eq, normalHeight_eq]
    exact one_le_exp_scaled_normalizedHeight p.val

end ProjectiveInput
end Q476.Algo
