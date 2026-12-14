import Mathlib
import Q476.GeomBridge
import Q476.GrowthMain

/-! The geometric and orbit parts of the growth branch, for any returning
graph and triple graph satisfying the height estimates of Sections 2–4. -/

namespace Q476.GeomGrowth

open GeomBridge

/-- A finite, checkable growth window for one residue subsequence, followed
by permanent avoidance of the original target. -/
theorem growth_search_of_graphs
    {X : Type*} {x : ℕ → X} {height : X → ℝ}
    {target legal : Set X} {triples zeros : Set (X × X × X)} {pairs : Set (X × X)}
    {b D L d N₀ : ℕ} {M C T K : ℝ} {hit : Fin d → ℕ → Prop}
    (hb : 1 ≤ b) (hL : 0 < L) (hD : D + 1 < 2 ^ L)
    (hT : 0 ≤ T) (hM : M ≤ T) (hC : C ≤ T)
    (tripleMem : ∀ i : ℕ, (x i, x (i+1), x (i+2)) ∈ triples)
    (tripleCert : ∀ p q r : X, (p, q, r) ∈ triples → (p, q, r) ∉ zeros →
      (4 * (b : ℝ) + 2) * height q ≤ (b : ℝ) * height p + height r + M)
    (regular : ∀ i : ℕ, x i ∈ legal)
    (pairMem : ∀ i : ℕ, x (i+L) ∈ exceptional target zeros → (x i, x (i+L)) ∈ pairs)
    (pairCert : ∀ p q : X, (p, q) ∈ pairs → p ∈ legal → q ∈ exceptional target zeros →
      height q ≤ ((b ^ L * D + 1 : ℕ) : ℝ) * height p + C)
    (cover : ∀ i : ℕ, x i ∈ exceptional target zeros → ∃ c : Fin d, hit c i)
    (returns : ∀ c : Fin d, ∀ j : ℕ, 0 < j → {i : ℕ | hit c i ∧ hit c (i+j)}.Finite)
    (hinj : Function.Injective x)
    (northcott : ∀ t : ℝ, {p : X | height p ≤ t}.Finite)
    (hK : 1 ≤ K) (bound : ∀ i : ℕ, N₀ ≤ i → height (x (i+1)) ≤ K * height (x i)) :
    ∃ s : ℕ, Growth.Window (height ∘ x) (fun i => x i ∈ exceptional target zeros)
      b T L s ∧ ∀ n : ℕ, s ≤ n → x n ∉ target := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  obtain ⟨s, cert, avoid⟩ := Growth.growth_search
    (x := x) (height := height) (E := fun i => x i ∈ exceptional target zeros)
    hb' hT hM hC hL (Growth.growth_gap_cast (Growth.growth_gap_of_degree hb hD))
    (orbit_recurrence (target := target) tripleMem tripleCert)
    (orbit_endpoint regular pairMem pairCert)
    cover returns hinj northcott hK bound
  exact ⟨s, cert, fun n hn hmem => avoid n hn (target_subset target zeros hmem)⟩

end Q476.GeomGrowth
