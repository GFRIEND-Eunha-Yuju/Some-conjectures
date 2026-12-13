import FlowNeighborCount
import DegreeInterval

open Real Filter

namespace Q404

theorem flowNeighbors : ∀ᶠ N : ℕ in atTop, ∀ h v : ℕ,
    N/(2*log N^4) ≤ (h:ℝ) → h ≤ N → 2*h ≤ v → v < N →
    ∀ b : ℕ, b < 2 → v % 2 + b = 1 →
    (h:ℝ)/log N ≤ ((Finset.univ.filter (fun i : Fin h => Nat.Prime (v+2*i.val+b+2))).card : ℝ) := by
  filter_upwards [Guy.prime_interval] with N hN
  intro h v hlo hhi hv hvN b hb hpar
  have hd := hN (v+1) h (by omega) hhi hlo
  rw [← flowNeighborCount hv hb hpar, Nat.add_sub_cancel] at hd
  exact hd

end Q404
