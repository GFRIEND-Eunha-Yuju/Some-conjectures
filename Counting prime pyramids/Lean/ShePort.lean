import SheTransfer
import CyclesCut
namespace Q404
open Filter
def PortCut : Prop :=
    ∃ N0 : ℕ, 256 ≤ N0 ∧ ∀ n : ℕ, N0 ≤ n → ∀ W : Finset (Fin n),
       (n : ℝ) / (5 * Real.log n) * min (W.card:ℝ) ((n:ℝ) - W.card) ≤ ((cutEdges n W).card:ℝ)
theorem she_suffix_of_port (h : PortCut) : ∀ᶠ n in atTop, SuffixBound n :=
  suffix_of_cut (fun n W => (cutEdges n W).card) h suffix_cut
end Q404
