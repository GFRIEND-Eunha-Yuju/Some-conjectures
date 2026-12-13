import Aggregate
import Excess
import FactorTail

namespace Smith
open Filter

theorem F_sparse : Tendsto (fun k : ℕ => (((Finset.range (10^(10000*k))).filter
    (fun m => 45000*k+k < F m)).card : ℝ) / (10:ℝ)^(10000*k)) atTop (nhds 0) := by
  have hn : ∀ p, 0 ≤ excess p := fun p => le_max_left _ _
  apply F_sparse_aux excess _ hn (aggregate excess hn) excess_avg
  intro p
  exact sub_le_iff_le_add'.mp (le_max_right _ _)

end Smith

