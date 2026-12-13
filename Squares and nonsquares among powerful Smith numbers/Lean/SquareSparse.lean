import SquareJoin
import SquareLow
import SquareCS
import SquarePair

namespace Smith

/-- Almost every square in this dilated family has a large decimal digit sum. -/
theorem S_sparse (c : ℕ) (hc : 0 < c) :
    Filter.Tendsto (fun k : ℕ =>
      (((Finset.range (10^(10000*k))).filter
        (fun m => S (c * (101^k * m)^2) < 90008*k)).card : ℝ) / ((10:ℝ)^(10000*k)))
      Filter.atTop (nhds 0) :=
  square_join low_count pair_count collision_count c hc

end Smith

