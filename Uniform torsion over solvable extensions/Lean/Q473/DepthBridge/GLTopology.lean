import Mathlib

/-! Compactness and the topological group structure on integral matrices. -/

namespace Q473.DepthBridge

/-- The matrix ring is compact by the product topology. Its units inherit
compactness from the closed embedding recording a matrix and its inverse. -/
theorem gl_compact (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N] [DecidableEq N] :
    CompactSpace (Matrix.GeneralLinearGroup N ℤ_[p]) := by
  letI : CompactSpace (Matrix N N ℤ_[p]) :=
    inferInstanceAs (CompactSpace (N → N → ℤ_[p]))
  infer_instance

/-- The topology on the units of the matrix ring makes GL a topological group. -/
theorem gl_topologicalGroup (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N] [DecidableEq N] :
    IsTopologicalGroup (Matrix.GeneralLinearGroup N ℤ_[p]) :=
  inferInstance

end Q473.DepthBridge
