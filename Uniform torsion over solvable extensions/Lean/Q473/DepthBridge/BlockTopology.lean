import Q473.DepthBridge.GLFaithful
import Q473.Limit.StableImage
import Q473.Limit.PadicBlocks

/-! The orbit maps and closed lattice thickenings used for finite powers. -/

namespace Q473.DepthBridge

open Q473.Limit

/-- Each coordinate of the orbit of a block vector is a coordinate of a
single-vector orbit under the original integral matrix group. -/
theorem block_continuous (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N] [DecidableEq N]
    (r : ℕ) :
    letI := padicBlockAction p N (Matrix.GeneralLinearGroup N ℤ_[p]) r
    ∀ x : ↥(padicLattice p (Fin r × N)),
      Continuous (fun g : Matrix.GeneralLinearGroup N ℤ_[p] => g • x) :=
  fun x => by
    apply continuous_induced_rng.2
    apply continuous_pi
    intro j
    have hc : Continuous (fun g : Matrix.GeneralLinearGroup N ℤ_[p] =>
        g • padicBlock p N x j.1) := continuous_id.smul continuous_const
    exact (continuous_apply j.2).comp (continuous_subtype_val.comp hc)

/-- Each thickening is closed in the standard integral lattice. -/
theorem thickening_closed (p : ℕ) [Fact p.Prime] (N : Type) [Fintype N] (r : ℕ)
    (W : Submodule ℚ_[p] (Fin r × N → ℚ_[p])) (k : ℕ) :
    IsClosed (thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) k) := by
  obtain ⟨hc, _, hw, _⟩ := padicLattice_conditions p (Fin r × N) W
  exact isClosed_subtype_thickening (padicLattice p (Fin r × N)) W (p : ℚ_[p]) hc hw k

end Q473.DepthBridge
