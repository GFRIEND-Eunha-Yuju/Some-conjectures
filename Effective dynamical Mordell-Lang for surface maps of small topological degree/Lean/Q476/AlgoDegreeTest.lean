import Q476.AlgoGeometric
import Q476.GeomKernelHilbert

namespace Q476.Algo

open Filter Topology

/-- The dynamical degree and the limit occur only in the termination proof. -/
structure DegreeInput where
  d : ℕ → ℕ
  δ : ℕ
  Hsq : ℕ
  J : ℕ
  hd : ∀ n, 1 ≤ d n
  hδ : 1 ≤ δ
  hlimit : ∃ dyn : ℝ, (δ : ℝ) < dyn ∧
    Tendsto (fun n : ℕ => (d n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 dyn)

namespace DegreeInput

variable (s : DegreeInput)

def passes (k : ℕ) : Prop :=
  s.J * ((4 * s.δ ^ k + 2 + 1) * (4 * s.δ ^ k + 2 + 1 + 2) * s.Hsq +
    4 * (4 * s.δ ^ k + 2 + 1) * s.d k) <
    (2 * s.δ ^ k + 1) * s.Hsq + 4 * s.d k + 2 * s.d (2 * k)

def step : {k : ℕ // 0 < k ∧ s.passes k} :=
  GeomKernelRatio.firstStep s.d s.δ s.Hsq s.J s.hd s.hδ s.hlimit

/-- The coefficient inequality for the graph of the selected iterate. -/
def kernelGap (b : ℕ) : Prop :=
  (s.J : ℝ) * ((b : ℝ) * ((4 * (b : ℝ) + 2 + 1) *
    ((s.Hsq : ℝ) + 2 * s.d s.step.val) +
    (4 * (b : ℝ) + 2 + 1) ^ 2 * s.Hsq / 2)) <
  (b : ℝ) * (((b : ℝ) + 1 / 2) * s.Hsq + 2 * (s.d s.step.val : ℝ) +
    s.d (2 * s.step.val))

theorem kernel_gap (b : ℕ) (associated : b = s.δ ^ s.step.val) : s.kernelGap b := by
  rw [associated]
  exact GeomKernelRatio.real_test_of_nat (s.δ ^ s.step.val) s.Hsq s.J (s.d s.step.val)
    (s.d (2 * s.step.val)) (one_le_pow₀ s.hδ) s.step.property.2

/-- The integer test also gives the eventual dimension inequality for
the two Hilbert functions of the selected triple graph. -/
theorem kernel_dimension (b : ℕ) (associated : b = s.δ ^ s.step.val)
    (V W : ℕ → ℕ) (vLinear vConstant wLinear wConstant : ℝ)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (V m : ℝ) = GeomKernelHilbert.graphQuadratic b s.Hsq
        (s.d s.step.val) (s.d (2 * s.step.val)) 1 * (m : ℝ) ^ 2 +
        vLinear * m + vConstant ∧
      (W m : ℝ) = GeomKernelHilbert.graphQuadratic b s.Hsq
        (s.d s.step.val) (s.d (2 * s.step.val)) (1 + (4 * (b : ℝ) + 2 + 1)) *
        (m : ℝ) ^ 2 + wLinear * m + wConstant) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → s.J * (W m - V m) < V m := by
  subst b
  exact GeomKernelHilbert.kernel_gap_of_integer_test V W (s.δ ^ s.step.val)
    s.Hsq s.J (s.d s.step.val) (s.d (2 * s.step.val)) (one_le_pow₀ s.hδ)
    s.step.property.2 vLinear vConstant wLinear wConstant hilbert

end DegreeInput

namespace ProjectiveInput

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {d c : ℕ}
  {Y : Type*} [TopologicalSpace Y]

/-- The searched step controls both the graph data and the residue classes.
The statement records hits of the original map and target equations. -/
theorem solve_selected_correct (a : ProjectiveInput K d)
    (s : DegreeInput) (associated : a.b = s.δ ^ s.step.val)
    (f : NormalPoint K d → Option (NormalPoint K d)) (legal : OrbitDefined f a.P)
    (atlas : AtlasOnOrbit a.atlas.coords a.atlas.decode a.atlas.charts f a.P)
    (t : BranchTests (NormalPoint K d) c) (geo : BranchGeometry t Y)
    (geometry : s.kernelGap a.b → a.Graphs s.step.val t geo)
    (returns : ∀ r : Fin s.step.val, ReturnTests (a.suborbit
      (atlasOrbit_defined a.atlas.coords a.atlas.decode a.atlas.charts f a.P legal atlas)
      s.step.val r.val) (hit a.atlas.coords a.atlas.target))
    (check : ∀ r, (returns r).check = t.hitPeriodic (a.suborbit
      (atlasOrbit_defined a.atlas.coords a.atlas.decode a.atlas.charts f a.P legal atlas)
      s.step.val r.val))
    (equations : List (MvPolynomial (Fin d) K)) (eqs : a.target.map PolyExpr.toMv = equations)
    (n : ℕ) :
    Covers (a.atlas.solve
      (atlasOrbit_defined a.atlas.coords a.atlas.decode a.atlas.charts f a.P legal atlas)
      s.step.val returns (fun r => a.estimates
        (atlasOrbit_defined a.atlas.coords a.atlas.decode a.atlas.charts f a.P legal atlas)
        s.step.val r.val t geo (geometry (s.kernel_gap a.b associated)) (returns r) (check r))) n ↔
      ∃ Q, partialIterate f n a.P = some Q ∧ ∀ p ∈ equations, MvPolynomial.eval Q.val p = 0 :=
  a.atlas.solve_correct_for_map f legal atlas s.step.val returns
    (fun r => a.estimates
      (atlasOrbit_defined a.atlas.coords a.atlas.decode a.atlas.charts f a.P legal atlas)
      s.step.val r.val t geo (geometry (s.kernel_gap a.b associated)) (returns r) (check r))
    s.step.property.1 equations eqs n

end ProjectiveInput
end Q476.Algo
