import DengLogFrame

/-! # From coordinate estimates to a single inverse norm bound

Each coefficient can have a different exponent in every boundary variable.
This does not require the columns to be orthogonal in the measured fibre,
nor any regularity of that fibre as a function of the base point. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι J : Type*} [Fintype ι] [Fintype J] {φ : Y.ratPt → ι → ℂ}
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]

/-- Given the lower estimate component by component, choose one strictly
subpolar exponent and one constant, independent of the coefficient vector.
The empty frame and empty divisor are allowed. -/
theorem Equation.coercive_of_log_bound (a : Equation D y) (hD : IsClosed D)
    (hφ : ContinuousAt φ y) (he : ∀ p, a.evalFn p = ∏ i, φ p i)
    (v : (p : OffOn D U) → J → V p) {γ : J → ι → ℝ} (t : J → ι → ℝ)
    (hγ : ∀ j i, γ j i < 1)
    (hl : ∀ j, ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in punctOn D y U, ∀ u : J → ℂ,
      ‖u j‖ ≤ (A * logFrameSize (-γ j) (t j) (φ p.val.val)) * ‖∑ l, u l • v p l‖) :
    ∃ β B : ℝ, β < 1 ∧ 0 < B ∧ ∀ᶠ p in punctOn D y U, ∀ u : J → ℂ,
      ‖u‖ ≤ (B * a.radius p.val.val ^ (-β)) * ‖∑ l, u l • v p l‖ := by
  choose A hA h using hl
  let f (j : J) (p : OffOn D U) := A j * logFrameSize (-γ j) (t j) (φ p.val.val)
  obtain ⟨β, -, hβ, -, hb⟩ := uniform_subpolar_of_log_bound (f := f) t
    (a.coord_bounds (U := U) hD hφ he) hγ (fun j => ⟨A j,hA j,Eventually.of_forall fun _ => le_rfl⟩)
  choose C hC hc using hb
  let B := 1 + ∑ j, C j
  have hB : 0 < B := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ => (hC j).le)
  have hCB (j : J) : C j ≤ B := (Finset.single_le_sum (f := C) (fun l _ => (hC l).le)
    (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨β, B, hβ, hB, ?_⟩
  filter_upwards [eventually_all.mpr h, eventually_all.mpr hc] with p hp hp' u
  have hr : 0 ≤ a.radius p.val.val ^ (-β) := Real.rpow_nonneg (norm_nonneg _) _
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hB.le hr) (norm_nonneg _))).mpr ?_
  intro j
  apply (hp j u).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hCB j) hr)
  rw [a.radius_eq_prod_norm he]
  exact hp' j

/-- Use estimates on one punctured germ to get all the nearby-centre
bounds on the original chart. This needs no assertions about the frame
at distant points of the chart. -/
theorem weightNear_of_log_bounds (hD : IsClosed D) (hu : U ∈ 𝓝 y)
    (a : Equation D y) (hφ : HolAt φ y) (he : ∀ p, a.evalFn p = ∏ i, φ p i)
    {m : (p : OffOn D U) → (J → ℂ) →ₗ[ℂ] V p} {v : J → OffOn D U → J → ℂ}
    (hv : ∀ j, ∀ᶠ p in punctOn D y U, ∀ l, HolAt (fun q => v j q l) p)
    {α : J → ι → ℝ} (k : J → ι → ℝ) (hα : ∀ j i, 0 ≤ α j i)
    (hb : ∀ j, ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in punctOn D y U,
      ‖m p (v j p)‖ ≤ A * logFrameSize (α j) (k j) (φ p.val.val)) :
    ∀ j, WeightNear m y (v j) := by
  obtain ⟨W, i, ho, hyW, -, hw⟩ := exists_zeroWeight_log_frame hD hu a hφ he hv k hα hb
  have hW := ho.mem_nhds hyW
  exact fun j => (weightNear_restrict_iff hW i).mpr ((hw j).near hW)

#print axioms Equation.coercive_of_log_bound
#print axioms weightNear_of_log_bounds
end Positive.Active.Deng
end
