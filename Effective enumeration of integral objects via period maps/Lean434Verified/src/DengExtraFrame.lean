import DengExtraBoundary

/-! # Extending across extra components: surjectivity in Deng (6.5)

The dual growth condition is imposed only for the active divisor. Divisibility
of the equations transfers the strict gap to the first pole to the full
boundary. A section on the smaller open therefore has a holomorphic expansion
whose coefficients extend to the centre, giving the desired extension.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}

/-- When an exponent is negative we use local boundedness and replace it by zero. -/
theorem extra_subpolar (i : D ⊆ E) (hE : IsClosed E) (a : Equation D y) (b : Equation E y)
    {f : OffOn D U → ℝ} {α B : ℝ} (hα : α < 1) (hB : 0 < B)
    (hb : ∀ᶠ p in punctOn D y U, f p ≤ B * a.radius p.val.val ^ (-α)) :
    ∃ β C : ℝ, β < 1 ∧ 0 < C ∧ ∀ᶠ p in punctOn E y U,
      f (OffOn.forget i p) ≤ C * b.radius p.val.val ^ (-β) := by
  have ht := (punct_nhds E y).comp (punctOn_val E y U)
  have h1 := (punctOn_forget i y U).eventually hb
  rcases le_total 0 α with ha | ha
  · obtain ⟨K,hK,hk⟩ := a.extra_bound b i
    have hi := inv_pos.mpr hK
    refine ⟨α, B * (K⁻¹) ^ (-α), hα, mul_pos hB (Real.rpow_pos_of_pos hi _), ?_⟩
    filter_upwards [h1, ht.eventually hk,
      ((punct_val E y).comp (punctOn_val E y U)).eventually (b.pos hE)] with p hp hk' h0
    change 0 < b.radius p.val.val at h0
    rw [mul_assoc, ← Real.mul_rpow hi.le h0.le]
    exact hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (mul_pos hi h0)
      ((inv_mul_le_iff₀ hK).mpr hk') (neg_nonpos.mpr ha)) hB.le)
  · have hr : 0 < a.radius y + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    have hc : ContinuousAt a.radius y := a.holAt_evalFn.continuousAt.norm
    refine ⟨0, B * (a.radius y + 1) ^ (-α), zero_lt_one,
      mul_pos hB (Real.rpow_pos_of_pos hr _), ?_⟩
    filter_upwards [h1, ht.eventually (hc.tendsto.eventually_lt_const (lt_add_one _))] with p hp hp'
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact hp.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hp'.le (neg_nonneg.mpr ha)) hB.le)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {v : ι → OffOn D U → ι → ℂ} {d : ι → (p : OffOn D U) → V p →L[ℂ] ℂ}

/-- A full-boundary zero-weight germ extends across every extra component.
The metric and frame need only be defined off D. The smaller divisor need
not be SNC for this direction. -/
theorem weightExtra_surjective (i : D ⊆ E) (hE : SNC Y.π E) (hc : (boundaryIdeal D).IsCartier)
    (hU : IsOpen U) (hy : y ∈ U) (a : Equation D y) (hv : ∀ j, ZeroWeight m (v j))
    (hd : ∀ᶠ p in punctOn D y U, ∀ j k, d j p (m p (v k p)) = if j = k then 1 else 0)
    (hb : ∀ j, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in punctOn D y U,
      ‖d j p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    Function.Surjective (weightExtra m y i hE.isClosed hc) := by
  obtain ⟨b⟩ := equation_exists hE.isCartier y
  have hx := fun j => (hv j).extra i hE.isClosed hc
  have hs := weightMap_surjective (d := fun j p => d j (OffOn.forget i p)) hE hU hy b hx
    ((punctOn_forget i y U).eventually hd) (by
      intro j
      obtain ⟨α,B,hα,hB,h⟩ := hb j
      exact extra_subpolar i hE.isClosed a b (f := fun p => ‖d j p‖) hα hB h)
  intro g
  obtain ⟨u,hu⟩ := hs g
  let w := fun j => (hv j).near (hU.mem_nhds hy)
  exact ⟨weightMap w u,(weightExtra_frame i hE.isClosed hc w u).trans hu⟩

#print axioms extra_subpolar
#print axioms weightExtra_surjective
end Positive.Active.Deng
end
