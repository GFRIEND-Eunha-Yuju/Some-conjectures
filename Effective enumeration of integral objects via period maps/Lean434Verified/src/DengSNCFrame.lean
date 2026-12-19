import DengSNCAtlas
import DengSNCDual
import DengVariableDual

/-! # Reconstruction on the complex points of a reduced SNC pair

Everything is stated on the original punctured open, with coefficients in the
analytic local ring of the scheme. The variation of the measurement with the
base point is unrestricted. Only estimates on the open complement are used. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
  {dual : ι → (p : OffOn D U) → V p →L[ℂ] ℂ}
  {v : ι → OffOn D U → κ → ℂ} {s : OffOn D U → κ → ℂ} {c : ι → OffOn D U → ℂ}

/-- No estimate on the given coefficients and no choice of their values at the
boundary is required. The tuple of germs reconstructs the section *before*
applying the measurement `m`. -/
theorem existsUnique_snc_frame (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (hs : ∀ a : Equation D y, Slow (punctOn D y U) (fun p => a.radius p.val.val)
      (fun p => ‖m p (s p)‖))
    (hc : ∀ i, ∀ᶠ p in punctOn D y U, HolAt (c i) p)
    (he : ∀ᶠ p in punctOn D y U, s p = ∑ i, c i p • v i p)
    (hd : ∀ᶠ p in punctOn D y U, ∀ i j, dual i p (m p (v j p)) = if i = j then 1 else 0)
    (hb : ∀ a : Equation D y, ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, ‖dual i p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    ∃! u : ι → HolOs y, ∀ᶠ p in punctOn D y U, s p = ∑ i, (u i).rep p.val.val • v i p := by
  have hm : ∀ᶠ p in punctOn D y U, m p (s p) = ∑ j, c j p • m p (v j p) := by
    filter_upwards [he] with p hp
    simp only [hp, map_sum, map_smul]
  have hu (i : ι) : ∃! b : HolOs y, ∀ᶠ p in punctOn D y U, b.rep p.val.val = c i p := by
    apply existsUnique_offOn_snc hD hU hy (hc i)
    intro a
    have hr := (punctOn_val D y U).eventually ((punct_val D y).eventually (a.pos hD.isClosed))
    exact (hs a).dualFrame_coefficients_rpow (frame := fun j p => m p (v j p))
      (u := c) hr (hb a) hm hd i
  choose u hu' using fun i => (hu i).exists
  refine ⟨u, ?_, ?_⟩
  · filter_upwards [he, eventually_all.mpr hu'] with p hp hp'
    rw [hp]; exact Finset.sum_congr rfl fun i _ => by rw [hp' i]
  intro w hw
  funext i
  refine (hu i).unique ?_ (hu' i)
  filter_upwards [dualFrame_read_coefficients (u := fun j p => (w j).rep p.val.val) hw hd,
    dualFrame_read_coefficients (u := c) he hd] with p hw' hc' using (hw' i).symm.trans (hc' i)

/-- The zero-weight growth condition characterises the free module on such
frames in the analytic local ring. The reverse implication needs no duals. -/
theorem slow_iff_unique_snc_frame (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (hv : ∀ i, ZeroWeight m (v i))
    (hc : ∀ i, ∀ᶠ p in punctOn D y U, HolAt (c i) p)
    (he : ∀ᶠ p in punctOn D y U, s p = ∑ i, c i p • v i p)
    (hd : ∀ᶠ p in punctOn D y U, ∀ i j, dual i p (m p (v j p)) = if i = j then 1 else 0)
    (hb : ∀ a : Equation D y, ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, ‖dual i p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    (∀ a : Equation D y, Slow (punctOn D y U) (fun p => a.radius p.val.val)
      (fun p => ‖m p (s p)‖)) ↔
      ∃! u : ι → HolOs y, ∀ᶠ p in punctOn D y U, s p = ∑ i, (u i).rep p.val.val • v i p := by
  refine ⟨fun hs => existsUnique_snc_frame hD hU hy hs hc he hd hb, ?_⟩
  rintro ⟨u, hu, -⟩ a
  have hr := (punctOn_val D y U).eventually ((punct_val D y).eventually (a.pos hD.isClosed))
  exact slow_of_holOs_expansion (m := m) (v := v) (σ := s) (a := u)
    ((punct_nhds D y).comp (punctOn_val D y U)) hr (fun i => (hv i).slow y hy a) hu

#print axioms existsUnique_snc_frame
#print axioms slow_iff_unique_snc_frame
end Positive.Active.Deng
end
