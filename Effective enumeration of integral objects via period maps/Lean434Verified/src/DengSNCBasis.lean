import DengSNCFrame
import DengChangeRadius

/-! # Free local frames of the zero-weight analytic extension

The square frame is only assumed holomorphic on the open part. Biorthogonality
in the measured fibre implies generation, so that neither the coefficient
functions nor their holomorphy are additional data. One local equation suffices. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {dual : ι → (p : OffOn D U) → V p →L[ℂ] ℂ}
  {v : ι → OffOn D U → ι → ℂ} {s : OffOn D U → ι → ℂ}

theorem measured_frame_spans {G : Type*} [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    {w : ι → ι → ℂ} {d : ι → G →L[ℂ] ℂ} {M : (ι → ℂ) →ₗ[ℂ] G}
    (hd : ∀ i j, d i (M (w j)) = if i = j then 1 else 0) :
    Submodule.span ℂ (Set.range w) = ⊤ := by
  refine LinearIndependent.span_eq_top_of_card_eq_finrank' ?_
    (Module.finrank_fintype_fun_eq_card ℂ).symm
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have h := congrArg M ha
  simp only [map_sum, map_smul, map_zero] at h
  rw [← dualFrame_eval (v := fun j => M (w j)) (d := d) hd a i, h, map_zero]

/-- One sub-polar estimate per dual vector in one equation gives the precise
free-frame criterion, without a supplied choice of coordinate functions. -/
theorem slow_iff_unique_snc_basis (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hv : ∀ i, ZeroWeight m (v i))
    (hs : ∀ k, ∀ᶠ p in punctOn D y U, HolAt (fun z => s z k) p)
    (hd : ∀ᶠ p in punctOn D y U, ∀ i j, dual i p (m p (v j p)) = if i = j then 1 else 0)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, ‖dual i p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    Slow (punctOn D y U) (fun p => a.radius p.val.val) (fun p => ‖m p (s p)‖) ↔
      ∃! u : ι → HolOs y, ∀ᶠ p in punctOn D y U, s p = ∑ i, (u i).rep p.val.val • v i p := by
  have htop : ∀ᶠ p in punctOn D y U, Submodule.span ℂ (Set.range fun i => v i p) = ⊤ := by
    filter_upwards [hd] with p hp
    exact measured_frame_spans (M := m p) (d := fun i => dual i p) hp
  obtain ⟨c, he, hc⟩ := exists_hol_frame_coefficients_of_span (v := v) (s := s)
    htop (fun i j => Eventually.of_forall ((hv i).hol j)) hs
  have hba (b : Equation D y) (i : ι) : ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, ‖dual i p‖ ≤ B * b.radius p.val.val ^ (-α) := by
    obtain ⟨α, B, hα, hB, hb⟩ := hb i
    obtain ⟨K, hK, h⟩ := offOn_subpolar_change hD.isClosed a b (f := fun p => ‖dual i p‖) hB hb
    exact ⟨α, K, hα, hK, h⟩
  rw [← slow_iff_unique_snc_frame hD hU hy hv hc he hd hba]
  exact ⟨fun h b => (Slow.offOn_equation_iff hD.isClosed a b _).mp h, fun h => h a⟩

/-- A section defined by the zero-weight growth condition therefore has a
unique holomorphic expansion at every such centre. -/
theorem ZeroWeight.unique_snc_basis (hs : ZeroWeight m s) (hD : SNC Y.π D)
    (hU : IsOpen U) (hy : y ∈ U) (a : Equation D y) (hv : ∀ i, ZeroWeight m (v i))
    (hd : ∀ᶠ p in punctOn D y U, ∀ i j, dual i p (m p (v j p)) = if i = j then 1 else 0)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, ‖dual i p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    ∃! u : ι → HolOs y, ∀ᶠ p in punctOn D y U, s p = ∑ i, (u i).rep p.val.val • v i p :=
  (slow_iff_unique_snc_basis (s := s) hD hU hy a hv
    (fun k => Eventually.of_forall (hs.hol k)) hd hb).mp (hs.slow _ hy a)

#print axioms measured_frame_spans
#print axioms slow_iff_unique_snc_basis
#print axioms ZeroWeight.unique_snc_basis
end Positive.Active.Deng
end
