import DengExtraEquiv
import DengMetricDual

/-! # Comparing zero-weight germs from bounds on the common open

The active frame only needs to be a germ. The lower bound can be checked
on the *smaller* open, even against a full-boundary equation. In particular
nothing is imposed on its inverse at a point of the extra divisor. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {v : ι → OffOn D U → ι → ℂ}

/-- Reconstruct a germ without assuming that its basis extends over the
whole of the chosen chart. The only neighbourhood growth used in the
coefficient argument is at the centre, for the section to be decomposed. -/
theorem weightMap_surjective_near (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hv : ∀ i, WeightNear m y (v i))
    {d : ι → (p : OffOn D U) → V p →L[ℂ] ℂ}
    (hd : ∀ᶠ p in punctOn D y U, ∀ i j, d i p (m p (v j p)) = if i = j then 1 else 0)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, ‖d i p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    Function.Surjective (weightMap hv) := by
  rintro ⟨g, s, hs, rfl⟩
  have htop : ∀ᶠ p in punctOn D y U, Submodule.span ℂ (Set.range fun i => v i p) = ⊤ := by
    filter_upwards [hd] with p hp
    exact measured_frame_spans (M := m p) (d := fun i => d i p) hp
  obtain ⟨c, he, hc⟩ := exists_hol_frame_coefficients_of_span (v := v) (s := s)
    htop (fun i j => (hv i).1.mono fun _ hp => hp j) (fun j => hs.1.mono fun _ hp => hp j)
  have hba (b : Equation D y) (i : ι) : ∃ α B : ℝ, α < 1 ∧ 0 < B ∧
      ∀ᶠ p in punctOn D y U, ‖d i p‖ ≤ B * b.radius p.val.val ^ (-α) := by
    obtain ⟨α, B, hα, hB, hb⟩ := hb i
    obtain ⟨K, hK, h⟩ := offOn_subpolar_change hD.isClosed a b (f := fun p => ‖d i p‖) hB hb
    exact ⟨α, K, hα, hK, h⟩
  obtain ⟨u, hu, -⟩ := existsUnique_snc_frame hD hU hy hs.2.self_of_nhds hc he hd hba
  refine ⟨u, Subtype.ext ?_⟩
  rw [weightMap_apply]
  exact Germ.coe_eq.mpr (hu.mono fun _ h => h.symm)

/-- The norm inverse is tested only on the common complement. The conclusion
is about the actual restriction, so that it can also be used for sections
that were not given together with any expression in the frame. -/
theorem weightExtra_bijective_of_common (i : D ⊆ E) (hE : SNC Y.π E)
    (hc : (boundaryIdeal D).IsCartier) (hU : IsOpen U) (hy : y ∈ U)
    (b : Equation E y) (hv : ∀ j, WeightNear m y (v j))
    {β B : ℝ} (hβ : β < 1) (hB : 0 < B)
    (hk : ∀ᶠ p in punctOn E y U, ∀ u : ι → ℂ,
      ‖u‖ ≤ (B * b.radius p.val.val ^ (-β)) *
        ‖∑ j, u j • m (OffOn.forget i p) (v j (OffOn.forget i p))‖) :
    Function.Bijective (weightExtra m y i hE.isClosed hc) := by
  obtain ⟨d, hd, he⟩ := exists_eventually_metric_dual (V := fun p => V (OffOn.forget i p))
    (v := fun p j => m (OffOn.forget i p) (v j (OffOn.forget i p)))
    (K := fun p => B * b.radius p.val.val ^ (-β)) hk
  have hs := weightMap_surjective_near (d := d) hE hU hy b
    (fun j => (hv j).extra i hE.isClosed hc) he
    (fun j => ⟨β, B, hβ, hB, hd.mono fun _ h => h j⟩)
  refine ⟨weightExtra_injective i hE hc hU, fun g => ?_⟩
  obtain ⟨u, hu⟩ := hs g
  exact ⟨weightMap hv u, (weightExtra_frame i hE.isClosed hc hv u).trans hu⟩

#print axioms weightMap_surjective_near
#print axioms weightExtra_bijective_of_common
end Positive.Active.Deng
end
