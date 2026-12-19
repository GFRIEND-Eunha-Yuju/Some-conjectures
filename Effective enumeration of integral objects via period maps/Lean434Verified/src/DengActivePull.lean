import DengExtraEquiv
import DengMetricIso
import DengWeightTensor

/-! # The inclusion in the active-boundary extension, Deng (6.3)–(6.5)

The full inverse image need not be the final divisor. The metric on the
active complement is compared to the pullback by a holomorphic isometry
on the common open, not by definitional equality of the two measurements.
The map is over the actual analytic local rings and is forced on pure tensors.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6200
set_option backward.isDefEq.respectTransparency false

section Comparison
variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : OffOn E U → Type*} {W : OffOn D U → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn E U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] W p}
  {v : ι → OffOn D U → ι → ℂ} {d : ι → (p : OffOn D U) → W p →L[ℂ] ℂ}

/-- The comparison in the direction from the full to the active extension.
Only the active-boundary frame and its dual are used. -/
theorem weight_active_comparison (i : D ⊆ E) (hE : SNC Y.π E) (hc : (boundaryIdeal D).IsCartier)
    (hU : IsOpen U) (hy : y ∈ U) (a : Equation D y) (hv : ∀ j, ZeroWeight n (v j))
    (hd : ∀ᶠ p in punctOn D y U, ∀ j k, d j p (n p (v k p)) = if j = k then 1 else 0)
    (hb : ∀ j, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in punctOn D y U,
      ‖d j p‖ ≤ B * a.radius p.val.val ^ (-α))
    (A : OffOn E U → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (ha : ∀ᶠ p in punctOn E y U, ∀ j k, HolAt (fun q => A q (Pi.single j 1) k) p)
    (hi : ∀ᶠ p in punctOn E y U, ∀ u, ‖n (OffOn.forget i p) (A p u)‖ = ‖m p u‖) :
    ∃! e : weightStalk m y ≃ₗ[HolOs y] weightStalk n y,
      ∀ g, (weightExtra n y i hE.isClosed hc (e g)).val =
        puncturedAction y (fun p => (A p).toLinearMap) g.val := by
  obtain ⟨b, hb', _⟩ := weightExtra_equiv i hE hc hU hy a hv hd hb
  obtain ⟨c, hc', _⟩ := weight_metric_iso (n := extraMetric i n) (m := m)
    (W := fun p => W (OffOn.forget i p)) hE.isClosed A ha hi
  have he (g : weightStalk n y) : weightExtra n y i hE.isClosed hc g = b g :=
    Subtype.ext (hb' g).symm
  have hs (g : weightStalk m y) : (weightExtra n y i hE.isClosed hc ((c.trans b.symm) g)).val =
      puncturedAction y (fun p => (A p).toLinearMap) g.val := by
    rw [he, LinearEquiv.trans_apply, b.apply_symm_apply, hc']
  refine ⟨c.trans b.symm, hs, fun e he' => LinearEquiv.ext fun g => ?_⟩
  exact weightExtra_injective i hE hc hU (Subtype.ext ((he' g).trans (hs g).symm))
end Comparison

section Pullback
variable {Y Z : SchFT ℂ} {D : Set Y.X} {B : Set Z.X} {U : Set Y.ratPt} {T : Set Z.ratPt}
  {μ : Z ⟶ Y} {z : Z.ratPt} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : OffOn D U → Type*} {W : OffOn B T → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn B T) → (ι → ℂ) →ₗ[ℂ] W p}
  {v : ι → OffOn D U → ι → ℂ} {d : ι → (p : OffOn D U) → V p →L[ℂ] ℂ}
  {w : ι → OffOn B T → ι → ℂ} {e : ι → (p : OffOn B T) → W p →L[ℂ] ℂ}

/-- The source of the injection is the analytic stalk of the pullback of
the downstairs extension. There is no assumption about a frame, dual bounds,
or a locally free extension on the full inverse image. -/
theorem active_tensor_inclusion (hD : SNC Y.π D) (hZ : SNC Z.π (μ.hom ⁻¹' D))
    (i : B ⊆ μ.hom ⁻¹' D) (hc : (boundaryIdeal B).IsCartier)
    (hU : IsOpen U) (hT : IsOpen T) (hz : z ∈ T) (h : Set.MapsTo μ.pt T U)
    (a : Equation D (μ.pt z)) (hv : ∀ j, ZeroWeight m (v j))
    (hd : ∀ᶠ p in punctOn D (μ.pt z) U, ∀ j k, d j p (m p (v k p)) = if j = k then 1 else 0)
    (hb : ∀ j, ∃ α C : ℝ, α < 1 ∧ 0 < C ∧ ∀ᶠ p in punctOn D (μ.pt z) U,
      ‖d j p‖ ≤ C * a.radius p.val.val ^ (-α))
    (b : Equation B z) (hw : ∀ j, ZeroWeight n (w j))
    (he : ∀ᶠ p in punctOn B z T, ∀ j k, e j p (n p (w k p)) = if j = k then 1 else 0)
    (hk : ∀ j, ∃ α C : ℝ, α < 1 ∧ 0 < C ∧ ∀ᶠ p in punctOn B z T,
      ‖e j p‖ ≤ C * b.radius p.val.val ^ (-α))
    (A : OffOn (μ.hom ⁻¹' D) T → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (ha : ∀ᶠ p in punctOn (μ.hom ⁻¹' D) z T, ∀ j k, HolAt (fun q => A q (Pi.single j 1) k) p)
    (hi : ∀ᶠ p in punctOn (μ.hom ⁻¹' D) z T, ∀ u,
      ‖n (OffOn.forget i p) (A p u)‖ = ‖m (restrictMapOn μ D h p) u‖) :
    letI : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
    ∃! F : HolOs z ⊗[HolOs (μ.pt z)] weightStalk m (μ.pt z) →ₗ[HolOs z] weightStalk n z,
      Function.Injective F ∧ ∀ r g,
        (weightExtra n z i hZ.isClosed hc (F (r ⊗ₜ[HolOs (μ.pt z)] g))).val =
          puncturedAction z (fun p => (A p).toLinearMap)
            (r • weightPull m z hD.isClosed hD.isCartier h g).val := by
  let _ : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
  obtain ⟨P, ⟨hP, hP'⟩, _⟩ := stalk_tensor_inclusion hD hZ hU hT hz h a hv hd hb
  obtain ⟨L, hL, _⟩ := weight_active_comparison (V := fun p => V (restrictMapOn μ D h p))
    (m := pullMetric h m) i hZ hc hT hz b hw he hk A ha hi
  let F := L.toLinearMap.comp P
  have hF (r : HolOs z) (g : weightStalk m (μ.pt z)) :
      (weightExtra n z i hZ.isClosed hc (F (r ⊗ₜ[HolOs (μ.pt z)] g))).val =
        puncturedAction z (fun p => (A p).toLinearMap)
          (r • weightPull m z hD.isClosed hD.isCartier h g).val := by
    rw [← hP']; exact hL _
  refine ⟨F, ⟨L.injective.comp hP, hF⟩, ?_⟩
  intro G hG
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r g =>
    exact weightExtra_injective (m := n) i hZ hc hT (Subtype.ext ((hG.2 r g).trans (hF r g).symm))
  | add x y hx hy => rw [map_add, map_add, hx, hy]
end Pullback

#print axioms weight_active_comparison
#print axioms active_tensor_inclusion
end Positive.Active.Deng
end
