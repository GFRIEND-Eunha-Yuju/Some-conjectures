import DengDirectLine
import DengActivePull
import DengMetricDual
import DengTwist

/-! # The analytic stalk inclusion on the sheet of §4.3, Deng (6.6)

Use the very component, point of étaleness and selected divisor produced by
`SheetModel`. Only a frame on the active complement is used, not a frame on the
base or on the full inverse image. No dual frame or flatness is required. The formula
on the common open specifies the map uniquely, including over ramification.
This is a local assertion; obtaining the initial big line is separate.
-/
noncomputable section
open Set Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped TensorProduct
namespace Positive.Active
open OrderComparison Resolved TransverseOrders BoundaryDetection Deng
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace SheetModel
variable {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {k : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    (P : SheetModel π j test k)

/-- No need to assume smoothness at a particular point of the map `μ`. -/
theorem full_snc : SNC P.Z.π (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) := by
  rw [← P.μ.over]; exact P.snc

theorem active_snc : SNC P.Z.π P.boundary.divisor := by
  rw [← P.μ.over]; exact P.boundary.crossings

variable {U : Set Y.ratPt} {T : Set P.Z.ratPt}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {V : OffOn (Set.range j.hom)ᶜ U → Type*} {W : OffOn P.boundary.divisor T → Type*}
  [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {m : (p : OffOn (Set.range j.hom)ᶜ U) → (ι → ℂ) →ₗ[ℂ] V p}
  {n : (p : OffOn P.boundary.divisor T) → (ι → ℂ) →ₗ[ℂ] W p}
  {w : ι → OffOn P.boundary.divisor T → ι → ℂ}

/-- Pull back a nonzero line map to the actual zero-weight module for the
selected boundary. The section representing the generator may have zeros. -/
theorem line_inclusion (z : P.Z.ratPt) (hD : SNC Y.π (Set.range j.hom)ᶜ)
    (hU : IsOpen U) (hT : IsOpen T) (hz : z ∈ T) (h : MapsTo P.μ.pt T U)
    (b : Equation P.boundary.divisor z) (hw : ∀ i, ZeroWeight n (w i))
    {β B : ℝ} (hβ : β < 1) (hB : 0 < B)
    (hk : ∀ᶠ p in punctOn P.boundary.divisor z T, ∀ u : ι → ℂ,
      ‖u‖ ≤ (B * b.radius p.val.val ^ (-β)) * ‖∑ i, u i • n p (w i p)‖)
    (G : OffOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) T → (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ))
    (hg : ∀ᶠ p in punctOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) z T, ∀ i l,
      HolAt (fun q => G q (Pi.single i 1) l) p)
    (hi : ∀ᶠ p in punctOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) z T, ∀ u,
      ‖n (OffOn.forget P.boundary.subset p) (G p u)‖ = ‖m (restrictMapOn P.μ _ h p) u‖)
    {L : Type*} [AddCommGroup L] [Module (HolOs (P.μ.pt z)) L]
    (l : HolOs (P.μ.pt z) ≃ₗ[HolOs (P.μ.pt z)] L)
    {f : L →ₗ[HolOs (P.μ.pt z)] weightStalk m (P.μ.pt z)} (hf : f ≠ 0) :
    letI : Algebra (HolOs (P.μ.pt z)) (HolOs z) := (localPull P.μ z).toAlgebra
    ∃! F : HolOs z ⊗[HolOs (P.μ.pt z)] L →ₗ[HolOs z] weightStalk n z,
      Function.Injective F ∧ ∀ r g,
        (weightExtra n z P.boundary.subset P.full_snc.isClosed P.active_snc.isCartier
          (F (r ⊗ₜ[HolOs (P.μ.pt z)] g))).val =
          puncturedAction z (fun p => (G p).toLinearMap)
            (r • weightPull m z hD.isClosed hD.isCartier h (f g)).val := by
  let _ : Algebra (HolOs (P.μ.pt z)) (HolOs z) := (localPull P.μ z).toAlgebra
  have := P.integral
  obtain ⟨e, he', hd'⟩ := exists_eventually_metric_dual (V := W)
    (v := fun p i => n p (w i p)) (K := fun p => B * b.radius p.val.val ^ (-β)) hk
  obtain ⟨F, ⟨hF,hF'⟩, _⟩ := line_full_inclusion P.point hD P.full_snc hU hT hz h l hf
  obtain ⟨J, hJ, _⟩ := weight_active_comparison
    (V := fun p => V (restrictMapOn P.μ (Set.range j.hom)ᶜ h p)) (m := pullMetric h m)
    (d := e) P.boundary.subset P.full_snc P.active_snc.isCartier hT hz b hw hd'
    (fun i => ⟨β,B,hβ,hB,he'.mono fun _ hp => hp i⟩) G hg hi
  let H := J.toLinearMap.comp F
  have ht (r : HolOs z) (g : L) :
      (weightExtra n z P.boundary.subset P.full_snc.isClosed P.active_snc.isCartier
        (H (r ⊗ₜ[HolOs (P.μ.pt z)] g))).val =
        puncturedAction z (fun p => (G p).toLinearMap)
          (r • weightPull m z hD.isClosed hD.isCartier h (f g)).val := by
    rw [← hF']; exact hJ _
  refine ⟨H, ⟨J.injective.comp hF, ht⟩, ?_⟩
  intro K hK
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r g =>
    exact weightExtra_injective (m := n) P.boundary.subset P.full_snc P.active_snc.isCartier hT
      (Subtype.ext ((hK.2 r g).trans (ht r g).symm))
  | add x y hx hy => rw [map_add, map_add, hx, hy]

#print axioms line_inclusion
end SheetModel
end Positive.Active
end
