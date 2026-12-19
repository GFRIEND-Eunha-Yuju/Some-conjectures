import DengSheetLine
import DengCommonFrame
import DengLogCoercive
import DengGaugeMono

/-! # Constructing the line inclusion on a sheet from coordinate estimates

The two boundary charts need not coincide. The section bounds upstairs
are in a chart of the active divisor, whereas the lower bound for the
synthesis operator only holds off the whole inverse image. The comparison
on the common open need only be injective, and can have logarithmic loss.
All three estimates are at one centre. This is a statement about analytic
stalks, not an algebraization or a construction of the initial big line. -/
noncomputable section
open Set Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped TensorProduct
namespace Positive.Active
open OrderComparison Resolved TransverseOrders BoundaryDetection Deng
set_option maxHeartbeats 10000000
set_option synthInstance.maxSize 6800
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Deng
variable {Y : SchFT ℂ} {D E : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
  {I J κ : Type*} [Fintype I] [Fintype J] [Fintype κ] [DecidableEq κ]
  {φ : Y.ratPt → I → ℂ} {ψ : Y.ratPt → J → ℂ}
  {W : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
  {n : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] W p} {w : κ → OffOn D U → κ → ℂ}

theorem weightExtra_bijective_of_log (i : D ⊆ E) (hE : SNC Y.π E) (hD : SNC Y.π D)
    (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hφ : HolAt φ y) (he : ∀ p, a.evalFn p = ∏ r, φ p r)
    (b : Equation E y) (hψ : ContinuousAt ψ y) (he' : ∀ p, b.evalFn p = ∏ r, ψ p r)
    (hw : ∀ j, ∀ᶠ p in punctOn D y U, ∀ l, HolAt (fun q => w j q l) p)
    {α : κ → I → ℝ} (k : κ → I → ℝ) (hα : ∀ j r, 0 ≤ α j r)
    (hu : ∀ j, ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in punctOn D y U,
      ‖n p (w j p)‖ ≤ A * logFrameSize (α j) (k j) (φ p.val.val))
    {γ : κ → J → ℝ} (t : κ → J → ℝ) (hγ : ∀ j r, γ j r < 1)
    (hl : ∀ j, ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in punctOn E y U, ∀ u : κ → ℂ,
      ‖u j‖ ≤ (A * logFrameSize (-γ j) (t j) (ψ p.val.val)) *
        ‖∑ l, u l • n (OffOn.forget i p) (w l (OffOn.forget i p))‖) :
    Function.Bijective (weightExtra n y i hE.isClosed hD.isCartier) := by
  have hv := weightNear_of_log_bounds (m := n) (v := w) hD.isClosed (hU.mem_nhds hy)
    a hφ he hw k hα hu
  obtain ⟨β,B,hβ,hB,h⟩ := b.coercive_of_log_bound (U := U)
    (V := fun p => W (OffOn.forget i p)) hE.isClosed hψ he'
    (fun p l => n (OffOn.forget i p) (w l (OffOn.forget i p))) t hγ hl
  exact weightExtra_bijective_of_common i hE hD.isCartier hU hy b hv hβ hB h
end Deng

namespace SheetModel
variable {O Y A : SchFT ℂ} {π : A ⟶ O} {j : O ⟶ Y} {k : ℕ}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    (P : SheetModel π j test k)
    {U : Set Y.ratPt} {T : Set P.Z.ratPt}
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {V : OffOn (Set.range j.hom)ᶜ U → Type*} {W : OffOn P.boundary.divisor T → Type*}
    [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    [∀ p, SeminormedAddCommGroup (W p)] [∀ p, NormedSpace ℂ (W p)]
    {m : (p : OffOn (Set.range j.hom)ᶜ U) → (ι → ℂ) →ₗ[ℂ] V p}
    {n : (p : OffOn P.boundary.divisor T) → (κ → ℂ) →ₗ[ℂ] W p}

/-- This step only uses surjectivity of the actual restriction; its injectivity
comes from density. The map it constructs is unique on the whole tensor product. -/
theorem line_inclusion_of_mono (z : P.Z.ratPt) (hD : SNC Y.π (Set.range j.hom)ᶜ)
    (hU : IsOpen U) (hT : IsOpen T) (hz : z ∈ T) (h : MapsTo P.μ.pt T U)
    (hs : Function.Surjective (weightExtra n z P.boundary.subset P.full_snc.isClosed
      P.active_snc.isCartier))
    (G : OffOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) T → (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hg : HiggsNear (V := fun p => V (restrictMapOn P.μ (Set.range j.hom)ᶜ h p))
      (W := fun p => W (OffOn.forget P.boundary.subset p))
      (pullMetric h m) (extraMetric P.boundary.subset n) z G)
    (hi : ∀ᶠ p in punctOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) z T, Function.Injective (G p))
    {L : Type*} [AddCommGroup L] [Module (HolOs (P.μ.pt z)) L]
    (l : HolOs (P.μ.pt z) ≃ₗ[HolOs (P.μ.pt z)] L)
    {f : L →ₗ[HolOs (P.μ.pt z)] weightStalk m (P.μ.pt z)} (hf : f ≠ 0) :
    letI : Algebra (HolOs (P.μ.pt z)) (HolOs z) := (localPull P.μ z).toAlgebra
    ∃! F : HolOs z ⊗[HolOs (P.μ.pt z)] L →ₗ[HolOs z] weightStalk n z,
      Function.Injective F ∧ ∀ r g,
        (weightExtra n z P.boundary.subset P.full_snc.isClosed P.active_snc.isCartier
          (F (r ⊗ₜ[HolOs (P.μ.pt z)] g))).val =
          puncturedAction z G (r • weightPull m z hD.isClosed hD.isCartier h (f g)).val := by
  let _ : Algebra (HolOs (P.μ.pt z)) (HolOs z) := (localPull P.μ z).toAlgebra
  have := P.integral
  obtain ⟨F, ⟨hF,hF'⟩, _⟩ := line_full_inclusion P.point hD P.full_snc hU hT hz h l hf
  have he := weightExtra_injective (y := z) (m := n) P.boundary.subset P.full_snc
    P.active_snc.isCartier hT
  let e := LinearEquiv.ofBijective _ ⟨he,hs⟩
  let H := e.symm.toLinearMap.comp ((weightHiggs P.full_snc.isClosed hg).comp F)
  have ht (r : HolOs z) (g : L) :
      (weightExtra n z P.boundary.subset P.full_snc.isClosed P.active_snc.isCartier
        (H (r ⊗ₜ[HolOs (P.μ.pt z)] g))).val =
        puncturedAction z G (r • weightPull m z hD.isClosed hD.isCartier h (f g)).val := by
    rw [← hF']
    exact congrArg Subtype.val (e.apply_symm_apply
      (weightHiggs P.full_snc.isClosed hg (F (r ⊗ₜ[HolOs (P.μ.pt z)] g))))
  refine ⟨H, ⟨e.symm.injective.comp ((weightHiggs_injective P.full_snc.isClosed hg hi).comp hF),
    ht⟩, ?_⟩
  intro K hK
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r g => exact he (Subtype.ext ((hK.2 r g).trans (ht r g).symm))
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The analytic stalk conclusion from the three raw estimates, not from an
assumed action on stalks, a dual frame, or a pre-existing extension isomorphism. -/
theorem line_inclusion_of_log (z : P.Z.ratPt) (hD : SNC Y.π (Set.range j.hom)ᶜ)
    (hU : IsOpen U) (hT : IsOpen T) (hz : z ∈ T) (h : MapsTo P.μ.pt T U)
    {I J : Type*} [Fintype I] [Fintype J] [Fintype κ] [DecidableEq κ]
    {φ : P.Z.ratPt → I → ℂ} {ψ : P.Z.ratPt → J → ℂ}
    (a : Equation P.boundary.divisor z) (hφ : HolAt φ z) (he : ∀ p, a.evalFn p = ∏ r, φ p r)
    (b : Equation (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) z) (hψ : HolAt ψ z)
    (he' : ∀ p, b.evalFn p = ∏ r, ψ p r)
    {w : κ → OffOn P.boundary.divisor T → κ → ℂ}
    (hw : ∀ d, ∀ᶠ p in punctOn P.boundary.divisor z T, ∀ l, HolAt (fun q => w d q l) p)
    {α : κ → I → ℝ} (s : κ → I → ℝ) (hα : ∀ d r, 0 ≤ α d r)
    (hu : ∀ d, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in punctOn P.boundary.divisor z T,
      ‖n p (w d p)‖ ≤ C * logFrameSize (α d) (s d) (φ p.val.val))
    {γ : κ → J → ℝ} (t : κ → J → ℝ) (hγ : ∀ d r, γ d r < 1)
    (hl : ∀ d, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p in punctOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) z T,
      ∀ u : κ → ℂ, ‖u d‖ ≤ (C * logFrameSize (-γ d) (t d) (ψ p.val.val)) *
        ‖∑ l, u l • n (OffOn.forget P.boundary.subset p) (w l (OffOn.forget P.boundary.subset p))‖)
    (G : OffOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) T → (ι → ℂ) →ₗ[ℂ] (κ → ℂ))
    (hg : ∀ᶠ p in punctOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) z T,
      ∀ d l, HolAt (fun q => G q (Pi.single d 1) l) p)
    {δ : J → ℝ} (r : J → ℝ) (hδ : ∀ d, 0 ≤ δ d) {B : ℝ} (hB : 0 < B)
    (hb : ∀ᶠ p in punctOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) z T, ∀ u,
      ‖n (OffOn.forget P.boundary.subset p) (G p u)‖ ≤
        (B * logFrameSize δ r (ψ p.val.val)) * ‖m (restrictMapOn P.μ _ h p) u‖)
    (hi : ∀ᶠ p in punctOn (P.μ.hom ⁻¹' (Set.range j.hom)ᶜ) z T, Function.Injective (G p))
    {L : Type*} [AddCommGroup L] [Module (HolOs (P.μ.pt z)) L]
    (l : HolOs (P.μ.pt z) ≃ₗ[HolOs (P.μ.pt z)] L)
    {f : L →ₗ[HolOs (P.μ.pt z)] weightStalk m (P.μ.pt z)} (hf : f ≠ 0) :
    letI : Algebra (HolOs (P.μ.pt z)) (HolOs z) := (localPull P.μ z).toAlgebra
    ∃! F : HolOs z ⊗[HolOs (P.μ.pt z)] L →ₗ[HolOs z] weightStalk n z,
      Function.Injective F ∧ ∀ r g,
        (weightExtra n z P.boundary.subset P.full_snc.isClosed P.active_snc.isCartier
          (F (r ⊗ₜ[HolOs (P.μ.pt z)] g))).val =
          puncturedAction z G (r • weightPull m z hD.isClosed hD.isCartier h (f g)).val := by
  have hs := weightExtra_bijective_of_log (w := w) (n := n) P.boundary.subset P.full_snc
    P.active_snc hT hz a hφ he b hψ.continuousAt he' hw s hα hu t hγ hl
  refine P.line_inclusion_of_mono z hD hU hT hz h hs.2 G ?_ hi l hf
  exact HiggsNear.of_log_comparison P.full_snc.isClosed b hψ he' hg r hδ hB hb

#print axioms line_inclusion_of_log
#print axioms line_inclusion_of_mono
#print axioms weightExtra_bijective_of_log
end SheetModel
end Positive.Active
end
