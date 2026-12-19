import DengWeightTensor
import DengFaithfulPull

/-! # A direct proof of the local line pullback in Deng (6.6)

There is no need for local freeness of the downstairs extension, a basis,
growth estimates on a basis, or a local normal form for the map. We test the
image of one line generator on the full punctured complement. The torsion-free
property there follows independently from the identity theorem. Only the
comparison with the smaller boundary will use an adapted frame upstairs.
-/
noncomputable section
open Set Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

section Line
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

theorem line_scalarExtension_monic (l : R ≃ₗ[R] M) (g : M →ₛₗ[algebraMap R S] N)
    (hi : Function.Injective (fun c : S => c • g (l 1))) :
    Function.Injective (scalarExtension g) := by
  apply scalarExtension_injective g (fun _ : Unit => l 1)
  · intro x
    obtain ⟨a,rfl⟩ := l.surjective x
    exact ⟨fun _ => a, by simp [← map_smul]⟩
  intro a b h
  funext i
  cases i
  apply hi
  simpa using h
end Line

variable {Y Z : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {W : Set Z.ratPt}
  {μ : Z ⟶ Y} {z : Z.ratPt} {κ : Type*} [Finite κ]
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}

/-- The rank-one part of (6.3) with *neither* an upstairs nor a downstairs
frame hypothesis. Here the extension is still taken at the entire preimage. -/
theorem line_full_inclusion [IrreducibleSpace Z.X] (he : ∃ p, μ.hom.EtaleAt p)
    (hD : SNC Y.π D) (hZ : SNC Z.π (μ.hom ⁻¹' D)) (hU : IsOpen U) (hW : IsOpen W)
    (hz : z ∈ W) (h : MapsTo μ.pt W U) {L : Type*} [AddCommGroup L] [Module (HolOs (μ.pt z)) L]
    (l : HolOs (μ.pt z) ≃ₗ[HolOs (μ.pt z)] L)
    {f : L →ₗ[HolOs (μ.pt z)] weightStalk m (μ.pt z)} (hf : f ≠ 0) :
    letI : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
    ∃! F : HolOs z ⊗[HolOs (μ.pt z)] L →ₗ[HolOs z]
        weightStalk (V := fun p => V (restrictMapOn μ D h p)) (pullMetric h m) z,
      Function.Injective F ∧ ∀ r x,
        F (r ⊗ₜ[HolOs (μ.pt z)] x) = r • weightPull m z hD.isClosed hD.isCartier h (f x) := by
  let _ : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
  let g : L →ₛₗ[algebraMap (HolOs (μ.pt z)) (HolOs z)]
        weightStalk (V := fun p => V (restrictMapOn μ D h p)) (pullMetric h m) z :=
    (weightPull m z hD.isClosed hD.isCartier h).comp f
  have hn : f (l 1) ≠ 0 := by
    intro h0
    have h' : f.comp l.toLinearMap = 0 := LinearMap.ext_ring h0
    apply hf
    apply LinearMap.ext
    intro x
    obtain ⟨r, rfl⟩ := l.surjective x
    exact DFunLike.congr_fun h' r
  have hne : g (l 1) ≠ 0 := by
    intro h0
    apply hn
    apply weightPull_injective he hD hZ hU hW hz h m
    rw [map_zero]
    exact h0
  refine ⟨scalarExtension g, ⟨line_scalarExtension_monic l g (weightLine_injective hZ hW hne),
    scalarExtension_tmul g⟩, ?_⟩
  exact fun F hF => scalarExtension_unique g F hF.2

#print axioms line_scalarExtension_monic
#print axioms line_full_inclusion
end Positive.Active.Deng
end
