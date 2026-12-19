import DengWeightPull

/-! # Scalar extension and the intrinsic map of analytic stalks in (6.3)

The map is independent of any choice of frame. The proof of monicity uses
only generation below and independence off the divisor above. In particular
it does not assume flatness of the change of local rings. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
section Algebra
variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
  {ι : Type*} [Fintype ι]

/-- Linearisation of a semilinear map. The induced `R`-action on the target
is kept local, so this also works with two different geometric pullbacks. -/
def scalarExtension (f : M →ₛₗ[algebraMap R S] N) : S ⊗[R] M →ₗ[S] N := by
  letI : Module R N := Module.compHom N (algebraMap R S)
  letI : IsScalarTower R S N := ⟨fun a b x => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let g : M →ₗ[R] N := ⟨f.toAddHom, fun a x => f.map_smulₛₗ a x⟩
  exact g.liftBaseChange S

theorem scalarExtension_tmul (f : M →ₛₗ[algebraMap R S] N) (a : S) (x : M) :
    scalarExtension f (a ⊗ₜ[R] x) = a • f x := by
  unfold scalarExtension
  rw [LinearMap.liftBaseChange_tmul]; rfl

theorem scalarExtension_unique (f : M →ₛₗ[algebraMap R S] N) (g : S ⊗[R] M →ₗ[S] N)
    (h : ∀ a x, g (a ⊗ₜ[R] x) = a • f x) : g = scalarExtension f := by
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a x => exact (h a x).trans (scalarExtension_tmul f a x).symm
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem tensorExpansion (v : ι → M) (hv : ∀ x : M, ∃ u : ι → R, ∑ i, u i • v i = x)
    (t : S ⊗[R] M) : ∃ c : ι → S, ∑ i, c i ⊗ₜ[R] v i = t := by
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨u, rfl⟩ := hv x
    exact ⟨fun i => u i • a, by rw [TensorProduct.tmul_sum]; simp only [TensorProduct.smul_tmul]⟩
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨w, rfl⟩ := hy
    exact ⟨u+w, by simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]⟩

theorem scalarExtension_injective (f : M →ₛₗ[algebraMap R S] N) (v : ι → M)
    (hv : ∀ x : M, ∃ u : ι → R, ∑ i, u i • v i = x)
    (hi : Function.Injective (fun c : ι → S => ∑ i, c i • f (v i))) :
    Function.Injective (scalarExtension f) := by
  intro x y h
  obtain ⟨a, rfl⟩ := tensorExpansion v hv x
  obtain ⟨b, rfl⟩ := tensorExpansion v hv y
  simp only [map_sum, scalarExtension_tmul] at h
  rw [show a = b from hi h]
end Algebra

section Geometric
variable {Y Z : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {W : Set Z.ratPt}
  {μ : Z ⟶ Y} {z : Z.ratPt} {ι κ : Type*} [Fintype ι]
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
  {v : ι → OffOn D U → κ → ℂ}

/-- The image of a pulled-back stalk is intrinsic. If a family generates
below and is independent on the punctured inverse image, then the map from
the tensor product is injective. No choice of generator occurs in its formula. -/
theorem stalk_tensor_inclusion_of_generators (hD : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (hZ : SNC Z.π (μ.hom ⁻¹' D)) (hW : IsOpen W) (hz : z ∈ W) (h : Set.MapsTo μ.pt W U)
    (hv : ∀ i, WeightNear m (μ.pt z) (v i)) (hs : Function.Surjective (weightMap hv))
    (hi : ∀ᶠ p in punctOn (μ.hom ⁻¹' D) z W,
      LinearIndependent ℂ (fun i => v i (restrictMapOn μ D h p))) :
    letI : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
    ∃! F : HolOs z ⊗[HolOs (μ.pt z)] weightStalk m (μ.pt z) →ₗ[HolOs z]
        weightStalk (V := fun p => V (restrictMapOn μ D h p)) (pullMetric h m) z,
      Function.Injective F ∧ ∀ a g, F (a ⊗ₜ[HolOs (μ.pt z)] g) = a • weightPull m z hD hc h g := by
  let _ : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
  let f : weightStalk m (μ.pt z) →ₛₗ[algebraMap (HolOs (μ.pt z)) (HolOs z)]
      weightStalk (V := fun p => V (restrictMapOn μ D h p)) (pullMetric h m) z :=
    weightPull m z hD hc h
  let w : ι → weightStalk m (μ.pt z) := fun i => ⟨↑(v i), _, hv i, rfl⟩
  have hb : ∀ x : weightStalk m (μ.pt z), ∃ u : ι → HolOs (μ.pt z), ∑ i, u i • w i = x := hs
  have he := weightMap_injective hZ hW hz (fun i => (hv i).pullback hD hc h) hi
  refine ⟨scalarExtension f, ⟨scalarExtension_injective f w hb ?_, scalarExtension_tmul f⟩,
    fun G hG => scalarExtension_unique f G hG.2⟩
  exact he

/-- A dual family used only *downstairs* supplies both generation and the
independence needed upstairs. Its pullback need not have sub-polar growth. -/
theorem stalk_tensor_inclusion [DecidableEq ι]
    {m' : (p : OffOn D U) → (ι → ℂ) →ₗ[ℂ] V p}
    {w : ι → OffOn D U → ι → ℂ} {d : ι → (p : OffOn D U) → V p →L[ℂ] ℂ}
    (hD : SNC Y.π D) (hZ : SNC Z.π (μ.hom ⁻¹' D)) (hU : IsOpen U) (hW : IsOpen W)
    (hz : z ∈ W) (h : Set.MapsTo μ.pt W U) (a : Equation D (μ.pt z))
    (hw : ∀ i, ZeroWeight m' (w i))
    (hd : ∀ᶠ p in punctOn D (μ.pt z) U, ∀ i j, d i p (m' p (w j p)) = if i = j then 1 else 0)
    (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in punctOn D (μ.pt z) U,
      ‖d i p‖ ≤ B * a.radius p.val.val ^ (-α)) :
    letI : Algebra (HolOs (μ.pt z)) (HolOs z) := (localPull μ z).toAlgebra
    ∃! F : HolOs z ⊗[HolOs (μ.pt z)] weightStalk m' (μ.pt z) →ₗ[HolOs z]
        weightStalk (V := fun p => V (restrictMapOn μ D h p)) (pullMetric h m') z,
      Function.Injective F ∧ ∀ b g, F (b ⊗ₜ[HolOs (μ.pt z)] g) =
        b • weightPull m' z hD.isClosed hD.isCartier h g := by
  apply stalk_tensor_inclusion_of_generators hD.isClosed hD.isCartier hZ hW hz h
    (fun i => (hw i).near (hU.mem_nhds (h hz))) (weightMap_surjective hD hU (h hz) a hw hd hb)
  apply (punctOn_map μ D z h).eventually (p := fun p => LinearIndependent ℂ (fun i => w i p))
  filter_upwards [hd] with p hp
  apply Fintype.linearIndependent_iff.mpr
  intro u hu i
  have he := congrArg (m' p) hu
  simp only [map_sum, map_smul, map_zero] at he
  rw [← dualFrame_eval (v := fun j => m' p (w j p)) (d := fun i => d i p) hp u i, he, map_zero]
end Geometric

#print axioms scalarExtension_injective
#print axioms stalk_tensor_inclusion_of_generators
#print axioms stalk_tensor_inclusion
end Positive.Active.Deng
end
