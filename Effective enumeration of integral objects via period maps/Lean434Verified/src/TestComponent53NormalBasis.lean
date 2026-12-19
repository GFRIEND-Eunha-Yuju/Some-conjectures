import TestComponent53Puncture

/-! # The return-sheaf neighbourhood condition on a normal complex base
Only the dense open is assumed smooth.  No resolution compatible with arrows
is needed: the resolution is used to verify a topological property of the base. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.Whole Positive.TheoremSix
open Positive.TheoremSix.Isolated Normal52.Return
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} [IsSFT ρ] [IsQuasiProjective ρ]
  {T O A : SchFT ℂ} [Smooth T.π]

theorem normal_intersection (hn : nnNormal Y) (j : T.X ⟶ Y) [IsOpenImmersion j]
    [IsDominant j] (wj : j ≫ ρ = T.π) {U : Set (ρ.An s₀)} (ho : IsOpen U)
    (hu : _root_.IsConnected U) : _root_.IsConnected (j.an wj ⁻¹' U) := by
  have hs : Smooth (j ≫ ρ) := by rw [wj]; infer_instance
  obtain ⟨M,p,hp,_⟩ := resolve_open j ρ hs j.denseRange
  let f := p.an (s := s₀) hp.over
  obtain ⟨_,_,pr,sur,_,dense⟩ := analytic_resolution hp s₀ j.denseRange
  have con := connected_preimage pr.isClosedMap (KltFibre.connected_of_normal hp j.denseRange hn) hu
  have eq : f ⁻¹' locus j ρ s₀ = (M.π.anSupport s₀) ⁻¹' range M.j := by
    ext x
    change x.val.support ∈ p ⁻¹' Set.range j ↔ x.val.support ∈ Set.range M.j
    rw [hp.preimage]
  have sm : ∀ y : M.π.An s₀, ∀ W ∈ 𝓝 y, ∃ V : Set (M.π.An s₀),
      IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧ _root_.IsConnected (V ∩ f ⁻¹' locus j ρ s₀) := by
    intro y W hw
    obtain ⟨V,hV,hy,le,_,hc⟩ := Comparison50.punctured_charts
      M.j.isOpenEmbedding.isOpen_range M.dense y hw
    exact ⟨V,hV,hy,le,by rw [eq]; exact hc⟩
  have hit := connected_on_dense dense sm (ho.preimage pr.continuous) con
  have him : _root_.IsConnected (f '' (f ⁻¹' U ∩ f ⁻¹' locus j ρ s₀)) :=
    hit.image f pr.continuous.continuousOn
  rw [← preimage_inter,image_preimage_eq _ sur] at him
  have emb := j.isOpenEmbedding_an (s := s₀) wj
  have h : _root_.IsConnected (j.an wj '' (j.an wj ⁻¹' U)) := by
    rw [image_preimage_eq_inter_range,j.range_an_support wj]
    exact him
  exact ⟨h.nonempty.of_image,emb.isEmbedding.isInducing.isPreconnected_image.mp h.isPreconnected⟩

theorem normal_basis (hn : nnNormal Y) (j : T.X ⟶ Y) [IsOpenImmersion j]
    [IsDominant j] (wj : j ≫ ρ = T.π) : Basis (j.an (s := s₀) wj) := by
  have : LocallyPathConnectedSpace (ρ.An s₀) := ret_ratPt_locallyPathConnected (⟨Y,ρ⟩ : SchFT ℂ)
  intro x W hx
  let V : Opens (ρ.An s₀) := ⟨connectedComponentIn (W : Set _) x,W.isOpen.connectedComponentIn⟩
  refine ⟨V,mem_connectedComponentIn hx,connectedComponentIn_subset _ _,Or.inr ⟨?_,?_⟩⟩
  · exact normal_intersection hn j wj V.isOpen (isConnected_connectedComponentIn_iff.mpr hx)
  · rw [j.range_an_support wj]
    exact fun z _ ↦ ρ.dense_anSupport_open s₀ j.isOpenEmbedding.isOpen_range j.denseRange z

#print axioms normal_basis

#print axioms normal_intersection
end Positive.Whole.Component52
end
