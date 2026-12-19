import TestKlt50Paths

/-! # Neighbourhoods for return germs on a dominant open immersion

Use the connected intersection in a smooth analytic chart. On pulling it
back by the analytic embedding one gets the actual inverse image needed by
the sheaf of lifts, not just a connected set of points in the ambient space.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.TheoremSix.Comparison50
namespace Positive.Whole.Split52
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A simply connected neighbourhood with connected inverse image. No
separatedness, affineness or global dimension bound on the source is used. -/
theorem connected_an_basis {K : Type} [Field K] {X Y : Scheme.{0}}
    {ρ : Y ⟶ Sp K} [Smooth ρ] {τ : X ⟶ Sp K}
    (j : X ⟶ Y) (wj : j ≫ ρ = τ) [IsOpenImmersion j] [IsDominant j]
    {s : (Sp K).pt ℂ} (x : ρ.An s) (W : Opens (ρ.An s)) (hx : x ∈ W) :
    ∃ U : Opens (ρ.An s), x ∈ U ∧ U ≤ W ∧ IsSimplyConnected (U : Set (ρ.An s)) ∧
      _root_.IsConnected (j.an wj ⁻¹' (U : Set (ρ.An s))) ∧
      (U : Set (ρ.An s)) ⊆ closure (range (j.an wj)) := by
  have op := j.isOpenEmbedding.isOpen_range
  obtain ⟨V,hV,hxV,sub,sc,con⟩ := punctured_charts op j.denseRange x (W.isOpen.mem_nhds hx)
  have he := j.isOpenEmbedding_an (s := s) wj
  have him : _root_.IsConnected (j.an wj '' (j.an wj ⁻¹' V)) := by
    rw [image_preimage_eq_inter_range,j.range_an_support wj]
    exact con
  refine ⟨⟨V,hV⟩,hxV,sub,sc,?_,?_⟩
  · exact ⟨him.nonempty.of_image,he.isEmbedding.isInducing.isPreconnected_image.mp him.isPreconnected⟩
  · rw [j.range_an_support wj]
    exact fun y _ ↦ ρ.dense_anSupport_open s op j.denseRange y

local notation "s₀" => Sp.pt (RingHom.id ℂ)

/-- The explicit `Basis` predicate for the complex open. Dominance always
provides the nonempty alternative, even at a point of the boundary. -/
theorem return_basis {Y : Scheme.{0}} {ρ : Y ⟶ Sp ℂ} [Smooth ρ] {T : SchFT ℂ}
    (j : T.X ⟶ Y) (wj : j ≫ ρ = T.π) [IsOpenImmersion j] [IsDominant j] :
    ∀ (x : ρ.An s₀) (W : Opens (ρ.An s₀)), x ∈ W →
      ∃ U : Opens (ρ.An s₀), x ∈ U ∧ U ≤ W ∧
        (IsEmpty ↥(j.an wj ⁻¹' (U : Set (ρ.An s₀))) ∨
          (_root_.IsConnected (j.an wj ⁻¹' (U : Set (ρ.An s₀))) ∧
           (U : Set (ρ.An s₀)) ⊆ closure (range (j.an wj)))) := by
  intro x W hx
  obtain ⟨U,hu,le,_,hc,hd⟩ := connected_an_basis j wj x W hx
  exact ⟨U,hu,le,.inr ⟨hc,hd⟩⟩

#print axioms connected_an_basis
#print axioms return_basis
end Positive.Whole.Split52
end
