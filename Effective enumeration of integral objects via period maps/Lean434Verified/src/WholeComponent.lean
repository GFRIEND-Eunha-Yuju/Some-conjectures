import WholeOpenAction
import WholeOpenImage
import SaturatedPart
import WholeNormalModification
import WholePositiveNode

/-! # A positive-dimensional action component (§4.2)

An action component need not be connected as a scheme. We minimize among all
nonempty saturated clopens, then check connectedness on the actual restriction
of the action. The choice of the part uses only the Noetherian topology.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive.Whole
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace AtlasAction

variable {S B X : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ B}
  (A : AtlasAction D a π) {U : X.Opens}

/-- A saturated open of the restricted action is saturated in the ambient
scheme. Unlike `Equivariant.saturated_image`, this needs no `GroupoidLaws`:
every arrow with target in `U` lifts to the target pullback. -/
theorem saturated_image_restrictOpen (hU : A.Saturated U) {W : U.toScheme.Opens}
    (hW : (A.restrict hU).Saturated W) : A.Saturated (U.ι ''ᵁ W) := by
  let t := pullback.snd D.t a
  let k := actionPullbackMap D.t a U.ι rfl
  have he : k ⁻¹ᵁ A.act ⁻¹ᵁ (U.ι ''ᵁ W) = k ⁻¹ᵁ t ⁻¹ᵁ (U.ι ''ᵁ W) := by
    unfold k t
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← A.openTransport_ι hU,
      actionPullbackMap_snd, Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage,
      Scheme.Hom.preimage_image_eq]
    exact hW.preimage_eq ((A.carries_restrict_iff hU).mpr (A.openTransport_carries hU))
  apply SetLike.ext
  intro z
  by_cases hz : t z ∈ U
  · have hr : z ∈ Set.range (pullback.fst t U.ι) := by
      rw [Scheme.Pullback.range_fst, U.range_ι]
      exact hz
    obtain ⟨w, rfl⟩ := hr
    rw [← (actionPullbackMap_square D.t a U.ι rfl).isoPullback_inv_fst, Scheme.Hom.comp_apply]
    exact SetLike.ext_iff.mp he _
  · have hz' : A.act z ∉ U := fun h => hz ((SetLike.ext_iff.mp hU z).mp h)
    exact iff_of_false (fun h => hz' (U.ι_image_le W h)) (fun h => hz (U.ι_image_le W h))

/-- Connectedness relative to the action, not to the underlying scheme alone. -/
def SaturatedConnected : Prop :=
  Nonempty X ∧ ∀ W : X.Opens, IsClopen (W : Set X) → A.Saturated W → W = ⊥ ∨ W = ⊤

/-- Minimality includes zero-dimensional saturated clopens. -/
structure IsComponent (V : X.Opens) : Prop where
  clopen : IsClopen (V : Set X)
  nonempty : (V : Set X).Nonempty
  saturated : A.Saturated V
  minimal : ∀ W : X.Opens, IsClopen (W : Set X) → A.Saturated W → W ≤ V →
    (W : Set X).Nonempty → W = V

/-- Follow a point above a strict chain of irreducible closed sets. Its least
saturated clopen neighbourhood retains positive dimension. -/
theorem exists_positive_component [TopologicalSpace.NoetherianSpace X]
    (hd : 0 < topologicalKrullDim X) :
    ∃ V : X.Opens, A.IsComponent V ∧ 0 < topologicalKrullDim V.toScheme := by
  obtain ⟨C, hc, hn, hs, hp, hm⟩ :=
    Active.exists_positive_saturated_clopen A.act (pullback.snd D.t a) hd
  let V : X.Opens := ⟨C, hc.isOpen⟩
  refine ⟨V, ⟨hc, hn, SetLike.ext hs, ?_⟩, hp⟩
  intro W hw hsw hle hne
  exact TopologicalSpace.Opens.ext (hm _ hw (SetLike.ext_iff.mp hsw) hle hne)

namespace IsComponent

variable {A} (h : A.IsComponent U)

include h in
theorem closed : IsClosedImmersion U.ι := by
  apply IsClosedImmersion.of_isPreimmersion
  rw [U.range_ι]
  exact h.clopen.isClosed

/-- The component carries the restriction of the given action. -/
def action : AtlasAction D (U.ι ≫ a) (U.ι ≫ π) := A.restrict h.saturated

theorem equivariant : h.action.Equivariant A U.ι := A.restrict_equivariant h.saturated

/-- Even a clopen given only on the component and saturated for its own
arrows must be trivial. -/
theorem connected : h.action.SaturatedConnected := by
  have : IsClosedImmersion U.ι := h.closed
  refine ⟨h.nonempty.to_subtype, ?_⟩
  intro W hw hW
  by_cases hn : (W : Set U.toScheme).Nonempty
  · right
    have hc : IsClopen (↑(U.ι ''ᵁ W) : Set X) := by
      rw [Scheme.Hom.coe_image]
      exact ⟨U.ι.isClosedMap _ hw.isClosed, U.ι.isOpenMap _ hw.isOpen⟩
    have he := h.minimal _ hc (A.saturated_image_restrictOpen h.saturated hW)
      (U.ι_image_le W) (hn.image U.ι)
    rw [← U.ι.preimage_image_eq W, he, U.ι_preimage_self]
  · exact Or.inl (TopologicalSpace.Opens.coe_eq_empty.mp (Set.not_nonempty_iff_eq_empty.mp hn))

end IsComponent
end AtlasAction

namespace NormalModification

attribute [local instance] NormalModification.qc

variable {F : Type} [Field F] {S Z : Scheme.{0}} {D : Atlas S}
  {a : Z ⟶ D.U} {π : Z ⟶ Sp F} {A : AtlasAction D a π} (M : NormalModification A)
local notation "p" => M.O.ι.fromNormalization
local notation "N" => M.O.ι.normalization

/-- Select on the normalization itself, using positivity of the original node.
The isomorphism locus pulls back to a dense saturated open of this component. -/
theorem exists_positive_component [AlgebraicGeometry.IsNoetherian Z]
    (hd : 0 < topologicalKrullDim Z) :
    ∃ (U : M.O.ι.normalization.Opens) (h : M.action.IsComponent U),
      0 < topologicalKrullDim U.toScheme ∧ nnNormal U.toScheme ∧ h.action.SaturatedConnected ∧
      h.action.Saturated (U.ι ⁻¹ᵁ (p ⁻¹ᵁ M.O)) ∧ Dense (↑(U.ι ⁻¹ᵁ (p ⁻¹ᵁ M.O)) : Set U.toScheme) := by
  have : IsFinite p := M.finite
  have : Surjective p := M.onto
  have : IsLocallyNoetherian N := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace N := QuasiCompact.compactSpace_of_compactSpace p
  have : AlgebraicGeometry.IsNoetherian N := {}
  obtain ⟨U, h, hu⟩ := M.action.exists_positive_component (positive_of_dominant_finite p hd)
  have hi : h.action.Equivariant M.action U.ι := h.equivariant
  have hp : M.action.Equivariant A p := M.equivariant
  exact ⟨U, h, hu, Active.nnNormal_of_open U.ι M.normal, h.connected,
    hi.saturated_preimage (hp.saturated_preimage M.stable),
    (Active.norm_dense M.O).preimage U.ι.isOpenMap⟩

end NormalModification

#print axioms AtlasAction.saturated_image_restrictOpen
#print axioms AtlasAction.exists_positive_component
#print axioms AtlasAction.IsComponent.closed
#print axioms AtlasAction.IsComponent.equivariant
#print axioms AtlasAction.IsComponent.connected
#print axioms NormalModification.exists_positive_component

end
end Positive.Whole
