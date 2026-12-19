import TestComponent52Centre
import TestComponent52Resolve

/-! # An arithmetic modification dominating a projective model over a split bad locus

The graph ideal itself need not be supported on the singular locus. Remove
its Cartier factor before taking an invariant multiple. No action is required
on the projective target, and no smoothness of the new modification is used. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace Bridge434.Cech
open AlgebraicGeometry.Scheme.IdealSheafData OAI.NumberTheory.Transcendence
open Positive.Whole.Prod49 Positive.TheoremSix Q478.Res.Glue
open Positive.Whole.IsolatedCentre
namespace Positive.Whole.AtlasAction.ArithmeticStage
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {X Y S : Scheme.{0}} [AlgebraicGeometry.IsReduced X] [IsAffine X]
    {K : IntermediateField ℚ ℂ} {B : Atlas S} [GroupoidLaws B] [QuasiCompact B.t]
    {a : X ⟶ B.U} {π : X ⟶ Sp K} [LocallyOfFiniteType π] [IsSeparated π]
    (A : AtlasAction B a π) {b : Sp K ⟶ S} (e : π ≫ b = a ≫ B.p)

/-- Rationality refers only to arrows above the bad points, not to *all*
closed points, which need not be rational over a number field. -/
def SplitArrows (a : X ⟶ B.U) (π : X ⟶ Sp K) [LocallyOfFiniteType π] : Prop :=
  ∀ r : ↥(pullback B.t a : Scheme.{0}), pullback.snd B.t a r ∉ π.smoothLocus →
    Function.Surjective ((pullback.snd B.t a ≫ π).mapRes r)

include e in
theorem dominates_of_split (hf : (closedPoints X \ (π.smoothLocus : Set X)).Finite)
    (split : SplitArrows a π) (p : Y ⟶ X) [IsProjective p] [IsIso (p ∣_ π.smoothLocus)] :
    ∃ (M : ArithmeticStage A) (f : M.X ⟶ Y), f ≫ p = M.p := by
  let O := π.smoothLocus
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian X := {}
  have := LocallyOfFiniteType.jacobsonSpace π
  obtain ⟨he,hc⟩ := closed_complement O.isOpen hf
  have hd := π.dense_smoothLocus_of_perfectField
  obtain ⟨σ,_,j,hj⟩ := IsProjective.embedding (f := p)
  let u := sectionOver p O
  have hu : u ≫ p = O.ι := (sectionOver_cartesian p O).w.trans (Category.id_comp _)
  obtain ⟨W,h,hw,s,hs,I,hI,hcoords⟩ := Hartogs49Reduced.exists_coords O hd (u ≫ j)
  obtain ⟨hdI,hi,g,hg⟩ := graph_ideal p j u hu h hw s hs I hI hcoords
  obtain ⟨C,hC,hCI⟩ := Dense49.exists_cartier_le I hdI
  have hn : ((residual I C).support : Set X) ⊆ (O : Set X)ᶜ := fun x h hx ↦
    (mem_support_residual_iff_no_nhds hC hCI x).mp h ⟨O,hx,hi⟩
  let G := A.groupoid b e.symm
  have : LocallyOfFiniteType G.p := inferInstanceAs (LocallyOfFiniteType π)
  have : QuasiCompact G.t := inferInstanceAs (QuasiCompact (pullback.snd B.t a))
  have sat : ∀ r : G.R, G.s r ∈ (O : Set X)ᶜ ↔ G.t r ∈ (O : Set X)ᶜ := by
    intro r
    apply not_congr
    change r ∈ A.act ⁻¹ᵁ O ↔ r ∈ pullback.snd B.t a ⁻¹ᵁ O
    rw [show A.act ⁻¹ᵁ O = _ from A.smooth_saturated]
  obtain ⟨J,d,o,hJ⟩ : ∃ J : X.IdealSheafData, residual I C ∣ J ∧ (J.support : Set X) ⊆ (O : Set X)ᶜ ∧ A.StableCentre J := symmetrise_split G (residual I C) he hc hn sat split
  have : IsQuasiProjective (𝟙 X) := IsQuasiProjective.of_isImmersion _
  have := J.isBlowup_π.isIso_restrict O (fun x hx hm ↦ o hm hx)
  have := J.isBlowup_π.isProjective (fg _) (𝟙 X)
  obtain ⟨D,hD⟩ := A.blowup_action J.isBlowup_π hJ
  let f := residualLift hC J.isBlowup_π I.isBlowup_π d ≫ g
  have hc' : f ≫ p = J.π := by rw [show f = _ ≫ g from rfl,Category.assoc,hg,residualLift_fac]
  exact ⟨⟨_,J.π,D,hD,lift_dense J.isBlowup_π hd⟩,f,hc'⟩

#print axioms dominates_of_split
end Positive.Whole.AtlasAction.ArithmeticStage
end
