import TestComponent54Dense

/-! # Constructing the action on the reduced arithmetic ambient fibre
Only the universal arrow scheme has to be reduced. The action laws and
comparison equivariance refer to arbitrary test schemes. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open AtlasReduction
variable {S Z X : Scheme.{0}} {D : Atlas S} {K : Type} [Field K] {b : Sp K ⟶ S}
  {a : X ⟶ D.U} {π : X ⟶ Sp K}

/-- Saturation is lifted on the universal arrow via its étale target. -/
theorem reduced_ambient_action [GroupoidLaws D] (s : IsPullback π a b D.p) :
    Nonempty (AtlasAction D (ι X ≫ a) (ι X ≫ π)) := by
  let j := ι X
  let r := pullback.fst D.t (j ≫ a)
  let t := pullback.snd D.t (j ≫ a)
  have eq : (t ≫ j ≫ π) ≫ b = (r ≫ D.s) ≫ D.p := by
    have w : r ≫ D.t = t ≫ j ≫ a := pullback.condition
    rw [Category.assoc,Category.assoc,s.w,Category.assoc r,D.over,← Category.assoc r D.t,w]
    simp only [Category.assoc]
  have : AlgebraicGeometry.IsReduced (pullback D.t (j ≫ a)) := Smooth.isReduced t
  obtain ⟨l,hl⟩ := exists_lift (s.lift (t ≫ j ≫ π) (r ≫ D.s) eq)
  refine atlasAction_of_saturated D _ _ ?_ ((nodeSaturated_iff D _ _).mpr ⟨l,?_,?_⟩)
  · intro P x y ha hp
    apply (cancel_mono (ι X)).mp
    apply s.hom_ext <;> rw [Category.assoc, Category.assoc] <;> assumption
  · rw [← Category.assoc,hl,s.lift_fst]
  · rw [← Category.assoc,hl,s.lift_snd]

/-- The finite comparison map and both of its coordinates come from
    the given closed node, not from an assumed equivariant lifting. -/
theorem node_to_reduction [AlgebraicGeometry.IsReduced Z]
    (s : IsPullback π a b D.p) {c : Z ⟶ D.U} {z : Z ⟶ Sp K}
    (e : z ≫ b = c ≫ D.p) [IsClosedImmersion (pullback.lift z c e)]
    (A : AtlasAction D c z) (B : AtlasAction D (ι X ≫ a) (ι X ≫ π)) :
    ∃ i : Z ⟶ red X, IsClosedImmersion i ∧ i ≫ ι X ≫ a = c ∧ i ≫ ι X ≫ π = z ∧ A.Equivariant B i := by
  let u := pullback.lift z c e ≫ s.isoPullback.inv
  obtain ⟨i,hi⟩ := exists_lift u
  have : IsClosedImmersion (i ≫ ι X) := by rw [hi]; unfold u; infer_instance
  have h₁ : i ≫ ι X ≫ a = c := by
    rw [← Category.assoc,hi]; unfold u; rw [Category.assoc,s.isoPullback_inv_snd,pullback.lift_snd]
  have h₂ : i ≫ ι X ≫ π = z := by
    rw [← Category.assoc,hi]; unfold u; rw [Category.assoc,s.isoPullback_inv_fst,pullback.lift_fst]
  refine ⟨i,IsClosedImmersion.of_comp i (ι X),h₁,h₂,?_⟩
  intro P r x y h
  obtain ⟨et,es,eb⟩ := A.ends h
  refine ⟨by rw [Category.assoc,h₁,et],?_⟩
  apply (cancel_mono (ι X)).mp
  apply s.hom_ext
  · simp only [Category.assoc,B.over,pullback.lift_snd_assoc,h₂,eb]
  · simp only [Category.assoc,B.source,pullback.lift_fst_assoc,h₁,es]

#print axioms reduced_ambient_action
#print axioms node_to_reduction
end Positive.Whole.Component52
end
