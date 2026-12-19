import TestEtale54Window
import TestComponent54On

/-! # Complex window on the prescribed open, or the original chart obstruction -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Whole.Seven44
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 850000
namespace Positive.TheoremSix.Isolated.Etale54
open Normal46 AtlasAction.ArithmeticStage Positive.Whole.Component52
open scoped ENat
variable {S X M Y : Scheme.{0}} {D : Atlas S} {b : Sp ℂ ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {π : X ⟶ Sp ℂ} {a : X ⟶ D.U}

/-- Keep both the given action `B` on the modification and the exact open `O`.
Only the sheet branch needs density upstairs and equivariance of `p`. -/
theorem window_on_or_failure [GroupoidLaws D] [IsAffine R.U]
    [IsAffine X] [AlgebraicGeometry.IsReduced X] [IsSFT π]
    (e : π ≫ b = a ≫ D.p) [IsClosedImmersion (pullback.lift π a e)]
    (P : RelativeScalarAtlas D b J) (C : AtlasAction D a π)
    (pos : 0 < topologicalKrullDim X)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J)
    (O : X.Opens) (sub : O ≤ π.smoothLocus) (ds : Dense (O : Set X)) (sat : C.Saturated O)
    (p : M ⟶ X) [IsIso (p ∣_ O)]
    [IsProjective p] (hn : nnNormal M)
    {σ : Y ⟶ Sp ℂ} [Smooth σ] (f : Y ⟶ J.obj.X) (wf : f ≫ J.obj.π = σ)
    (m : M ⟶ Y) (wm : m ≫ σ = p ≫ π) (eq : m ≫ f ≫ P.u = p ≫ a)
    (hd : Dense ((p ⁻¹ᵁ O : M.Opens) : Set M))
    {aM : M ⟶ D.U} {B : AtlasAction D aM (p ≫ π)} (hb : B.Equivariant C p) :
    ComplexWindow B (p ⁻¹ᵁ O) ∨ FailedWindow J (topologicalKrullDim X) := by
  rcases Component52.sheet_on_or_failure e P C pos dim hp O sub ds sat p hn f wf m wm eq with
    h | fail
  · have := IsProjective.isProper p
    have : IsSFT (p ≫ π) := {}
    exact Or.inl (window_on_of_target_sheet sat hn hd hb h)
  · exact Or.inr fail

#print axioms window_on_or_failure
end Positive.TheoremSix.Isolated.Etale54
end
