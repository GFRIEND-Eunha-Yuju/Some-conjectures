import PMRoute42

/-! # The selected compactified sheet has the dimension of the original patch

Check: `bash work/bridge42/test.sh TestSheetDim45`.
-/

open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
set_option autoImplicit false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection
attribute [local instance] discreteGL discreteGL_spec

namespace SelectedFrame.Restriction
open GriffithsPatch
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {r : F.Restriction} {W : WindowCompletion P.O} {D : W.T.X.Line} {l : ℕ}

/-- The same irreducible component maps étale to the patch and by an open
immersion to the compactification. Neither the twist nor its length is restricted. -/
theorem Twisted.sheet_dim (T : r.Twisted W D l) :
    topologicalKrullDim T.B.Z.X = topologicalKrullDim P.O.X := by
  have := P.sm
  have := P.irr
  have := Smooth.isReduced P.O.π
  have := isIntegral_of_irreducibleSpace_of_isReduced P.O.X
  have := T.B.irr
  have := T.B.inc
  have := T.B.smooth
  have := T.B.integral
  have := T.B.et
  exact (Resolved.etale_dim T.B.w).symm.trans (Resolved.etale_dim (T.B.v ≫ T.π))

#check Twisted.sheet_dim
#print axioms Twisted.sheet_dim
end SelectedFrame.Restriction
end Positive.Active
