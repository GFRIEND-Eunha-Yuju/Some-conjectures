import PMFinite42
import PMSlice42
import PMZero42

/-! # Algebraization of arbitrary holomorphic bundles in pure dimension

Dimension induction is on the projective variety, not on the bundle rank.
At the successor step `finH1_of_vb` is applied before constructing any
algebraic model. Only the bundle on a smooth proper slice uses the induction
hypothesis. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Numerical
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Proper
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 7000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng.AlgebraicBlocks.CartierSlice
open FinitePresent VBAlgebraize
variable {Y : SchFT ℂ} [IsProjective Y.π] [Smooth Y.π]
    {F : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
attribute [local instance] IsProjective.isProper

theorem span_of_vb {d : ℕ} (hd : Pure Y.π d) (hv : F.VB) :
    ∀ x, lineSpan F x = ⊤ := by
  induction d generalizing Y with
  | zero => exact span_dim_zero hd hv
  | succ d ih =>
    refine (seed_of_lower_dim hd hv (finH1_of_vb hv) ?_).span hv
    intro Z _ _ i _ hZ
    exact ih hZ (((holRestrict i).isBC_unitMod F).vb hv)

theorem model_of_vb {d : ℕ} (hd : Pure Y.π d) (hv : F.VB) :
    ∃ M : ModSh.{0,0,0} Y.X.𝒪, M.FP ∧ Nonempty (((Y.π.anHolMap cxPt).pullMod M).Equiv F) :=
  (model_iff hv).mpr (span_of_vb hd hv)

theorem realization_of_vb {d : ℕ} (hd : Pure Y.π d) (hv : F.VB) : Nonempty (Realization F) := by
  obtain ⟨M,hM,⟨e⟩⟩ := model_of_vb hd hv
  exact ⟨ofEquiv hM e hv⟩

#print axioms span_of_vb
#print axioms model_of_vb
#print axioms realization_of_vb
end Positive.Active.Deng.AlgebraicBlocks.CartierSlice
end
