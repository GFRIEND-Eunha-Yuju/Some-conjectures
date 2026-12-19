import DengWindowRead

/-! # Positivity after projection of a weight block

The source sheaf can be larger than the successive quotient. The rank test
and the pulled-back Gram form use the same projection, including at the top. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.SatSingular.GramBound
open Higgs.Plucker KernelSym TorsionDet GramTransition SatPositive Kahler BlockRead GramImage
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 500000
set_option autoImplicit false
open GradedFrame
variable {Z : SchFT ℂ} {D : Set Z.X} {k : ℕ} (R : GeneralSNC.Descent.System D k)
    {P Q : R.bundle.Sub} (a : P ≤ Q)
section Marked
variable [IsIntegral Z.X] [Smooth Z.π] {E N L K : ModSh.{0,0,0} Z.X.𝒪}
    {l t r : ℕ} {A : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Z.ratPt)} {d : AnalyticMaps A K}
    {θ : N.Hom (L.tensor K)} (W : Matched A d t θ) (u : (A W.index).Hom (subquotient a))
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {U : Type} (m : U → Model V) (p : ℤ)
    (j : E.Hom N) (S : N.Sub) (hE : E.FT) (hr : genericRank E = r) (hN : N.VB)
local notation "J₁" => projectedRead R a u
local notation "g₀" => plucker Z.π hE hr hN j
local notation "φ₀" => weight W.u (J₁) (g₀)
local notation "A₀" => (detLine Z.π hE hr)⁻¹

/-- A fibre rank test on the actual projected image now suffices for both
parts of the metric criterion.  No analytic basis is chosen on a stratum. -/
theorem projected_weight (hj : j.range = S) (hk : S ≤ θ.ker)
    (hi : ProjectedRank R a u W.u S r)
    (hm : ∀ x : Off D, MarkedAt m x p (outgoing A d W.index)
      (fun z v w ↦ inner ℂ ((J₁) z v) ((J₁) z w))) :
    (∀ y : Z.ratPt, y.val.support ∉ D → Good (frames (Z.holLine cxPt A₀)) (φ₀) y) ∧
      SlowAtEdge D (A₀) (φ₀) := by
  exact marked_weight R Q.subtype (GradedFrame.project a)
    (ModSh.Sub.inclusion a).range.mkQ_surjective W u m p j S hE hr hN hj hk hi hm

#print axioms projected_weight
end Marked
end Positive.Active.Deng.SatSingular.GramBound
end
