import DengActiveMatrix
import DengWeightArrow

/-! # The unique smaller-boundary differential and its entries

The output includes the equality on the full sheaf, not just equality on
interior fibres. The entire construction allows different ranks in the charts. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000
namespace Positive.Active.Deng.BlockRead
open AlgebraicBlocks
variable {Y : SchFT ℂ} {D E : Set Y.X} {P B : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    (s : D ⊆ E)
local notation "Ω" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π E)
local notation "Ω₀" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)

structure ActiveLift (s : D ⊆ E) (t : LocalArrow P (B.tensor Ω)) where
  small : LocalArrow P (B.tensor Ω₀)
  lift : (activeTensor s B).comp small.glue = t.glue

variable {t : LocalArrow P (B.tensor ((Y.π.anHolMap cxPt).pullMod (logCotangent Y.π E)))}

theorem ActiveLift.unique (hD : SNC Y.π D) (hE : SNC Y.π E) (hB : B.VB)
    (a b : ActiveLift (Y := Y) (D := D) (E := E) (P := P) (B := B) s t) : a.small.glue = b.small.glue := by
  refine ModSh.Hom.ext (funext fun x => LinearMap.ext fun y =>
    activeTensor_injective s hD hE B hB x ?_)
  exact congrArg (fun w => w.stalk x y) (a.lift.trans b.lift.symm)

theorem ActiveLift.apply (a : ActiveLift (Y := Y) (D := D) (E := E) (P := P) (B := B) s t) (x : Y.ratPt) (u : P x) :
    activeTensor s B x (a.small.glue x u) = t.glue x u :=
  congrArg (fun w => w.stalk x u) a.lift

theorem ActiveLift.range (a : ActiveLift (Y := Y) (D := D) (E := E) (P := P) (B := B) s t) : t.glue.range ≤ (activeTensor s B).range := by
  apply (t.glue.range_le_iff _).mpr
  exact fun x u => ⟨_,ActiveLift.apply s a x u⟩

namespace WeightChart
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (hD : SNC Y.π D) (hE : SNC Y.π E)
    (T : Y.ratPt → WeightChart E P B V W)
    (hc : ∀ x, ∃ i, x ∈ (T i).U)
    (ho : LocalMatrix.Compatible (fun i => (T i).matrix hE) E)

def activeLift (hD : SNC Y.π D) (hm : ∀ x, x ∈ (T x).U) (hd : ∀ x, (T x).DividesAt D hE x) :
    ActiveLift s (LocalMatrix.arrow (fun i => (T i).matrix hE) hE
      ((target_vb T hc).tensor (logPull_vb hE)) hc ho) := by
  let hv := (target_vb T hc).tensor (logPull_vb hE)
  let a := LocalMatrix.arrow (fun i => (T i).matrix hE) hE hv hc ho
  have hi := activeTensor_injective s hD hE B (target_vb T hc)
  have hr := arrow_range s hD hE T hv hc ho hm hd
  exact ⟨a.factor (activeTensor s B) hi hr, a.factor_glue (activeTensor s B) hi hr⟩

end WeightChart
#print axioms ActiveLift.unique
#print axioms ActiveLift.apply
#print axioms ActiveLift.range
#print axioms WeightChart.activeLift
end Positive.Active.Deng.BlockRead
end
