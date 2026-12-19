import DengActiveRange
import DengWeightColumns
import DengFactorArrow

/-! # Local divisibility in a centred weight chart suffices for global descent

The chart tested at a boundary point may depend on the point. We do not
need any uniform choice of axes on the whole of a chart or its overlaps. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000
namespace Positive.Active.Deng.BlockRead.WeightChart
open AlgebraicBlocks
variable {Y : SchFT ℂ} {D E : Set Y.X} {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    {P B : ModSh.{0,0,0} (HolSheaf Y.ratPt)} (s : D ⊆ E) (hD : SNC Y.π D) (hE : SNC Y.π E)
    (C : WeightChart E P B V W)
local notation "Ω" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π E)

def DividesAt (D : Set Y.X) (hE : SNC Y.π E) (C : WeightChart E P B V W) (x : Y.ratPt) : Prop :=
  ∀ j i, ∀ k ∈ ordinaryAxes D x.val.support (fun k => C.w k x.val.support),
    (Y.π.anHolMap cxPt) x (C.w k x.val.support) ∣ HolSheaf.germ (C.coeff hE j i k) x

include hD in
theorem column_range (x : Y.ratPt) (hx : x ∈ C.U) (hd : C.DividesAt D hE x) (j : Fin C.r) :
    (C.matrix hE).map x (C.u j x) ∈ LinearMap.range (activeTensor s B x) := by
  obtain ⟨b,hb⟩ := C.bv x hx
  rw [show (C.matrix hE).map x (C.u j x) = logColumn hE C.w C.v (C.coeff hE j) x
      from (C.matrix hE).map_v hx j]
  exact (logColumn_mem_activeTensor_range_iff s hD hE (C.locus hx).2 B b C.w C.v
    (C.coeff hE j) (fun _ => rfl) hb).mpr (hd j)

variable (T : Y.ratPt → WeightChart E P B V W)

include hD in
theorem arrow_range (hv : (B.tensor Ω).VB) (hc : ∀ x, ∃ i, x ∈ (T i).U)
    (ho : LocalMatrix.Compatible (fun i => (T i).matrix hE) E)
    (hm : ∀ x, x ∈ (T x).U) (hd : ∀ x, (T x).DividesAt D hE x) :
    (LocalMatrix.arrow (fun i => (T i).matrix hE) hE hv hc ho).glue.range ≤
      (activeTensor s B).range := by
  apply LocalArrow.range_of_basis
  intro x
  obtain ⟨b,hb⟩ := (T x).bu x (hm x)
  refine ⟨_,b,fun j => ?_⟩
  rw [hb j, (LocalMatrix.arrow (fun i => (T i).matrix hE) hE hv hc ho).glue_eq x x (hm x)]
  exact (T x).column_range s hD hE x (hm x) (hd x) j

#print axioms column_range
#print axioms arrow_range
end Positive.Active.Deng.BlockRead.WeightChart
end
