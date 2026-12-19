import DengWeightArrow

noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 480000
namespace Positive.Active.Deng.BlockRead.WeightChart
open AlgebraicBlocks HodgeAdapter Higgs.Plucker
open Q478.Twelve.CentralPolarization Q478.Twelve.PolarizedDifferential
variable {Y : SchFT ℂ} {D : Set Y.X} {P B : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (hD : SNC Y.π D)
local notation "𝓐" => HolSheaf Y.ratPt
local notation "Ω" => RingSh.Map.pullMod (Y.π.anHolMap cxPt) (logCotangent Y.π D)

variable {ι : Type} (T : ι → WeightChart D P B V W)
    (cover : ∀ x, ∃ i, x ∈ (T i).U)
    (compat : LocalMatrix.Compatible (fun i => (T i).matrix hD) D)

/-- Entry rule for gluing along an interior matrix comparison. -/
theorem matrixArrow_entry (i : ι) (u : OffOn D (T i).U)
    (b : Basis (Fin (T i).t) (𝓐 u.val.val) (B u.val.val)) (he : ∀ k, b k = (T i).v k u.val.val)
    (j : Fin (T i).r) (k l) :
    logEntry hD ((T i).locus u.property).2 b ((LocalMatrix.arrow (fun i => (T i).matrix hD) hD
        ((target_vb T cover).tensor (logPull_vb hD)) cover compat).glue u.val.val
        ((T i).u j u.val.val)) k l = (T i).A l u (Pi.single j 1) k := by
  rw [(LocalMatrix.arrow (fun i => (T i).matrix hD) hD
        ((target_vb T cover).tensor (logPull_vb hD)) cover compat).glue_eq i _ u.property]
  exact (T i).entry hD u b he j k l

#print axioms matrixArrow_entry
end Positive.Active.Deng.BlockRead.WeightChart
end
