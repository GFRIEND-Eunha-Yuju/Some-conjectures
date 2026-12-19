import DengSheetOpen

noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.inc

namespace SheetModel
variable {O A : SchFT ℂ} {W : WindowCompletion O} {π : A ⟶ O} {m : ℕ}
  {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ W.T}, Arc μ (Set.range W.j.hom)ᶜ → Prop}
  (D : SheetModel π W.j test m)

private theorem exists_sheetInv :
    ∃ f : C(Off (D.μ.hom ⁻¹' W.edge), D.C.ratPt),
      (∀ p, HolAt f p) ∧ ∀ p, D.w.pt (f p) = p.val := by
  have edge : D.μ.hom ⁻¹' W.edge = (Set.range D.w.hom)ᶜ := complement_of_square D.square
  have := D.inc
  have lift : ∀ p : Off (D.μ.hom ⁻¹' W.edge), ∃ t, D.w.pt t = p.val := by
    intro p
    apply (D.w.mem_range_analytic_pt p.val).mpr
    exact not_not.mp fun h => p.property (edge.symm.subset h)
  choose f hf using lift
  have hol : ∀ p, HolAt f p := by
    intro p
    obtain ⟨d,hd,ed⟩ := D.w.exists_regAt_lift
      (show HolAt (fun q : Off (D.μ.hom ⁻¹' W.edge) => q.val) p from regAt_subtype_val)
      ⟨f p,hf p⟩
    apply hd.congr
    filter_upwards [ed] with q hq
    exact (D.w.isOpenEmbedding_pt _).injective (hq.trans (hf q).symm)
  exact ⟨⟨f,continuous_iff_continuousAt.mpr fun p => (hol p).continuousAt⟩,hol,hf⟩

/-- Invert the open immersion off the full inverse image of the base boundary,
not merely off the selected components. -/
def sheetInv : C(Off (D.μ.hom ⁻¹' W.edge), D.C.ratPt) := D.exists_sheetInv.choose

theorem sheetInvHol (p : Off (D.μ.hom ⁻¹' W.edge)) : HolAt D.sheetInv p :=
  D.exists_sheetInv.choose_spec.1 p

theorem sheetInv_active (p : Off (D.μ.hom ⁻¹' W.edge)) :
    (D.activeOpen (D.sheetInv p)).val = p.val :=
  D.exists_sheetInv.choose_spec.2 p

theorem sheetInv_base (p : Off (D.μ.hom ⁻¹' W.edge)) :
    D.baseOpen (D.sheetInv p) = restrictMap D.μ W.edge p :=
  Subtype.ext ((D.base_square _).trans (congrArg D.μ.pt (D.sheetInv_active p)))

#print axioms sheetInvHol
#print axioms sheetInv_active
#print axioms sheetInv_base

end SheetModel
end Positive.Active
end
