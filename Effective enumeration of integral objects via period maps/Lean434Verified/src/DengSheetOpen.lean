import DengBaseLine
import DengMixedCocycle
import DengPluckerPower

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

/-! # The two comparison maps on the actual RET sheet

The left map omits just the selected components. The right map lands in the
complement of the whole boundary on the base. These two complements generally
have different inverse images in the compactification of the sheet. -/
namespace SheetModel
variable {O A : SchFT ℂ} {W : WindowCompletion O} {π : A ⟶ O} {m : ℕ}
  {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ W.T}, Arc μ (Set.range W.j.hom)ᶜ → Prop}
  (D : SheetModel π W.j test m)

theorem avoids_selected (t : D.C.ratPt) : (D.w.pt t).val.support ∉ D.boundary.divisor := by
  have h : D.boundary.divisor ⊆ (Set.range D.w.hom)ᶜ := by
    rw [← complement_of_square D.square]; exact D.boundary.subset
  exact fun e => h e ((D.w.ratPt_mem_range _).mp (Set.mem_range_self t))

def activeOpen : C(D.C.ratPt, Off D.boundary.divisor) :=
  ⟨fun t => ⟨D.w.pt t,D.avoids_selected t⟩,(D.w.continuous_pt _).subtype_mk _⟩

def baseOpen : C(D.C.ratPt, Off W.edge) :=
  ⟨fun t => W.embed ((D.v ≫ π).pt t),
    ((W.j.continuous_pt _).comp ((D.v ≫ π).continuous_pt _)).subtype_mk _⟩

theorem activeHol (t : D.C.ratPt) : HolAt D.activeOpen t := regAt_subtype.mpr (D.w.regAt_pt t)

theorem baseHol (t : D.C.ratPt) : HolAt D.baseOpen t :=
  regAt_subtype.mpr ((W.j.regAt_pt _).comp ((D.v ≫ π).regAt_pt t))

@[simp] theorem inside_baseOpen (t : D.C.ratPt) :
    W.inside (D.baseOpen t) = (D.v ≫ π).pt t := W.inside_embed _

theorem base_square (t : D.C.ratPt) : (D.baseOpen t).val = D.μ.pt (D.activeOpen t).val := by
  change ((D.v ≫ π) ≫ W.j).pt t = (D.w ≫ D.μ).pt t
  rw [show (D.v ≫ π) ≫ W.j = D.w ≫ D.μ from SFT.Hom.ext D.square.w]
end SheetModel
#print axioms SheetModel.base_square
#print axioms SheetModel.activeHol
#print axioms SheetModel.baseHol
end Positive.Active
end
