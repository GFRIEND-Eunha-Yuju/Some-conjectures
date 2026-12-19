import DengMarkedMap
import DengSheetInverse
import DengLengthContinuous

/-! # An algebraic comparison over the compactified sheet

Only the selected boundary appears in the target extension. The calculation
of the gauge, and hence the non-vanishing assertion, take place on the
complement of the *whole* inverse divisor. The algebraic section is defined
on the entire smooth projective model.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active
open OrderComparison Resolved TransverseOrders BoundaryDetection Deng Deng.MetricCocycle
attribute [local instance] WindowCompletion.inc SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
namespace SheetModel
variable {O A : SchFT ℂ} {W : WindowCompletion O} {π : A ⟶ O} {m : ℕ}
  {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ W.T}, Arc μ (Set.range W.j.hom)ᶜ → Prop}
  (D : SheetModel π W.j test m)
local notation "Ω₀" => Off (D.μ.hom ⁻¹' W.edge)
local notation "α₀" => HolSheaf.map D.activeOpen D.activeHol
local notation "β₀" => HolSheaf.map D.baseOpen D.baseHol
local notation "ι₀" => HolSheaf.map D.sheetInv D.sheetInvHol
variable {L : HolLine (Off W.edge)} {K : HolLine (Off D.boundary.divisor)} {v : Off D.boundary.divisor → ℝ} {w : Off W.edge → ℝ}
    {f : Off W.edge → ℂ} {k : Off D.boundary.divisor → ℂ} {M : W.T.X.Line} {N : D.Z.X.Line}
    {g : (HolSheaf D.C.ratPt).Rawˣ}

theorem base_frames (L : HolLine (Off W.edge)) :
    FramePull (restrictMap D.μ W.edge) L ((ι₀).lineMap ((β₀).lineMap L)) 1 := by
  have h := (FramePull.hol D.baseOpen D.baseHol L).comp_hol D.sheetInv D.sheetInvHol
  rw [show D.baseOpen ∘ D.sheetInv = restrictMap D.μ W.edge from funext D.sheetInv_base] at h
  exact h

theorem selected_frames (e : LineBundle.principal (HolSheaf D.C.ratPt) g * (α₀).lineMap K =
    (β₀).lineMap L) :
    FramePull (forgetOff (Y := D.Z) (E := D.μ.hom ⁻¹' W.edge) D.boundary.subset) K ((ι₀).lineMap ((β₀).lineMap L))
      (vals g.val ∘ D.sheetInv) := by
  have h := (FramePull.isometry D.activeOpen D.activeHol K g e).comp_hol D.sheetInv D.sheetInvHol
  rw [show D.activeOpen ∘ D.sheetInv = forgetOff (Y := D.Z) (E := D.μ.hom ⁻¹' W.edge) D.boundary.subset from
    funext fun p => Subtype.ext (D.sheetInv_active p)] at h
  exact h

theorem marked_section (hw : ∀ p, 0 < w p) (hv : ∀ p, 0 < v p) (hc : RegularWeight K v)
    (ha : Presents W.edge L M f (fun V u => Upper W.edge V (length w u)))
    (hm : Presents D.boundary.divisor K N k (fun V u => Adapted D.boundary.divisor V (length v u)))
    (e : LineBundle.principal (HolSheaf D.C.ratPt) g * (α₀).lineMap K = (β₀).lineMap L)
    (he : ∀ t, v (D.activeOpen t) = ‖vals g.val t‖ * w (D.baseOpen t)) :
    ∃ a : D.Z.X.Raw, (N / D.μ.hom.lineMap M).Reg a ∧ ∀ p : Ω₀, IsUnit (a p.val.val.support) ∧
      vals ((D.Z.π.anHolMap cxPt).rawMap a) p.val = f (restrictMap D.μ W.edge p) /
        (vals g.val (D.sheetInv p) * k (forgetOff (Y := D.Z) (E := D.μ.hom ⁻¹' W.edge) D.boundary.subset p)) := by
  refine Presents.descend_comparison D.μ D.boundary.subset W.snc D.full_snc D.active_snc
    hw hv hc ha hm (D.base_frames L) (D.selected_frames e) ?_
  intro p
  have h := he (D.sheetInv p)
  rw [D.sheetInv_base,show D.activeOpen (D.sheetInv p) = forgetOff (Y := D.Z) (E := D.μ.hom ⁻¹' W.edge) D.boundary.subset p from
    Subtype.ext (D.sheetInv_active p)] at h
  exact h

/-- No choice of a global trivialization of either extension. -/
theorem unit_section (hw : ∀ p, 0 < w p) (hv : ∀ p, 0 < v p) (hc : RegularWeight K v)
    (ha : Prolongs W.edge L w M) (hm : Prolongs D.boundary.divisor K v N)
    (e : LineBundle.principal (HolSheaf D.C.ratPt) g * (α₀).lineMap K = (β₀).lineMap L)
    (he : ∀ t, v (D.activeOpen t) = ‖vals g.val t‖ * w (D.baseOpen t)) :
    ∃ a : D.Z.X.Raw, (N / D.μ.hom.lineMap M).Reg a ∧ ∀ p : Ω₀, IsUnit (a p.val.val.support) := by
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hm⟩ := hm
  obtain ⟨a,hr,hs⟩ := D.marked_section hw hv hc ha.upper hm e he
  exact ⟨a,hr,fun p => (hs p).1⟩

#print axioms base_frames
#print axioms selected_frames
#print axioms marked_section
#print axioms unit_section
end SheetModel
end Positive.Active
end
