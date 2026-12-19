import GenusForm40
import GenusComparison40
import GenusCohomology40
import GenusPoint40
import GenusPole40

/-! A base-point-free pencil of degree one on a smooth projective complex
curve with no global canonical forms. No Riemann–Roch bound is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 6500
namespace Positive.Active.CurvePeriod
variable (Y : SchFT ℂ) [AlgebraicGeometry.IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]

/-- Pass from the geometric genus used by the period argument to H¹ of
    the algebraic structure sheaf, via the compact Kähler comparison. -/
theorem h1_of_genus_zero (dim : topologicalKrullDim Y.X = 1)
    (hz : hd Y.π (canonical Y.π) = 0) : Subsingleton (Y.X.𝒪.toAbSh.H 1) :=
  GenusCohomology40.h1_of_forms Y (GenusComparison40.subsingleton_holDiff_one Y
    (GenusForm40.cotangent_sections_subsingleton Y dim hz))

/-- Degree one, computed as the colength of the reduced point; the two
    sections are distinguished by evaluation in its fibre. -/
theorem pair_of_genus_zero (dim : topologicalKrullDim Y.X = 1)
    (hz : hd Y.π (canonical Y.π) = 0) :
    ∃ (L : Y.X.Line) (s t : Y.X.Raw), degree L = 1 ∧ L.Reg s ∧ L.Reg t ∧
      ∀ x : Y.X, IsUnit (s x) ∨ IsUnit (t x) := by
  obtain ⟨p,_⟩ := SFT.exists_ratPt_mem (X := Y) (Set.univ_nonempty (α := Y.X))
    isOpen_univ.isLocallyClosed
  obtain ⟨hs,_,t,ht,_,hpair⟩ := GenusPole40.exists_section_ratPt Y dim
    (h1_of_genus_zero Y dim hz) p
  exact ⟨_,_,t,GenusPoint40.point_degree Y dim p.val.support (SFT.ratPt_closed p),hs,ht,hpair⟩

end Positive.Active.CurvePeriod
