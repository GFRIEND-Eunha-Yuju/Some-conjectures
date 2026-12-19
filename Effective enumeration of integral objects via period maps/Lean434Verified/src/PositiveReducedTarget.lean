import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

open AlgebraicGeometry
namespace Positive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem reduced_target {X : Scheme.{u}} (I : X.IdealSheafData) :
    AlgebraicGeometry.IsReduced I.radical.subscheme := by
  rw [AlgebraicGeometry.IsReduced.iff_of_openCover
    I.radical.subscheme I.radical.subschemeCover.openCover]
  intro U
  change X.affineOpens at U
  change AlgebraicGeometry.IsReduced
    (Spec (CommRingCat.of (Γ(X, U.1) ⧸ I.radical.ideal U)))
  rw [affine_isReduced_iff]
  change _root_.IsReduced (Γ(X, U.1) ⧸ I.radical.ideal U)
  rw [← Ideal.isRadical_iff_quotient_reduced, Scheme.IdealSheafData.radical_ideal]
  intro x hx
  rwa [Ideal.radical_idem] at hx

end Positive



