import Q474.Geometry.IdealNonzero
import OAI.NumberTheory.Transcendence.Eff.Localization
import Mathlib.AlgebraicGeometry.Properties

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective

namespace Q474.Geometry
noncomputable section
attribute [local instance] effective_geometry

theorem sections_ne_iff {K : Type} [Field K] (Y : SchFT K) [IsIntegral Y.X]
    {U : Y.X.Opens} (a b : Γ(Y.X,U)) :
    a ≠ b ↔ Surjective (Y.openSub (Y.X.basicOpen (a - b))).toBase.hom := by
  rw [← open_nonempty_iff_surjective,Set.nonempty_iff_ne_empty]
  have h : (Y.X.basicOpen (a - b) : Set Y.X) = ∅ ↔ Y.X.basicOpen (a - b) = ⊥ :=
    ⟨fun e => SetLike.coe_injective e,fun e => by rw [e]; rfl⟩
  simp only [ne_eq,h,basicOpen_eq_bot_iff,sub_eq_zero]

theorem sections_decEq :
    Can (EFIELD k, ESCH k Y, INPUT U : Y.X.Opens,
      ALL [IsIntegral Y.X], decEqE Γ(Y.X,U)) := by
  eff_intro' k Y U a b
  eff_apply can_decide_semi
  · eff
  · eff_change semi (a ≠ b)
    rw [sections_ne_iff Y a b]
    eff

theorem affine_decEq :
    Can (EFIELD k, ESCH k Y, INPUT V : Y.X.affineOpens,
      ALL [IsIntegral Y.X], decEqE Γ(Y.X,V.val)) := by
  eff_intro' k Y V
  eff_apply sections_decEq k Y V.val <;> eff

theorem affine_enumField :
    Can (EFIELD k, ESCH k Y, INPUT V : Y.X.affineOpens,
      ALL [IsIntegral Y.X] [Nonempty V.val], enumField (FractionRing Γ(Y.X,V.val))) := by
  eff_intro' k Y V
  eff_have : decEqE Γ(Y.X,V.val)
  · eff_apply affine_decEq k Y V <;> eff
  eff_have : enumRing Γ(Y.X,V.val)
  · eff
  eff

end
end Q474.Geometry
