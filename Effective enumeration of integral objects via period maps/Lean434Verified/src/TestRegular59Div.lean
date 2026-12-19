import TestWall58Obstruction

/-! Nonzero base scalars act injectively on the actual divisorial stalks. -/
noncomputable section
namespace Q478.Regular59
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase Q478.Wall58
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Evaluation of base sections in the local ring (not the residue field) remains
injective at every point of an integral dominant source. -/
lemma spStalk_injective {S T : Scheme.{0}} [IsIntegral S] [AlgebraicGeometry.IsReduced T]
    (g : S ⟶ T) [IsDominant g] [QuasiCompact g] (x : S) :
    Function.Injective ((g ≫ T.toSpecΓ).spStalk x) := by
  have := IsSchemeTheoreticallyDominant.of_isDominant g
  intro a b h
  apply g.app_injective ⊤
  apply germ_injective_of_isIntegral S x (U := g ⁻¹ᵁ ⊤) trivial
  change (g ≫ T.toSpecΓ).spCoord a x = (g ≫ T.toSpecΓ).spCoord b x at h
  rw [Scheme.Hom.comp_spCoord, Scheme.Hom.comp_spCoord, Scheme.Hom.rawMap_apply,
    Scheme.Hom.rawMap_apply, Scheme.Hom.spCoord_toSpecΓ, Scheme.Hom.spCoord_toSpecΓ,
    Scheme.Hom.mapOs_germOs, Scheme.Hom.mapOs_germOs] at h
  exact h

/-- Cancel in the function field after including the stalk of `O(D)` as a submodule.
Neither affineness of the base nor smoothness of the model is needed. -/
lemma regular_div {X : ComplexVariety} (Y : BirationalModel X) (W : ComplexVariety)
    (hw : W.IsNormal) (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (D : WeilDivisor W.scheme) (r : Γ(X.scheme, ⊤)) (hr : r ≠ 0) :
    ∀ x, Function.Injective ((divMod W hw D).smulEnd
      (((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ).spSections r) x) := by
  have := Y.proper
  have := Q478.Discrepancy56.dominant p
  let g := p ≫ Y.morphism
  intro x a b h
  let c : W.scheme.presheaf.stalk x := (g ≫ X.scheme.toSpecΓ).spStalk x r
  have hc : c ≠ 0 := (map_ne_zero_iff _ (spStalk_injective g x)).mpr hr
  let t := algebraMap (W.scheme.presheaf.stalk x) W.scheme.functionField c
  have ht : t ≠ 0 := (map_ne_zero_iff _
    (IsFractionRing.injective (W.scheme.presheaf.stalk x) W.scheme.functionField)).mpr hc
  let u : W.scheme.functionField := a.val
  let v : W.scheme.functionField := b.val
  have he : t * u = t * v := congrArg (fun z : divMod W hw D x ↦ z.val) h
  have huv : u = v := mul_left_cancel₀ ht he
  exact Subtype.ext huv

#print axioms spStalk_injective
#print axioms regular_div
end Q478.Regular59
