import TestSurface44

/-! Unit sections and removal of a fixed Cartier component. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.UnitClass45

variable {X : Scheme.{0}} {M : X.Line} {b : X.Raw}

private theorem isomorphic_one_of_unit (hb : M.Reg b) (hu : ∀ x, IsUnit (b x)) :
    M.Isomorphic 1 := by
  obtain ⟨u, rfl⟩ := (Pi.isUnit_iff.mpr hu : IsUnit b)
  exact (show LineBundle.Isomorphic 1 M from
    ⟨u, (mul_one _).trans hb.eq_principalLine.symm⟩).symm

/-- A section which is a unit at every stalk trivializes the numerical class. -/
theorem numClass_eq_zero_of_unit (π : X ⟶ Sp ℂ) [IsProjective π]
    (hb : M.Reg b) (hu : ∀ x, IsUnit (b x)) : numClass M = 0 :=
  (numClass_congr π (isomorphic_one_of_unit hb hu)).trans (numClass_one π)

/-- Tensoring by a line with a unit section preserves the dimension of sections. -/
theorem hd_mul_of_unit (π : X ⟶ Sp ℂ) (L : X.Line)
    (hb : M.Reg b) (hu : ∀ x, IsUnit (b x)) : hd π (L * M) = hd π L := by
  simpa only [mul_one] using
    hd_congr π ((LineBundle.Isomorphic.refl L).mul (isomorphic_one_of_unit hb hu))

/-- The inverse twist by the same line also preserves the dimension. -/
theorem hd_div_of_unit (π : X ⟶ Sp ℂ) (L : X.Line)
    (hb : M.Reg b) (hu : ∀ x, IsUnit (b x)) : hd π (L / M) = hd π L := by
  simpa only [div_mul_cancel] using (hd_mul_of_unit π (L / M) hb hu).symm

/-- Multiplication by the Cartier equation is bijective on sections when
every section vanishes upon restriction to the cut. -/
theorem hd_div_of_restriction_zero (π : X ⟶ Sp ℂ) {t : Numerical.Test X}
    {B L : X.Line} {s : X.Raw} (hc : Cut t.i B s)
    (hz : ∀ a : X.Raw, L.Reg a → t.i.rawMap a = 0) : hd π (L / B) = hd π L := by
  have hr : ((L / B)⁻¹ * L).Reg s := by
    rw [inv_div, div_mul_cancel]
    exact hc.reg
  let u : (L / B).toMod.Hom L.toMod := ModSh.homOfLine s (fun x _ ↦ hr x)
  let f : Numerical.S π (L / B).toMod →ₗ[ℂ] Numerical.S π L.toMod :=
    { toFun := u.sections
      map_add' := map_add _
      map_smul' := fun c v ↦ u.sections.map_smul (π.spSections c) v }
  have hf : Function.Bijective f := by
    constructor
    · intro v w he
      apply Sheets.Hom.ext
      exact funext fun x ↦ funext fun _ ↦ (hc.regular x).right
        (congrArg (fun a : L.toMod.Sections ↦ a.app x ()) he)
    · intro v
      have ha := L.reg_sections v
      obtain ⟨d, hd', he⟩ := Surface44.divide_section hc ha (hz _ ha)
      refine ⟨(L / B).sectionOfReg d hd', ?_⟩
      apply Sheets.Hom.ext
      exact funext fun x ↦ funext fun _ ↦ (mul_comm (d x) (s x)).trans (congrFun he x).symm
  exact congrArg Int.ofNat (LinearEquiv.ofBijective f hf).finrank_eq

#print axioms numClass_eq_zero_of_unit
#print axioms hd_mul_of_unit
#print axioms hd_div_of_unit
#print axioms hd_div_of_restriction_zero

end Positive.Active.Deng.SatSingular.UnitClass45
end
