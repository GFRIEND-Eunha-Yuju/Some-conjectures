import TestCone55Comparison

/-! The actual complex base change of the arithmetic identity atlas. -/
noncomputable section
namespace Q478.TheoremSeven.Cone55
open AlgebraicGeometry CategoryTheory OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry Positive
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Branch Divisorial Seven53
open ComplexFibre (D)
open private fibreSft from TestSeven53Fibre
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 420000
set_option synthInstance.maxSize 6500

lemma atlas_integral : IsIntegral atlasX :=
  normal_model_integral coneIso.inv (coneIso.inv.birationalOver _ _ (Category.comp_id _))
    atlas_dimensions.2.2

def atlasVariety : ComplexVariety := by
  have : IsSFT atlasπ := fibreSft _ both_presented.2
  exact ⟨atlasX,atlasπ,atlas_integral,inferInstance,inferInstance⟩

theorem atlas_normal : atlasVariety.IsNormal := fun x ↦ (atlas_dimensions.2.2 x).2

def atlasForm : RationalTopForms atlasVariety 3 := topWedge atlasVariety (coords atlasVariety coneIso.inv)

/-- The three coordinates in the rational form are those of the original
arithmetic projection of this fibre. -/
theorem atlas_coordinates : coords atlasVariety coneIso.inv = fun j ↦ atlasVariety.scheme.atGen
    (![atlasBase.spCoord sCoord, atlasBase.spCoord aCoord, atlasBase.spCoord bCoord] j) := by
  unfold coords Glue.ordered
  rw [atlas_over.2]
  rfl

section General
variable (X : ComplexVariety) (p : X.scheme ⟶ Sp D) [IsIso p]
    (hn : X.IsNormal) (e : p ≫ πX = X.structural)

include e in
theorem exists_lc : ∃ K : WeilDivisor X.scheme, ∃ hQ : IsQCartier X.scheme (rationalize X.scheme K + 0),
    IsLogCanonical X hn 3 (topWedge X (coords X p)) K 0 hQ := by
  obtain ⟨K,hK,_⟩ := canonical_exists X p (iso_birat X p) hn e (base_discr_ne X p hn e) (base_form_ne X p hn e)
  exact ⟨K,base_qcartier X p hn e hK,lc X p hn e hK _⟩
end General

/-- No comparison hypothesis or canonical-divisor data are supplied. -/
theorem atlas_lc : ∃ K : WeilDivisor atlasVariety.scheme,
    ∃ hQ : IsQCartier atlasVariety.scheme (rationalize atlasVariety.scheme K + 0),
    IsLogCanonical atlasVariety atlas_normal 3 atlasForm K 0 hQ :=
  exists_lc atlasVariety coneIso.inv atlas_normal atlas_over.1
