import TestHigher52Projective
import TestLinearPart55Sections

/-! Moving part of a complete effective linear system on a smooth integral
    complex projective variety. The section is retained on the full complement
    of the base locus, not just on some unspecified smaller dense open. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Scheme.IdealSheafData Positive.TheoremSix.FibreModification
namespace Positive.Active.Deng.LinearPart55
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 7000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Sp ℂ) [Smooth π] [IsProjective π]
  {L : X.Line}

/-- Resolve the actual base ideal. Effectivity supplies a point of its unit locus. -/
theorem projective_baseIdeal (hL : Eff L) :
    let U : X.Opens := (baseIdeal L).support.compl
    ∃ (Z : Scheme.{0}) (t : Z ⟶ X) (a : U.toScheme ⟶ Z) (_ : IsIntegral Z),
      Smooth (t ≫ π) ∧ IsProjective (t ≫ π) ∧ IsProjective t ∧ Tower t ∧ Birat t ∧
      DenseRange U.ι ∧ DenseRange a ∧ a ≫ t = U.ι ∧ ((baseIdeal L).comap t).IsCartier := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  let U : X.Opens := (baseIdeal L).support.compl
  obtain ⟨s, hs, x, hx⟩ := hL
  have hxU : x ∈ U := fun h ↦ (mem_support_iff_stalk_ne_top _).mp h
    (unit_of_section L ⟨s, hs⟩ hx)
  have hd : DenseRange U.ι := by rw [DenseRange, U.range_ι]; exact U.isOpen.dense ⟨x, hxU⟩
  have unit (u : U.toScheme) : (baseIdeal L).stalk (U.ι u) = ⊤ :=
    Classical.byContradiction fun ne ↦ u.property ((mem_support_iff_stalk_ne_top _).mpr ne)
  obtain ⟨Z, t, a, ht, pt, sm, da, ea, hc⟩ :=
    Higher52.projective_principalize π U.ι hd (baseIdeal L) unit
  have : IsDominant U.ι := ⟨hd⟩
  have : IsDominant a := ⟨da⟩
  have : Nonempty U.toScheme := ⟨⟨x, hxU⟩⟩
  have := irreducibleSpace_of_isDominant a
  have := Smooth.isReduced (t ≫ π)
  have hZ := isIntegral_of_irreducibleSpace_of_isReduced Z
  have hb := Birat.of_dominant_section ea
  exact ⟨Z, t, a, hZ, sm, IsProjective.comp t π, pt, ht, hb, hd, da, ea, hc⟩

/-- A single smooth projective integral modification and a single moving line,
    with generation, effective fixed part and the complete `h0` comparison. -/
theorem linear_part (hL : Eff L) :
    ∃ (Z : Scheme.{0}) (t : Z ⟶ X) (_ : IsIntegral Z) (M : Z.Line),
      Smooth (t ≫ π) ∧ IsProjective (t ≫ π) ∧ IsProjective t ∧ Tower t ∧ Birat t ∧
      (∃ (U : X.Opens) (a : U.toScheme ⟶ Z), DenseRange U.ι ∧ DenseRange a ∧ a ≫ t = U.ι) ∧
      M.GloballyGenerated ∧ Eff (t.lineMap L / M) ∧
      Volume.h0 π L ≤ Volume.h0 (t ≫ π) M := by
  obtain ⟨Z, t, a, hZ, sm, pZ, pt, ht, hb, hd, da, ea, hc⟩ := projective_baseIdeal π hL
  have := hb.isDominant
  obtain ⟨q, hq, _⟩ := divide_system L t hc
  let M := t.lineMap L / cartierLine ((baseIdeal L).comap t)
  refine ⟨Z, t, hZ, M, sm, pZ, pt, ht, hb, ⟨_, a, hd, da, ea⟩,
    hq.globallyGenerated, ?_, h0_moving π L t hc⟩
  dsimp only [M]
  rw [div_div_cancel]
  exact SmoothMetric.eff_cartier hc

end Positive.Active.Deng.LinearPart55
end
