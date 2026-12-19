import PositiveSectionFixed

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry Bridge434.Jac Q478.External

namespace Positive
variable {F : IntermediateField ℚ ℂ} {Y : Scheme.{0}} [IsIntegral Y]
    {ρ : Y ⟶ Sp F} [IsProper ρ] [Smooth ρ]

theorem hasSection_of_big (e : ProjectiveEmbedding ρ) (hb : Big (canonical ρ)) :
    HasSection ρ := by
  have := (pullLine_ample e).compactSpace
  have := (pullLine_ample e).isSeparated
  exact (hasSection_iff_fixed_eff e).mpr (hb.exists_eff_div (pullLine e))

theorem hasSection_iff_big (e : ProjectiveEmbedding ρ) :
    HasSection ρ ↔ Big (canonical ρ) :=
  ⟨big_canonical_of_hasSection, hasSection_of_big e⟩

#print axioms hasSection_iff_big
end Positive
