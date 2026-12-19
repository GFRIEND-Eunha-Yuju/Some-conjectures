import PositivePullAmple
import BigDiv

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry Bridge434.Jac Q478.External

namespace Positive
variable {M : IntermediateField ℚ ℂ} {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp M} [IsProper π] [Smooth π]

theorem big_canonical_of_hasSection (h : HasSection π) : Big (canonical π) := by
  obtain ⟨H, hH, m, hm, s, hs⟩ := h
  exact big_of_eff_div hH hm (eff_of_nonzero_section π _ s hs)

theorem fixed_eff_of_hasSection (e : ProjectiveEmbedding π) (h : HasSection π) :
    ∃ m : ℕ, 0 < m ∧ Eff (canonical π ^ m / pullLine e) := by
  have := (pullLine_ample e).compactSpace
  have := (pullLine_ample e).isSeparated
  exact (big_canonical_of_hasSection h).exists_eff_div (pullLine e)

theorem hasSection_iff_fixed_eff (e : ProjectiveEmbedding π) :
    HasSection π ↔ ∃ m : ℕ, 0 < m ∧ Eff (canonical π ^ m / pullLine e) := by
  refine ⟨fixed_eff_of_hasSection e, ?_⟩
  rintro ⟨m, hm, hEff⟩
  exact hasSection_of_eff e hm hEff

#print axioms hasSection_iff_fixed_eff
end Positive
