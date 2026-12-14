import OAI.NumberTheory.Transcendence.Eff.Algebraic
import Mathlib.FieldTheory.SplittingField.IsSplittingField

namespace Q474.Arithmetic
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Effective
open Polynomial
noncomputable section

/-- Taking all algebraic roots as generators gives the complex splitting field. -/
theorem variable_split_generators (f : ℚ[X]) (l : List qbar)
    (hl : f.aroots qbar = (l : Multiset qbar)) :
    IntermediateField.adjoin ℚ (f.rootSet ℂ) = genField l := by
  classical
  have hs : (f.map (algebraMap ℚ qbar)).Splits := IsAlgClosed.splits _
  have hr : f.rootSet qbar = {x | x ∈ l} := by
    ext x
    simp [rootSet_def, hl]
  rw [← hs.image_rootSet qbar.val, hr]
  rfl

theorem variable_split_field (f : ℚ[X]) :
    IsSplittingField ℚ (IntermediateField.adjoin ℚ (f.rootSet ℂ)) f :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

theorem effective_variable_split_nf [EnumQbar] :
    Can (INPUT f : ℚ[X], nfData (IntermediateField.adjoin ℚ (f.rootSet ℂ))) := by
  eff_intro f
  eff_destruct! hl : f.aroots qbar with [l]
  eff_use l
  · eff
  · exact variable_split_generators f l hl

theorem effective_variable_split [EnumQbar] :
    Can (INPUT f : ℚ[X], FIND l : List qbar, IsSplittingField ℚ (genField l) f) := by
  eff_intro f
  eff_destruct! hl : f.aroots qbar with [l]
  eff_use l
  · eff
  · rw [← variable_split_generators f l hl]
    exact variable_split_field f

end
end Q474.Arithmetic
