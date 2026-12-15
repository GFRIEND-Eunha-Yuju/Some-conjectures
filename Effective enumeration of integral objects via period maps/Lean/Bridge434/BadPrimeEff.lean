import BoundEffective

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

noncomputable def badBound (u : Coeff × List Coeff) : ℕ :=
  Arith.inputDiscrBound u.1 + Arith.codeDenominator u.1 +
    (u.2.map Arith.codeDenominator).sum

theorem badBound_computable : Computable badBound := by
  have hs : ∀ l : List Coeff, (l.map Arith.codeDenominator).sum =
      l.foldr (fun a s => Arith.codeDenominator a + s) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.foldr_cons, ih]
  have hd := eff_iff_computable.mpr codeDenominator_computable
  have hb := eff_iff_computable.mpr coeff_computable
  apply eff_iff_computable.mp
  unfold badBound
  simp only [hs]
  eff

theorem badBound_member (c : Coeff) (l : List Coeff) (a : Coeff) (ha : a ∈ l) :
    Arith.codeDenominator a ≤ badBound (c, l) := by
  unfold badBound
  refine le_trans ?_ (Nat.le_add_left _ _)
  change Arith.codeDenominator a ≤ (l.map Arith.codeDenominator).sum
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | h
    · exact Nat.le_add_right _ _
    · exact le_trans (ih h) (Nat.le_add_left _ _)

#print axioms badBound_computable
#print axioms badBound_member

end Q478.External
