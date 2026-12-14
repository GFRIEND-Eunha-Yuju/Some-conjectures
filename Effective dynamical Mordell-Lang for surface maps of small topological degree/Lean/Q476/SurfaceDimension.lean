import Q476.NormalNoetherian

namespace Q476.Algo
open TopologicalSpace Order
open TopologicalSpace.IrreducibleCloseds

theorem proper_dimension {X : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    (dim : topologicalKrullDim X ≤ 2) (S : Set X) (closed : IsClosed S)
    (proper : S ≠ Set.univ) : topologicalKrullDim S ≤ 1 := by
  let topSet : IrreducibleCloseds X :=
    ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩
  let f := IrreducibleCloseds.map (Subtype.val : S → X) continuous_subtype_val
  have mono : StrictMono f := map_strictMono_of_isInducing .subtypeVal
  rw [topologicalKrullDim, krullDim_eq_iSup_height]
  refine iSup_le fun Z => ?_
  have lt : f Z < topSet := by
    apply lt_of_le_not_ge (show f Z ≤ topSet from Set.subset_univ _)
    intro h
    have sub : (f Z : Set X) ⊆ S :=
      closure_minimal (by rintro _ ⟨z,_,rfl⟩; exact z.property) closed
    exact proper (Set.eq_univ_of_univ_subset (Set.Subset.trans h sub))
  have high : height topSet ≤ 2 := by
    have h := (height_le_krullDim topSet).trans dim
    exact WithBot.coe_le_coe.mp (show (↑(height topSet) : WithBot ℕ∞) ≤ ↑(2 : ℕ∞) by
      simpa using h)
  have h : height Z + 1 ≤ 1 + 1 :=
    (add_le_add_left (height_le_height_apply_of_strictMono f mono Z) 1).trans
      ((height_add_one_le lt).trans (by rw [one_add_one_eq_two]; exact high))
  have hz : height Z ≤ 1 := (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp h
  simpa using (WithBot.coe_le_coe.mpr hz : (↑(height Z) : WithBot ℕ∞) ≤ ↑(1 : ℕ∞))

end Q476.Algo

