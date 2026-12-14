import Mathlib

namespace Q476.GenericFinite

/-- A self-embedding of a finitely generated function field of
    transcendence degree two has finite positive degree. -/
theorem positive {L E : Type*} [Field L] [Field E] [Algebra L E] {d : ℕ}
    (f : Fin d → E) (generates : IntermediateField.adjoin L (Set.range f) = ⊤)
    (dim : Algebra.trdeg L E = 2) (φ : E →ₐ[L] E) : 1 ≤ Module.finrank φ.fieldRange E := by
  have image : Algebra.trdeg L φ.fieldRange = 2 :=
    φ.equivFieldRange.symm.trdeg_eq.trans dim
  have tower := trdeg_add_eq (A := E) L φ.fieldRange
  rw [image, dim] at tower
  have alg : Algebra.IsAlgebraic φ.fieldRange E := by
    apply trdeg_eq_zero_iff.mp
    refine (Cardinal.add_eq_left_iff.mp tower).resolve_left fun h => ?_
    have lower := (le_max_left _ _).trans h
    exact (not_le_of_gt (show (2 : Cardinal) < Cardinal.aleph0 by simp)) lower
  have full : IntermediateField.adjoin φ.fieldRange (Set.range f) = ⊤ :=
    IntermediateField.adjoin_eq_top_of_adjoin_eq_top L generates
  have : Finite (Set.range f) := (Set.finite_range f).to_subtype
  have : FiniteDimensional φ.fieldRange (IntermediateField.adjoin φ.fieldRange (Set.range f)) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (alg.1 x).isIntegral)
  have : FiniteDimensional φ.fieldRange E :=
    FiniteDimensional.of_surjective
      (IntermediateField.adjoin φ.fieldRange (Set.range f)).val.toLinearMap
      (fun x => ⟨⟨x, by rw [full]; trivial⟩, rfl⟩)
  exact Module.finrank_pos

end Q476.GenericFinite
