import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace Q478.Desc

/-- A finite intermediate extension is contained in a finite normal one,
even if the ambient algebraically closed field is transcendental over K. -/
theorem exists_finite_normal_overfield {K Ω : Type*} [Field K] [Field Ω]
    [Algebra K Ω] [IsAlgClosed Ω] (E : IntermediateField K Ω) [FiniteDimensional K E] :
    ∃ M : IntermediateField K Ω, E ≤ M ∧ FiniteDimensional K M ∧ Normal K M := by
  refine ⟨IntermediateField.normalClosure K E Ω, ?_, inferInstance, ?_⟩
  · intro x hx
    exact E.val.fieldRange_le_normalClosure ⟨⟨x, hx⟩, rfl⟩
  · letI : IsNormalClosure K E (IntermediateField.normalClosure K E Ω) :=
      Algebra.IsAlgebraic.isNormalClosure_normalClosure
        (fun x : E => IsAlgClosed.splits ((minpoly K x).map (algebraMap K Ω)))
    exact IsNormalClosure.normal (K := E)

end Q478.Desc
