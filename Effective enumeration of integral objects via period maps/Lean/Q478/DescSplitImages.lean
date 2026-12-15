import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Q478.Desc

variable {ι : Type*} (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
  (E : ι → Type*) [∀ i, Field (E i)] [∀ i, Algebra K (E i)]

/-- The subfield for a chosen factor and a chosen embedding of that factor. -/
def familyImages (p : Σ i, E i →ₐ[K] Ω) : IntermediateField K Ω :=
  p.2.fieldRange

instance familyImages_finiteDimensional [∀ i, FiniteDimensional K (E i)]
    (p : Σ i, E i →ₐ[K] Ω) : FiniteDimensional K (familyImages K Ω E p) :=
  Module.Finite.of_surjective p.2.equivFieldRange.toLinearEquiv.toLinearMap
    p.2.equivFieldRange.surjective

end Q478.Desc
