import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.Fintype.Sigma

/-! Field factors in descent.tex, lines 113–121. The geometric pullback
supplies the quotient map. Effective Hermite–Minkowski enumeration supplies
the indexed family of extensions. -/

namespace Q478.Desc

section Factor

variable {K A L : Type*} [Field K] [CommRing A] [Field L]
  [Algebra K A] [Algebra K L] [FiniteDimensional K A]

theorem fieldFactor_finite (f : A →ₐ[K] L) (hf : Function.Surjective f) :
    FiniteDimensional K L :=
  Module.Finite.of_surjective f.toLinearMap hf

theorem fieldFactor_degree_le (f : A →ₐ[K] L) (hf : Function.Surjective f) :
    Module.finrank K L ≤ Module.finrank K A :=
  LinearMap.finrank_le_finrank_of_surjective (f := f.toLinearMap) hf

end Factor

section Embeddings

variable (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
  {ι : Type*} [Finite ι] (E : ι → Type*) [∀ i, Field (E i)]
  [∀ i, Algebra K (E i)] [∀ i, FiniteDimensional K (E i)]

theorem finite_field_embeddings : Finite (Σ i, E i →ₐ[K] Ω) := by
  letI := Fintype.ofFinite ι
  infer_instance

theorem finite_field_images :
    (Set.range (fun p : Σ i, E i →ₐ[K] Ω => p.2.fieldRange)).Finite := by
  letI := finite_field_embeddings K Ω E
  exact Set.finite_range _

end Embeddings

end Q478.Desc
