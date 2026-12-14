import Mathlib
import Q476.GeomProjection

/-!
# Q476. Transport of coordinate spaces by a function field endomorphism

Every power is transported by the same algebra homomorphism. Taking
the union of these pieces and then the generated intermediate field
commutes with that homomorphism.
-/

namespace Q476.GeomMappedField

open GeomProjection
open scoped Pointwise

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

theorem map_mul (A B : Submodule K E) (φ : E →ₐ[K] E) :
    (A * B).map φ.toLinearMap = A.map φ.toLinearMap * B.map φ.toLinearMap :=
  Submodule.map_mul A B φ

theorem map_pow (A : Submodule K E) (φ : E →ₐ[K] E) (n : ℕ) :
    (A ^ n).map φ.toLinearMap = (A.map φ.toLinearMap) ^ n :=
  Submodule.map_pow A φ n

theorem finrank_map (A : Submodule K E) (φ : E →ₐ[K] E) :
    Module.finrank K (A.map φ.toLinearMap) = Module.finrank K A :=
  (Submodule.equivMapOfInjective φ.toLinearMap φ.injective A).finrank_eq.symm

theorem one_mem_map (A : Submodule K E) (φ : E →ₐ[K] E) (h : (1 : E) ∈ A) :
    (1 : E) ∈ A.map φ.toLinearMap :=
  Submodule.mem_map.mpr ⟨1, h, φ.map_one⟩

theorem functionField_map (A : Submodule K E) (φ : E →ₐ[K] E) :
    functionField (A.map φ.toLinearMap) = (functionField A).map φ := by
  unfold functionField GeomClearVisible.visible
  rw [IntermediateField.adjoin_map, Set.image_iUnion]
  apply congrArg (IntermediateField.adjoin K)
  apply congrArg (fun s : ℕ → Set E => ⋃ n, s n)
  funext n
  exact congrArg (fun M : Submodule K E => (M : Set E)) (map_pow A φ n).symm

theorem functionField_map_eq_fieldRange (A : Submodule K E) (φ : E →ₐ[K] E)
    (hgen : functionField A = ⊤) :
    functionField (A.map φ.toLinearMap) = φ.fieldRange := by
  rw [functionField_map, hgen, AlgHom.fieldRange_eq_map]

end Q476.GeomMappedField
