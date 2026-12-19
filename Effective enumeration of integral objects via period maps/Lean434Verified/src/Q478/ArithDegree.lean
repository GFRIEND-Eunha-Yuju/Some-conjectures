import Q478.ArithField
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Q478.Arith

theorem discr_eq_of_degree_le_one (K F : Type*) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [Module.Finite K F]
    (hdeg : Module.finrank K F ≤ 1) : NumberField.discr K = NumberField.discr F := by
  have heq : Module.finrank K K = Module.finrank K F := by
    rw [Module.finrank_self]
    exact le_antisymm Module.finrank_pos hdeg
  have hsurj : Function.Surjective (Algebra.linearMap K F) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := Algebra.linearMap K F) heq).mp (algebraMap K F).injective
  exact NumberField.discr_eq_discr_of_ringEquiv K
    (RingEquiv.ofBijective (algebraMap K F) ⟨(algebraMap K F).injective, hsurj⟩)

theorem cancel_degree_height (K F : Type*) [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] [Module.Finite K F]
    (hdeg : Module.finrank K F ≤ 1) (height : ℝ)
    (h : height ≤ Real.log |(NumberField.discr F : ℝ)| / Module.finrank ℚ F + height +
      (prescribedConstant (NumberField.discr K) : ℝ)) : False := by
  rw [discr_eq_of_degree_le_one K F hdeg] at h
  exact cancel_field_height F height h

end Q478.Arith
