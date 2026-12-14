import Mathlib

/-! A locally quasi-finite map sends every strict specialization chain to
a strict chain. This bounds the dimension of the normalized curve. -/

namespace Q476.CurveSchemeNormalization

open AlgebraicGeometry CategoryTheory

universe u

variable {X Y : Scheme.{u}}

theorem strict_on_specializations (f : X ⟶ Y) [LocallyQuasiFinite f] :
    StrictMono (fun x : X => f x) := by
  intro x y h
  have spec : y ⤳ x := h.le
  have image_le : f x ≤ f y := spec.map f.continuous
  refine lt_iff_le_not_ge.mpr ⟨image_le, ?_⟩
  intro reverse
  have reverse_spec : f x ⤳ f y := reverse
  have eq : f x = f y := (reverse_spec.antisymm (spec.map f.continuous)).eq
  have same : y = x :=
    (f.isDiscrete_preimage_singleton (f y)).eq_of_specializes spec rfl eq
  exact h.ne same.symm

theorem dimension_le (f : X ⟶ Y) [LocallyQuasiFinite f] :
    Order.krullDim X ≤ Order.krullDim Y :=
  Order.krullDim_le_of_strictMono _ (strict_on_specializations f)

theorem dimension_le_one (f : X ⟶ Y) [AlgebraicGeometry.IsFinite f]
    (dim : Order.krullDim Y ≤ 1) : Order.krullDim X ≤ 1 :=
  (dimension_le f).trans dim

theorem dimension_eq (X : Scheme.{u}) : topologicalKrullDim X = Order.krullDim X :=
  Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))

theorem topological_dimension_le (f : X ⟶ Y) [LocallyQuasiFinite f] :
    topologicalKrullDim X ≤ topologicalKrullDim Y := by
  rw [dimension_eq, dimension_eq]
  exact dimension_le f

end Q476.CurveSchemeNormalization
