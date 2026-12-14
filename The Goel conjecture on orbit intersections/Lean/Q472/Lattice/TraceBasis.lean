import Q472.FieldModel.Spectrum

/-! The coefficient vectors in the joint splitting field give a rational
basis. The trace computation uses only multiplication in the field model
and a finite sum of rational coordinates. -/

namespace Q472.Lattice.TraceBasis

open Q472.FieldModel
open Q472.FieldModel.Spectrum (Scalars)

variable {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℤ)

private noncomputable def fromData : Model.Vector A B ≃ₗ[ℚ] Scalars A B where
  toFun v := ⟨v⟩
  invFun x := x.data
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' v w := by
    apply (FieldModel.Spectrum.linear A B).injective
    rw [map_add]
    change Normal.value (Model.polynomial A B) (v + w) =
      Normal.value (Model.polynomial A B) v + Normal.value (Model.polynomial A B) w
    simp only [Normal.value_eq_sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' q v := by
    change (⟨q • v⟩ : Scalars A B) = q • (⟨v⟩ : Scalars A B)
    apply (FieldModel.Spectrum.linear A B).injective
    rw [map_smul]
    change Normal.value (Model.polynomial A B) (q • v) =
      q • Normal.value (Model.polynomial A B) v
    simp only [Normal.value_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

noncomputable def basis : Module.Basis (Fin (Model.dimension A B)) ℚ (Scalars A B) :=
  Module.Basis.ofEquivFun (fromData A B).symm

theorem basis_apply (i : Fin (Model.dimension A B)) :
    basis A B i = ⟨Pi.single i (1 : ℚ)⟩ := by
  rw [basis, Module.Basis.coe_ofEquivFun]
  <;> rfl

theorem repr_apply (x : Scalars A B) (i : Fin (Model.dimension A B)) :
    (basis A B).repr x i = x.data i := by
  rw [basis, Module.Basis.ofEquivFun_repr_apply]
  <;> rfl

def trace (x : Scalars A B) : ℚ :=
  ∑ i : Fin (Model.dimension A B), (x * (⟨Pi.single i (1 : ℚ)⟩ : Scalars A B)).data i

theorem trace_eq (x : Scalars A B) : trace A B x = Algebra.trace ℚ (Scalars A B) x := by
  rw [Algebra.trace_eq_matrix_trace (basis A B), Matrix.trace]
  unfold trace
  apply Finset.sum_congr rfl
  intro i _
  change _ = Algebra.leftMulMatrix (basis A B) x i i
  rw [Algebra.leftMulMatrix_eq_repr_mul, repr_apply, basis_apply]

end Q472.Lattice.TraceBasis
