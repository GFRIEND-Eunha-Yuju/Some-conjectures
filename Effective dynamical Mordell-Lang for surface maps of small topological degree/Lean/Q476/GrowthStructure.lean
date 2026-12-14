import Mathlib

namespace Q476.Growth

/-- Rational coordinates of one and of every product of two basis vectors. -/
@[ext]
structure StructureTable (r : ℕ) where
  unit : Fin r → ℚ
  coeff : Fin r → Fin r → Fin r → ℚ

variable {r : ℕ}

def StructureTable.mul (t : StructureTable r) (x y : Fin r → ℚ) : Fin r → ℚ :=
  fun k => ∑ i, ∑ j, x i * y j * t.coeff i j k

/-- A realization identifies the stored operations with those of a number field. -/
def StructureTable.Valid (t : StructureTable r) : Prop :=
  ∃ (K : Type) (F : Field K),
    letI : Field K := F
    ∃ (N : NumberField K),
      letI : NumberField K := N
      ∃ e : (Fin r → ℚ) ≃ₗ[ℚ] K,
        e t.unit = 1 ∧ ∀ x y, e (t.mul x y) = e x * e y

variable {K : Type} [F : Field K] [N : NumberField K]

noncomputable def tableOfBasis (b : Module.Basis (Fin r) ℚ K) : StructureTable r where
  unit := fun k => b.repr 1 k
  coeff := fun i j k => b.repr (b i * b j) k

theorem tableOfBasis_unit (b : Module.Basis (Fin r) ℚ K) :
    b.equivFun.symm (tableOfBasis b).unit = 1 :=
  b.equivFun.symm_apply_apply 1

theorem tableOfBasis_mul (b : Module.Basis (Fin r) ℚ K) (x y : Fin r → ℚ) :
    b.equivFun.symm ((tableOfBasis b).mul x y) =
      b.equivFun.symm x * b.equivFun.symm y := by
  have expand : (tableOfBasis b).mul x y =
      ∑ i, ∑ j, (x i * y j) • b.equivFun (b i * b j) := by
    funext k
    simp only [StructureTable.mul, tableOfBasis, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Module.Basis.equivFun_apply]
  rw [expand, b.equivFun_symm_apply x, b.equivFun_symm_apply y, Finset.sum_mul]
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply, Finset.mul_sum,
    smul_mul_smul_comm]

theorem tableOfBasis_valid (b : Module.Basis (Fin r) ℚ K) : (tableOfBasis b).Valid :=
  ⟨K, F, N, b.equivFun.symm, tableOfBasis_unit b, tableOfBasis_mul b⟩

end Q476.Growth
