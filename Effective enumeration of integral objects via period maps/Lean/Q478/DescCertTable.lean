import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Basic

/-! Multiplication tables for a finite algebra on a field-valued chart.
The basis and the constants are mathematical data. Effective extraction of
a free basis over a localized coordinate ring is a separate step. -/

namespace Q478.Desc

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]

noncomputable def mulTable (b : Module.Basis ι K A) (i j k : ι) : K :=
  b.coord k (b i * b j)

theorem mulTable_apply [Fintype ι] (b : Module.Basis ι K A) (x y : A) (k : ι) :
    b.coord k (x * y) =
      ∑ i, ∑ j, b.coord i x * b.coord j y * mulTable b i j k := by
  have expand (z : A) : (∑ i, b.coord i z • b i) = z := b.sum_repr z
  calc
    b.coord k (x * y) =
        b.coord k ((∑ i, b.coord i x • b i) * (∑ j, b.coord j y • b j)) := by
      rw [expand x, expand y]
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc,
        mul_smul_comm, map_smul, smul_eq_mul, mulTable, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      exact mul_left_comm _ _ _

theorem finiteMulTable_exists (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    [FiniteDimensional K A] [Nontrivial A] :
    ∃ n : ℕ, 0 < n ∧ ∃ b : Module.Basis (Fin n) K A,
      ∀ (x y : A) (k : Fin n), b.coord k (x * y) =
        ∑ i, ∑ j, b.coord i x * b.coord j y * mulTable b i j k :=
  ⟨Module.finrank K A, Module.finrank_pos, Module.finBasis K A,
    mulTable_apply (Module.finBasis K A)⟩

end Q478.Desc
