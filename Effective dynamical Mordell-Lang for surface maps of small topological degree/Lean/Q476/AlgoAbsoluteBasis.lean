import Q476.GrowthBasisTest
import Q476.CurveFieldDescent

/-! Build a rational basis by evaluating powers of a single algebraic
element. The value of its degree comes from a bounded search. -/

namespace Q476.Algo.Absolute

open IntermediateField Growth

private theorem transfer_basis {K : Type*} [Field K] [NumberField K]
    {r : ℕ} (t : Fin r → K) {M : Module ℚ K}
    (h : ∃ b : @Module.Basis (Fin r) ℚ K _ _ M, ∀ i, t i = b i) :
    ∃ b : @Module.Basis (Fin r) ℚ K _ _ (Algebra.toModule : Module ℚ K),
      ∀ i, t i = b i := by
  rw [Subsingleton.elim M (Algebra.toModule : Module ℚ K)] at h
  exact h

variable {L : Type*} [Field L] [Algebra ℚ L]

private theorem powers_basis (y : L) (hy : IsIntegral ℚ y) (r : ℕ)
    (degree : r = (minpoly ℚ y).natDegree) :
    ∃ b : @Module.Basis (Fin r) ℚ ℚ⟮y⟯ _ _ ((ℚ⟮y⟯).module' (R := ℚ)), ∀ i,
      (⟨y, mem_adjoin_simple_self ℚ y⟩ : ℚ⟮y⟯) ^ i.val = b i := by
  subst r
  letI : Algebra ℚ ℚ⟮y⟯ := (ℚ⟮y⟯).toSubalgebra.algebra
  refine ⟨(adjoin.powerBasis hy).basis, fun i => ?_⟩
  exact ((adjoin.powerBasis hy).basis_eq_pow i).symm

def generatedTable (y : L) (hy : IsIntegral ℚ y) (r : ℕ)
    (degree : r = (minpoly ℚ y).natDegree) [NumberField ℚ⟮y⟯] :
    RationalTable ℚ⟮y⟯ where
  rank := r
  table := fun i => (⟨y, mem_adjoin_simple_self ℚ y⟩ : ℚ⟮y⟯) ^ i.val
  valid := by
    apply transfer_basis _ (M := (ℚ⟮y⟯).module' (R := ℚ))
    exact powers_basis y hy r degree

theorem scaled_mem [CharZero L] (x : L) {n : ℕ} (hn : 0 < n) :
    x ∈ ℚ⟮(n : L) * x⟯ := by
  have nonzero : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have lift := (ℚ⟮(n : L) * x⟯).div_mem (mem_adjoin_simple_self ℚ ((n : L) * x))
    ((ℚ⟮(n : L) * x⟯).natCast_mem n)
  rwa [mul_div_cancel_left₀ _ nonzero] at lift

theorem scaled_le (E : IntermediateField ℚ L) (x : E) (n : ℕ) :
    ℚ⟮(n : L) * (x : L)⟯ ≤ E := by
  apply adjoin_le_iff.mpr
  exact Set.singleton_subset_iff.mpr (E.mul_mem (E.natCast_mem n) x.property)

end Q476.Algo.Absolute
