import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Field.Basic

namespace Q478.Desc

open MvPolynomial

variable {K Ω σ ι τ : Type*} [Field K] [Field Ω] [Algebra K Ω]
  (f : ι → MvPolynomial σ K) (g : τ → MvPolynomial σ K)

/-- Introduce one inverse coordinate for each inequation. -/
noncomputable def inverseSystem : ι ⊕ τ → MvPolynomial (σ ⊕ τ) K
  | .inl i => rename Sum.inl (f i)
  | .inr j => rename Sum.inl (g j) * X (Sum.inr j) - 1

theorem exists_inverseSystem_iff :
    (∃ y : σ ⊕ τ → Ω, ∀ i, aeval y (inverseSystem f g i) = 0) ↔
    ∃ x : σ → Ω, (∀ i, aeval x (f i) = 0) ∧ ∀ j, aeval x (g j) ≠ 0 := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ∘ Sum.inl, ?_, ?_⟩
    · intro i
      simpa only [inverseSystem, aeval_rename] using hy (.inl i)
    · intro j hj
      have h := hy (.inr j)
      simp only [inverseSystem, map_sub, map_mul, aeval_rename, map_one,
        sub_eq_zero] at h
      rw [hj, zero_mul] at h
      exact zero_ne_one h
  · rintro ⟨x, hx, hg⟩
    refine ⟨Sum.elim x (fun j => (aeval x (g j))⁻¹), ?_⟩
    rintro (i | j)
    · simp only [inverseSystem, aeval_rename]
      exact hx i
    · simp only [inverseSystem, map_sub, map_mul, aeval_rename, aeval_X,
        map_one, sub_eq_zero]
      exact mul_inv_cancel₀ (hg j)

end Q478.Desc
