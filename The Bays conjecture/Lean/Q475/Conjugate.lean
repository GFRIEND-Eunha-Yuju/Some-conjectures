import Mathlib
import Q475.Fixed
import Q475.Separate

namespace Q475

open scoped BigOperators

/-- A relation holding on every conjugate is zero. We eliminate one coefficient
at a time by first normalizing it to one and then subtracting a conjugate. -/
theorem conjugate_relation_eq_zero {r : ℕ} (β : Fin r → ℂ)
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) β)
    (a : Fin r → ℂ)
    (ha : ∀ σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ,
      ∑ j, a j * σ (β j) = 0) :
    ∀ j, a j = 0 := by
  classical
  suffices elim : ∀ s : Finset (Fin r), ∀ c : Fin r → ℂ,
      (∀ j, j ∉ s → c j = 0) →
      (∀ σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ,
        ∑ j, c j * σ (β j) = 0) → ∀ j, c j = 0 from
    elim Finset.univ a (by simp) ha
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c hc _ j
    exact hc j (by simp)
  | @insert i s _ ih =>
    intro c hc hrel
    by_cases hi : c i = 0
    · refine ih c ?_ hrel
      intro j hj
      by_cases hji : j = i
      · exact hji.symm ▸ hi
      exact hc j (by simp [hji, hj])
    let b : Fin r → ℂ := fun j => (c i)⁻¹ * c j
    have hbi : b i = 1 := inv_mul_cancel₀ hi
    have hb (σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ) :
        ∑ j, b j * σ (β j) = 0 := by
      simp only [b, mul_assoc, ← Finset.mul_sum, hrel, mul_zero]
    have hfixed (τ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ) (j : Fin r) :
        τ (b j) = b j := by
      apply sub_eq_zero.mp
      refine ih (fun l => τ (b l) - b l) ?_ ?_ j
      · intro l hl
        by_cases hli : l = i
        · simp [hli, hbi]
        have hcl := hc l (by simp [hli, hl])
        simp [b, hcl]
      · intro σ
        simp only [sub_mul, Finset.sum_sub_distrib, hb, sub_zero]
        have h := congrArg τ (hb (σ.trans τ.symm))
        simpa only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
          AlgEquiv.apply_symm_apply] using h
    let d : Fin r → algebraicClosure ℚ ℂ :=
      fun j => ⟨b j, fixed_mem_algClosure (b j) (fun τ => hfixed τ j)⟩
    have hd : ∑ j, d j • β j = 0 := by
      change ∑ j, b j * β j = 0
      exact hb 1
    have hdi : d i = 0 := Fintype.linearIndependent_iff.mp hβ d hd i
    have hzero : b i = 0 := congrArg (fun z : algebraicClosure ℚ ℂ => (z : ℂ)) hdi
    exact (one_ne_zero (hbi.symm.trans hzero)).elim

/-- The conjugates fixing all algebraic numbers span every coordinate vector. -/
theorem single_mem_span_conjugates {r : ℕ} (β : Fin r → ℂ)
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) β) (j : Fin r) :
    (Pi.single j 1 : Fin r → ℂ) ∈ Submodule.span ℂ
      (Set.range (fun σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ => fun l => σ (β l))) :=
  single_mem_span_of_sum_eq_zero
    (fun σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ => fun l => σ (β l))
    (conjugate_relation_eq_zero β hβ) j

end Q475
