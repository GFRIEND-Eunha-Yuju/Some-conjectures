import Q475.DenominatorBase

namespace Q475

/-- Choose rational coordinates separately in every row. -/
theorem denominator_basis {n r : ℕ} (β : Fin r → ℂ) (x : Fin n → ℂ)
    (hx : ∀ i, x i ∈ Submodule.span ℚ (Set.range β)) :
    ∃ Q : Fin n → Fin r → ℚ, x = rationalPoint β Q := by
  have h (i : Fin n) : ∃ c : Fin r → ℚ, ∑ j, c j • β j = x i :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hx i)
  choose Q hQ using h
  exact ⟨Q, funext fun i => (hQ i).symm⟩

/-- A single positive denominator gives one additive group for all the points.
Its generators have just one possibly nonzero coordinate, of the form β j / N. -/
theorem denominator_fg {n r : ℕ} (β : Fin r → ℂ) (N : ℕ) (hN : 0 < N) :
    ∃ (γ : Fin r → ℂ) (Λ : AddSubgroup (Fin n → ℂ)), Λ.FG ∧
      ∀ Q : Fin n → Fin r → ℚ, (∀ i j, ∃ a : ℤ, (N : ℚ) * Q i j = a) →
        rationalPoint β Q ∈ Λ ∧
          ∃ M : Fin n → Fin r → ℤ, ∀ i, rationalPoint β Q i = ∑ j, (M i j : ℂ) * γ j := by
  classical
  let γ (j : Fin r) := β j / (N : ℂ)
  let g (p : Fin n × Fin r) (i : Fin n) := if p.1 = i then γ p.2 else 0
  let Λ := AddSubgroup.closure (Set.range g)
  refine ⟨γ, Λ, (AddSubgroup.fg_iff Λ).mpr ⟨Set.range g, rfl, Set.finite_range g⟩, ?_⟩
  intro Q hQ
  choose M hM using hQ
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hrep (i : Fin n) : rationalPoint β Q i = ∑ j, (M i j : ℂ) * γ j := by
    unfold rationalPoint
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : (N : ℂ) * (Q i j : ℂ) = (M i j : ℂ) := by
      exact_mod_cast hM i j
    rw [Rat.smul_def, ← hc, mul_comm (N : ℂ), mul_assoc, mul_div_cancel₀ _ hn]
  refine ⟨?_, M, hrep⟩
  have heq : rationalPoint β Q = ∑ j, ∑ i, M i j • g (i, j) := by
    funext k
    rw [hrep]
    simp [Finset.sum_apply, g, zsmul_eq_mul, mul_ite]
  rw [heq]
  refine Λ.sum_mem fun j _ => Λ.sum_mem fun i _ => ?_
  exact Λ.zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self (i, j))) _

end Q475
