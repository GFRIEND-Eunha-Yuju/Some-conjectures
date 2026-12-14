import Q474.Counter.UnitSupport
import Mathlib.Algebra.MonoidAlgebra.MapDomain

namespace Q474.Decision

variable {K α : Type*} [Field K]
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra K Λ

theorem laurent_unit_single {p : R} (hp : IsUnit p) :
    ∃ γ : Λ, ∃ c : K, c ≠ 0 ∧ p = MonoidAlgebra.single γ c := by
  classical
  let e := AddMonoidAlgebra.toMultiplicative K (α → ℤ)
  let coord : α → (α → ℤ) →+ ℤ := fun i =>
    { toFun := fun a => a i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have sep : ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y := by
    intro x y h
    by_contra! h'
    exact h (funext h')
  obtain ⟨a, ha⟩ := Counter.unit_support_singleton coord sep (hp.map e.symm)
  have hm : a ∈ (e.symm p).coeff.support := by rw [ha]; simp
  have he : e.symm p = AddMonoidAlgebra.single a ((e.symm p).coeff a) := by
    ext b
    by_cases hb : a = b
    · subst b
      simp
    · have hz : (e.symm p).coeff b = 0 := by
        apply Finsupp.notMem_support_iff.mp
        rw [ha, Finset.mem_singleton]
        exact Ne.symm hb
      simp [hz, hb]
  refine ⟨Multiplicative.ofAdd a, _, Finsupp.mem_support_iff.mp hm, ?_⟩
  refine (e.apply_symm_apply p).symm.trans ((congrArg e he).trans ?_)
  simp [e]

theorem laurent_prime_support {p : R} (hp : Prime p) : 1 < p.coeff.support.card := by
  classical
  obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr
    (show p.coeff ≠ 0 from fun h => hp.ne_zero (MonoidAlgebra.coeff_eq_zero.mp h))
  by_contra h
  have he : p = MonoidAlgebra.single a (p.coeff a) := by
    ext b
    by_cases hb : a = b
    · subst b
      simp
    · have hz : p.coeff b = 0 := by
        by_contra hn
        exact h (Finset.one_lt_card.mpr ⟨a, ha, b, Finsupp.mem_support_iff.mpr hn, hb⟩)
      simp [hz, hb]
  apply hp.not_isUnit
  rw [he]
  refine isUnit_iff_exists_inv.mpr ⟨MonoidAlgebra.single a⁻¹ (p.coeff a)⁻¹, ?_⟩
  rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_inv_cancel₀
    (Finsupp.mem_support_iff.mp ha), MonoidAlgebra.one_def]

end Q474.Decision
