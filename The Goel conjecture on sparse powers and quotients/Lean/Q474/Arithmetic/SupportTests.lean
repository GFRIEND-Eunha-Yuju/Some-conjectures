import Q474.Arithmetic.ProductEstimate
import Q474.Counter.BoundaryPrimes

/-! A single denominator for all omitted-place tests, uniform in time. -/
open OAI.NumberTheory.Transcendence.Arith Finset
namespace Q474.Arithmetic
open scoped Classical
variable {K Γ : Type} [Field K] [NumberField K] [CommGroup Γ]

theorem polynomial_abv_le_one (v : FinPlace K) (P : Polynomial K)
    (h : ∀ j < P.natDegree + 1, v.abv (P.coeff j) ≤ 1) (m : ℕ) :
    v.abv (P.eval (m : K)) ≤ 1 := by
  rw [Polynomial.eval_eq_sum_range]
  have hn : (range (P.natDegree + 1)).Nonempty := ⟨0, mem_range.mpr (Nat.succ_pos _)⟩
  refine (v.isNonarchimedean.apply_sum_le_sup hn).trans (sup'_le hn _ ?_)
  intro j hj
  have hm : v.abv (m : K) ≤ 1 :=
    v.isNonarchimedean.apply_natCast_le_one (map_zero_le v.abv 1) (map_one v.abv)
  rw [map_mul, map_pow]
  exact (mul_le_mul (h j (mem_range.mp hj)) (pow_le_one₀ (v.abv.nonneg _) hm)
    (pow_nonneg (v.abv.nonneg _) _) zero_le_one).trans_eq (one_mul _)

theorem root_tests (χ : Γ →* K) {n : ℕ} (F : Fin n → MonoidAlgebra (Polynomial K) Γ) :
    ∃ D : ℕ, 0 < D ∧ ∀ v : FinPlace K, v.valuation K (D : K) = 1 →
      (∀ i m j, v.abv (supportValues (F i) m j) ≤ 1) ∧
      (∀ i, ∀ a ∈ (F i).coeff.support, v.abv (χ a) = 1) := by
  let I := Σ i, ↥((F i).coeff.support)
  let P := fun u : I => (F u.1).coeff u.2.val
  let J := Σ u : I, Fin ((P u).natDegree + 1)
  let t : I ⊕ J → K := Sum.elim (fun u => χ u.2.val)
    (fun s => (P s.1).coeff s.2.val)
  obtain ⟨D, hd, h⟩ := Counter.finite_tests t
  refine ⟨D, hd, fun v hv => ⟨?_, ?_⟩⟩
  · intro i m j
    apply polynomial_abv_le_one
    intro k hk
    by_cases hz : ((F i).coeff j.val).coeff k = 0
    · rw [hz, map_zero]
      exact zero_le_one
    exact (h v hv (.inr ⟨⟨i,j⟩, ⟨k,hk⟩⟩) hz).le
  · intro i a ha
    refine h v hv (.inl ⟨i, ⟨a,ha⟩⟩) ?_
    change χ a ≠ 0
    intro hz
    have he := congrArg χ (mul_inv_cancel a)
    rw [map_mul, hz, zero_mul, map_one] at he
    exact zero_ne_one he

theorem supportPowers_max (χ : Γ →* K) (P : MonoidAlgebra (Polynomial K) Γ)
    (m : ℕ) (hn : recurrenceEval χ m P ≠ 0) (v : FinPlace K)
    (hu : ∀ a ∈ P.coeff.support, v.abv (χ a) = 1) :
    (Place.fin v).abvMax (supportPowers χ P m) = 1 := by
  have : Nonempty ↥(P.coeff.support) := by
    by_contra h
    apply hn
    rw [recurrence_expansion]
    exact sum_eq_zero fun a ha => (h ⟨⟨a,ha⟩⟩).elim
  have h (i : P.coeff.support) : v.abv (χ i.val) = 1 := hu _ i.property
  simp only [Place.abvMax, supportPowers, Place.abv_fin, map_pow, h, one_pow, ciSup_const]

end Q474.Arithmetic
