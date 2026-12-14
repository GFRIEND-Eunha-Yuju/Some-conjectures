import Q476.AlgoIsolation
import Q476.AlgoOpenSupports

/-! Transfer separation and isolation to the common degree used for sampling.
It suffices that the family spans by evaluation. -/

namespace Q476.Algo.SampleOracle

variable {K : Type*} [Field K] {d m n : ℕ}
  (B : Fin m → PolyExpr (Fin d) K) (N : ℕ)
  (spans : ∀ p : MvPolynomial (Fin d) K, p.IsHomogeneous N →
    ∃ c : Fin m → K, ∀ x : Fin d → K,
      MvPolynomial.eval x p = ∑ i, c i * (B i).value x)

include spans

theorem support_of_homogeneous (p : MvPolynomial (Fin d) K) (hp : p.IsHomogeneous N) :
    ∃ c, support B c = {y : NormalPoint K d | MvPolynomial.eval y.val p ≠ 0} := by
  obtain ⟨c, hc⟩ := spans p hp
  refine ⟨c, ?_⟩
  ext y
  change eval B y.val c ≠ 0 ↔ MvPolynomial.eval y.val p ≠ 0
  rw [eval_apply, hc]

variable (part : Fin n → Set (NormalPoint K d)) (D : Fin n → ℕ)
  (separate : ∀ b y, y ∉ part b → ∃ p : MvPolynomial (Fin d) K, ∃ k ≤ D b,
    p.IsHomogeneous k ∧ MvPolynomial.eval y.val p ≠ 0 ∧
    ∀ x ∈ part b, MvPolynomial.eval x.val p = 0)

include separate

theorem supports_isolate (irredundant : ∀ c, ∃ y ∈ part c, ∀ b, b ≠ c → y ∉ part b)
    (hN : (∑ b, D b) ≤ N) :
    ∀ c, ∃ v, ∀ b, (part b ∩ support B v).Nonempty ↔ b = c := by
  intro c
  obtain ⟨p, hp, isolates⟩ :=
    homogeneous_isolate_sum_le part D separate irredundant N hN c
  obtain ⟨v, hv⟩ := support_of_homogeneous B N spans p hp
  refine ⟨v, ?_⟩
  rw [hv]
  exact isolates

theorem supports_separate (hN : (∑ b, D b) ≤ N) :
    ∀ c y, y ∉ part c → ∃ v, y ∈ support B v ∧ ¬ (part c ∩ support B v).Nonempty := by
  intro c y hy
  obtain ⟨p, hp, hn, hz⟩ := homogeneous_separate_sum_le part D separate N hN c y hy
  obtain ⟨v, hv⟩ := support_of_homogeneous B N spans p hp
  refine ⟨v, ?_⟩
  rw [hv]
  refine ⟨hn, ?_⟩
  rintro ⟨x, hx, hne⟩
  exact hne (hz x hx)

end Q476.Algo.SampleOracle
