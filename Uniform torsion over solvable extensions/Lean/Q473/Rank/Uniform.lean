import Mathlib
import Q473.Rank.Descent
import Q473.Rank.Models

/-! Uniform exclusion of rank-one elements for a finite list of integral models. -/
namespace Q473.Rank

variable {σ ι : Type} [Fintype σ]

def hasRankOne {K : Type} [Field K] (M : Matrix ι ι K) : Prop :=
  (∃ i j, M i j ≠ 0) ∧ minorsVanish M

theorem normalize_pivot {K : Type} [Field K] (A : σ → Matrix ι ι ℤ)
    (x : σ → K) (u v : ι) (hne : linComb A x u v ≠ 0)
    (hmin : minorsVanish (linComb A x)) :
    ∃ y : σ → K, ∀ t, MvPolynomial.aeval y (equations A u v t) = 0 := by
  refine ⟨(linComb A x u v)⁻¹ • x, (equations_iff A u v _).mpr ⟨?_, ?_⟩⟩
  · rw [linComb_smul_apply, inv_mul_cancel₀ hne]
  · intro i j k l
    simp only [linComb_smul_apply]
    rw [mul_mul_mul_comm, hmin i j k l, mul_mul_mul_comm]

theorem pivot_obstruction (A : σ → Matrix ι ι ℤ)
    (h : ∀ (K : Type) [Field K] [CharZero K] (x : σ → K), ¬ hasRankOne (linComb A x))
    (u v : ι) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ (K : Type) [Field K], (n : K) ≠ 0 →
      ∀ x : σ → K, (∀ t, MvPolynomial.aeval x (equations A u v t) = 0) → False := by
  apply exists_natCast_obstruction (equations A u v)
  intro K _ _ x hx
  obtain ⟨hpivot, hmin⟩ := (equations_iff A u v x).mp hx
  exact h K x ⟨⟨u, v, by rw [hpivot]; exact one_ne_zero⟩, hmin⟩

theorem rankOne_bound [Fintype ι] (A : σ → Matrix ι ι ℤ)
    (h : ∀ (K : Type) [Field K] [CharZero K] (x : σ → K), ¬ hasRankOne (linComb A x)) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → ∀ (K : Type) [Field K] [CharP K p] (x : σ → K),
      ¬ hasRankOne (linComb A x) := by
  classical
  choose n hn hobs using pivot_obstruction A h
  refine ⟨Finset.univ.sup (fun z : ι × ι => n z.1 z.2), ?_⟩
  intro p hp K _ _ x hx
  obtain ⟨⟨u, v, hne⟩, hmin⟩ := hx
  have hlt : n u v < p :=
    lt_of_le_of_lt (Finset.le_sup (f := fun z : ι × ι => n z.1 z.2)
      (Finset.mem_univ (u, v))) hp
  have hnK : (n u v : K) ≠ 0 := by
    intro hz
    have hdvd := (CharP.cast_eq_zero_iff K p (n u v)).mp hz
    exact (not_le_of_gt hlt) (Nat.le_of_dvd (Nat.pos_of_ne_zero (hn u v)) hdvd)
  obtain ⟨y, hy⟩ := normalize_pivot A x u v hne hmin
  exact hobs u v K hnK y hy

theorem rankOne_uniform_bound {T : Type} [Fintype T] {S N : T → Type}
    [∀ t, Fintype (S t)] [∀ t, Fintype (N t)]
    (A : ∀ t, S t → Matrix (N t) (N t) ℤ)
    (h : ∀ t (K : Type) [Field K] [CharZero K] (x : S t → K),
      ¬ hasRankOne (linComb (A t) x)) :
    ∃ B : ℕ, ∀ p : ℕ, B < p → ∀ t (K : Type) [Field K] [CharP K p] (x : S t → K),
      ¬ hasRankOne (linComb (A t) x) := by
  classical
  choose B hB using fun t => rankOne_bound (A t) (h t)
  refine ⟨Finset.univ.sup B, ?_⟩
  intro p hp t K _ _ x
  exact hB t p (lt_of_le_of_lt (Finset.le_sup (f := B) (Finset.mem_univ t)) hp) K x

end Q473.Rank
