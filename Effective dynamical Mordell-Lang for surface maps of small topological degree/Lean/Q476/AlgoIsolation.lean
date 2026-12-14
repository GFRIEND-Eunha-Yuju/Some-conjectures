import Q476.AlgoNormalize

/-! Homogeneous forms of one prescribed degree separate points and isolate
components. The degree bound uses the sum of the individual bounds. -/

namespace Q476.Algo

open MvPolynomial

variable {K : Type*} [Field K] {d n : ℕ}

/-- The normalized coordinate equal to one preserves the value at y. -/
theorem homogeneous_pad {p : MvPolynomial (Fin d) K} {m N : ℕ}
    (hp : p.IsHomogeneous m) (hm : m ≤ N) (y : NormalPoint K d) :
    ∃ q : MvPolynomial (Fin d) K, q.IsHomogeneous N ∧ eval y.val q = eval y.val p ∧
      ∀ x : NormalPoint K d, eval x.val p = 0 → eval x.val q = 0 := by
  obtain ⟨j, hj, _⟩ := y.property
  refine ⟨p * X j ^ (N - m), ?_, ?_, ?_⟩
  · have hh := hp.mul (isHomogeneous_X_pow (R := K) j (N - m))
    rw [Nat.add_sub_of_le hm] at hh
    exact hh
  · simp [hj]
  · intro x hx
    simp [hx]

variable (part : Fin n → Set (NormalPoint K d)) (B : Fin n → ℕ)
  (separate : ∀ b y, y ∉ part b → ∃ p : MvPolynomial (Fin d) K, ∃ m ≤ B b,
    p.IsHomogeneous m ∧ eval y.val p ≠ 0 ∧ ∀ x ∈ part b, eval x.val p = 0)

include separate

theorem homogeneous_separate_sum_le (N : ℕ) (hN : (∑ b, B b) ≤ N)
    (b : Fin n) (y : NormalPoint K d) (hy : y ∉ part b) :
    ∃ p : MvPolynomial (Fin d) K, p.IsHomogeneous N ∧ eval y.val p ≠ 0 ∧
      ∀ x ∈ part b, eval x.val p = 0 := by
  obtain ⟨p, m, hm, hp, hn, hz⟩ := separate b y hy
  have hb : B b ≤ ∑ i, B i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (B i)) (Finset.mem_univ b)
  obtain ⟨q, hq, he, hv⟩ := homogeneous_pad hp (hm.trans (hb.trans hN)) y
  exact ⟨q, hq, fun h => hn (he.symm.trans h), fun x hx => hv x (hz x hx)⟩

/-- One factor per component. At the distinguished index take a power of
the normalized coordinate, so the full product has degree exactly the sum. -/
theorem homogeneous_isolating_product (c : Fin n) (y : NormalPoint K d)
    (outside : ∀ b, b ≠ c → y ∉ part b) :
    ∃ p : MvPolynomial (Fin d) K, p.IsHomogeneous (∑ b, B b) ∧ eval y.val p ≠ 0 ∧
      ∀ b, b ≠ c → ∀ x ∈ part b, eval x.val p = 0 := by
  have factors : ∀ b : Fin n, ∃ p : MvPolynomial (Fin d) K,
      p.IsHomogeneous (B b) ∧ eval y.val p ≠ 0 ∧
      (b ≠ c → ∀ x ∈ part b, eval x.val p = 0) := by
    intro b
    by_cases hbc : b = c
    · obtain ⟨j, hj, _⟩ := y.property
      exact ⟨X j ^ B b, isHomogeneous_X_pow j (B b), by simp [hj],
        fun hne => (hne hbc).elim⟩
    · obtain ⟨p, m, hm, hp, hn, hz⟩ := separate b y (outside b hbc)
      obtain ⟨q, hq, he, hv⟩ := homogeneous_pad hp hm y
      exact ⟨q, hq, fun h => hn (he.symm.trans h), fun _ x hx => hv x (hz x hx)⟩
  choose p hp using factors
  refine ⟨∏ b, p b, IsHomogeneous.prod Finset.univ p B (fun b _ => (hp b).1), ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun b _ => (hp b).2.1
  · intro b hbc x hx
    rw [map_prod]
    by_contra hn
    exact (Finset.prod_ne_zero_iff.mp hn b (Finset.mem_univ b)) ((hp b).2.2 hbc x hx)

theorem homogeneous_isolate_sum_le
    (irredundant : ∀ c, ∃ y ∈ part c, ∀ b, b ≠ c → y ∉ part b)
    (N : ℕ) (hN : (∑ b, B b) ≤ N) (c : Fin n) :
    ∃ p : MvPolynomial (Fin d) K, p.IsHomogeneous N ∧
      ∀ b, (part b ∩ {y : NormalPoint K d | eval y.val p ≠ 0}).Nonempty ↔ b = c := by
  obtain ⟨y, hy, outside⟩ := irredundant c
  obtain ⟨p, hp, hn, hz⟩ := homogeneous_isolating_product part B separate c y outside
  obtain ⟨q, hq, he, hv⟩ := homogeneous_pad hp hN y
  refine ⟨q, hq, ?_⟩
  intro b
  constructor
  · rintro ⟨x, hx, hne⟩
    by_contra hbc
    exact hne (hv x (hz b hbc x hx))
  · rintro rfl
    exact ⟨y, hy, fun h => hn (he.symm.trans h)⟩

end Q476.Algo
