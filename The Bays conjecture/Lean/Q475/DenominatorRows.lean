import Mathlib

namespace Q475

/-- Uniformly bounded denominators on a rational spanning set give a
single denominator for every entry of every matrix satisfying P. -/
theorem denominator_rows {n r : ℕ} (D : Set (Fin n → ℚ)) (hfull : Submodule.span ℚ D = ⊤)
    (P : (Fin n → Fin r → ℚ) → Prop)
    (h : ∀ v ∈ D, ∃ N : ℕ, 0 < N ∧ ∀ Q, P Q → ∀ j : Fin r, ∃ a : ℤ,
      (N : ℚ) * (∑ i, v i * Q i j) = a) :
    ∃ N : ℕ, 0 < N ∧ ∀ Q, P Q → ∀ i j, ∃ a : ℤ, (N : ℚ) * Q i j = a := by
  have hspan (v : Fin n → ℚ) (hv : v ∈ Submodule.span ℚ D) :
      ∃ N : ℕ, 0 < N ∧ ∀ Q, P Q → ∀ j : Fin r, ∃ a : ℤ,
        (N : ℚ) * (∑ i, v i * Q i j) = a := by
    induction hv using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact ⟨1, one_pos, fun _ _ _ => ⟨0, by simp⟩⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨M, hM, hx⟩ := ihx
      obtain ⟨N, hN, hy⟩ := ihy
      refine ⟨M * N, mul_pos hM hN, ?_⟩
      intro Q hQ j
      obtain ⟨a, ha⟩ := hx Q hQ j
      obtain ⟨b, hb⟩ := hy Q hQ j
      refine ⟨(N : ℤ) * a + (M : ℤ) * b, ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Nat.cast_mul, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, ← ha, ← hb]
      ring
    | smul q x _ ih =>
      obtain ⟨N, hN, hx⟩ := ih
      refine ⟨q.den * N, mul_pos q.den_pos hN, ?_⟩
      intro Q hQ j
      obtain ⟨a, ha⟩ := hx Q hQ j
      refine ⟨q.num * a, ?_⟩
      have hq : q * (q.den : ℚ) = q.num :=
        (eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp (Rat.num_div_den q).symm
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Nat.cast_mul,
        Int.cast_mul, ← ha, ← hq]
      ring
  have hrow (i : Fin n) : ∃ N : ℕ, 0 < N ∧ ∀ Q, P Q → ∀ j : Fin r,
      ∃ a : ℤ, (N : ℚ) * Q i j = a := by
    simpa [ite_mul] using hspan (fun k => if k = i then 1 else 0) (by rw [hfull]; trivial)
  choose N hN using hrow
  refine ⟨∏ i, N i, Finset.prod_pos (fun i _ => (hN i).1), ?_⟩
  intro Q hQ i j
  obtain ⟨a, ha⟩ := (hN i).2 Q hQ j
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ i)
  refine ⟨(t : ℤ) * a, ?_⟩
  rw [ht, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← ha]
  ring

end Q475
