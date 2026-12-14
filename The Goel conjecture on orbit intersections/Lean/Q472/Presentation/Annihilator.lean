import Mathlib

/-!
# Q472, §1. Finding a common exponent for the saturation

The input homomorphism evaluates integer combinations of the supplied
saturated lattice basis. Torsion of each basis image ensures eventual
success. The search itself uses only evaluation and decidable equality.
-/

namespace Q472.Presentation.Annihilator

variable {t : ℕ} {G : Type*} [AddCommGroup G]

private theorem common_on (f : (Fin t → ℤ) →+ G)
    (torsion : ∀ i : Fin t, ∃ n : ℕ, 0 < n ∧ n • f (Pi.single i (1 : ℤ)) = 0)
    (s : Finset (Fin t)) :
    ∃ n : ℕ, 0 < n ∧ ∀ i ∈ s, n • f (Pi.single i (1 : ℤ)) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.zero_lt_one, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨n, hn, hi⟩ := torsion i
    obtain ⟨m, hm, hs⟩ := ih
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [mul_smul, hi, smul_zero]
    · rw [Nat.mul_comm, mul_smul, hs j hj, smul_zero]

variable [DecidableEq G]

def test (f : (Fin t → ℤ) →+ G) (e : ℕ) : Bool :=
  decide (0 < e ∧ ∀ i : Fin t, e • f (Pi.single i (1 : ℤ)) = 0)

theorem test_iff (f : (Fin t → ℤ) →+ G) (e : ℕ) :
    test f e = true ↔ 0 < e ∧ ∀ i : Fin t, e • f (Pi.single i (1 : ℤ)) = 0 := by
  simp only [test, decide_eq_true_eq]

theorem test_sound (f : (Fin t → ℤ) →+ G) {e : ℕ} (h : test f e = true)
    (x : Fin t → ℤ) : e • f x = 0 := by
  have hb := ((test_iff f e).mp h).2
  have expand : x = ∑ i : Fin t, x i • Pi.single i (1 : ℤ) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  rw [expand, map_sum, Finset.smul_sum]
  refine Finset.sum_eq_zero ?_
  intro i _
  rw [map_zsmul, smul_comm e (x i), hb i, smul_zero]

/-- Test the positive candidates in descending order up to the budget. -/
def search (f : (Fin t → ℤ) →+ G) : ℕ → Option ℕ
  | 0 => none
  | n + 1 => if test f (n + 1) then some (n + 1) else search f n

theorem search_sound (f : (Fin t → ℤ) →+ G) {budget e : ℕ}
    (h : search f budget = some e) :
    0 < e ∧ e ≤ budget ∧ ∀ x, e • f x = 0 := by
  induction budget with
  | zero => simp [search] at h
  | succ n ih =>
    rw [search] at h
    split at h
    · rename_i ht
      have he := Option.some.inj h
      subst e
      exact ⟨Nat.succ_pos n, le_rfl, test_sound f ht⟩
    · obtain ⟨hp, hb, hx⟩ := ih h
      exact ⟨hp, Nat.le_succ_of_le hb, hx⟩

theorem search_succeeds (f : (Fin t → ℤ) →+ G) {e budget : ℕ}
    (he : test f e = true) (hle : e ≤ budget) :
    ∃ k, search f budget = some k := by
  have hp := ((test_iff f e).mp he).1
  induction budget with
  | zero => omega
  | succ n ih =>
    by_cases ht : test f (n + 1) = true
    · exact ⟨n + 1, by simp [search, ht]⟩
    · have hne : e ≠ n + 1 := by
        intro h
        apply ht
        rw [← h]
        exact he
      obtain ⟨k, hk⟩ := ih (by omega)
      exact ⟨k, by simp [search, ht, hk]⟩

theorem eventual_success (f : (Fin t → ℤ) →+ G)
    (torsion : ∀ i : Fin t, ∃ n : ℕ, 0 < n ∧ n • f (Pi.single i (1 : ℤ)) = 0) :
    ∃ threshold : ℕ, ∀ budget ≥ threshold, ∃ e, search f budget = some e := by
  obtain ⟨n, hn, h⟩ := common_on f torsion Finset.univ
  have ht := (test_iff f n).mpr ⟨hn, fun i => h i (Finset.mem_univ i)⟩
  exact ⟨n, fun _ hb => search_succeeds f ht hb⟩

end Q472.Presentation.Annihilator
