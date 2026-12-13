import Base

namespace EES

/- Instead of enumerating cycles, use the first missing backward residue at
each vertex as a rank. Pigeonhole gives a short period in one step. -/
theorem cycleFit (S : Finset ℝ) (d : ℝ) (hd : 1 < d)
    (ha : ¬ ∃ r : ℝ → ℕ, ∀ u ∈ S, ∀ v ∈ S, v-u = 1 ∨ v-u = -d → r u < r v) :
    ∃ p q : ℕ, 0 < q ∧ d+1 = (p : ℝ)/q ∧ p ≤ S.card := by
  classical
  by_contra h
  let reach := fun (v : ℝ) (n : ℕ) => ∃ u ∈ S, ∃ m : ℕ,
    v - u = (n : ℝ) - m * (d + 1)
  have missing (v : ℝ) : ∃ n : ℕ, ¬ reach v n := by
    by_contra! hall
    have ht (i : Fin (S.card + 1)) : ∃ u : ↥S, ∃ m : ℕ,
        v - u.val = (i.val : ℝ) - m * (d+1) := by
      obtain ⟨u, hu, m, hm⟩ := hall i.val
      exact ⟨⟨u,hu⟩,m,hm⟩
    choose f m hm using ht
    have step (i j : Fin (S.card + 1)) (hij : i.val < j.val) (he : f i = f j) :
        False := by
      have hi := hm i
      rw [he] at hi
      have hlt : (i.val : ℝ) < j.val := by exact_mod_cast hij
      have hmlt : m i < m j := by
        by_contra! hle
        have hmle : (m j : ℝ) ≤ m i := by exact_mod_cast hle
        linarith [hm j, mul_le_mul_of_nonneg_right hmle (show 0 ≤ d+1 by linarith)]
      apply h
      refine ⟨j.val-i.val, m j-m i, by omega, ?_, by omega⟩
      rw [eq_div_iff (by exact_mod_cast (Nat.sub_pos_of_lt hmlt).ne' : ((m j-m i : ℕ) : ℝ) ≠ 0),
        Nat.cast_sub hij.le, Nat.cast_sub hmlt.le]
      linarith [hm j]
    have inj : Function.Injective f := by
      intro i j he
      rcases lt_trichotomy i.val j.val with hlt|heq|hgt
      · exact (step i j hlt he).elim
      · exact Fin.ext heq
      · exact (step j i hgt he.symm).elim
    have hc := Fintype.card_le_of_injective f inj
    simp at hc
  apply ha
  refine ⟨fun u => Nat.find (missing u), ?_⟩
  intro u _ v hv huv
  change Nat.find (missing u) < Nat.find (missing v)
  by_contra! hle
  apply Nat.find_spec (missing v)
  generalize heq : Nat.find (missing v) = k at *
  cases k with
  | zero => exact ⟨v, hv, 0, by simp⟩
  | succ k =>
    have hu : reach u k := by
      by_contra hn
      have := Nat.find_min' (missing u) hn
      omega
    obtain ⟨w, hw, m, hm⟩ := hu
    rcases huv with ht|ht
    · exact ⟨w, hw, m, by push_cast; linarith⟩
    · exact ⟨w, hw, m+1, by push_cast; linarith⟩

end EES

