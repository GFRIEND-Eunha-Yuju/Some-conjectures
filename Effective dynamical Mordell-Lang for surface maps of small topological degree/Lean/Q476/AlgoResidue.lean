import Mathlib

namespace Q476.Algo

/-- Reassemble the residue classes on the tail starting at `s`.
A pair with second component zero represents a singleton. -/
def mergeResidues (s k : ℕ) (a : ℕ → List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range k).flatMap fun r =>
    (a r).map fun p => (s + r + k * p.1, k * p.2)

/-- The merged list covers exactly the hits from `s` onwards. -/
theorem mergeResidues_correct (s k : ℕ) (a : ℕ → List (ℕ × ℕ)) (hit : ℕ → Bool)
    (hk : 0 < k)
    (ha : ∀ r < k, ∀ m : ℕ, (∃ p ∈ a r, ∃ t : ℕ, m = p.1 + p.2 * t) ↔
      hit (s + r + k * m) = true) (n : ℕ) :
    (∃ p ∈ mergeResidues s k a, ∃ t : ℕ, n = p.1 + p.2 * t) ↔
      s ≤ n ∧ hit n = true := by
  have affine (r : ℕ) (p : ℕ × ℕ) (t : ℕ) :
      s + r + k * (p.1 + p.2 * t) = s + r + k * p.1 + k * p.2 * t := by
    rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc]
  simp only [mergeResidues, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨q, hq, t, ht⟩
    obtain ⟨r, hr, p, hp, rfl⟩ := hq
    rw [ht.trans (affine r p t).symm]
    exact ⟨le_trans (Nat.le_add_right s r) (Nat.le_add_right _ _),
      (ha r hr _).mp ⟨p, hp, t, rfl⟩⟩
  · rintro ⟨hs, hhit⟩
    have hindex : s + (n - s) % k + k * ((n - s) / k) = n := by
      rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le hs]
    have hr := Nat.mod_lt (n - s) hk
    obtain ⟨p, hp, t, ht⟩ :=
      (ha _ hr ((n - s) / k)).mpr (by rw [hindex]; exact hhit)
    refine ⟨(s + (n - s) % k + k * p.1, k * p.2),
      ⟨(n - s) % k, hr, p, hp, rfl⟩, t, ?_⟩
    rw [ht] at hindex
    exact hindex.symm.trans (affine _ p t)

end Q476.Algo
