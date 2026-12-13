import Base

namespace Cz

open Finset

private def pack (t : ℕ) (ht : 0 < t) : (Σ _ : Fin t, ℤ) ↪ ℤ where
  toFun := fun p => p.2 * (t : ℤ) + p.1.val
  inj' := by
    rintro ⟨i,a⟩ ⟨j,c⟩ he
    change a * (t : ℤ) + i.val = c * (t : ℤ) + j.val at he
    have hi := i.isLt
    have hj := j.isLt
    have hac : a = c := by
      rcases lt_trichotomy a c with h|h|h
      · have hh := mul_le_mul_of_nonneg_right (show a + 1 ≤ c by omega) (Int.natCast_nonneg t)
        rw [add_mul, one_mul] at hh
        omega
      · exact h
      · have hh := mul_le_mul_of_nonneg_right (show c + 1 ≤ a by omega) (Int.natCast_nonneg t)
        rw [add_mul, one_mul] at hh
        omega
    subst c
    have hij : i = j := Fin.ext (by omega)
    subst j
    rfl

theorem blow (A : Finset ℤ) (m b t : ℕ) (hm : 0 < m) (ht : 0 < t)
    (hA : A.card = m) (hb : b ≤ m) (h : ∀ k : ℕ, 1 ≤ k → k ≤ m → r A k ≥ b) :
    ∃ B : Finset ℤ, B.card = t*m ∧ ∀ k : ℕ, 1 ≤ k → k ≤ t*m → r B k ≥ t*b := by
  let B := (univ.sigma (fun _ : Fin t => A)).map (pack t ht)
  refine ⟨B, ?_, ?_⟩
  · simp [B, card_sigma, hA]
  intro k _ hk
  let q : Fin t → ℕ := fun i => (i.val + k) / t
  let D : Fin t → Finset ℤ := fun i => A.filter fun a => a + (q i : ℤ) ∈ A
  have bound (i : Fin t) : b ≤ (D i).card := by
    have hq : q i ≤ m := by
      apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul ht).mpr
      rw [Nat.succ_mul, Nat.mul_comm m t]
      omega
    by_cases hz : q i = 0
    · simpa [D, hz, hA] using hb
    · exact h (q i) (by omega) hq
  change t*b ≤ (B.filter fun a => a + (k : ℤ) ∈ B).card
  calc
    t*b = ∑ _i : Fin t, b := by simp
    _ ≤ ∑ i : Fin t, (D i).card := Finset.sum_le_sum fun i _ => bound i
    _ = ((univ.sigma D).map (pack t ht)).card := by rw [card_map, card_sigma]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      obtain ⟨⟨i,a⟩, hia, rfl⟩ := mem_map.mp hx
      have ha : a ∈ D i := (mem_sigma.mp hia).2
      obtain ⟨haA, haQ⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨mem_map.mpr ⟨⟨i,a⟩, mem_sigma.mpr ⟨mem_univ _, haA⟩, rfl⟩, ?_⟩
      let j : Fin t := ⟨(i.val + k) % t, Nat.mod_lt _ ht⟩
      refine mem_map.mpr ⟨⟨j,a + (q i : ℤ)⟩, mem_sigma.mpr ⟨mem_univ _, haQ⟩, ?_⟩
      change (a + (q i : ℤ)) * t + j.val = a * t + i.val + (k : ℤ)
      have eq : (j.val : ℤ) + (t : ℤ) * q i = i.val + (k : ℤ) := by
        exact_mod_cast Nat.mod_add_div (i.val + k) t
      linear_combination eq

end Cz
