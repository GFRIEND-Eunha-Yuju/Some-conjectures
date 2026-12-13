import HamiltonHall

namespace Q404
open scoped Classical
open Finset
variable {α : Type} [Fintype α]

theorem long_factor_core (E : α → α → Prop) (ξ : ℝ) (hξ : 0 < ξ)
    (init : ∃ p : Equiv.Perm α, ∀ i, E i (p i))
    (reach : ∀ (x : α) (p : Equiv.Perm α) (P : Equiv.Perm α → Prop),
      (∀ q : Equiv.Perm α, q = p ∨ P q → ∃ B : Finset α, x ∈ B ∧
      (B.card : ℝ) ≤ ξ * Fintype.card α + 1 ∧
      ∀ w, w ∉ B → E (q.symm x) w → P (Equiv.swap x w * q)) →
      ∃ r : Equiv.Perm α, P r ∧ E (r.symm x) x)
    (safe : ∀ (p : Equiv.Perm α) (x : α) (s : ℕ),
      (∀ k : ℕ, 0 < k → k < s → (p ^ k) x ≠ x) →
      ∃ B : Finset α, x ∈ B ∧ B.card ≤ 2*s+1 ∧ ∀ w, w ∉ B →
      ∀ i : α, ∀ k : ℕ, 0 < k → k ≤ s → ((Equiv.swap x w * p)^k) i = i →
      (p^k) i = i ∧ i ≠ x) :
    ∃ σ : Equiv.Perm α, (∀ i, E i (σ i)) ∧ ∀ i, ξ * Fintype.card α / 2 ≤
      ((Finset.univ.filter fun j => σ.SameCycle i j).card : ℝ) := by
  let T := ξ * Fintype.card α / 2
  have obtainFactor (s : ℕ) (hs : (s : ℝ) ≤ T) :
      ∃ p : Equiv.Perm α, (∀ i, E i (p i)) ∧
        ∀ i, ∀ k : ℕ, 0 < k → k ≤ s → (p^k) i ≠ i := by
    induction s with
    | zero =>
      obtain ⟨p, hp⟩ := init
      exact ⟨p, hp, fun i k hk hk' => by omega⟩
    | succ s ih =>
      let good := fun p : Equiv.Perm α => (∀ i, E i (p i)) ∧
        ∀ i, ∀ k : ℕ, 0 < k → k ≤ s → (p^k) i ≠ i
      let bad := fun p : Equiv.Perm α => univ.filter fun i => (p^(s+1)) i = i
      obtain ⟨p₀, hp₀⟩ := ih (by push_cast at hs; linarith)
      obtain ⟨p, hp, hmin⟩ := exists_min_image (univ.filter good) (fun p => (bad p).card)
        ⟨p₀, mem_filter.mpr ⟨mem_univ _, hp₀⟩⟩
      have hg : good p := (mem_filter.mp hp).2
      refine ⟨p, hg.1, ?_⟩
      intro x k hk hks he
      by_cases hl : k ≤ s
      · exact hg.2 x k hk hl he
      obtain rfl : s+1 = k := by omega
      let P := fun q : Equiv.Perm α => (∀ i, q i ≠ x → E i (q i)) ∧
        ∀ i, ∀ j : ℕ, 0 < j → j ≤ s+1 → (q^j) i = i → (p^j) i = i ∧ i ≠ x
      have step : ∀ q : Equiv.Perm α, q = p ∨ P q → ∃ B : Finset α, x ∈ B ∧
          (B.card : ℝ) ≤ ξ * Fintype.card α + 1 ∧
          ∀ w, w ∉ B → E (q.symm x) w → P (Equiv.swap x w * q) := by
        intro q hq
        obtain ⟨B, hx, hB, hsafe⟩ := safe q x (s+1) (by
          intro j hj hj' eq
          rcases hq with rfl | hq
          · exact hg.2 x j hj (by omega) eq
          · exact (hq.2 x j hj hj'.le eq).2 rfl)
        refine ⟨B, hx, ?_, ?_⟩
        · have h : (B.card : ℝ) ≤ 2*((s+1 : ℕ) : ℝ)+1 := by exact_mod_cast hB
          unfold T at hs
          linarith
        intro w hw e
        constructor
        · intro i hi
          change Equiv.swap x w (q i) ≠ x at hi
          change E i (Equiv.swap x w (q i))
          by_cases hh : q i = x
          · rw [hh, Equiv.swap_apply_left]
            rwa [← hh, q.symm_apply_apply] at e
          have hw' : q i ≠ w := fun h => hi (h ▸ Equiv.swap_apply_right x w)
          rw [Equiv.swap_apply_of_ne_of_ne hh hw']
          rcases hq with rfl | hq
          · exact hg.1 i
          · exact hq.1 i hh
        · intro i j hj hj' eq
          obtain ⟨e', ne⟩ := hsafe w hw i j hj hj' eq
          rcases hq with rfl | hq
          · exact ⟨e', ne⟩
          · exact hq.2 i j hj hj' e'
      obtain ⟨r, hr, er⟩ := reach x p P step
      have gr : good r := by
        constructor
        · intro i
          by_cases h : r i = x
          · rw [← h, r.symm_apply_apply] at er
            exact er
          exact hr.1 i h
        · intro i j hj hj' eq
          exact hg.2 i j hj hj' (hr.2 i j hj (by omega) eq).1
      have ss : bad r ⊂ bad p := by
        constructor
        · intro i hi
          exact mem_filter.mpr ⟨mem_univ _, (hr.2 i (s+1) (by omega) le_rfl
            (mem_filter.mp hi).2).1⟩
        · intro h
          have h' := h (show x ∈ bad p from mem_filter.mpr ⟨mem_univ _, he⟩)
          exact (hr.2 x (s+1) (by omega) le_rfl (mem_filter.mp h').2).2 rfl
      exact (not_lt.mpr (hmin r (mem_filter.mpr ⟨mem_univ _, gr⟩))) (card_lt_card ss)
  obtain ⟨p,hp,hn⟩ := obtainFactor ⌊T⌋₊ (Nat.floor_le (by unfold T; positivity))
  refine ⟨p,hp,fun i => ?_⟩
  have hcard : ⌊T⌋₊ + 1 ≤ (univ.filter fun j => p.SameCycle i j).card := by
    rw [← card_range (⌊T⌋₊+1)]
    apply card_le_card_of_injOn (fun k => (p ^ k) i)
    · intro k _
      exact mem_filter.mpr ⟨mem_univ _, (Equiv.Perm.SameCycle.refl p i).pow_right⟩
    · have hlt : ∀ a b : ℕ, b < ⌊T⌋₊ + 1 → a < b → (p^a) i ≠ (p^b) i := by
        intro a b hb hab he
        apply hn i (b-a) (by omega) (by omega)
        apply (p^a).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab.le]
        exact he.symm
      intro a ha b hb eq
      rcases lt_trichotomy a b with h|h|h
      · exact (hlt a b (mem_range.mp hb) h eq).elim
      · exact h
      · exact (hlt b a (mem_range.mp ha) h eq.symm).elim
  exact le_trans (Nat.lt_floor_add_one T).le (by exact_mod_cast hcard)
end Q404
