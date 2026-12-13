import Mathlib

namespace Q404
open scoped Classical
open Equiv.Perm

private theorem orbitReturn {α : Type} (q : Equiv.Perm α) {i : α} {k : ℕ}
    (hi : (q ^ k) i = i) (j : ℕ) : (q ^ k) ((q ^ j) i) = (q ^ j) i := by
  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, pow_add, Equiv.Perm.mul_apply, hi]

/-- Changing the two incoming edges avoids short cycles if the new target
is not within s steps of the origin in either direction. -/
theorem swap_safe {α : Type} [Fintype α] (p : Equiv.Perm α) (x : α) (s : ℕ)
    (hmin : ∀ k : ℕ, 0 < k → k < s → (p ^ k) x ≠ x) :
    ∃ B : Finset α, x ∈ B ∧ B.card ≤ 2*s+1 ∧ ∀ w, w ∉ B → ∀ i : α, ∀ k : ℕ,
      0 < k → k ≤ s → ((Equiv.swap x w * p)^k) i = i → (p^k) i = i ∧ i ≠ x := by
  let A := (Finset.range (s+1)).image (fun j => (p^j) x)
  let C := (Finset.range s).image (fun j => ((p^(j+1))⁻¹) x)
  refine ⟨A ∪ C, Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨0, Finset.mem_range.mpr (by omega), by simp⟩), ?_, ?_⟩
  · have ha : A.card ≤ s+1 := Finset.card_image_le.trans (Finset.card_range _).le
    have hc : C.card ≤ s := Finset.card_image_le.trans (Finset.card_range _).le
    exact (Finset.card_union_le A C).trans (by omega)
  intro w hw i k hk hks
  let q := Equiv.swap x w * p
  have fw (j : ℕ) (hj : j ≤ s) : (p^j) x ≠ w := by
    intro h
    exact hw (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr (by omega), h⟩))
  have bw (j : ℕ) (hj : j < s) : (p^(j+1)) w ≠ x := by
    intro h
    apply hw
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j, Finset.mem_range.mpr hj, by rw [← h, ← Equiv.Perm.mul_apply, inv_mul_cancel, one_apply]⟩)
  have step (j : ℕ) (v : α) : (q^(j+1)) v = Equiv.swap x w (p ((q^j) v)) := by
    rw [pow_succ', Equiv.Perm.mul_apply]; rfl
  have eqx (j : ℕ) (hj : j < s) : (q^j) x = (p^j) x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [step, ih (by omega), ← Equiv.Perm.mul_apply p (p^j), ← pow_succ',
          Equiv.swap_apply_of_ne_of_ne (hmin _ (by omega) hj) (fw _ hj.le)]
  have nx : (q^k) x ≠ x := by
    obtain _ | j := k
    · omega
    rw [step, eqx j (by omega), ← Equiv.Perm.mul_apply p (p^j), ← pow_succ']
    exact fun h => fw _ hks ((Equiv.swap x w).injective (h.trans (Equiv.swap_apply_right x w).symm))
  have nw : (q^k) w ≠ w := by
    intro h
    have eqw (j : ℕ) (hj : j ≤ s) : (q^j) w = (p^j) w := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hne : (p^(j+1)) w ≠ w := by
          intro hp
          have hz : (q^(j+1)) w = x := by
            rw [step, ih (by omega), ← Equiv.Perm.mul_apply p (p^j), ← pow_succ', hp, Equiv.swap_apply_right]
          have hret := orbitReturn q h (j+1)
          rw [hz] at hret
          exact nx hret
        rw [step, ih (by omega), ← Equiv.Perm.mul_apply p (p^j), ← pow_succ',
            Equiv.swap_apply_of_ne_of_ne (bw j (by omega)) hne]
    obtain _ | j := k
    · omega
    rw [step, eqw j (by omega), ← Equiv.Perm.mul_apply p (p^j), ← pow_succ'] at h
    exact bw j (by omega) ((Equiv.swap x w).injective (h.trans (Equiv.swap_apply_left x w).symm))
  intro hi
  change (q^k) i = i at hi
  have eqi (j : ℕ) : (q^j) i = (p^j) i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hret := orbitReturn q hi (j+1)
      have hnex : (q^(j+1)) i ≠ x := fun e => nx (by rwa [e] at hret)
      have hnew : (q^(j+1)) i ≠ w := fun e => nw (by rwa [e] at hret)
      calc
        _ = Equiv.swap x w ((q^(j+1)) i) := (Equiv.swap_apply_of_ne_of_ne hnex hnew).symm
        _ = _ := by rw [step, ih, pow_succ', Equiv.Perm.mul_apply]; simp
  exact ⟨(eqi k).symm.trans hi, fun e => nx (by rwa [e] at hi)⟩
end Q404


