import Mathlib

namespace Q404

open Finset

/-- A function at distance at most k is obtained by at most k single-coordinate edits.
Allowing a null edit gives a uniform bound even for the empty domain. -/
theorem hamming_bound {N : ℕ} (f : Fin N → Fin N) (k : ℕ) :
    (Finset.univ.filter (fun g : Fin N → Fin N =>
      (Finset.univ.filter (fun i => g i ≠ f i)).card ≤ k)).card ≤ (N+1)^(2*k) := by
  classical
  let diff := fun g : Fin N → Fin N => univ.filter (fun i => g i ≠ f i)
  let ball := fun r : ℕ => univ.filter (fun g => (diff g).card ≤ r)
  have mem (g : Fin N → Fin N) (r : ℕ) : g ∈ ball r ↔ (diff g).card ≤ r := by
    simp only [ball, mem_filter, mem_univ, true_and]
  have eq_of_empty (g : Fin N → Fin N) (h : diff g = ∅) : g = f := by
    funext i
    by_contra hi
    have : i ∈ diff g := mem_filter.mpr ⟨mem_univ i, hi⟩
    simp [h] at this
  change (ball k).card ≤ (N+1)^(2*k)
  induction k with
  | zero =>
    have h : ball 0 ⊆ {f} := by
      intro g hg
      exact mem_singleton.mpr (eq_of_empty g (card_eq_zero.mp
        (Nat.eq_zero_of_le_zero ((mem g 0).mp hg))))
    simpa using card_le_card h
  | succ k ih =>
    let edit : (Fin N → Fin N) × Option (Fin N × Fin N) → (Fin N → Fin N) :=
      fun p => match p.2 with
      | none => p.1
      | some (i, v) => Function.update p.1 i v
    have h : ball (k+1) ⊆ ((ball k) ×ˢ univ).image edit := by
      intro g hg
      by_cases e : diff g = ∅
      · exact mem_image.mpr ⟨(g, none), mem_product.mpr
          ⟨(mem g k).mpr (by simp [e]), mem_univ _⟩, rfl⟩
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr e
      let g' := Function.update g i (f i)
      have de : diff g' = (diff g).erase i := by
        ext j
        by_cases hj : j = i
        · subst j
          simp [diff, g']
        · simp [diff, g', hj]
      have le := (mem g (k+1)).mp hg
      have hg' : g' ∈ ball k := by
        rw [mem, de, card_erase_of_mem hi]
        omega
      refine mem_image.mpr ⟨(g', some (i, g i)), mem_product.mpr ⟨hg', mem_univ _⟩, ?_⟩
      change Function.update g' i (g i) = g
      funext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [g', hj]
    calc
      (ball (k+1)).card ≤ _ := card_le_card h
      _ ≤ _ := card_image_le
      _ = (ball k).card * (N*N+1) := by simp [card_product]
      _ ≤ (N+1)^(2*k) * (N+1)^2 := Nat.mul_le_mul ih (by nlinarith)
      _ = (N+1)^(2*(k+1)) := by rw [Nat.mul_add, Nat.mul_one, pow_add]

end Q404
