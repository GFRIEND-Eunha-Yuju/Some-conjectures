import Mathlib

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Adding a finite family of terms of strictly larger value preserves the
value of a nonzero term. The value assigned to zero is immaterial. -/
private theorem valuation_add_sum (ν : F → ℤ)
    (hsep : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν x < ν y → x + y ≠ 0 ∧ ν (x + y) = ν x)
    (x : F) (hx : x ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, f i ≠ 0 → ν x < ν (f i)) :
    x + ∑ i ∈ s, f i ≠ 0 ∧ ν (x + ∑ i ∈ s, f i) = ν x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hx]
  | @insert i s hi ih =>
    obtain ⟨hne, heq⟩ := ih (fun j hj => h j (Finset.mem_insert.mpr (Or.inr hj)))
    rw [Finset.sum_insert hi, add_comm (f i), ← add_assoc]
    by_cases hz : f i = 0
    · rw [hz, add_zero]
      exact ⟨hne, heq⟩
    obtain ⟨hn, hv⟩ := hsep _ _ hne hz (heq.trans_lt (h i (Finset.mem_insert_self i s) hz))
    exact ⟨hn, hv.trans heq⟩

/-- Representatives with distinct values are linearly independent over the
constant field, so a finite-dimensional space has only finitely many values. -/
theorem finite_valuation_image (ν : F → ℤ)
    (hsep : ∀ x y : F, x ≠ 0 → y ≠ 0 → ν x < ν y → x + y ≠ 0 ∧ ν (x + y) = ν x)
    (hsc : ∀ (a : K) (x : F), a ≠ 0 → x ≠ 0 → ν (a • x) = ν x)
    (V : Submodule K F) [FiniteDimensional K V] :
    (ν '' {x : F | x ∈ V ∧ x ≠ 0}).Finite := by
  classical
  let S := ν '' {x : F | x ∈ V ∧ x ≠ 0}
  have hrep (i : S) : ∃ x : F, x ∈ V ∧ x ≠ 0 ∧ ν x = i.val := by
    obtain ⟨x, ⟨hx, hn⟩, hv⟩ := i.property
    exact ⟨x, hx, hn, hv⟩
  choose x hx hn hv using hrep
  have hli : LinearIndependent K x := by
    refine linearIndependent_iff'.mpr ?_
    intro s a hsum i hi
    by_contra hai
    obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (s.filter fun k => a k ≠ 0)
      (fun k => k.val) ⟨i, Finset.mem_filter.mpr ⟨hi, hai⟩⟩
    obtain ⟨hjs, haj⟩ := Finset.mem_filter.mp hj
    have hlt (k : S) (hk : k ∈ s.erase j) (hak : a k • x k ≠ 0) :
        ν (a j • x j) < ν (a k • x k) := by
      have hne : a k ≠ 0 := fun h => hak (by rw [h, zero_smul])
      obtain ⟨hkj, hks⟩ := Finset.mem_erase.mp hk
      rw [hsc _ _ haj (hn j), hsc _ _ hne (hn k), hv, hv]
      exact lt_of_le_of_ne (hmin k (Finset.mem_filter.mpr ⟨hks, hne⟩))
        (fun he => hkj (Subtype.ext he.symm))
    have h := valuation_add_sum ν hsep (a j • x j) (smul_ne_zero haj (hn j))
      (s.erase j) (fun k => a k • x k) hlt
    exact h.1 ((Finset.add_sum_erase s (fun k => a k • x k) hjs).trans hsum)
  obtain ⟨t, ht⟩ := (show V.FG from Module.Finite.iff_fg.mp inferInstance)
  apply Set.finite_coe_iff.mp
  apply hli.finite_of_le_span_finite x (t : Set F)
  rw [ht]
  rintro _ ⟨i, rfl⟩
  exact hx i

end Q475
