import Mathlib

open Finset

namespace Walsh

/-- Cutting a long path from the centre and retaining a rooted decoration
at each step bounds each coefficient by a power of the rooted series. -/
theorem treeTallAux (r : ℕ → ℝ) (rh bh : ℕ → ℕ → ℝ)
    (hr : ∀ n, r n = ∑ h ∈ range (n+1), rh n h)
    (hn : ∀ n h, 0 ≤ rh n h)
    (he : ∀ n h, n ≤ h → rh n h = 0)
    (hu : ∀ n h, rh n (h+1) ≤ ∑ k ∈ range (n+1), r k * rh (n-k) h)
    (hb : ∀ n h, bh n h ≤ ∑ k ∈ range (n+1), rh k h * rh (n-k) h)
    (m H : ℕ) (z : ℝ) (hz : 0 ≤ z)
    (hz1 : Summable fun n => r n * z^n)
    (hle : (∑' n, r n * z^n) ≤ 1) :
    (∑ h ∈ (range (m+1)).filter (H ≤ ·), bh m h) * z^m ≤
      (∑' n, r n * z^n)^H := by
  let R := ∑' n, r n * z^n
  have rn (n : ℕ) : 0 ≤ r n := by rw [hr]; exact sum_nonneg fun h _ => hn n h
  have rz (n : ℕ) : 0 ≤ r n * z^n := mul_nonneg (rn n) (pow_nonneg hz n)
  have R0 : 0 ≤ R := tsum_nonneg rz
  have rs (n : ℕ) : (∑ k ∈ range (n+1), r k * z^k) ≤ R :=
    hz1.sum_le_tsum _ (fun k _ => rz k)
  have ar (n : ℕ) (s : Finset ℕ) : (∑ h ∈ s, rh n h) ≤ r n := by
    rw [hr]
    calc
      _ ≤ ∑ h ∈ s ∪ range (n+1), rh n h :=
        sum_le_sum_of_subset_of_nonneg subset_union_left (fun h _ _ => hn n h)
      _ = _ := by
        symm
        apply sum_subset subset_union_right
        intro h _ hnot
        exact he n h (by simp only [mem_range] at hnot; omega)
  have step (n i : ℕ) (s : Finset ℕ)
      (ih : ∀ j, (∑ h ∈ s, rh j h) * z^j ≤ R^i) :
      (∑ h ∈ s, ∑ k ∈ range (n+1), r k * rh (n-k) h) * z^n ≤ R^(i+1) := by
    rw [sum_comm, sum_mul, pow_succ']
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (rs n) (pow_nonneg R0 i))
    rw [sum_mul]
    apply sum_le_sum
    intro k hk
    have hk' : k ≤ n := by simp only [mem_range] at hk; omega
    rw [← mul_sum]
    calc
      _ = r k * z^k * ((∑ h ∈ s, rh (n-k) h) * z^(n-k)) := by
        rw [show z^n = z^k * z^(n-k) by rw [← pow_add, Nat.add_sub_of_le hk']]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (ih _) (rz k)
  have cut (i : ℕ) (s : Finset ℕ) (hs : ∀ h ∈ s, i ≤ h) (n : ℕ) :
      (∑ h ∈ s, rh n h) * z^n ≤ R^i := by
    induction i generalizing s n with
    | zero =>
      rw [pow_zero]
      exact (mul_le_mul_of_nonneg_right (ar n s) (pow_nonneg hz n)).trans
        ((hz1.le_tsum n (fun k _ => rz k)).trans hle)
    | succ i ih =>
      let t := s.image (fun h => h - 1)
      have ht : ∀ h ∈ t, i ≤ h := by
        intro h hh
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hh
        specialize hs a ha
        omega
      apply le_trans _ (step n i t (ih t ht))
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz n)
      have inj : Set.InjOn (fun h : ℕ => h - 1) s := by
        intro a ha b hb' heq
        have ha1 := hs a ha
        have hb1 := hs b hb'
        dsimp at heq
        omega
      unfold t
      rw [sum_image inj]
      apply sum_le_sum
      intro h hh
      simpa only [Nat.sub_add_cancel (show 1 ≤ h by specialize hs h hh; omega)] using
        hu n (h-1)
  let s := (range (m+1)).filter (H ≤ ·)
  have hs : ∀ h ∈ s, H ≤ h := fun h hh => (mem_filter.mp hh).2
  refine le_trans ?_ ((step m H s (cut H s hs)).trans ?_)
  · apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz m)
    apply sum_le_sum
    intro h _
    apply (hb m h).trans
    apply sum_le_sum
    intro k _
    have ht := ar k {h}
    rw [sum_singleton] at ht
    exact mul_le_mul_of_nonneg_right ht (hn _ _)
  · rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg R0 H) hle

end Walsh

