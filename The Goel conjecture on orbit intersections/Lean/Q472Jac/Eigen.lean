import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Algebra.Rat

/-! The last differential step in the Jacobian argument for nondegenerate sums.
Applying D − a to every summand kills the component of eigenvalue a. -/

namespace Q472Jac

variable {K : Type} [Field K] [CharZero K]

private theorem shift_sum (D : Derivation ℚ K K) (a : K) (f : K → K) (xs : List K) :
    (xs.map (fun x => D (f x) - a * f x)).sum =
      D (xs.map f).sum - a * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, map_add, mul_add, sub_add_sub_comm]

private theorem eigen_shift (D : Derivation ℚ K K) {a c y : K}
    (ha : D a = 0) (hc : D c = 0) (hy : D y = c * y) :
    D (D y - a * y) = c * (D y - a * y) := by
  rw [hy, map_sub, D.leibniz, D.leibniz, hc, ha]
  simp only [smul_eq_mul, mul_zero, add_zero, hy, mul_sub, mul_left_comm a c y]

omit [CharZero K] in
private theorem selected_sum (xs : List K) (p : K → Bool) (f : K → K) (b : K)
    (h : ∀ x ∈ xs, f x = if p x then b * x else 0) :
    (xs.map f).sum = b * (xs.filter p).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, h x (by simp),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    cases hp : p x <;> simp [hp, mul_add]

private theorem isolate_one (D : Derivation ℚ K K) (xs : List K) (c : K → K)
    (hc : ∀ x ∈ xs, D (c x) = 0)
    (hn : ∀ ys : List K, ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0)
    (h1 : ∃ x ∈ xs, c x = 1)
    (remaining : List K) (f : K → K) (b : K) (hb : b ≠ 0)
    (hs : (xs.map f).sum = 0)
    (he : ∀ x ∈ xs, D (f x) = c x * f x)
    (ht : ∀ x ∈ xs, c x = 1 → f x = b * x)
    (hz : ∀ x ∈ xs, c x ≠ 1 → c x ∉ remaining → f x = 0)
    (hk : ∀ a ∈ remaining, D a = 0) : False := by
  classical
  induction remaining generalizing f b with
  | nil =>
    let p := fun x => decide (c x = 1)
    have hm : ∀ x ∈ xs, f x = if p x then b * x else 0 := by
      intro x hx
      by_cases h : c x = 1
      · simpa [p, h] using ht x hx h
      · simpa [p, h] using hz x hx h (by simp)
    obtain ⟨x, hx, hx1⟩ := h1
    have hmem : x ∈ xs.filter p := List.mem_filter.mpr ⟨hx, by simp [p, hx1]⟩
    have hne : xs.filter p ≠ [] := by
      intro h
      rw [h] at hmem
      simp at hmem
    rw [selected_sum xs p f b hm] at hs
    exact (mul_ne_zero hb (hn _ List.filter_sublist hne)) hs
  | cons a remaining ih =>
    have htail : ∀ t ∈ remaining, D t = 0 :=
      fun t ht' => hk t (List.mem_cons_of_mem _ ht')
    by_cases ha : a = 1
    · refine ih f b hb hs he ht ?_ htail
      intro x hx hne hnot
      exact hz x hx hne (by simp [ha, hne, hnot])
    have hDa : D a = 0 := hk a (by simp)
    refine ih (fun x => D (f x) - a * f x) ((1 - a) * b)
      (mul_ne_zero (sub_ne_zero.mpr (Ne.symm ha)) hb) ?_ ?_ ?_ ?_ htail
    · rw [shift_sum, hs, map_zero, mul_zero, sub_self]
    · intro x hx
      exact eigen_shift D hDa (hc x hx) (he x hx)
    · intro x hx hx1
      rw [he x hx, hx1, ht x hx hx1, ← sub_mul, mul_assoc]
    · intro x hx hne hnot
      by_cases h : c x = a
      · rw [he x hx, h, sub_self]
      · rw [hz x hx hne (by simp [h, hnot]), map_zero, mul_zero, sub_self]

/-- A sum of logarithmically constant eigenvectors equal to −1 cannot be
nondegenerate if it contains a nonzero vector of eigenvalue one. -/
theorem eigen_absurd (D : Derivation ℚ K K) (xs : List K) (hs : xs.sum = -1)
    (hn : ∀ ys : List K, ys.Sublist xs → ys ≠ [] → ys.sum ≠ 0)
    (hc : ∀ x ∈ xs, D (x⁻¹ * D x) = 0)
    (h1 : ∃ x ∈ xs, x ≠ 0 ∧ D x = x) : False := by
  let c := fun x : K => x⁻¹ * D x
  have he : ∀ x : K, D x = c x * x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · dsimp [c]
      rw [mul_comm x⁻¹, mul_assoc, inv_mul_cancel₀ hx, mul_one]
  have hsel : ∃ x ∈ xs, c x = 1 := by
    obtain ⟨x, hx, hx0, hx1⟩ := h1
    exact ⟨x, hx, by simp [c, hx1, hx0]⟩
  refine isolate_one D xs c hc hn hsel (xs.map c) D 1 one_ne_zero ?_ ?_ ?_ ?_ ?_
  · have hsum : ∀ ys : List K, (ys.map D).sum = D ys.sum := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, map_add]
    rw [hsum, hs, map_neg, D.map_one_eq_zero, neg_zero]
  · intro x hx
    have h := congrArg D (he x)
    have hcx : D (c x) = 0 := hc x hx
    rw [D.leibniz, hcx, smul_zero, add_zero, smul_eq_mul] at h
    exact h
  · intro x _ hx1
    exact (he x).trans (by rw [hx1])
  · intro x hx _ hnot
    exact (hnot (List.mem_map.mpr ⟨x, hx, rfl⟩)).elim
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hc x hx

end Q472Jac
