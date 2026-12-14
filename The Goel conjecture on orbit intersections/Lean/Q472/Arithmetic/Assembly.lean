import Q472.Arithmetic.Places
import Q472.Arithmetic.Gap

/-!
# From non-torsion and a projective height theorem to repeated-index bounds

The coefficient family p is fixed. Its evaluations a include the sign on
the right. The gap is taken over off-diagonal pairs on each side separately.
-/

namespace Q472.Arithmetic.Assembly

open Q472.Height.Blocks

variable {K P I J : Type*} [Field K] [NumberField K] [Fintype I] [Fintype J]

noncomputable def gap (x : I ⊕ J → Kˣ) : ℝ :=
  min (Gap.gap (fun i : I => x (Sum.inl i))) (Gap.gap (fun j : J => x (Sum.inr j)))

theorem gap_pos (x : I ⊕ J → Kˣ)
    (hl : ∀ i k : I, i ≠ k → ¬ IsOfFinOrder (x (Sum.inl i) / x (Sum.inl k)))
    (hr : ∀ j k : J, j ≠ k → ¬ IsOfFinOrder (x (Sum.inr j) / x (Sum.inr k))) :
    0 < gap x :=
  lt_min (Gap.gap_pos (fun i : I => x (Sum.inl i)) hl)
    (Gap.gap_pos (fun j : J => x (Sum.inr j)) hr)

noncomputable def numerator (S : Places K P) (x : I ⊕ J → Kˣ)
    (p : I ⊕ J → Polynomial K) (H : ℝ) : ℝ :=
  H * (1 + S.cost x p) + Coefficients.cost p + Coefficients.cost p

noncomputable def bound (S : Places K P) (x : I ⊕ J → Kˣ)
    (p : I ⊕ J → Polynomial K) (H : ℝ) : ℕ :=
  ⌈numerator S x p H / gap x⌉₊

/-- The deep input is restricted to actual minimal blocks. In applications
H is fixed by the field and the total number of terms. -/
theorem repeated (S : Places K P) (x a : I ⊕ J → Kˣ)
    (p : I ⊕ J → Polynomial K) {n m : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hl : ∀ i k : I, i ≠ k → ¬ IsOfFinOrder (x (Sum.inl i) / x (Sum.inl k)))
    (hr : ∀ j k : J, j ≠ k → ¬ IsOfFinOrder (x (Sum.inr j) / x (Sum.inr k)))
    (ha : ∀ z, ∃ k ≤ max n m, (a z : K) = (p z).eval (k : K))
    (hblock : ∀ b, IsMinimal (terms x a n m) b →
      blockHeight (terms x a n m) b ≤ H * (1 + S.count (terms x a n m) b)) :
    Q472.Pairing.Separation.RepeatedBounds
      (fun z => (terms x a n m z : K)) n m (bound S x p H) := by
  have hg := gap_pos x hl hr
  refine repeated_bounds (n := n) (m := m) (D := bound S x p H)
    (W := S.cost x p) (E := Coefficients.cost p)
    x a (S.count (terms x a n m)) hg hH ?_ ?_
    (Coefficients.coeff_le p a ha) ?_ hblock ?_
  · intro i k hik
    exact (min_le_left _ _).trans (Gap.gap_le (fun j : I => x (Sum.inl j)) hik)
  · intro j k hjk
    exact (min_le_right _ _).trans (Gap.gap_le (fun i : J => x (Sum.inr i)) hjk)
  · intro b _
    exact S.count_le x a p (Sum.elim (fun _ : I => n) (fun _ : J => m)) ha b
  · exact (div_le_iff₀ hg).mp (Nat.le_ceil (numerator S x p H / gap x))

end Q472.Arithmetic.Assembly
