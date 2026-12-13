import WalshDist

namespace Walsh.Rose
open GromovHausdorff
noncomputable section

private def rate (n : ℕ) : ℝ := if n = 0 then 1 else Real.sqrt n

private theorem rate_pos (n : ℕ) : 0 < rate n := by
  unfold rate
  split
  · exact one_pos
  · positivity

/-- A separate type prevents the scaled and original metrics from sharing
an instance. -/
private def Resized (X : Type) (_n : ℕ) : Type := X

private instance resizedFinite (X : Type) [Finite X] (n : ℕ) : Finite (Resized X n) :=
  inferInstanceAs (Finite X)

private instance resizedNonempty (X : Type) [Nonempty X] (n : ℕ) : Nonempty (Resized X n) :=
  inferInstanceAs (Nonempty X)

private instance resizedMetric (X : Type) [MetricSpace X] (n : ℕ) : MetricSpace (Resized X n) where
  dist x y := dist (show X from x) (show X from y) / rate n
  dist_self x := by rw [dist_self (show X from x), zero_div]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle _ _ _) (rate_pos n).le
  eq_of_dist_eq_zero := by
    intro x y h
    exact (@dist_eq_zero X _ x y).mp ((div_eq_zero_iff.mp h).resolve_right (rate_pos n).ne')

/-- A metric space of order n on the square-root scale. -/
def scaled (X : Type) [MetricSpace X] [Finite X] [Nonempty X] (n : ℕ) : GHSpace :=
  toGHSpace (Resized X n)

private theorem recover {X : Type} [MetricSpace X] {n : ℕ} (hn : 0 < n)
    (x y : Resized X n) :
    dist x y * Real.sqrt n = dist (show X from x) (show X from y) := by
  change dist (show X from x) (show X from y) / rate n * Real.sqrt n = _
  rw [rate, ite_eq_right hn.ne', div_mul_cancel₀ _ (by positivity)]

theorem scaled_test {X Y : Type} [MetricSpace X] [Finite X] [Nonempty X]
    [MetricSpace Y] [Finite Y] [Nonempty Y] {n k : ℕ}
    (hk : k < n) (ι : X → Y)
    (diameter : ∀ x y : X, dist x y ≤ (n:ℝ))
    (subdivision : ∀ x y, |dist x y - dist (ι x) (ι y)| ≤ 1)
    (cover : ∀ y, ∃ x, dist y (ι x) ≤ (k:ℝ))
    (f : GHSpace → ℝ) {L : ℝ} (hL : 0 ≤ L) (hf : ∀ p, f p ∈ Set.Icc 0 1)
    (hlip : ∀ p q, |f p - f q| ≤ L * dist p q) :
    |f (scaled Y n) - f (scaled X (n-k))| ≤ metricErr L n k := by
  let j : Resized X (n-k) → Resized Y n := ι
  have hn : 0 < n := by omega
  have hm : 0 < n-k := by omega
  have h : Insertion n k j := by
    refine ⟨hk, ?_, ?_, ?_⟩
    · intro x y
      rw [recover hm]
      exact diameter x y
    · intro x y
      rw [recover hm, recover hn]
      exact subdivision x y
    · intro y
      obtain ⟨x,hx⟩ := cover y
      refine ⟨x,?_⟩
      rw [recover hn]
      exact hx
  rw [abs_sub_comm]
  exact h.test_bound f hL hf hlip

end
end Walsh.Rose
