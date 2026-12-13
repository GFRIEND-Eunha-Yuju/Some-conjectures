import WalshMetric
open GromovHausdorff
namespace Walsh
variable {X Y : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

/-- The two metric spaces carry their rescaled distances. Multiplication by
the square root of the respective order recovers the number of edges. -/
structure Insertion (n k : ℕ) (ι : X → Y) : Prop where
  smaller : k < n
  diameter : ∀ x y : X, dist x y * Real.sqrt (n-k:ℕ) ≤ (n:ℝ)
  subdivision : ∀ x y : X,
    |dist x y * Real.sqrt (n-k:ℕ) - dist (ι x) (ι y) * Real.sqrt n| ≤ 1
  cover : ∀ y, ∃ x, dist y (ι x) * Real.sqrt n ≤ (k:ℝ)

variable {n k : ℕ} {ι : X → Y}

theorem Insertion.distortion (h : Insertion n k ι) (x y : X) :
    |dist x y - dist (ι x) (ι y)| ≤ 1/Real.sqrt n +
      n * (1/Real.sqrt (n-k:ℕ) - 1/Real.sqrt n) := by
  have hn := h.smaller
  have hn' : 0 < n := by omega
  have hm : 0 < n-k := by omega
  let a := Real.sqrt n
  let b := Real.sqrt (n-k:ℕ)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hab : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n k)
  have hd : 0 ≤ 1/b-1/a := sub_nonneg.mpr (one_div_le_one_div_of_le hb hab)
  have he : dist x y - dist (ι x) (ι y) =
      (dist x y * b - dist (ι x) (ι y) * a)/a + dist x y * b * (1/b-1/a) := by
    field_simp
    <;> ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (h.subdivision x y) ha.le
  · rw [abs_of_nonneg (mul_nonneg (mul_nonneg dist_nonneg hb.le) hd)]
    exact mul_le_mul_of_nonneg_right (h.diameter x y) hd

theorem Insertion.gh_bound (h : Insertion n k ι) :
    ghDist X Y ≤ ((2:ℝ)*k+1)/Real.sqrt n + n*(1/Real.sqrt (n-k:ℕ)-1/Real.sqrt n) := by
  have hn := h.smaller
  have hn' : 0 < n := by omega
  have ha : 0 < Real.sqrt n := by positivity
  have hcover : ∀ y : Y, ∃ x : (Set.univ : Set X), dist y (ι x.val) ≤ k/Real.sqrt n := by
    intro y
    obtain ⟨x, hx⟩ := h.cover y
    exact ⟨⟨x,Set.mem_univ x⟩,(le_div_iff₀ ha).mpr hx⟩
  have hg := ghDist_le_of_approx_subsets (s := (Set.univ : Set X))
    (fun x => ι x.val) (ε₁ := 0) (fun x => ⟨x,Set.mem_univ x, by simp⟩)
    hcover (fun x y => h.distortion x.val y.val)
  have hm : 0 < n-k := by omega
  have hab := one_div_le_one_div_of_le (by positivity : 0 < Real.sqrt (n-k:ℕ))
    (show Real.sqrt (n-k:ℕ) ≤ Real.sqrt n from Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n k))
  have H := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hab)
  have hc : ((2:ℝ)*k+1)/Real.sqrt n = 2*((k:ℝ)/Real.sqrt n) + 1/Real.sqrt n := by ring
  rw [hc]
  linarith [show 0 ≤ (k:ℝ)/Real.sqrt n by positivity,show 0 ≤ 1/Real.sqrt n by positivity]

theorem Insertion.test_bound (h : Insertion n k ι) (f : GHSpace → ℝ) {L : ℝ}
    (hL : 0 ≤ L) (hf : ∀ p, f p ∈ Set.Icc 0 1)
    (hlip : ∀ p q, |f p - f q| ≤ L * dist p q) :
    |f (toGHSpace X) - f (toGHSpace Y)| ≤ metricErr L n k := by
  rw [metricErr, ite_eq_left h.smaller]
  refine le_min ?_ ((hlip _ _).trans (mul_le_mul_of_nonneg_left h.gh_bound hL))
  obtain ⟨a,b⟩ := hf (toGHSpace X)
  obtain ⟨c,d⟩ := hf (toGHSpace Y)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
end Walsh

