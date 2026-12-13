import CodeLower
import CodeUpper
import WalshFacts

/-! Transfer of bounded observables through the two explicit centre decompositions. -/

open Filter Topology Finset
namespace Walsh.Code
open scoped Classical

noncomputable def BF (F : ∀ h, Sym2 (layer h).α → ℝ) (n h : ℕ) : ℝ :=
  ∑ p ∈ bicentric h n, F h p

/-- We assign zero weight to the one-vertex central tree, the only tree of radius zero. -/
noncomputable def CF (G : ∀ h, Multiset (layer h).α → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | h + 1 => ∑ t ∈ centric h n, G h t

noncomputable def sumB (F : ∀ h, Sym2 (layer h).α → ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ range (n + 1), BF F n h

noncomputable def sumC (G : ∀ h, Multiset (layer h).α → ℝ) (n : ℕ) : ℝ :=
  ∑ h ∈ range (n + 1), CF G n h

/-- An observable whose change under insertion satisfies the distortion estimate
has the same limiting mean on the two diameter parities as on all free trees. -/
theorem observable_transfer (F : ∀ h, Sym2 (layer h).α → ℝ)
    (G : ∀ h, Multiset (layer h).α → ℝ) (a L : ℝ) (hL : 0 ≤ L)
    (hF : ∀ h p, 0 ≤ F h p ∧ F h p ≤ 1)
    (hG : ∀ h t, 0 ≤ G h t ∧ G h t ≤ 1)
    (close : ∀ n h, ∀ k ≤ n, ∀ p ∈ bicentric h (n-k), ∀ s ∈ root (layer h).full k,
      |G h (p.toMultiset + s) - F h p| ≤ metricErr L n k)
    (hmean : Tendsto (fun n => (sumB F n + sumC G n) / (b n + c n)) atTop (𝓝 a)) :
    Tendsto (fun n => sumB F n / b n) atTop (𝓝 a) ∧
    Tendsto (fun n => sumC G n / c n) atTop (𝓝 a) := by
  refine shape_transfer (BF F) (CF G) (sumB F) (sumC G) L a hL ?_ ?_ ?_ ?_
    (fun _ => rfl) (fun _ => rfl) ?_ ?_ hmean
  · exact fun _ h => sum_nonneg fun p _ => (hF h p).1
  · intro n h
    cases h with
    | zero => exact le_rfl
    | succ h => exact sum_nonneg fun t _ => (hG h t).1
  · intro n h
    unfold BF
    refine (sum_le_sum (s := bicentric h n) (fun p _ => (hF h p).2)).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_one, bicentric_card]
  · intro n h
    cases h with
    | zero => exact cHeight_nonneg n 0
    | succ h =>
      rw [CF]
      refine (sum_le_sum (s := centric h n) (fun t _ => (hG h t).2)).trans ?_
      rw [sum_const, nsmul_eq_mul, mul_one, centric_card]
  · intro n h
    exact weighted_insert_lower h n (F h) (G h) (metricErr L n)
      (fun t _ => (hG h t).1) (close n h)
  · intro n h
    exact weighted_insert_upper n h (F h) (G h) (metricErr L n)
      (fun t _ => hG h t) (fun k hk _ => close n h k hk)

end Walsh.Code
