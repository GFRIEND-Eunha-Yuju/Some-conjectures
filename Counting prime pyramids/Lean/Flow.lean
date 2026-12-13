import FlowFull
import FlowNetwork
namespace Q404
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Near-uniform doubly stochastic weights on an expanding bipartite graph. -/
theorem near_uniform (A : ι → ι → ℝ) (c D δ : ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hc : 0 < c) (hc' : c < 1/4)
    (hD : 0 < D) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hr : ∀ i, |(∑ j, A i j)-D| ≤ δ*(c/100)*D)
    (hs : ∀ j, |(∑ i, A i j)-D| ≤ δ*(c/100)*D)
    (hexp : ∀ X Y : Finset ι, Fintype.card ι ≤ X.card + Y.card →
      c*D*(min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j) :
    ∃ P : ι → ι → ℝ, (∀ i j, (1-δ)/D*A i j ≤ P i j) ∧
      (∀ i j, P i j ≤ (1+δ)/D*A i j) ∧
      (∀ i, ∑ j, P i j = 1) ∧ (∀ j, ∑ i, P i j = 1) := by
  let b (i : ι) := 1-(1-δ)/D*(∑ j, A i j)
  let d (j : ι) := 1-(1-δ)/D*(∑ i, A i j)
  have he : 0 ≤ c/100 := by positivity
  have hb := fun i => residual_bounds hD hδ hδ' he (hr i)
  have hd := fun i => residual_bounds hD hδ hδ' he (hs i)
  have ht : ∑ i, b i = ∑ j, d j := by
    unfold b d
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_comm (f := A)]
  have h₀ : 0 ≤ δ*(1-c/100) := mul_nonneg hδ.le (by linarith)
  have cut := flowFull A b d c D δ (c/100) ha hc hc' rfl hD hδ
    (fun i => (hb i).1) (fun j => (hd j).1)
    (fun i => (hb i).2) (fun j => (hd j).2) ht hexp
  obtain ⟨f,hf₁,hf₂,hfr,hfs⟩ := fractional_flow b d (fun i j => 2*δ/D*A i j)
    (fun i => h₀.trans (hb i).2.1) (fun j => h₀.trans (hd j).2.1)
    (fun i j => mul_nonneg (by positivity) (ha i j)) ht cut
  refine ⟨fun i j => (1-δ)/D*A i j + f i j, ?_, ?_, ?_, ?_⟩
  · exact fun i j => le_add_of_nonneg_right (hf₁ i j)
  · intro i j
    calc
      _ ≤ (1-δ)/D*A i j + 2*δ/D*A i j := add_le_add_right (hf₂ i j) _
      _ = _ := by ring
  · intro i
    rw [sum_add_distrib, ← mul_sum, hfr]
    unfold b
    ring
  · intro j
    rw [sum_add_distrib, ← mul_sum, hfs]
    unfold d
    ring

end Q404
