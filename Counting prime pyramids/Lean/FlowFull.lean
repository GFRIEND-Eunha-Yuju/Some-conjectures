import FlowDegrees
import FlowExpansion
import FlowCut

namespace Q404
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem flowHalf (A : ι → ι → ℝ) (b d : ι → ℝ) (c D δ η : ℝ)
    (ha : ∀ i j, 0 ≤ A i j)
    (hc : 0 < c) (hc' : c < 1/4) (hη : η = c/100)
    (hD : 0 < D) (hδ : 0 < δ)
    (hr : ∀ i, (1-η)*D ≤ ∑ j, A i j ∧ ∑ j, A i j ≤ (1+η)*D)
    (hs : ∀ j, ∑ i, A i j ≤ (1+η)*D)
    (hb : ∀ i, b i ≤ δ*(1+η)) (hd : ∀ j, δ*(1-η) ≤ d j)
    (hexp : ∀ X Y : Finset ι, Fintype.card ι ≤ X.card + Y.card →
      c*D*(min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j)
    (X Y : Finset ι) (hxy : X.card ≤ Y.card) :
    (∑ i ∈ X, b i) - (∑ j ∈ Yᶜ, d j) ≤ ∑ i ∈ X, ∑ j ∈ Y, 2*δ/D*A i j := by
  simp_rw [← Finset.mul_sum]
  exact (residual_cut b d hb hd X Y).trans (flowCut (by positivity) (by positivity)
    hc hc' hη hD hδ (sum_nonneg fun i _ => sum_nonneg fun j _ => ha i j)
    (flowDegree A D η ha (fun i => (hr i).1) hs X Y)
    (flowExpansion A c D η ha hc hD (fun i => (hr i).2) hexp X Y hxy))

theorem flowFull (A : ι → ι → ℝ) (b d : ι → ℝ) (c D δ η : ℝ)
    (ha : ∀ i j, 0 ≤ A i j)
    (hc : 0 < c) (hc' : c < 1/4) (hη : η = c/100)
    (hD : 0 < D) (hδ : 0 < δ)
    (hr : ∀ i, (1-η)*D ≤ ∑ j, A i j ∧ ∑ j, A i j ≤ (1+η)*D)
    (hs : ∀ j, (1-η)*D ≤ ∑ i, A i j ∧ ∑ i, A i j ≤ (1+η)*D)
    (hb : ∀ i, δ*(1-η) ≤ b i ∧ b i ≤ δ*(1+η))
    (hd : ∀ j, δ*(1-η) ≤ d j ∧ d j ≤ δ*(1+η))
    (ht : ∑ i, b i = ∑ j, d j)
    (hexp : ∀ X Y : Finset ι, Fintype.card ι ≤ X.card + Y.card →
      c*D*(min X.card Y.card : ℕ) ≤ ∑ i ∈ X, ∑ j ∈ Y, A i j)
    (X Y : Finset ι) :
    (∑ i ∈ X, b i) - (∑ j ∈ Yᶜ, d j) ≤ ∑ i ∈ X, ∑ j ∈ Y, 2*δ/D*A i j := by
  rcases le_total X.card Y.card with hl|hl
  · exact flowHalf A b d c D δ η ha hc hc' hη hD hδ hr (fun i => (hs i).2)
      (fun i => (hb i).2) (fun j => (hd j).1) hexp X Y hl
  · have he : (∑ i ∈ X, b i) - (∑ j ∈ Yᶜ, d j) =
        (∑ j ∈ Y, d j) - (∑ i ∈ Xᶜ, b i) := by
      linarith only [ht, sum_add_sum_compl X b, sum_add_sum_compl Y d]
    rw [he, sum_comm]
    apply flowHalf (fun i j => A j i) d b c D δ η (fun i j => ha j i) hc hc' hη hD hδ
      hs (fun i => (hr i).2) (fun i => (hd i).2) (fun j => (hb j).1) _ Y X hl
    intro S T h
    rw [min_comm, sum_comm]
    exact hexp T S (by omega)

end Q404
