import Q474.HeightBudget

open Finset OAI.NumberTheory.Transcendence.Arith
open scoped NumberField Classical

namespace Q474
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def radical (V : Finset (FinPlace K)) (z : Fin n → K) : ℝ :=
  ∑ v ∈ V, if 0 < ∑ j, ((Counter.placeOrder v K).ord (z j)).toNat
    then primeWeight v else 0

/-- Subtract the good-place contributions from the complete height. -/
def assembleMass (V : Finset (FinPlace K)) (z : Fin n → K)
    (h cost : Fin n → ℝ) (loss : ℝ)
    (hint : ∀ v ∈ V, ∀ j, v.valuation K (z j) ≤ 1)
    (hc : ∀ i, 0 ≤ cost i)
    (hp : ∀ i, ∑ v ∈ V, primeTerm (z i) v ≤ h i + cost i)
    (hg : ∑ i, h i ≤ radical V z + loss)
    (hgap : ∀ i, 2 * (loss + ∑ j, cost j) < h i) :
    Arithmetic.BranchCounts (𝓞 K) K n := by
  let r (i : Fin n) := h i + cost i - ∑ v ∈ V, primeTerm (z i) v
  have hr (i : Fin n) : 0 ≤ r i := sub_nonneg.mpr (hp i)
  refine ⟨V, z, primeWeight, h, ∑ i, r i, ∑ i, h i, ∑ i, cost i, loss,
    fun v _ => primeWeight_nonneg v, hint, sum_nonneg (fun i _ => hr i),
    ?_, ?_, hg, hgap⟩
  · intro i
    have hi := single_le_sum (f := r) (fun j _ => hr j) (mem_univ i)
    change h i ≤ (∑ v ∈ V, primeTerm (z i) v) + ∑ j, r j
    have he : h i ≤ (∑ v ∈ V, primeTerm (z i) v) + r i := by
      unfold r
      linarith only [hc i]
    exact he.trans (add_le_add le_rfl hi)
  · have he : (∑ v ∈ V, ((∑ j, ((Counter.placeOrder v K).ord (z j)).toNat : ℕ) : ℝ)
        * primeWeight v) = ∑ j, ∑ v ∈ V, primeTerm (z j) v := by
      simp only [Nat.cast_sum, sum_mul, primeTerm]
      rw [sum_comm]
    rw [he, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    unfold r
    linarith

def localCost (b : Place K → ℝ) : ℝ := ∑ᶠ v, b v

/-- Each support can have its own cardinality. -/
def branchCounts (V : Finset (FinPlace K)) (z : Fin n → K)
    (ι : Fin n → Type) [∀ i, Finite (ι i)] (x : ∀ i, ι i → K)
    (b : Fin n → Place K → ℝ) (loss : ℝ)
    (hz : ∀ i, z i ≠ 0) (hc : ∀ i v, 0 ≤ b i v)
    (hb : ∀ i, Function.HasFiniteSupport (b i))
    (hn : ∀ i v, 0 ≤ mass (x i) (z i) v + b i v)
    (hint : ∀ v ∈ V, ∀ i, v.valuation K (z i) ≤ 1)
    (hcoeff : ∀ v ∈ V, ∀ i, b i (.fin v) = 0)
    (hx : ∀ v ∈ V, ∀ i, (Place.fin v).abvMax (x i) = 1)
    (hg : ∑ i, absoluteHeight (x i) ≤ radical V z + loss)
    (hgap : ∀ i, 2 * (loss + ∑ j, localCost (b j)) < absoluteHeight (x i)) :
    Arithmetic.BranchCounts (𝓞 K) K n :=
  assembleMass V z (fun i => absoluteHeight (x i)) (fun i => localCost (b i))
    loss hint (fun i => finsum_nonneg (hc i))
    (fun i => partial_height (x i) (z i) (hz i) (b i) (hb i) (hn i) V
      (fun v hv => hint v hv i) (fun v hv => hcoeff v hv i) (fun v hv => hx v hv i))
    hg hgap

end
end Q474
