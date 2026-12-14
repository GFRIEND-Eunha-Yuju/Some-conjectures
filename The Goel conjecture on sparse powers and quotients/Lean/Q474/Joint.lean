import Q474.ActualCounts
import Q474.PositiveSlope

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open scoped NumberField Classical
open Finset

namespace Q474
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def countedValues {P Q : Problem} {Z : Set P.X} {W : Set Q.X} {C D : ℤ}
    (h : DoubleEstimate P Q Z W C D)
    (p : Lift P) (q : Lift Q) (hp : p.off Z) (hq : q.off W)
    (V : Finset (FinPlace K))
    (σ : Fin n → Type) [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    (x c : ∀ i, σ i → K) (loss : ℝ)
    (hx : ∀ i, x i ≠ 0)
    (hz : ∀ i, ∑ j, c i j * x i j ≠ 0)
    (hc : ∀ v ∈ V, ∀ i j, v.abv (c i j) ≤ 1)
    (hm : ∀ v ∈ V, ∀ i, (Place.fin v).abvMax (x i) = 1)
    (k : ℕ) (discrepancy multiplicity exceptionalHeight : Fin k → ℝ)
    (L logIndex : ℝ) (hL : 1 ≤ L)
    (hd : ∀ i, multiplicity i ≤ L * discrepancy i)
    (he : ∀ i, 0 ≤ exceptionalHeight i)
    (hfirst : (∑ i, discrepancy i * exceptionalHeight i) ≤ P.hKD.height p.lift)
    (hsecond : (∑ i, absoluteHeight (x i)) +
      (∑ i, (discrepancy i - multiplicity i) * exceptionalHeight i) ≤ Q.hKD.height q.lift)
    (hc₁ : p.count ≤ logIndex)
    (hc₂ : q.count ≤ radical V (fun i => ∑ j, c i j * x i j) + logIndex)
    (herr : L * logIndex + (L - 1) * p.correction C + q.correction D ≤ loss)
    (hgap : ∀ i, 2 * (loss + ∑ j, localCost (coeffError (c j))) < absoluteHeight (x i)) :
    Arithmetic.BranchCounts (𝓞 K) K n := by
  refine evaluatedCounts V σ x c loss hx hz hc hm ?_ hgap
  have hi := h p q hp hq k discrepancy multiplicity exceptionalHeight
    L _ _ logIndex hL hd he hfirst hsecond hc₁ hc₂
  linarith only [hi,herr]

end
end Q474
