import Q474.Counter.BranchMass
import Q474.EffectiveGap

/-! All factors enter the total height and the radical. Only the selected
factor needs a positive linear slope. -/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open scoped NumberField Classical
open Finset

namespace Q474.Counter
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

def targetMass (V : Finset (FinPlace K)) (z : Fin n → K)
    (h cost : Fin n → ℝ) (loss : ℝ)
    (hint : ∀ v ∈ V, ∀ j, v.valuation K (z j) ≤ 1)
    (hc : ∀ i, 0 ≤ cost i)
    (hp : ∀ i, ∑ v ∈ V, primeTerm (z i) v ≤ h i + cost i)
    (hg : ∑ i, h i ≤ radical V z + loss)
    : OrbitMass (𝓞 K) (1 : K) z := by
  let r (i : Fin n) := h i + cost i - ∑ v ∈ V, primeTerm (z i) v
  have hr (i : Fin n) : 0 ≤ r i := sub_nonneg.mpr (hp i)
  refine ⟨V, primeWeight, fun v _ => primeWeight_nonneg v, hint,
    fun v _ => (placeOrder v K).at_one, ∑ i, r i, ∑ i, h i, h, ∑ i, cost i, loss,
    sum_nonneg (fun i _ => hr i), ?_, ?_, hg⟩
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

def targetBranches (V : Finset (FinPlace K)) (z : Fin n → K)
    (ι : Fin n → Type) [∀ i, Finite (ι i)] (x : ∀ i, ι i → K)
    (b : Fin n → Place K → ℝ) (loss : ℝ)
    (hz : ∀ i, z i ≠ 0) (hc : ∀ i v, 0 ≤ b i v)
    (hb : ∀ i, Function.HasFiniteSupport (b i))
    (hn : ∀ i v, 0 ≤ mass (x i) (z i) v + b i v)
    (hint : ∀ v ∈ V, ∀ i, v.valuation K (z i) ≤ 1)
    (hcoeff : ∀ v ∈ V, ∀ i, b i (.fin v) = 0)
    (hx : ∀ v ∈ V, ∀ i, (Place.fin v).abvMax (x i) = 1)
    (hg : ∑ i, absoluteHeight (x i) ≤ radical V z + loss)
    : OrbitMass (𝓞 K) (1 : K) z :=
  targetMass V z (fun i => absoluteHeight (x i)) (fun i => localCost (b i))
    loss hint (fun i => finsum_nonneg (hc i))
    (fun i => partial_height (x i) (z i) (hz i) (b i) (hb i) (hn i) V
      (fun v hv => hint v hv i) (fun v hv => hcoeff v hv i) (fun v hv => hx v hv i))
    hg

def targetValues (V : Finset (FinPlace K))
    (σ : Fin n → Type) [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    (x c : ∀ i, σ i → K) (loss : ℝ)
    (hx : ∀ i, x i ≠ 0)
    (hz : ∀ i, ∑ j, c i j * x i j ≠ 0)
    (hc : ∀ v ∈ V, ∀ i j, v.abv (c i j) ≤ 1)
    (hm : ∀ v ∈ V, ∀ i, (Place.fin v).abvMax (x i) = 1)
    (hg : ∑ i, absoluteHeight (x i) ≤ radical V (fun i => ∑ j, c i j * x i j) + loss)
    : OrbitMass (𝓞 K) (1 : K) (fun i => ∑ j, c i j * x i j) := by
  refine targetBranches V _ σ x (fun i => coeffError (c i)) loss hz
    (fun i => coeffError_nonneg (c i)) (fun i => coeffError_finite (c i))
    (fun i v => corrected_mass_nonneg (c i) (x i) v (hx i) (hz i)) ?_ ?_ hm hg
  · intro v hv i
    have h := linear_bound (c i) (x i) (Place.fin v)
    rw [finite_coeffBound (c i) v (hc v hv i), hm v hv i, one_mul, Place.abv_fin] at h
    exact (v.abv_le_one_iff _).mp h
  · intro v hv i
    rw [coeffError, finite_coeffBound (c i) v (hc v hv i), Real.log_one, mul_zero]

def targetJoint {P Q : Problem} {Z : Set P.X} {W : Set Q.X} {C D : ℤ}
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
    : OrbitMass (𝓞 K) (1 : K) (fun i => ∑ j, c i j * x i j) := by
  refine targetValues V σ x c loss hx hz hc hm ?_
  have hi := h p q hp hq k discrepancy multiplicity exceptionalHeight
    L _ _ logIndex hL hd he hfirst hsecond hc₁ hc₂
  linarith only [hi,herr]

/-- Isolate the chosen branch even if the list contains pure time terms. -/
theorem target_isolate {P Q : Problem} {Z : Set P.X} {W : Set Q.X} {C D : ℤ}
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
    (i : Fin n) (j l : σ i) (hl : x i l ≠ 0)
    (u : K) (m a b : ℕ) (hmpos : 0 < m)
    (hratio : x i j / x i l = ((m : K) ^ a / (m : K) ^ b) * u ^ m)
    (slope logCoeff fixedCost scale : ℝ)
    (B E : ℕ) (hcut : Q474.cutoff B E < m)
    (hscale : 0 < scale) (hslope : 1 ≤ scale * (height u - 2 * slope))
    (hb : scale * ((a : ℝ) + b + 2 * logCoeff) ≤ B)
    (hcost : scale * (2 * (fixedCost + ∑ t, localCost (coeffError (c t)))) ≤ E)
    (hupper : loss ≤ slope * m + logCoeff * Real.log m + fixedCost) :
    ∃ v ∈ V, (placeOrder v K).ord (∑ t, c i t * x i t) = 1 ∧
      ∀ r, r ≠ i → (placeOrder v K).ord (∑ t, c r t * x r t) = 0 := by
  let D' := targetJoint h p q hp hq V σ x c loss hx hz hc hm k
    discrepancy multiplicity exceptionalHeight L logIndex hL hd he hfirst hsecond hc₁ hc₂ herr
  have gap := Q474.support_gap (x i) j l hl u m a b hmpos hratio loss
    (∑ t, localCost (coeffError (c t))) slope logCoeff fixedCost scale B E hcut
    hscale hslope hb hcost hupper
  exact Q474.place_isolation D'.places (fun r => ∑ t, c r t * x r t) D'.weight i
    D'.nonneg D'.integral D'.remainder D'.totalHeight (D'.height i) D'.cost
    D'.losses D'.remainder_nonneg (D'.part i) D'.full D'.global_bound gap

end
end Q474.Counter
