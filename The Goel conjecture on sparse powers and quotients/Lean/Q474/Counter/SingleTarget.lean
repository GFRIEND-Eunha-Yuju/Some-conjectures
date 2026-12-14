import Q474.Counter.TargetCount

/-! One reduced hypersurface: the two height bounds produce a rational
prime of exact order one without factoring the Laurent polynomial. -/

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open scoped NumberField Classical
open Finset

namespace Q474.Counter

set_option synthInstance.maxSize 1500 in
theorem single_target_prime {K : Type*} [Field K] [NumberField K]
    {ι : Type} [Fintype ι] [Nonempty ι]
    {P Q : Problem} {Z : Set P.X} {W : Set Q.X} {C D : ℤ}
    (h : DoubleEstimate P Q Z W C D)
    (p : Lift P) (q : Lift Q) (hp : p.off Z) (hq : q.off W)
    (V : Finset (FinPlace K)) (x c : ι → K) (loss : ℝ)
    (z : ℤ) (hz : z ≠ 0) (hval : ∑ j, c j * x j = (z : K))
    (hc : ∀ v ∈ V, ∀ j, v.abv (c j) ≤ 1)
    (hm : ∀ v ∈ V, (Place.fin v).abvMax x = 1)
    (k : ℕ) (discrepancy multiplicity exceptionalHeight : Fin k → ℝ)
    (L logIndex : ℝ) (hL : 1 ≤ L)
    (hd : ∀ i, multiplicity i ≤ L * discrepancy i)
    (he : ∀ i, 0 ≤ exceptionalHeight i)
    (hfirst : (∑ i, discrepancy i * exceptionalHeight i) ≤ P.hKD.height p.lift)
    (hsecond : absoluteHeight x +
      (∑ i, (discrepancy i - multiplicity i) * exceptionalHeight i) ≤ Q.hKD.height q.lift)
    (hc₁ : p.count ≤ logIndex)
    (hc₂ : q.count ≤ radical V (fun _ : Fin 1 => (z : K)) + logIndex)
    (herr : L * logIndex + (L - 1) * p.correction C + q.correction D ≤ loss)
    (j l : ι) (hl : x l ≠ 0) (u : K) (m : ℕ) (hmpos : 0 < m)
    (hratio : x j / x l = u ^ m)
    (slope logCoeff fixedCost scale : ℝ)
    (B E : ℕ) (hcut : Q474.cutoff B E < m)
    (hscale : 0 < scale) (hslope : 1 ≤ scale * (height u - 2 * slope))
    (hb : scale * (2 * logCoeff) ≤ B)
    (hcost : scale * (2 * (fixedCost + localCost (coeffError c))) ≤ E)
    (hupper : loss ≤ slope * m + logCoeff * Real.log m + fixedCost) :
    HasSimplePrime z := by
  have hx : x ≠ 0 := fun hx => hl (congrFun hx l)
  have hn : ∑ j, c j * x j ≠ 0 := by rw [hval]; exact_mod_cast hz
  obtain ⟨v, _, hi, _⟩ := target_isolate (n := 1) h p q hp hq V (fun _ => ι)
    (fun _ => x) (fun _ => c) loss (fun _ => hx) (fun _ => hn)
    (fun v hv _ => hc v hv) (fun v hv _ => hm v hv)
    k discrepancy multiplicity exceptionalHeight L logIndex hL hd he hfirst
    (by simpa using hsecond) hc₁ (by simpa only [hval] using hc₂) herr
    0 j l hl u m 0 0 hmpos (by simpa using hratio)
    slope logCoeff fixedCost scale B E hcut hscale hslope
    (by simpa using hb) (by simpa using hcost) hupper
  rw [hval] at hi
  exact exists_prime_dvd_once_of_placeOrder v hi

end Q474.Counter
