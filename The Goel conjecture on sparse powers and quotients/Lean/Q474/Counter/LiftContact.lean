import Q474.Counter.ContactCount
import Q474.Counter.TargetCount

/-! Combine the actual contact predicates of the two lifts with the
single-branch height gap. The two fields of definition need not coincide.
Valuations of the factors are taken in the field of the second lift. -/

open AlgebraicGeometry OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open scoped NumberField Classical

namespace Q474.Counter
attribute [local instance] FieldOfDefinition.num

variable {P Q : Problem} {Z : Set P.X} {W : Set Q.X} {C D : ℤ} {n : ℕ}

theorem counts_of_reductions (p : Lift P) (q : Lift Q)
    (S : Finset (FinPlace p.field.F)) (T : Finset (FinPlace q.field.F))
    (m : ℕ) (hm : 0 < m) (z : Fin n → q.field.F) (hz : ∀ i, z i ≠ 0)
    (hp : ∀ v : FinPlace p.field.F, v ∉ S → v.valuation p.field.F (m : p.field.F) = 1 →
      ¬ P.contact.hit ⟨p.field.desc.val⟩ v)
    (hq : ∀ v : FinPlace q.field.F, v ∉ T → v.valuation q.field.F (m : q.field.F) = 1 →
      Q.contact.hit ⟨q.field.desc.val⟩ v → v.valuation q.field.F (∏ i, z i) < 1) :
    p.count ≤ Real.log m + max (∑ v ∈ S, primeWeight v) (∑ v ∈ T, primeWeight v) ∧
    q.count ≤ radical (radicalPlaces T m z hz) z +
      (Real.log m + max (∑ v ∈ S, primeWeight v) (∑ v ∈ T, primeWeight v)) := by
  exact ⟨(boundary_count P.contact ⟨p.field.desc.val⟩ S m hm hp).trans
      (add_le_add le_rfl (le_max_left _ _)),
    (divisor_count Q.contact ⟨q.field.desc.val⟩ T m hm z hz hq).trans
      (add_le_add le_rfl (add_le_add le_rfl (le_max_right _ _)))⟩

set_option synthInstance.maxSize 2000 in
set_option maxHeartbeats 600000 in
theorem isolated_of_reductions (h : DoubleEstimate P Q Z W C D)
    (p : Lift P) (q : Lift Q) (hp : p.off Z) (hq : q.off W)
    (S : Finset (FinPlace p.field.F)) (T : Finset (FinPlace q.field.F))
    (m : ℕ) (hm : 0 < m)
    (σ : Fin n → Type) [∀ i, Fintype (σ i)] [∀ i, Nonempty (σ i)]
    (x c : ∀ i, σ i → q.field.F) (loss : ℝ)
    (hx : ∀ i, x i ≠ 0) (hz : ∀ i, ∑ j, c i j * x i j ≠ 0)
    (hc : ∀ v : FinPlace q.field.F, v ∉ T → ∀ i j, v.abv (c i j) ≤ 1)
    (hunit : ∀ v : FinPlace q.field.F, v ∉ T → v.valuation q.field.F (m : q.field.F) = 1 →
      ∀ i, (Place.fin v).abvMax (x i) = 1)
    (k : ℕ) (discrepancy multiplicity exceptionalHeight : Fin k → ℝ)
    (L : ℝ) (hL : 1 ≤ L)
    (hd : ∀ i, multiplicity i ≤ L * discrepancy i)
    (he : ∀ i, 0 ≤ exceptionalHeight i)
    (hfirst : (∑ i, discrepancy i * exceptionalHeight i) ≤ P.hKD.height p.lift)
    (hsecond : (∑ i, absoluteHeight (x i)) +
      (∑ i, (discrepancy i - multiplicity i) * exceptionalHeight i) ≤ Q.hKD.height q.lift)
    (hboundary : ∀ v : FinPlace p.field.F, v ∉ S →
      v.valuation p.field.F (m : p.field.F) = 1 → ¬ P.contact.hit ⟨p.field.desc.val⟩ v)
    (hcontact : ∀ v : FinPlace q.field.F, v ∉ T → v.valuation q.field.F (m : q.field.F) = 1 →
      Q.contact.hit ⟨q.field.desc.val⟩ v →
        v.valuation q.field.F (∏ i, ∑ j, c i j * x i j) < 1)
    (herr : L * (Real.log m + max (∑ v ∈ S, primeWeight v) (∑ v ∈ T, primeWeight v)) +
      (L - 1) * p.correction C + q.correction D ≤ loss)
    (i : Fin n) (j l : σ i) (hl : x i l ≠ 0)
    (u : q.field.F) (a b : ℕ)
    (hratio : x i j / x i l = ((m : q.field.F) ^ a / (m : q.field.F) ^ b) * u ^ m)
    (slope logCoeff fixedCost scale : ℝ)
    (B E : ℕ) (hcut : Q474.cutoff B E < m)
    (hscale : 0 < scale) (hslope : 1 ≤ scale * (height u - 2 * slope))
    (hb : scale * ((a : ℝ) + b + 2 * logCoeff) ≤ B)
    (hcost : scale * (2 * (fixedCost + ∑ t, localCost (coeffError (c t)))) ≤ E)
    (hupper : loss ≤ slope * m + logCoeff * Real.log m + fixedCost) :
    ∃ v : FinPlace q.field.F, v ∉ T ∧ v.valuation q.field.F (m : q.field.F) = 1 ∧
      (placeOrder v q.field.F).ord (∑ t, c i t * x i t) = 1 ∧
      ∀ r, r ≠ i → (placeOrder v q.field.F).ord (∑ t, c r t * x r t) = 0 := by
  let z := fun i => ∑ j, c i j * x i j
  obtain ⟨h₁,h₂⟩ := counts_of_reductions p q S T m hm z hz hboundary hcontact
  have hgood (v : FinPlace q.field.F) (hv : v ∈ radicalPlaces T m z hz) :=
    (mem_radicalPlaces T m z hz v).mp hv
  obtain ⟨v, hv, hv₁, hv₂⟩ := target_isolate h p q hp hq (radicalPlaces T m z hz)
    σ x c loss hx hz (fun v hv => hc v (hgood v hv).1)
    (fun v hv => hunit v (hgood v hv).1 (hgood v hv).2.1)
    k discrepancy multiplicity exceptionalHeight L _ hL hd he hfirst hsecond h₁ h₂ herr
    i j l hl u m a b hm hratio slope logCoeff fixedCost scale B E hcut hscale hslope
    hb hcost hupper
  exact ⟨v, (hgood v hv).1, (hgood v hv).2.1, hv₁, hv₂⟩

end Q474.Counter
