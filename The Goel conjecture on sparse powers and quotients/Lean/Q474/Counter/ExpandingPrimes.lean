import Q474.Counter.OrbitExpansion
import Q474.Counter.PolynomialCost

/-! The growth test at a prescribed omitted finite place. A rate can be
specified independently of the exponent under inspection, so the bound
also applies before a monomial factor is restored. -/

open OAI.NumberTheory.Transcendence.Arith Q474.Arithmetic
open scoped NumberField Classical

namespace Q474.Counter
variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n : ℕ}
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

set_option maxHeartbeats 2000000 in
theorem prime_product_budget (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (p : Fin n → R) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (ht : ∀ i, ¬ p i ∣ clockElement K α) (e : Fin n → ℕ)
    (w : FinPlace K) (slope : ℝ) (hslope : 0 < slope) :
    ∃ (N : ℕ) (rate A B : ℝ), rate < slope ∧
      ∀ m : ℕ, N ≤ m → ∀ γ ∈ (∏ i, p i ^ e i).coeff.support,
        (Place.fin w).weight * (Real.log (w.abv (χ γ)) * m -
          Real.log (w.abv (recurrenceEval χ m (∏ i, p i ^ e i)))) ≤
          rate * m + A * Real.log m + B := by
  let D := Finset.univ.sup e
  have hD (i : Fin n) : e i ≤ D := Finset.le_sup (f := e) (Finset.mem_univ i)
  obtain ⟨N,U,r,a,hN,hr,hU⟩ := orbit_expansion g hg hind χ hχ hinj p hp hd ht D slope hslope
  obtain ⟨V,hV,hc,hu⟩ := exists_test_set χ p (insert w U)
  obtain ⟨b,hz,hbound⟩ := hU V ((Finset.subset_insert _ _).trans hV)
  obtain ⟨c,d,hcost⟩ := family_log_cost p (fun i => (hp i).ne_zero)
  refine ⟨N, (D : ℝ) * r, (D : ℝ) * (a + c), (D : ℝ) * (b + d), hr, ?_⟩
  intro m hm γ hγ
  let W := radicalPlaces V m (fun i => recurrenceEval χ m (p i)) (hz m hm)
  have hw (v : FinPlace K) (hv : v ∈ W) : v ∉ V :=
    ((mem_radicalPlaces V m _ (hz m hm) v).mp hv).1
  refine (product_estimate χ p e D hD γ hγ m W w
    (fun h => hw w h (hV (Finset.mem_insert_self _ _))) _ (hz m hm)
    (fun v hv i j => hc v (hw v hv) i m j)
    (fun v hv i => supportPowers_max χ (p i) m (hz m hm i) v (hu v (hw v hv) i))
    (hbound m hm)).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hcost m (hN.trans_le hm)))
    (Nat.cast_nonneg D)).trans_eq (by ring)

theorem finite_from_expansion (χ : Λ →* K) (S : Set (FinPlace K)) (H : R)
    (γ : Λ) (w : FinPlace K) (hw : w ∉ S)
    (N : ℕ) (rate A B : ℝ)
    (hr : rate < (Place.fin w).weight * Real.log (w.abv (χ γ)))
    (h : ∀ m : ℕ, N ≤ m →
      (Place.fin w).weight * (Real.log (w.abv (χ γ)) * m -
        Real.log (w.abv (recurrenceEval χ m H))) ≤ rate * m + A * Real.log m + B) :
    ∃ M : ℕ, ∀ m : ℕ, recurrenceEval χ m H ∈ S.integer K → m < M := by
  have hs := sub_pos.mpr hr
  let scale := ((Place.fin w).weight * Real.log (w.abv (χ γ)) - rate)⁻¹
  obtain ⟨b,hb⟩ := exists_nat_gt (scale * A)
  obtain ⟨c,hc⟩ := exists_nat_gt (scale * B)
  refine ⟨max N (cutoff b c + 1), expanding_cutoff χ S H γ w hw N b c rate A B scale
    (inv_pos.mpr hs) ?_ hb.le hc.le h⟩
  exact (inv_mul_cancel₀ hs.ne').symm.le

theorem expanding_primes (g : α → K) (hg : ∀ i, g i ≠ 0)
    (hind : ∀ a : α → ℤ, a ≠ 0 → Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m))
    (χ : Λ →* K) (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (hinj : Function.Injective χ)
    (p : Fin n → R) (hp : ∀ i, Prime (p i))
    (hd : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (ht : ∀ i, ¬ p i ∣ clockElement K α) (e : Fin n → ℕ)
    (γ : Λ) (hγ : γ ∈ (∏ i, p i ^ e i).coeff.support)
    (S : Set (FinPlace K)) (w : FinPlace K) (hw : w ∉ S) (hv : 1 < w.valuation K (χ γ)) :
    ∃ M : ℕ, ∀ m : ℕ, recurrenceEval χ m (∏ i, p i ^ e i) ∈ S.integer K → m < M := by
  have ha : 1 < w.abv (χ γ) := lt_of_not_ge fun h => hv.not_ge ((w.abv_le_one_iff _).mp h)
  obtain ⟨N,r,A,B,hr,h⟩ := prime_product_budget g hg hind χ hχ hinj p hp hd ht e w _
    (mul_pos (Place.fin w).weight_pos (Real.log_pos ha))
  exact finite_from_expansion χ S _ γ w hw N r A B hr (fun m hm => h m hm γ hγ)

end Q474.Counter
