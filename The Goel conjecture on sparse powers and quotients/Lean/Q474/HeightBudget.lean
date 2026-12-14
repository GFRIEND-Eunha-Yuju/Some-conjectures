import Q474.Coefficient
import Q474.Arithmetic.FromCounts
import Q474.DoubleCount

open Finset OAI.NumberTheory.Transcendence.Arith

namespace Q474
noncomputable section
open scoped Classical NumberField

theorem partial_finsum {α β : Type*} (f : α → ℝ) (hf : Function.HasFiniteSupport f)
    (hn : ∀ a, 0 ≤ f a) (g : β → α) (hg : Function.Injective g) (s : Finset β) :
    ∑ v ∈ s, f (g v) ≤ ∑ᶠ a, f a := by
  let u := s.image g ∪ hf.toFinset
  have h : Function.support f ⊆ (u : Set α) := fun a ha =>
    mem_union_right _ (hf.mem_toFinset.mpr ha)
  rw [finsum_eq_sum_of_support_subset _ h, ← sum_image (f := f) (g := g) hg.injOn]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left fun a _ _ => hn a

variable {K : Type*} [Field K] [NumberField K]

def primeWeight (v : FinPlace K) : ℝ :=
  Real.log v.asIdeal.absNorm / Module.finrank ℚ K

theorem primeWeight_nonneg (v : FinPlace K) : 0 ≤ primeWeight v := by
  unfold primeWeight
  rw [← v.step_pow_deg, Real.log_pow]
  exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg v.one_lt_step.le)) (by positivity)

def primeTerm (z : K) (v : FinPlace K) : ℝ :=
  (((Counter.placeOrder v K).ord z).toNat : ℝ) * primeWeight v

def absoluteHeight {ι : Type*} [Finite ι] (x : ι → K) : ℝ :=
  Height.logHeight x / Module.finrank ℚ K

/-- A finite part of a factor's mass is bounded by the complete projective
height plus the coefficient cost, independently of all omitted places. -/
theorem partial_height {ι : Type*} [Finite ι] (x : ι → K) (z : K) (hz : z ≠ 0)
    (b : Place K → ℝ) (hb : Function.HasFiniteSupport b)
    (hn : ∀ v, 0 ≤ mass x z v + b v)
    (V : Finset (FinPlace K))
    (hint : ∀ v ∈ V, v.valuation K z ≤ 1)
    (hcoeff : ∀ v ∈ V, b (.fin v) = 0)
    (hx : ∀ v ∈ V, (Place.fin v).abvMax x = 1) :
    ∑ v ∈ V, primeTerm z v ≤ absoluteHeight x + ∑ᶠ v, b v := by
  have hs : Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv z)) := by
    have h := Place.hasFiniteSupport_log_abvMax (Set.finite_range (fun _ : Unit => z))
    simpa only [Place.abvMax,ciSup_const] using h
  have ht := ((Place.hasFiniteSupport_log_abvMax (Set.finite_range x)).sub hs).mul_right
      (fun v : Place K => v.weight)
  have hu : Function.HasFiniteSupport (mass x z) := ht
  unfold absoluteHeight
  rw [← corrected_mass_sum x z b hb]
  have hinj : Function.Injective (Place.fin : FinPlace K → Place K) := by
    intro j k hjk
    simpa using hjk
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (partial_finsum
    (fun v => mass x z v + b v) (hu.add hb) hn Place.fin hinj V)
  intro v hv
  rw [hcoeff v hv, add_zero, finite_mass x hz v (hx v hv)]
  unfold primeTerm primeWeight
  have hp := Counter.placeOrder_nonneg_of_integral v (hint v hv)
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hp]

end
end Q474
