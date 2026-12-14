import Q474.ActualCounts

/-! Keeping one omitted place in the height budget. -/
open OAI.NumberTheory.Transcendence.Arith Finset
open scoped NumberField Classical
namespace Q474.Arithmetic
variable {K : Type*} [Field K] [NumberField K]

theorem partial_height_with_place {ι : Type*} [Finite ι]
    (x : ι → K) (z : K) (hz : z ≠ 0)
    (b : Place K → ℝ) (hb : Function.HasFiniteSupport b)
    (hn : ∀ v, 0 ≤ mass x z v + b v)
    (V : Finset (FinPlace K)) (w : FinPlace K) (hw : w ∉ V)
    (hint : ∀ v ∈ V, v.valuation K z ≤ 1)
    (hcoeff : ∀ v ∈ V, b (.fin v) = 0)
    (hx : ∀ v ∈ V, (Place.fin v).abvMax x = 1) :
    (∑ v ∈ V, primeTerm z v) + (mass x z (.fin w) + b (.fin w)) ≤
      absoluteHeight x + localCost b := by
  have hs : Function.HasFiniteSupport (fun v : Place K => Real.log (v.abv z)) := by
    have h := Place.hasFiniteSupport_log_abvMax (Set.finite_range (fun _ : Unit => z))
    simpa only [Place.abvMax, ciSup_const] using h
  have hu : Function.HasFiniteSupport (mass x z) :=
    ((Place.hasFiniteSupport_log_abvMax (Set.finite_range x)).sub hs).mul_right
      (fun v : Place K => v.weight)
  have hinj : Function.Injective (Place.fin : FinPlace K → Place K) := by
    intro j k hjk
    simpa using hjk
  have h := partial_finsum (fun v => mass x z v + b v) (hu.add hb) hn
    Place.fin hinj (insert w V)
  rw [sum_insert hw, add_comm, corrected_mass_sum x z b hb] at h
  refine le_trans (le_of_eq (congrArg (fun t => t + (mass x z (.fin w) + b (.fin w)))
    (sum_congr rfl ?_))) h
  intro v hv
  rw [hcoeff v hv, add_zero, finite_mass x hz v (hx v hv)]
  unfold primeTerm primeWeight
  rw [← Int.cast_natCast, Int.toNat_of_nonneg (Counter.placeOrder_nonneg_of_integral v (hint v hv))]

theorem omitted_mass {n : ℕ} (V : Finset (FinPlace K)) (w : FinPlace K) (hw : w ∉ V)
    (z : Fin n → K) (ι : Fin n → Type) [∀ i, Finite (ι i)] (x : ∀ i, ι i → K)
    (b : Fin n → Place K → ℝ) (loss : ℝ)
    (hz : ∀ i, z i ≠ 0) (hb : ∀ i, Function.HasFiniteSupport (b i))
    (hn : ∀ i v, 0 ≤ mass (x i) (z i) v + b i v)
    (hint : ∀ v ∈ V, ∀ i, v.valuation K (z i) ≤ 1)
    (hcoeff : ∀ v ∈ V, ∀ i, b i (.fin v) = 0)
    (hx : ∀ v ∈ V, ∀ i, (Place.fin v).abvMax (x i) = 1)
    (hg : ∑ i, absoluteHeight (x i) ≤ radical V z + loss) :
    ∑ i, (mass (x i) (z i) (.fin w) + b i (.fin w)) ≤ loss + ∑ i, localCost (b i) := by
  refine Counting.deleted_mass_bound univ V
    (fun v i => ((Counter.placeOrder v K).ord (z i)).toNat)
    primeWeight (fun _ => true) (fun v _ => primeWeight_nonneg v) _
    (∑ i, absoluteHeight (x i)) _ _ ?_ ?_
  · have he : (∑ v ∈ V, ((∑ i, ((Counter.placeOrder v K).ord (z i)).toNat : ℕ) : ℝ)
        * primeWeight v) = ∑ i, ∑ v ∈ V, primeTerm (z i) v := by
      simp only [Nat.cast_sum, sum_mul, primeTerm]
      rw [sum_comm]
    rw [he, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun i _ => partial_height_with_place (x i) (z i) (hz i) (b i)
      (hb i) (hn i) V w hw (fun v hv => hint v hv i) (fun v hv => hcoeff v hv i)
      (fun v hv => hx v hv i)
  · simpa only [radical, true_and] using hg

theorem omitted_mass_products {n : ℕ} (V : Finset (FinPlace K)) (w : FinPlace K) (hw : w ∉ V)
    (ι : Fin n → Type) [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    (x c : ∀ i, ι i → K) (loss : ℝ)
    (hx : ∀ i, x i ≠ 0)
    (hz : ∀ i, ∑ j, c i j * x i j ≠ 0)
    (hc : ∀ v ∈ V, ∀ i j, v.abv (c i j) ≤ 1)
    (hm : ∀ v ∈ V, ∀ i, (Place.fin v).abvMax (x i) = 1)
    (hg : ∑ i, absoluteHeight (x i) ≤ radical V (fun i => ∑ j, c i j * x i j) + loss)
    (e : Fin n → ℕ) (D : ℕ) (hD : ∀ i, e i ≤ D) :
    ∑ i, (e i : ℝ) * mass (x i) (∑ j, c i j * x i j) (.fin w) ≤
      (D : ℝ) * (loss + ∑ i, localCost (coeffError (c i))) := by
  have hn (i : Fin n) (v : Place K) :
      0 ≤ mass (x i) (∑ j, c i j * x i j) v + coeffError (c i) v :=
    corrected_mass_nonneg (c i) (x i) v (hx i) (hz i)
  have hi (v : FinPlace K) (hv : v ∈ V) (i : Fin n) :
      v.valuation K (∑ j, c i j * x i j) ≤ 1 := by
    have h := linear_bound (c i) (x i) (Place.fin v)
    rw [finite_coeffBound (c i) v (hc v hv i), hm v hv i, one_mul, Place.abv_fin] at h
    exact (v.abv_le_one_iff _).mp h
  have hb (v : FinPlace K) (hv : v ∈ V) (i : Fin n) : coeffError (c i) (.fin v) = 0 := by
    rw [coeffError, finite_coeffBound (c i) v (hc v hv i), Real.log_one, mul_zero]
  have h := omitted_mass V w hw _ ι x (fun i => coeffError (c i)) loss hz
    (fun i => coeffError_finite (c i)) hn hi hb hm hg
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg D))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (coeffError_nonneg (c i) (.fin w)))
    (Nat.cast_nonneg (e i))).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (hD i)) (hn i (.fin w)))

end Q474.Arithmetic
