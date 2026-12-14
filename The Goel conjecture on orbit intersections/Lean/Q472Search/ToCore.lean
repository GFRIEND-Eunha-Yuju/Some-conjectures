import Q472Search.HeightBound
import Q472Search.Count
import Q472Search.Erase
import Q472Search.Projective
import Q472Search.Integer
import Q472.Arithmetic.FinitePlaces

/-! A computable projective bound for the actual radical in the orbit argument. -/

namespace Q472Search
open OAI.NumberTheory.EffectiveVojta.Transfer.RealWorld
open OAI.NumberTheory.Vojta
open Q472.Height.Blocks
open Q472.Arithmetic.FinitePlaces

variable {K ι : Type} [Field K] [NumberField K]

theorem count_nonneg (t : ι → Kˣ) (b : Finset ι) :
    0 ≤ (standard K).count t b :=
  Finset.sum_nonneg (fun v _ => (standard K).nonneg v)

theorem coordinate_hit_le (t : ι → Kˣ) (b : Finset ι) {i j : ι}
    (hi : i ∈ b) (hj : j ∈ b) :
    mean (hit ((t j : K) / (t i : K))) ≤ (standard K).count t b := by
  rw [← Units.val_div_eq_div_val]
  apply mean_hit_le (t j / t i) ((standard K).radical t b)
  intro v hv
  have he : order (t j) v = order (t i) v := by
    by_contra h
    exact hv (((standard K).mem_radical t b v).mpr ⟨j, hj, i, hi, h⟩)
  have hp : (power v (t j)).choose = (power v (t i)).choose := neg_injective he
  rw [Units.val_div_eq_div_val, map_div₀, (power v (t j)).choose_spec,
    (power v (t i)).choose_spec, hp, ← (power v (t i)).choose_spec]
  exact div_self (NumberField.FinitePlace.pos_iff.mpr (Units.ne_zero (t i))).ne'

theorem totalHit_le (xs : List K) (r : ℝ) (h : ∀ x ∈ xs, mean (hit x) ≤ r) :
    totalHit xs ≤ (xs.length : ℝ) * r := by
  induction xs with
  | nil => simp [totalHit]
  | cons a xs ih =>
    rw [show totalHit (a :: xs) = mean (hit a) + totalHit xs from List.sum_cons,
      List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    exact add_le_add (h _ List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem discriminant_le (K : Type) [Field K] [NumberField K] :
    normalizedLogDiscriminant K ≤ ((NumberField.discr K).natAbs : ℝ) := by
  have hdeg : 1 ≤ (Module.finrank ℚ K : ℝ) := by
    exact_mod_cast (show 1 ≤ Module.finrank ℚ K from Module.finrank_pos)
  unfold normalizedLogDiscriminant
  rw [div_le_iff₀ (zero_lt_one.trans_le hdeg)]
  apply le_trans _ (le_mul_of_one_le_right (Nat.cast_nonneg _) hdeg)
  have habs (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
    rcases le_total 0 z with hp | hn
    · have he : (z.natAbs : ℤ) = z := by omega
      rw [abs_of_nonneg (show 0 ≤ (z : ℝ) by exact_mod_cast hp), ← Int.cast_natCast, he]
    · have he : (z.natAbs : ℤ) = -z := by omega
      rw [abs_of_nonpos (show (z : ℝ) ≤ 0 by exact_mod_cast hn), ← Int.cast_natCast, he, Int.cast_neg]
  rw [habs]
  exact Real.log_le_self (abs_nonneg _)

private theorem factor_le {m n D : ℕ} {r δ h : ℝ}
    (hm : m ≤ n) (hr : 0 ≤ r) (hd : δ ≤ D) (hh : h ≤ (m : ℝ) * r) :
    1 + δ + h ≤ ((1 + D + n : ℕ) : ℝ) * (1 + r) := by
  have h₁ : (1 + (D : ℝ)) * r ≥ 0 :=
    mul_nonneg (add_nonneg zero_le_one (Nat.cast_nonneg _)) hr
  have h₂ : (m : ℝ) * r ≤ n * r := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hr
  push_cast
  rw [mul_add, mul_one, add_mul]
  exact add_le_add ((add_le_add le_rfl hd).trans (le_add_of_nonneg_right (Nat.cast_nonneg n)))
    ((hh.trans h₂).trans (le_add_of_nonneg_left h₁))

/-- The input to the integer bound consists of a cardinality limit, a degree
limit and the absolute discriminant of the ambient number field. -/
theorem block_estimate {n d : ℕ} (hd : Module.finrank ℚ K ≤ d)
    (t : ι → Kˣ) (b : Finset ι) (hcard : b.card ≤ n) (hb : IsMinimal t b) :
    blockHeight t b ≤ (envelope n d (NumberField.discr K).natAbs : ℝ) *
      (1 + (standard K).count t b) := by
  classical
  obtain ⟨⟨i, hi⟩, hs, hn⟩ := hb
  let xs := (b.erase i).toList.map fun j => (t j : K)
  have hlen : xs.length ≤ n := by
    simp only [xs, List.length_map, Finset.length_toList]
    exact (Finset.card_le_card (Finset.erase_subset i b)).trans hcard
  obtain ⟨hs', hn'⟩ := erase_minimal t b i hi hs hn
  obtain ⟨hz, hnd⟩ := normalized_zero_sum (t i : K) (Units.ne_zero (t i)) xs hs' hn'
  let ys := xs.map fun y => y / (t i : K)
  have hlen' : ys.length ≤ n := by simpa only [ys, List.length_map] using hlen
  have hhit : totalHit ys ≤ (ys.length : ℝ) * (standard K).count t b := by
    apply totalHit_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact coordinate_hit_le t b hi (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).2
  have hr := count_nonneg t b
  have hfactor := factor_le hlen' hr (discriminant_le K) hhit
  apply (projective_le t b i hi).trans
  apply (totalHeight_le ys d hd hz hnd).trans
  apply (mul_le_mul_of_nonneg_left hfactor (Nat.cast_nonneg _)).trans
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (envelope_ge hlen'))
    (add_nonneg zero_le_one hr)

theorem block_estimate_all [Fintype ι] (t : ι → Kˣ) (b : Finset ι) (hb : IsMinimal t b) :
    blockHeight t b ≤
      (envelope (Fintype.card ι) (Module.finrank ℚ K) (NumberField.discr K).natAbs : ℝ) *
        (1 + (standard K).count t b) :=
  block_estimate le_rfl t b (Finset.card_le_univ b) hb

end Q472Search
