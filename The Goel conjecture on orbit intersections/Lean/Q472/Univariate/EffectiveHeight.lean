import Q472.Arithmetic.FinitePlaces
import Q472.Univariate.Arithmetic

/-!
Section 6. Convert a specified projective estimate at the normalized finite
places into a coefficient for the one-variable search. The projective
constant and the rounded upper bound are explicit natural-number inputs.
-/

namespace Q472.Univariate.EffectiveHeight

open Q472.Arithmetic Q472.Height.Blocks Q472.Height.NumberField
open Q472.Univariate.Arithmetic

variable {K P ι : Type*} [Field K] [_root_.NumberField K]

/-- Pull back a block along the inclusion of the finite support. Only
indices are mapped, even when the evaluated terms have equal values. -/
private theorem lift_block (s t : Finset Kˣ) (ht : t ⊆ s) (hne : t.Nonempty)
    (f : Kˣ → K) (g : ↥s → Kˣ) (hg : ∀ i : ↥s, (g i : K) = f i.val)
    (hz : (∑ u ∈ t, f u) = 0)
    (hmin : ∀ v : Finset Kˣ, v ⊆ t → v.Nonempty → (∑ u ∈ v, f u) = 0 → v = t) :
    ∃ b : Finset ↥s, IsMinimal g b ∧ ∀ i : ↥s, i.val ∈ t → i ∈ b := by
  classical
  let e : ↥s ↪ Kˣ := ⟨Subtype.val, Subtype.val_injective⟩
  let b := Finset.univ.filter (fun i : ↥s => e i ∈ t)
  have hb (i : ↥s) : i ∈ b ↔ e i ∈ t := by simp [b]
  have hmap : b.map e = t := by
    ext u
    rw [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact (hb i).mp hi
    · intro hu
      exact ⟨⟨u, ht hu⟩, (hb _).mpr hu, rfl⟩
  have hsum (d : Finset ↥s) : (∑ u ∈ d.map e, f u) = ∑ i ∈ d, (g i : K) := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun i _ => (hg i).symm)
  refine ⟨b, ⟨?_, ?_, ?_⟩, fun i => (hb i).mpr⟩
  · obtain ⟨u, hu⟩ := hne
    exact ⟨⟨u, ht hu⟩, (hb _).mpr hu⟩
  · rw [← hsum b, hmap]
    exact hz
  · intro d hd hdne hdz
    have hsub : d.map e ⊆ t := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hu
      exact (hb i).mp (hd hi)
    have hdm : d.map e = t := by
      apply hmin _ hsub
      · obtain ⟨i, hi⟩ := hdne
        exact ⟨e i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
      · rw [hsum d]
        exact hdz
    ext i
    refine ⟨fun hi => hd hi, ?_⟩
    intro hi
    have hmem : e i ∈ d.map e := by
      rw [hdm]
      exact (hb i).mp hi
    obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hmem
    exact e.injective he ▸ hj

private theorem pair_height [Fintype ι] (S : Places K P) (x a : ι → Kˣ)
    (p : ι → Polynomial K) (n : ℕ)
    (ha : ∀ i, (a i : K) = (p i).eval (n : K))
    (H : ℝ) (hH : 0 ≤ H) (b : Finset ι)
    (hproj : blockHeight (fun i => a i * x i ^ n) b ≤
      H * (1 + S.count (fun i => a i * x i ^ n) b))
    (i j : ι) (hi : i ∈ b) (hj : j ∈ b) :
    height ((x i / x j) ^ n) ≤ (majorant S x p H : ℝ) * (1 + Real.log ((n : ℝ) + 2)) := by
  have he (k : ι) : ∃ m ≤ n, (a k : K) = (p k).eval (m : K) := ⟨n, le_rfl, ha k⟩
  have hlog := Coefficients.log_factor n
  have hcount := S.count_le x a p (fun _ => n) he b
  have hterm := (quotient_le_block (fun k => a k * x k ^ n) b hi hj).trans
    (hproj.trans (mul_le_mul_of_nonneg_left (add_le_add hlog hcount) hH))
  rw [height_pow]
  refine (Q472.Height.Ratio.ratio_bound (G := Kˣ) (height (K := K))
    (height_mul_le (K := K)) (height_inv (K := K)) (height_pow (K := K))
    (x i) (x j) (a i) (a j) n).trans ?_
  refine (add_le_add (add_le_add hterm (Coefficients.coeff_le p a he i))
    (Coefficients.coeff_le p a he j)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.le_ceil (H * (1 + S.cost x p) + Coefficients.cost p + Coefficients.cost p))
    (zero_le_one.trans hlog))
  exact le_of_eq (by ring)

/-- A coefficient exception bound, a projective height theorem for this
support and a numerical upper bound on the costs suffice for every block. -/
theorem block (s : Finset Kˣ) (p : Kˣ → Polynomial K) (E H C : ℕ)
    (hcoeff : ∀ u ∈ s, ∀ n : ℕ, (p u).eval (n : K) = 0 → n ≤ E)
    (hproj : ∀ (t : ↥s → Kˣ) (b : Finset ↥s), IsMinimal t b →
      blockHeight t b ≤ (H : ℝ) * (1 + (FinitePlaces.standard K).count t b))
    (hcost : majorant (FinitePlaces.standard K) (fun i : ↥s => i.val)
      (fun i : ↥s => p i.val) (H : ℝ) ≤ C) :
    Bound.MinimalHeightBound s p E C := by
  let x : ↥s → Kˣ := fun i => i.val
  let q : ↥s → Polynomial K := fun i => p i.val
  intro n hn t ht hz hmin u hu v hv _
  have hne (i : ↥s) : (q i).eval (n : K) ≠ 0 :=
    fun he => (not_le.mpr hn) (hcoeff i.val i.property n he)
  let a : ↥s → Kˣ := fun i => Units.mk0 ((q i).eval (n : K)) (hne i)
  have ha (i : ↥s) : (a i : K) = (q i).eval (n : K) := rfl
  have hg (i : ↥s) : ((a i * x i ^ n : Kˣ) : K) =
      (p i.val).eval (n : K) * (i.val : K) ^ n := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ha, q, x]
  obtain ⟨b, hb, hmem⟩ := lift_block s t ht ⟨u, hu⟩
    (fun w => (p w).eval (n : K) * (w : K) ^ n)
    (fun i => a i * x i ^ n) hg hz hmin
  have hpair := pair_height (FinitePlaces.standard K) x a q n ha (H : ℝ)
    (Nat.cast_nonneg H) b (hproj _ b hb)
    ⟨u, ht hu⟩ ⟨v, ht hv⟩ (hmem ⟨u, ht hu⟩ hu) (hmem ⟨v, ht hv⟩ hv)
  exact hpair.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost)
    (zero_le_one.trans (Coefficients.log_factor n)))

end Q472.Univariate.EffectiveHeight
