import Q476.CurveSearch
import Q476.CurveLinear
import Q476.CurveResidues
import Q476.CurveTranslation

/-! Degree-one cases of Section 7, with the same output format as the main search. -/

namespace Q476.CurveApplications

open Q476.Algo Q476.CurveSearch Q476.CurveTranslation

def finiteOrder {X : Type*} [DecidableEq X] (u : X → X) (Q : X) (hit : X → Bool)
    (family : Set (X → X)) (finite : family.Finite) (identity : id ∈ family)
    (closed : ∀ f ∈ family, f ∘ u ∈ family) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (u^[n] Q) = true} := by
  refine solve (fun n => u^[n] Q) hit (fun _ => false) ?_
    (Or.inl (CurveResidues.repeat_of_finite_maps u Q family finite identity closed)) ?_
  · intro i j same
    change u^[i] Q = u^[j] Q at same
    change u^[i + 1] Q = u^[j + 1] Q
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', same]
  · intro N impossible
    contradiction

def fixed {X : Type*} {u : X → X} {Q : X} (fixedPoint : u Q = Q) (hit : X → Bool) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (u^[n] Q) = true} := by
  refine ⟨if hit Q = true then allTimes else [], ?_⟩
  intro n
  rw [Function.iterate_fixed fixedPoint]
  by_cases h : hit Q = true
  · rw [if_pos h]
    exact iff_of_true (covers_allTimes n) h
  · rw [if_neg h]
    exact iff_of_false (covers_nil n) h

def unipotent {K : Type*} [Field K] [DecidableEq K] (coordinate : K →+ ℚ)
    (nonzero : coordinate 1 ≠ 0) (start : K) (target : Finset (Option K)) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔
      CurveLinear.translate^[n] (some start) ∈ target} := by
  let times := CurveLinear.hitTimes coordinate start target
  refine ⟨(times.sort (· ≤ ·)).map (fun i => (i, 0)), ?_⟩
  intro n
  rw [← CurveLinear.mem_hitTimes_iff coordinate nonzero start target n]
  constructor
  · rintro ⟨p, hp, t, ht⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have same : n = i := by simpa using ht
    rw [same]
    simpa only [Finset.mem_sort] using hi
  · intro hn
    refine ⟨(n, 0), List.mem_map.mpr ⟨n, ?_, rfl⟩, 0, rfl⟩
    simpa only [Finset.mem_sort] using hn

def dilation {G : Type*} [CommGroup G] [DecidableEq G]
    (z₀ α : G) (hit : G → Bool) (above : ℕ → Bool)
    (h : G → ℝ) (C₀ C₁ T : ℝ)
    (northcott : ∀ B : ℝ, Set.Finite {z : G | h z ≤ B})
    (bounded : ∀ z, hit z = true → h z ≤ T)
    (compareHeight : ∀ n, above n = true ↔ T < h (z₀ * α ^ n))
    (even : ∀ z, 3 / 2 * h z - C₀ ≤ h (z ^ 2 / z₀))
    (odd : ∀ z, 3 / 2 * h z - C₁ ≤ h (α * z ^ 2 / z₀))
    (threshold : 2 * max C₀ C₁ ≤ T) :
    {a : List (ℕ × ℕ) // ∀ n : ℕ, Covers a n ↔ hit (z₀ * α ^ n) = true} := by
  refine doublingSearch (fun n => z₀ * α ^ n) hit above ?_ h (max C₀ C₁) T
    northcott bounded compareHeight (mul_height_bounds h z₀ α C₀ C₁ even odd) threshold
  intro i j same
  change z₀ * α ^ i = z₀ * α ^ j at same
  change z₀ * α ^ (i + 1) = z₀ * α ^ (j + 1)
  simp only [pow_succ, ← mul_assoc, same]

def translation {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Q₀ S : G) (hit : G → Bool) (above : ℕ → Bool)
    (h : G → ℝ) (C₀ C₁ T : ℝ)
    (northcott : ∀ B : ℝ, Set.Finite {z : G | h z ≤ B})
    (bounded : ∀ z, hit z = true → h z ≤ T)
    (compareHeight : ∀ n : ℕ, above n = true ↔ T < h (Q₀ + n • S))
    (even : ∀ z, 3 / 2 * h z - C₀ ≤ h ((2 : ℕ) • z - Q₀))
    (odd : ∀ z, 3 / 2 * h z - C₁ ≤ h ((2 : ℕ) • z - Q₀ + S))
    (threshold : 2 * max C₀ C₁ ≤ T) :
    {a : List (ℕ × ℕ) // ∀ n : ℕ, Covers a n ↔ hit (Q₀ + n • S) = true} := by
  refine doublingSearch (fun n => Q₀ + n • S) hit above ?_ h (max C₀ C₁) T
    northcott bounded compareHeight (add_height_bounds h Q₀ S C₀ C₁ even odd) threshold
  intro i j same
  change Q₀ + i • S = Q₀ + j • S at same
  change Q₀ + (i + 1) • S = Q₀ + (j + 1) • S
  simp only [add_nsmul, one_nsmul, ← add_assoc, same]

/-- Solve each of the twelve translation orbits and undo the index change.
The two height constants and threshold may vary with the residue. -/
def elliptic {G : Type*} [AddCommGroup G] [DecidableEq G]
    (u : G → G) (linear : G →+ G) (offset : G)
    (affine : ∀ z, u z = linear z + offset)
    {d : ℕ} (divides : d ∣ 12) (period : ∀ z, (linear : G → G)^[d] z = z)
    (Q : G) (hit : G → Bool) (above : ℕ → ℕ → Bool)
    (h : G → ℝ) (C₀ C₁ T : ℕ → ℝ)
    (northcott : ∀ B : ℝ, Set.Finite {z : G | h z ≤ B})
    (bounded : ∀ r < 12, ∀ z, hit z = true → h z ≤ T r)
    (compareHeight : ∀ r < 12, ∀ n : ℕ,
      above r n = true ↔ T r < h (u^[r] Q + n • (u^[12] 0)))
    (even : ∀ r < 12, ∀ z, 3 / 2 * h z - C₀ r ≤ h ((2 : ℕ) • z - u^[r] Q))
    (odd : ∀ r < 12, ∀ z,
      3 / 2 * h z - C₁ r ≤ h ((2 : ℕ) • z - u^[r] Q + u^[12] 0))
    (threshold : ∀ r < 12, 2 * max (C₀ r) (C₁ r) ≤ T r) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (u^[n] Q) = true} := by
  let answer := fun (r : ℕ) (hr : r < 12) =>
    translation (u^[r] Q) (u^[12] 0) hit (above r) h (C₀ r) (C₁ r) (T r)
      northcott (bounded r hr) (compareHeight r hr) (even r hr) (odd r hr)
      (threshold r hr)
  let classes := fun r => if hr : r < 12 then (answer r hr).val else []
  refine ⟨mergeResidues 0 12 classes, ?_⟩
  have correct : ∀ r < 12, ∀ m : ℕ,
      Covers (classes r) m ↔ hit (u^[0 + r + 12 * m] Q) = true := by
    intro r hr m
    have translated := affine_twelfth u linear offset affine divides period
    change Covers (if h' : r < 12 then (answer r h').val else []) m ↔ _
    rw [dif_pos hr, Nat.zero_add, Nat.add_comm r (12 * m),
      translation_residue u (u^[12] 0) translated Q r m]
    exact (answer r hr).property m
  intro n
  exact (mergeResidues_correct 0 12 classes (fun i => hit (u^[i] Q))
    (by decide) correct n).trans (and_iff_right (Nat.zero_le n))

end Q476.CurveApplications
