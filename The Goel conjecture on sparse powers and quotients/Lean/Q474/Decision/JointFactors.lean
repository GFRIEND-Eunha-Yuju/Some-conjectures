import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Q474.Decision

open UniqueFactorizationMonoid

variable {R : Type*} [CommMonoidWithZero R]

private theorem prod_count_support [DecidableEq R] (s : Finset R) (m : Multiset R)
    (h : ∀ x ∈ m, x ∈ s) :
    (∏ x ∈ s, x ^ m.count x) = m.prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hm := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have he : (∏ x ∈ s, x ^ (if x = a then 1 else 0 : ℕ)) = a := by
      rw [Finset.prod_eq_single_of_mem a ha]
      · simp
      · intro b _ hba
        simp [hba]
    simp only [Multiset.count_cons, pow_add, Finset.prod_mul_distrib, hm, he,
      Multiset.prod_cons, mul_comm a]

private theorem prod_count_index [DecidableEq R] (s : Finset R) (m : Multiset R)
    (h : ∀ x ∈ m, x ∈ s) :
    (∏ i, (s.equivFin.symm i).val ^ m.count (s.equivFin.symm i).val) = m.prod := by
  calc
    _ = ∏ x : s, x.val ^ m.count x.val :=
      Equiv.prod_comp s.equivFin.symm (fun x : s => x.val ^ m.count x.val)
    _ = ∏ x ∈ s, x ^ m.count x := Finset.prod_attach s (fun x => x ^ m.count x)
    _ = m.prod := prod_count_support s m h

/-- Common factor list for two nonzero elements, with no unused primes.
    The zero-length list is allowed when both elements are units. -/
theorem joint_factors [UniqueFactorizationMonoid R] {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ n : ℕ, ∃ p : Fin n → R, ∃ f g : Fin n → ℕ, ∃ u v : R,
      IsUnit u ∧ IsUnit v ∧ (∀ i, Prime (p i)) ∧
      (∀ i j, i ≠ j → ¬ Associated (p i) (p j)) ∧
      (∀ i, 0 < f i + g i) ∧
      a = u * ∏ i, p i ^ f i ∧ b = v * ∏ i, p i ^ g i ∧
      (a ∣ b ↔ ∀ i, f i ≤ g i) := by
  classical
  letI : StrongNormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid
  let s := (normalizedFactors (a * b)).toFinset
  let p : Fin s.card → R := fun i => (s.equivFin.symm i).val
  have hmem (i) : p i ∈ normalizedFactors (a * b) :=
    Multiset.mem_toFinset.mp (s.equivFin.symm i).property
  have hleft (x) (hx : x ∈ normalizedFactors a) : x ∈ s := by
    simp [s, normalizedFactors_mul ha hb, hx]
  have hright (x) (hx : x ∈ normalizedFactors b) : x ∈ s := by
    simp [s, normalizedFactors_mul ha hb, hx]
  obtain ⟨u, hu⟩ := prod_normalizedFactors ha
  obtain ⟨v, hv⟩ := prod_normalizedFactors hb
  refine ⟨s.card, p, fun i => (normalizedFactors a).count (p i),
    fun i => (normalizedFactors b).count (p i), u, v, u.isUnit, v.isUnit,
    fun i => prime_of_normalized_factor _ (hmem i), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hassoc
    exact hij (s.equivFin.symm.injective (Subtype.ext
      (mem_normalizedFactors_eq_of_associated (hmem i) (hmem j) hassoc)))
  · intro i
    have h := hmem i
    rw [normalizedFactors_mul ha hb] at h
    simpa only [Multiset.count_add] using Multiset.count_pos.mpr h
  · have hprod : (∏ i, p i ^ (normalizedFactors a).count (p i)) =
        (normalizedFactors a).prod := prod_count_index s _ hleft
    rw [hprod, mul_comm]
    exact hu.symm
  · have hprod : (∏ i, p i ^ (normalizedFactors b).count (p i)) =
        (normalizedFactors b).prod := prod_count_index s _ hright
    rw [hprod, mul_comm]
    exact hv.symm
  · rw [dvd_iff_normalizedFactors_le_normalizedFactors ha hb, Multiset.le_iff_count]
    refine ⟨fun h i => h (p i), ?_⟩
    intro h x
    by_cases hx : x ∈ normalizedFactors a
    · have he : p (s.equivFin ⟨x, hleft x hx⟩) = x := by simp [p]
      simpa only [he] using h (s.equivFin ⟨x, hleft x hx⟩)
    · simp [hx]

end Q474.Decision
