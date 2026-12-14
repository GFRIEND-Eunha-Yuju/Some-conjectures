import Mathlib

open Filter

namespace Q473.Height

theorem poly_budget {D V k : Type*} [Field k] (v : V → AbsoluteValue k ℝ)
    (hv : ∀ᶠ u in cofinite, ∀ y z : k, v u (y + z) ≤ max (v u y) (v u z))
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1)
    (P : MvPolynomial D k) :
    ∃ C : V → ℝ, (∀ u, 1 ≤ C u) ∧ (∀ᶠ u in cofinite, C u = 1) ∧
      ∀ u (x : D → k), (∀ j, v u (x j) ≤ 1) → v u (MvPolynomial.eval x P) ≤ C u := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨fun u => max 1 (v u a), fun u => le_max_left _ _, ?_, ?_⟩
    · by_cases ha : a = 0
      · exact Eventually.of_forall fun u => by
          change max 1 (v u a) = 1
          rw [ha, (v u).map_zero, max_eq_left zero_le_one]
      · filter_upwards [hu a ha] with u h
        rw [h, max_self]
    · intro u x _
      rw [MvPolynomial.eval_C]
      exact le_max_right _ _
  | add P Q ihP ihQ =>
    obtain ⟨C, hC, hC1, hP⟩ := ihP
    obtain ⟨B, hB, hB1, hQ⟩ := ihQ
    refine ⟨fun u => if ∀ y z : k, v u (y + z) ≤ max (v u y) (v u z)
      then max (C u) (B u) else C u + B u, ?_, ?_, ?_⟩
    · intro u
      dsimp only
      split
      · exact (hC u).trans (le_max_left _ _)
      · exact (hC u).trans (le_add_of_nonneg_right (zero_le_one.trans (hB u)))
    · filter_upwards [hv, hC1, hB1] with u h hc hb
      rw [ite_eq_left h, hc, hb, max_self]
    · intro u x hx
      rw [map_add]
      dsimp only
      split
      next h => exact (h _ _).trans (max_le_max (hP u x hx) (hQ u x hx))
      next => exact ((v u).add_le _ _).trans (add_le_add (hP u x hx) (hQ u x hx))
  | mul_X P j ih =>
    obtain ⟨C, hC, hC1, hP⟩ := ih
    refine ⟨C, hC, hC1, ?_⟩
    intro u x hx
    rw [map_mul, MvPolynomial.eval_X, map_mul]
    exact (mul_le_of_le_one_right ((v u).nonneg _) (hx j)).trans (hP u x hx)

/-- Inserting one makes the bound apply to the empty family as well. -/
theorem poly_family_budget {D V k I : Type*} [Field k] [Finite I]
    (v : V → AbsoluteValue k ℝ)
    (hv : ∀ᶠ u in cofinite, ∀ y z : k, v u (y + z) ≤ max (v u y) (v u z))
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1)
    (P : I → MvPolynomial D k) :
    ∃ C : V → ℝ, (∀ u, 1 ≤ C u) ∧ (∀ᶠ u in cofinite, C u = 1) ∧
      ∀ u (i : I) (x : D → k), (∀ j, v u (x j) ≤ 1) →
        v u (MvPolynomial.eval x (P i)) ≤ C u := by
  classical
  let _ := Fintype.ofFinite I
  choose C _hC hC1 hP using fun i => poly_budget v hv hu (P i)
  let bounds (u : V) : Finset ℝ := insert 1 (Finset.univ.image fun i => C i u)
  have hone (u : V) : 1 ∈ bounds u := Finset.mem_insert_self _ _
  have hne (u : V) : (bounds u).Nonempty := ⟨1, hone u⟩
  refine ⟨fun u => (bounds u).max' (hne u), fun u => Finset.le_max' _ _ (hone u), ?_, ?_⟩
  · have hall : ∀ᶠ u in cofinite, ∀ i, C i u = 1 := eventually_all.mpr hC1
    filter_upwards [hall] with u h
    have hm := Finset.max'_mem (bounds u) (hne u)
    rcases Finset.mem_insert.mp hm with he | he
    · exact he
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      exact hi.symm.trans (h i)
  · intro u i x hx
    apply (hP i u x hx).trans
    apply Finset.le_max'
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

end Q473.Height
