import Q475.WronskianModel
import Q475.WronskianLog

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {r : ℕ}

/-- The union of the supports of the generators works for every monomial. -/
theorem finite_order_support (P : DivisorSystem K F) (g : Fin r → F)
    (hg : ∀ j, g j ≠ 0) :
    ∃ S : Finset (F → ℤ), (∀ ν ∈ S, ν ∈ P.places) ∧
      ∀ ν ∈ P.places, ν ∉ S → ∀ m : Fin r → ℤ, ν (∏ j, g j ^ (m j)) = 0 := by
  classical
  let support := fun j => (P.support (g j) (hg j)).toFinset
  refine ⟨Finset.univ.biUnion support, ?_, ?_⟩
  · intro ν hν
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hν
    exact ((P.support (g j) (hg j)).mem_toFinset.mp hj).1
  · intro ν hν hout m
    rw [wronskianOrder ν (P.div ν hν) g hg m]
    apply Finset.sum_eq_zero
    intro j _
    have hz : ν (g j) = 0 := by
      by_contra hne
      exact hout (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        (P.support (g j) (hg j)).mem_toFinset.mpr ⟨hν, hne⟩⟩)
    rw [hz, mul_zero]

/-- The same space controls logarithmic derivatives of all characters of
tuples in the generated group, independently of the length of the tuple. -/
theorem smul_log_character (D : Derivation K F F) (g : Fin r → F)
    (hg : ∀ j, g j ≠ 0) :
    ∃ W : Submodule K F, W.FG ∧ ∀ {n : ℕ} (y : Fin n → F),
      (∀ i, ∃ m : Fin r → ℤ, y i = ∏ j, g j ^ (m j)) → ∀ u : Fin n → ℤ,
      D (∏ i, y i ^ (u i)) / (∏ i, y i ^ (u i)) ∈ W := by
  obtain ⟨W, hW, hlog⟩ := wronskianLog D g hg
  refine ⟨W, hW, ?_⟩
  intro n y hy u
  choose m hm using hy
  have he : (∏ i, y i ^ (u i)) = ∏ j, g j ^ (∑ i, m i j * u i) := by
    simp only [hm, ← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl ?_
    intro j _
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ (hg j), ih]
  rw [he]
  exact hlog (fun j => ∑ i, m i j * u i)

end Q475
