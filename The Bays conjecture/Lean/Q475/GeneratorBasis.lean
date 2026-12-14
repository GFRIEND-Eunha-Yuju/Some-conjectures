import Mathlib

namespace Q475

/-- Starting with the period, adjoin only generators outside the rational span. -/
theorem generator_basis (s : Finset ℂ)
    (hs : ∀ z ∈ s, IsAlgebraic ℚ (Complex.exp z)) :
    ∃ (r : ℕ) (β : Fin r → ℂ),
      LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) β) ∧
      (∀ j, IsAlgebraic ℚ (Complex.exp (β j))) ∧
      ∀ z ∈ s, z ∈ Submodule.span ℚ
        (Set.range (Fin.cons (2 * Real.pi * Complex.I : ℂ) β)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, ?_, (fun j => Fin.elim0 j), ?_⟩
    · apply LinearIndependent.finCons
      · exact linearIndependent_empty_type
      · have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
            Complex.I_ne_zero
        simpa using hpi
    · simp
  | @insert z s _ ih =>
    obtain ⟨r, β, hli, ha, hspan⟩ :=
      ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
    by_cases hz : z ∈ Submodule.span ℚ
        (Set.range (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))
    · refine ⟨r, β, hli, ha, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hz
      · exact hspan w hw
    · refine ⟨r + 1, Fin.snoc β z, ?_, ?_, ?_⟩
      · rw [Fin.cons_snoc_eq_snoc_cons]
        exact hli.finSnoc hz
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]
          exact hs z (Finset.mem_insert_self _ _)
        · rw [Fin.snoc_castSucc]
          exact ha i
      · rw [Fin.cons_snoc_eq_snoc_cons]
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Submodule.subset_span ⟨Fin.last (r + 1), by rw [Fin.snoc_last]⟩
        · refine Submodule.span_mono ?_ (hspan w hw)
          rintro _ ⟨i, rfl⟩
          exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]⟩

end Q475
