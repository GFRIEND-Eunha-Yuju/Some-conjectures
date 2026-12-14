import Q474.Counter.Recurrence
import Q474.Counter.VariableFromMass

/-! Specialization to the single reduced hypersurface on each progression.
The count uses the whole squarefree Laurent polynomial as one factor. -/

namespace Q474.Counter

open Polynomial NumberField

variable {K : Type*} [Field K] [NumberField K] {f : ℚ[X]} [IsSplittingField ℚ K f]

set_option synthInstance.maxSize 1800 in
/-- For the given recurrence the orbit forms have full support and are squarefree.
The estimates of Sections 3 and 4 on those forms imply both conclusions of Section 7. -/
theorem variable_recurrence (hf : Irreducible f) (hd : 1 < f.natDegree)
    (hnt : ∀ i j : f.rootSet K, i ≠ j →
      ¬ IsOfFinOrder (splittingRootUnit hf hd i / splittingRootUnit hf hd j))
    (u : ℕ → ℤ) (hu : ∃ n, u n ≠ 0)
    (hrec : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
      f.coeff i * (u (n + i) : ℚ) = 0) :
    let b := splittingRootUnit (K := K) hf hd
    let w := NumberField.Units.torsionOrder K
    ∃ F : Fin w → AddMonoidAlgebra K (Additive (powerGroup b w)),
      (∀ r, (F r).coeff.support.card = f.natDegree ∧ Squarefree (F r) ∧
        ∀ m, rootEval (powerGroup b w).subtype m (F r) = (u (w * m + r.val) : K)) ∧
      ∀ (start B C : Fin w → ℕ)
        (data : ∀ r m, start r ≤ m → OrbitMass (𝓞 K) (1 : K)
          (fun _ : Unit => rootEval (powerGroup b w).subtype m (F r))),
        (∀ r m h, MeetsOrbitBounds (data r m h) m (B r) (C r)) →
        (∀ n, variableCutoff (firstCovered start B C) ≤ n → HasSimplePrime (u n)) ∧
        (∀ n, n ∈ powerIndices u (variableCutoff (firstCovered start B C)) ↔
          IsPerfectPower (u n)) := by
  classical
  let b := splittingRootUnit (K := K) hf hd
  let w := NumberField.Units.torsionOrder K
  have hw : 0 < w := NumberField.Units.torsionOrder_pos K
  obtain ⟨c, _, _, hforms⟩ := recurrence_forms hf hd hnt u hu hrec
  let F : Fin w → AddMonoidAlgebra K (Additive (powerGroup b w)) :=
    fun r => rootForm (powerGenerator b w) (fun i => c i * (b i : K) ^ r.val)
  refine ⟨F, fun r => hforms r.val, ?_⟩
  intro start B C data bounds
  have hclass : ∀ r : Fin w, ∀ m, firstCovered start B C r ≤ m →
      HasSimplePrime (u (w * m + r.val)) := by
    intro r m hm
    obtain ⟨hstart, hcut⟩ := max_le_iff.mp hm
    obtain ⟨v, _, hi, _⟩ := (data r m hstart).isolated ()
      ((bounds r m hstart).gap hcut ())
    have he : rootEval (powerGroup b w).subtype m (F r) = (u (w * m + r.val) : K) :=
      (hforms r.val).2.2 m
    apply exists_prime_dvd_once_of_placeOrder (K := K) v
    rw [← he]
    exact hi
  exact ⟨hasSimplePrime_after_cutoff u hw _ hclass, variable_indices_exact u hw _ hclass⟩

end Q474.Counter
