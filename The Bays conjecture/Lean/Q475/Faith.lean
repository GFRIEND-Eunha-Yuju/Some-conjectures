import Mathlib
import Q475.Ultra

open Filter

namespace Q475

variable {ι : Type} {n r : ℕ} (U : Ultrafilter ι)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (χ : (Fin n → ℤ) → Ultra U) (ζ : (Fin n → ℤ) → ℂ) (α : Fin r → ℂ)
    (hformula : ∀ v, χ v = germHom U (fun i => ζ v * ∏ t, α t ^ (m i v t)))
    (hfree : ∀ v, v ≠ 0 → ∀ c : ℂ, χ v ≠ algebraMap ℂ (Ultra U) c)

include hformula hfree

private theorem faith_of_eventually_const (v : Fin n → ℤ) (b : Fin r → ℤ)
    (hb : ∀ᶠ i in (U : Filter ι), m i v = b) : v = 0 := by
  by_contra hv
  apply hfree v hv (ζ v * ∏ t, α t ^ (b t))
  rw [hformula, ← germHom_const, germHom_eq]
  filter_upwards [hb] with i hi
  rw [hi]

/-- Every nonzero character has an exponent vector escaping all bounded sets. -/
theorem faith_diverges :
    ∀ v, v ≠ 0 → Tendsto (fun i => ‖m i v‖) (U : Filter ι) atTop := by
  intro v hv
  apply tendsto_atTop.2
  intro R
  rcases U.em (fun i => R ≤ ‖m i v‖) with h | h
  · exact h
  · have hb : ∀ᶠ i in (U : Filter ι),
        ∃ b ∈ Metric.closedBall (0 : Fin r → ℤ) R, m i v = b := by
      filter_upwards [h] with i hi
      refine ⟨m i v, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (lt_of_not_ge hi).le
    obtain ⟨b, _, heq⟩ := (Ultrafilter.eventually_exists_mem_iff
      (f := U) (P := fun b i => m i v = b)
      (isCompact_closedBall (0 : Fin r → ℤ) R).finite_of_discrete).mp hb
    exact (hv (faith_of_eventually_const U m χ ζ α hformula hfree v b heq)).elim

/-- Algebraic exponent germs over the complex constants force a trivial character. -/
theorem faith_algebraic :
    ∀ v, (∀ j, IsAlgebraic ℂ (germHom U (fun i => (m i v j : ℂ)))) → v = 0 := by
  intro v hv
  have hconst (j : Fin r) : ∃ c : ℂ, ∀ᶠ i in (U : Filter ι), (m i v j : ℂ) = c := by
    have hmem := mem_algebraicClosure_iff.mpr (hv j)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (algebraicClosure ℂ (Ultra U))] at hmem
    obtain ⟨c, hc⟩ : ∃ c : ℂ, algebraMap ℂ (Ultra U) c =
        germHom U (fun i => (m i v j : ℂ)) := hmem
    exact ⟨c, (germHom_eq U _ (fun _ => c)).mp hc.symm⟩
  choose c hc using hconst
  have hall : ∀ᶠ i in (U : Filter ι), ∀ j, (m i v j : ℂ) = c j :=
    eventually_all.mpr hc
  obtain ⟨i₀, hi₀⟩ := hall.exists
  apply faith_of_eventually_const U m χ ζ α hformula hfree v (m i₀ v)
  filter_upwards [hall] with i hi
  exact funext fun j => Int.cast_injective (α := ℂ) ((hi j).trans (hi₀ j).symm)

end Q475
