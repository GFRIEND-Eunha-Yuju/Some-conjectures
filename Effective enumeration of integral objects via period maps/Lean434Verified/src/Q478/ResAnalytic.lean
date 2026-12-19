import Mathlib.Analysis.Analytic.Constructions

namespace Q478.Res

/-- Coordinate form of analytic descent on a smooth chart or smooth test
space. The scalar pushforward theorem remains a geometric input. -/
theorem analytic_descent_coordinates {𝕜 E Y ι : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [Fintype ι] (U : Set E) (π : Y → E) (hπ : ∀ x ∈ U, ∃ y, π y = x)
    (regular : (Y → 𝕜) → Prop)
    (pushforward : ∀ f, regular f → ∃ g : E → 𝕜,
      AnalyticOnNhd 𝕜 g U ∧ ∀ y, g (π y) = f y)
    (lift : Y → ι → 𝕜) (hlift : ∀ i, regular (fun y => lift y i)) :
    ∃ g : E → ι → 𝕜, AnalyticOnNhd 𝕜 g U ∧ (∀ y, g (π y) = lift y) ∧
      ∀ k : E → ι → 𝕜, (∀ y, k (π y) = lift y) → Set.EqOn k g U := by
  choose coord hc he using fun i => pushforward _ (hlift i)
  refine ⟨fun x i => coord i x, ?_, ?_, ?_⟩
  · intro x hx
    exact analyticAt_pi_iff.mpr (fun i => hc i x hx)
  · exact fun y => funext fun i => he i y
  · intro k hk x hx
    obtain ⟨y, rfl⟩ := hπ x hx
    exact (hk y).trans (funext fun i => (he i y).symm)

end Q478.Res
