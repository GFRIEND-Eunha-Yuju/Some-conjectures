import BigDiscrete

namespace Positive

/-- A finite subfamily detects the common kernel, even when the index type is empty. -/
theorem finite_kernel {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (D : I → E →L[ℂ] ℂ) :
    ∃ (m : ℕ) (j : Fin m → I), ∀ v : E, (∀ k, D (j k) v = 0) → ∀ i, D i v = 0 := by
  let L : I → Module.Dual ℂ E := fun i ↦ (D i).toLinearMap
  obtain ⟨b, hb, hspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range L)
  have hpre : ∀ k, ∃ i, L i = b k := hb
  choose j hj using hpre
  refine ⟨_, j, ?_⟩
  intro v hv i
  have h : Submodule.span ℂ (Set.range L) ≤ LinearMap.ker (Module.Dual.eval ℂ E v) := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [← hj k]
    exact hv k
  exact h (Submodule.subset_span (Set.mem_range_self (f := L) i))

end Positive

#print axioms Positive.finite_kernel
