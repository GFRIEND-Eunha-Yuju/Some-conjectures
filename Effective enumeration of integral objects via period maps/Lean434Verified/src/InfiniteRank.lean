import BigDiscrete

namespace Positive

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The common kernel of the whole family has minimum dimension somewhere on `V`. -/
theorem min_family_kernel [FiniteDimensional ℂ E]
    (D : E → I → E →L[ℂ] ℂ) {V : Set E} (h : V.Nonempty) :
    ∃ a ∈ V, ∀ x ∈ V, Module.finrank ℂ (⨅ i, LinearMap.ker (D a i).toLinearMap : Submodule ℂ E) ≤
      Module.finrank ℂ (⨅ i, LinearMap.ker (D x i).toLinearMap : Submodule ℂ E) := by
  classical
  let d (x : E) := Module.finrank ℂ (⨅ i, LinearMap.ker (D x i).toLinearMap : Submodule ℂ E)
  obtain ⟨y, hy⟩ := h
  have hex : ∃ n : ℕ, ∃ x ∈ V, d x = n := ⟨d y, y, hy, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec hex
  refine ⟨a, ha, fun x hx => ?_⟩
  change d a ≤ d x
  rw [he]
  exact Nat.find_min' hex ⟨x, hx, rfl⟩

/-- Restricting to finitely many coordinates can only enlarge the common kernel. -/
theorem kernel_subfamily_le {m : ℕ} (j : Fin m → I) (A : I → E →L[ℂ] ℂ) :
    (⨅ i, LinearMap.ker (A i).toLinearMap) ≤
      LinearMap.ker (ContinuousLinearMap.pi (A ∘ j)).toLinearMap := by
  intro x hx
  apply LinearMap.mem_ker.mpr
  funext i
  have hle := iInf_le (fun k => LinearMap.ker (A k).toLinearMap) (j i)
  have hxj : x ∈ LinearMap.ker (A (j i)).toLinearMap := hle hx
  exact LinearMap.mem_ker.mp hxj

#print axioms min_family_kernel
#print axioms kernel_subfamily_le

end Positive
