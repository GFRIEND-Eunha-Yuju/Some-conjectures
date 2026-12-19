import HermiteCode

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open Polynomial

namespace Q478.External

theorem root_invariant (b d : ℕ) (σ : GQ) {x : qbar} (hx : x ∈ liftRoots b d) :
    σ x ∈ liftRoots b d := by
  obtain ⟨a, ha, hy⟩ := Finset.mem_biUnion.mp hx
  refine Finset.mem_biUnion.mpr ⟨a, ha, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hy ⊢
  refine ⟨hy.1, ?_⟩
  have eq : (aeval (σ x) : Polynomial ℤ →ₐ[ℤ] qbar) =
      (σ.toAlgHom.restrictScalars ℤ).comp (aeval x) := by
    ext
    simp
  rw [eq, AlgHom.comp_apply, hy.2, map_zero]

theorem fix_roots (b d : ℕ) (σ : GQ) :
    σ ∈ GK (commonField b d) ↔ ∀ x ∈ liftRoots b d, σ x = x := by
  unfold commonField
  rw [mem_GK_genField]
  simpa using (List.map_eq_map_iff (f := ⇑σ) (g := id) (l := (liftRoots b d).toList))

instance common_galois (b d : ℕ) : IsGalois ℚ (commonField b d) := by
  apply (normal_GK_iff _).mp
  constructor
  intro σ hσ τ
  apply (fix_roots b d _).mpr
  intro x hx
  change τ (σ (τ.symm x)) = x
  rw [(fix_roots b d σ).mp hσ _ (root_invariant b d τ.symm hx), AlgEquiv.apply_symm_apply]

#print axioms common_galois
end Q478.External

