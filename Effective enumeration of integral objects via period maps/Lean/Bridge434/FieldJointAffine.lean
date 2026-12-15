import IntAffineFixed

open OAI.NumberTheory.Transcendence

namespace Q478.External

theorem joint_affine (E : IntermediateField ℚ ℂ) [NumberField E]
    {R : Type} [CommRing R] (φ : R →+* qbar) {T : Set R}
    (hT : Algebra.adjoin ℤ T = ⊤) (hv : ∀ s ∈ T, (φ s : ℂ) ∈ E) :
    ∃ ψ : R →+* E, (IntermediateField.inclusion (nf_le_qbar E)).toRingHom.comp ψ = φ := by
  have fixed (σ : GK E) (a : R) : σ.val (φ a) = φ a := by
    have ha : a ∈ Algebra.adjoin ℤ T := by
      rw [hT]
      exact Algebra.mem_top
    refine Algebra.adjoin_induction (p := fun x _ => σ.val (φ x) = φ x)
      (fun s hs => (mem_GK E).mp σ.property (φ s) (hv s hs)) ?_ ?_ ?_ ha
    · intro n
      change σ.val (φ (n : R)) = φ (n : R)
      rw [map_intCast, map_intCast]
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro x y _ _ hx hy
      rw [map_mul, map_mul, hx, hy]
  obtain ⟨ψ, hψ, _⟩ := (affine_fixed_iff E φ).mp fixed
  exact ⟨ψ, RingHom.ext fun a => Subtype.ext (hψ a)⟩

#print axioms joint_affine

end Q478.External
