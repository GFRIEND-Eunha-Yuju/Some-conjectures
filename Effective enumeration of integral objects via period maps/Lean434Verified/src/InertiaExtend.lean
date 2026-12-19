import Mathlib

namespace Bridge434.Inertia

variable {R A E : Type*} [CommSemiring R] [Semiring A] [Semiring E]
    [Algebra R A] [Algebra R E] (φ : A →ₐ[R] E) (B : Subalgebra R E)
    {S : Set A} (hS : Algebra.adjoin R S = ⊤)

include hS in
theorem image_mem_of_generators (h : ∀ s ∈ S, φ s ∈ B) (a : A) : φ a ∈ B := by
  have hle : Algebra.adjoin R S ≤ B.comap φ := Algebra.adjoin_le h
  rw [hS] at hle
  exact hle (show a ∈ (⊤ : Subalgebra R A) from trivial)

include hS in
theorem extend_iff :
    (∀ s ∈ S, φ s ∈ B) ↔ ∃! ψ : A →ₐ[R] B, B.val.comp ψ = φ := by
  constructor
  · intro h
    refine ⟨φ.codRestrict B (image_mem_of_generators φ B hS h), rfl, ?_⟩
    intro ψ hψ
    apply DFunLike.ext
    intro a
    exact Subtype.ext (DFunLike.congr_fun hψ a)
  · rintro ⟨ψ, hψ, _⟩ s _
    rw [← hψ]
    exact (ψ s).property

#print axioms extend_iff
end Bridge434.Inertia
