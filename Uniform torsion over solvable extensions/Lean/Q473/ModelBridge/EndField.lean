import Mathlib

/-! The finite Galois extension on which a geometric endomorphism action is trivial. -/

namespace Q473.ModelBridge

variable {K : Type*} [Field K] [CharZero K] {G : Type*} [Group G]

/-- An open kernel suffices for finiteness of the image. -/
theorem end_action_finite_range
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* G)
    (hop : IsOpen (ρ.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K))) :
    Finite ρ.range := by
  exact (QuotientGroup.quotientKerEquivRange ρ).finite_iff.mp
    (ρ.ker.quotient_finite_of_isOpen hop)

/-- The field is the fixed field of the kernel itself, so its degree is
exactly the order of the image and its fixing subgroup acts trivially. -/
theorem end_field_of_range_bound {B : ℕ}
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* G)
    (hop : IsOpen (ρ.ker : Set (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)))
    (hb : Nat.card ρ.range ≤ B) :
    ∃ F : IntermediateField K (AlgebraicClosure K),
      FiniteDimensional K F ∧ IsGalois K F ∧
      Module.finrank K F = Nat.card ρ.range ∧ Module.finrank K F ≤ B ∧
      F.fixingSubgroup = ρ.ker ∧ ∀ σ ∈ F.fixingSubgroup, ρ σ = 1 := by
  let F := IntermediateField.fixedField ρ.ker
  let H : ClosedSubgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :=
    ⟨ρ.ker, ρ.ker.isClosed_of_isOpen hop⟩
  have hfix : F.fixingSubgroup = ρ.ker := InfiniteGalois.fixingSubgroup_fixedField H
  have hfin : FiniteDimensional K F := by
    apply (InfiniteGalois.isOpen_iff_finite F).mp
    rw [hfix]
    exact hop
  have hgal : IsGalois K F := by
    apply (InfiniteGalois.normal_iff_isGalois F).mp
    rw [hfix]
    infer_instance
  have hdegree : Module.finrank K F = Nat.card ρ.range := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, Subgroup.index_ker]
  refine ⟨F, hfin, hgal, hdegree, hdegree.le.trans hb, hfix, ?_⟩
  intro σ hσ
  rw [hfix] at hσ
  exact MonoidHom.mem_ker.mp hσ

end Q473.ModelBridge
