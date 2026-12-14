import Q474.Geometry.UniformDescent
import Q474.Geometry.EffectiveRadical
import Mathlib.RingTheory.FiniteType

/-! The descent, including its two algebraic branches, over the presented
split torus. Only the principal-open test is specific to the height argument. -/

namespace Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem uniform_torus_descent :
    Can (ALL (α : Type*) (K : Type*) [Fintype α] [Field K] [CharZero K]
        [ERep α] [ERep K] (F : Type*) [Field F]
        (z : ℕ → AddMonoidAlgebra K (α → ℤ) →+* F)
        (guard : List (MvPolynomial (Bool × α) K) → MvPolynomial (Bool × α) K → ℕ → Prop)
        (_ : ∀ s c b, guard s c b →
          torusPresentation K α c ∉ nodeRadical (torusPresentation K α) s ∧
          ∀ m, nodeHit (torusPresentation K α) z s m →
            z m (torusPresentation K α c) ≠ 0 → m ≤ b)
        (_ : ∀ s, nodeRadical (torusPresentation K α) s ≠ ⊥ →
          (nodeRadical (torusPresentation K α) s).IsPrime → ∃ c b, guard s c b),
      enumField K ⟶ₑ finData α ⟶ₑ
      (INPUT s c b, semi (guard s c b)) ⟶ₑ
      INPUT s, ALL _ : nodeRadical (torusPresentation K α) s ≠ ⊥,
      FIND u : ℕ, ∀ m, nodeHit (torusPresentation K α) z s m → m ≤ u) := by
  eff_intro α K _ _ _ _ _ F _ z guard sound complete field data test
  have : IsNoetherianRing (AddMonoidAlgebra K (α → ℤ)) :=
    Algebra.FiniteType.isNoetherianRing K _
  eff_obtain a ha := data eff_snd
  eff_apply uniform_descent (MvPolynomial (Bool × α) K) (AddMonoidAlgebra K (α → ℤ)) F
    (torusPresentation K α) (torusPresentation_surjective K α) z guard sound complete
  · eff_change enumerate (AddMonoidAlgebra K ((Bool × α) →₀ ℕ))
    eff
  · eff_intro s
    eff_apply effective_torus_node_empty α K s a ha <;> eff
  · eff_intro s c d
    unfold splitsNode
    eff_apply effective_torus_node_split α K s a c d ha <;> eff
  · eff

end
end Q474.Geometry
