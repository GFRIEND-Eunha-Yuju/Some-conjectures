import Q474.Geometry.TorusRadical
import OAI.NumberTheory.Transcendence.Eff.Eliminate

/-! Uniform radical and splitting tests over an enumerated field. -/

namespace Q474.Geometry
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem effective_torus_node_mem :
    Can (ALL (α : Type*) (K : Type*) [Fintype α] [Field K] [CharZero K]
      [ERep α] [ERep K], enumField K ⟶ₑ finData α ⟶ₑ
      INPUT (s : List (MvPolynomial (Bool × α) K)) (a : List α)
        (P : MvPolynomial (Bool × α) K), ALL (_ : ∀ i, i ∈ a),
      getE (torusPresentation K α P ∈ nodeRadical (torusPresentation K α) s)) := by
  eff_intro' α K s a P ha
  rw [torus_node_mem s a ha]
  unfold torusRelation
  eff_apply Relations.mem_mvPoly <;> eff

theorem effective_torus_node_empty :
    Can (ALL (α : Type*) (K : Type*) [Fintype α] [Field K] [CharZero K]
      [ERep α] [ERep K], enumField K ⟶ₑ finData α ⟶ₑ
      INPUT (s : List (MvPolynomial (Bool × α) K)) (a : List α),
      ALL (_ : ∀ i, i ∈ a), getE (nodeRadical (torusPresentation K α) s = ⊤)) := by
  eff_intro' α K s a ha
  rw [torus_node_empty s a ha]
  unfold torusRelation
  eff_apply Relations.mem_mvPoly <;> eff

theorem effective_torus_node_split :
    Can (ALL (α : Type*) (K : Type*) [Fintype α] [Field K] [CharZero K]
      [ERep α] [ERep K], enumField K ⟶ₑ finData α ⟶ₑ
      INPUT (s : List (MvPolynomial (Bool × α) K)) (a : List α)
        (P Q : MvPolynomial (Bool × α) K), ALL (_ : ∀ i, i ∈ a),
      getE (torusPresentation K α P ∉ nodeRadical (torusPresentation K α) s ∧
        torusPresentation K α Q ∉ nodeRadical (torusPresentation K α) s ∧
        torusPresentation K α P * torusPresentation K α Q ∈
          nodeRadical (torusPresentation K α) s)) := by
  eff_intro' α K s a P Q ha
  rw [torus_node_split s a ha]
  unfold torusRelation
  eff [Relations.mem_mvPoly]

end
end Q474.Geometry
