import Q474.Geometry.EffectiveGraph
import Q474.Geometry.UniformTorus

/-! Effective graph certificates over the reduced, possibly reducible node
in the presentation with both positive and inverse coordinates. -/

namespace Q474.Geometry

open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Effective
open Polynomial
noncomputable section

variable {K α : Type} [Field K] [Fintype α]

def torusNodeIdeal (s : List (MvPolynomial (Bool × α) K)) :
    Ideal (MvPolynomial (Bool × α) K) :=
  Ideal.comap (torusPresentation K α) (nodeRadical (torusPresentation K α) s)

theorem effective_torus_graph_tests :
    Can (ALL (α K : Type) [Fintype α] [Field K] [CharZero K] [ERep α] [ERep K],
      enumField K ⟶ₑ finData α ⟶ₑ
      INPUT (s : List (MvPolynomial (Bool × α) K)) (m n : ℕ)
        (a : K) (E : List Poly) (cut : Poly) (d : MvPolynomial (Bool × α) K)
        (u : Fin m → MvPolynomial (Bool × α) K)
        (v : Fin n → Polynomial (MvPolynomial (Bool × α) K))
        (inverse : Polynomial (MvPolynomial (Bool × α) K)),
        getE (graphTests a E cut (torusNodeIdeal s) d u v inverse)) := by
  eff_intro α K _ _ _ _ _ field data s m n a E cut d u v inverse
  eff_obtain l hl := data eff_snd
  eff_have : INPUT r, getE (r ∈ torusNodeIdeal s)
  · eff_intro r
    rw [torusNodeIdeal, Ideal.mem_comap]
    eff_apply effective_torus_node_mem α K s l r hl <;> eff
  eff_apply effective_graph_tests K _ (torusNodeIdeal s) m n a E cut d u v inverse <;> eff

end
end Q474.Geometry
