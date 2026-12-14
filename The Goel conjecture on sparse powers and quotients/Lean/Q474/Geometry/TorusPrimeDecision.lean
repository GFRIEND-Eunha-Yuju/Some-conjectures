import Q474.Geometry.PrimeDecision
import Q474.Geometry.TorusGraphTests

namespace Q474.Geometry
open Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
noncomputable section

theorem torusNodeIdeal_prime_iff {α K : Type} [Fintype α] [Field K]
    (s : List (MvPolynomial (Bool × α) K)) :
    (torusNodeIdeal s).IsPrime ↔ (nodeRadical (torusPresentation K α) s).IsPrime := by
  constructor
  · intro h
    refine ⟨fun ht => h.ne_top (by rw [torusNodeIdeal, ht]; simp), ?_⟩
    intro x y hxy
    obtain ⟨a, rfl⟩ := torusPresentation_surjective K α x
    obtain ⟨b, rfl⟩ := torusPresentation_surjective K α y
    rw [← map_mul] at hxy
    exact h.mem_or_mem (x := a) (y := b) hxy
  · intro h
    exact Ideal.comap_isPrime (torusPresentation K α) _

theorem effective_torus_node_prime :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (s : List (MvPolynomial (Bool × α) K)),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel),
      getE (nodeRadical (torusPresentation K α) s).IsPrime) := by
  eff_intro' α K +fd a rel s hgen ha hr
  eff_obtain l hl := fd eff_snd
  rw [← torusNodeIdeal_prime_iff, torusNodeIdeal, torus_node_preimage s l hl]
  eff_apply effective_mv_ideal_prime (Bool × α) K a rel _ hgen ha hr
  all_goals try unfold torusRelation
  all_goals eff

end
end Q474.Geometry

