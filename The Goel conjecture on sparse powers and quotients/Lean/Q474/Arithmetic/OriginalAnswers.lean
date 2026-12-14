import Q474.Arithmetic.PisotAnswer
import Q474.Arithmetic.MultiplierReport
import Q474.Arithmetic.NonzeroDescent
import Q474.Arithmetic.ExpansionPrime
import Q474.Arithmetic.ExpansionEffective

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode

theorem PisotSpec.finite_test {u : PisotInput} {q : PowerInstance u} {t : PisotAnswer}
    (h : PisotSpec q t) :
    (∀ n, ∃ y : q.K, y ^ u.2.1 = seriesValue q.F n) ↔
      ∀ n ≤ t.2.1.1 + t.1, ∃ y : q.K, y ^ u.2.1 = seriesValue q.F n := by
  refine ⟨fun hall n _ => hall n,fun htest n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ t.2.1.1 + t.1
    · exact htest n hn
    have hw := h.1
    obtain ⟨r,hr,m,hm⟩ := (h.2.2.2.1 (n - t.1) (by omega)).mp
      (ih (n - t.1) (by omega))
    refine (h.2.2.2.1 n (by omega)).mpr ⟨r,hr,m+1,?_⟩
    rw [Nat.mul_succ]
    omega

/-- The three algorithms use the raw field relation and recurrence lists.
The quotient input also codes the finite set of places by a nonzero marker. -/
def OriginalAnswers : Prop :=
  (∃ f : PisotInput → Part PisotAnswer, Partrec f ∧
    ∀ input (q : PowerInstance input), ∃ t ∈ f input, PisotSpec q t) ∧
  (∃ f : QuotientInput → Part MultiplierReport, Partrec f ∧
    ∀ input (q : MarkedPair input), ∃ t ∈ f input, MultiplierReportSpec q t) ∧
  (∃ f : QuotientInput → Part (ℕ × PeriodicCode), Partrec f ∧
    ∀ input (q : SimpleInput input), ∃ t ∈ f input,
      ArithmeticCuts (placeSupport q.z) q.p.F q.p.G t.1 ∧ 0 < t.2.2.1 ∧
      ∀ n, codeMem t.2 n ↔ quotientTruth (placeSupport q.z) q.p.F q.p.G n)

theorem original_answers (hopen : EffectivePrimeOpen) (hgraph : EffectivePatchGraph) :
    OriginalAnswers := by
  have hcut := effective_torus_prime_of_patch hgraph
  have hnz := effective_torus_nonzero hopen
  exact ⟨coded_pisot_answer hcut,coded_multiplier_answer hcut hnz,
    coded_simple_answer hcut hnz (effective_torus_expansion hgraph)⟩

end Q474.Arithmetic.StackField
