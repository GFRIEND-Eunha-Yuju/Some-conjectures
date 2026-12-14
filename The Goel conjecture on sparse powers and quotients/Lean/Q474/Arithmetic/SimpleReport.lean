import Q474.Arithmetic.SimpleCuts
import Q474.Decision.IntegralGenerator

/-! Uniform class cut and exact S-integrality tables for simple denominators. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.Arith

theorem unit_class_arithmetic_cuts {input : QuotientInput} (p : CodedPair.{0} input)
    (S : Set (FinPlace p.K)) (hS : S.Finite)
    (hs : ∀ r, clearedTerms (decodedTerms p.G) 1 r ≠ [] →
      IsUnit (monicContent (clearedTerms (decodedTerms p.G) 1 r))) :
    ∃ M : ℕ, ∀ N ≥ M, ArithmeticCuts S p.F p.G N := by
  choose B hB using fun r => simple_class_cuts p S hS r (hs r)
  let w := torsionStep (Module.finrank ℚ p.K) 1
  refine ⟨max 1 ((Finset.range w).sup B),fun N hN => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hN
  exact ⟨h1,fun r hr => hB r N ((Finset.le_sup (f := B) (Finset.mem_range.mpr hr)).trans h2)⟩

theorem simple_arithmetic_cuts {input : QuotientInput} (p : CodedPair.{0} input)
    (S : Set (FinPlace p.K)) (hS : S.Finite) (hs : termDegree (decodedTerms p.G) = 0) :
    ∃ M : ℕ, ∀ N ≥ M, ArithmeticCuts S p.F p.G N := by
  apply unit_class_arithmetic_cuts p S hS
  intro r h
  exact unit_content_of_simple _ h (fun z hz => (reducedTerms_nonzero _ z hz).2)
    (Nat.eq_zero_of_le_zero ((cleared_degree _ 1 r).trans_eq hs))

theorem simple_report :
    ∃ f : QuotientInput × ℕ → Part PeriodicCode, Partrec f ∧
      ∀ input (p : CodedPair.{0} input) (z : 𝓞 p.K), z ≠ 0 →
        Represents p.a input.2.1 (z : p.K) → termDegree (decodedTerms p.G) = 0 →
        ∃ M : ℕ, ∀ N ≥ M, ∃ t, f (input,N) = Part.some t ∧ 0 < t.2.1 ∧
          ∀ n, codeMem t n ↔ quotientTruth (placeSupport z) p.F p.G n := by
  obtain ⟨f,hf,he⟩ := coded_quotient_report.{0}
  refine ⟨f,hf,?_⟩
  intro input p z hz hr hs
  obtain ⟨M,hM⟩ := simple_arithmetic_cuts p (placeSupport z) (placeSupport_finite hz) hs
  exact ⟨M,fun N hN => he input p z hr N (hM N hN)⟩

theorem simple_exact_table {K : Type} [Field K] [NumberField K]
    (S : Set (FinPlace K)) (hS : S.Finite) (F G : List (List K × K))
    (hs : termDegree (decodedTerms G) = 0) :
    ∃ t : PeriodicCode, 0 < t.2.1 ∧ ∀ n, codeMem t n ↔ quotientTruth S F G n := by
  obtain ⟨a,ha,hgen⟩ := exists_integral_generator K
  obtain ⟨rel,hr⟩ := Rational.relation_exists a (IsIntegral.of_finite ℚ a)
  obtain ⟨z,hz,rfl⟩ := exists_placeSupport S hS
  obtain ⟨sz,hsz⟩ := coverage a hgen (z : K)
  obtain ⟨sf,hsf⟩ := series_coverage (coverage a hgen) F
  obtain ⟨sg,hsg⟩ := series_coverage (coverage a hgen) G
  let input : QuotientInput := (rel,sz,sf,sg)
  let p : CodedPair.{0} input :=
    { K := K, a := a, F := F, G := G, hgen := hgen, ha := ha, hr := hr, hf := hsf, hg := hsg }
  obtain ⟨_,_,h⟩ := simple_report
  obtain ⟨M,hM⟩ := h input p z hz hsz hs
  obtain ⟨t,_,ht,hmem⟩ := hM M le_rfl
  exact ⟨t,ht,hmem⟩

end Q474.Arithmetic.StackField
