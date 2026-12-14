import Q474.Arithmetic.VariableAnswer
import Q474.Arithmetic.VariableRaw
import Q474.Arithmetic.VariableCode
import Q474.Arithmetic.VariableTest
import Q474.Arithmetic.VariableSplit
import Q474.Counter.VariableList
import Q474.Counter.Goel
import OAI.NumberTheory.Transcendence.Eff.Exact
import OAI.NumberTheory.Transcendence.Eff.DNF
import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Geo.SA.EffBaseStep
import OAI.NumberTheory.Transcendence.Geo.SA.EffEnum

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode Q474.Counter Polynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
noncomputable section

abbrev VariableInput := List Rational.Code × List ℤ

def characteristic (input : VariableInput) := coordinatePoly (input.1.map Rational.decode)

structure VariableInstance (input : VariableInput) where
  u : ℕ → ℤ
  hf : Irreducible (characteristic input)
  hd : 1 < (characteristic input).natDegree
  hnt : ∀ i j : (characteristic input).rootSet ℂ, i ≠ j →
    ¬ IsOfFinOrder (splittingRootUnit hf hd i / splittingRootUnit hf hd j)
  hu : ∃ n, u n ≠ 0
  hs : input.2 = (List.range (characteristic input).natDegree).map u
  hrec : ∀ n : ℕ, ∑ i ∈ Finset.range ((characteristic input).natDegree + 1),
    (characteristic input).coeff i * (u (n + i) : ℚ) = 0

def VariableReport (input : VariableInput) (p : VariableInstance input) (out : ℕ × List ℕ) :=
  (∀ n ≥ out.1, HasSimplePrime (p.u n)) ∧
  (∀ n, n ∈ out.2 ↔ IsPerfectPower (p.u n))

set_option synthInstance.maxSize 6000
set_option maxHeartbeats 5000000 in
theorem effective_variable_report :
    Can (INPUT input : VariableInput, ALL p : VariableInstance input,
      FIND out : ℕ × List ℕ, VariableReport input p out) := by
  let : EffQE := EffQE.assemblyStep
  let : Geo.SA.QE := DNF.assemblyStepQE
  let : ESABase := EffBaseStep.assemblyStep
  let : ESATheory := ESATheory.assemblyStep
  let : EnumQbar := EnumQbar.assemblyStep
  have solve := effective_variable_bound (effective_torus_prime_of_patch effective_patch_graph)
  eff_intro input p
  let f := characteristic input
  eff_have : getE f
  · eff_apply effective_variable_polynomial input.1
    eff
  eff_have : getE p.u
  · eff_apply effective_variable_sequence f input.2 p.u p.hf.ne_zero p.hs p.hrec <;> eff
  eff_obtain l hl := effective_variable_split f
  · eff
  let K := genField l
  let : IsSplittingField ℚ K f := hl
  have hnt := variable_nondegenerate_of_complex p.hf p.hd p.hnt K
  have hex := variable_terms_exists p.hf p.hd hnt p.u p.hu p.hrec
  eff_obtain terms ht := effective_variable_terms K f p.u hex
  · eff
  · eff
  · eff
  eff_obtain code hcode := effective_variable_code K terms
  · eff
  · eff
  obtain ⟨a,hgen,ha,hr,hs,hd⟩ := hcode
  obtain ⟨hne,hsim,hf,hb,hall,hnd,hcard,hc,he⟩ :=
    TermsTest.correct p.hf p.hd hnt p.u p.hrec ht
  let q : PowerInstance code := {
    K := K, a := a, F := terms, hgen := hgen, ha := ha, hr := hr, hf := hs,
    hd := by rw [hd]; exact Nat.zero_lt_one
    hne := hne, hsimple := hsim }
  have hn : Normal ℚ K := Normal.of_isSplittingField f
  have hq : VariableSpec q := ⟨hn,f,hf,hb,hall,hnd,hcard,hc⟩
  eff_obtain B hB := solve code q hq p.u he
  · eff
  eff_obtain hits hh := effective_variable_list p.u B
    (fun n h => (hB n h.le).not_power)
  · eff
  · eff
  eff_use (B,hits)
  · eff
  exact ⟨hB,hh⟩

theorem variable_perfect_powers :
    ∃ run : VariableInput → Part (ℕ × List ℕ), Partrec run ∧
      ∀ input (p : VariableInstance input), ∃ out ∈ run input, VariableReport input p out :=
  (can_param_iff_partrec VariableInstance VariableReport).mp effective_variable_report

def rationalTriple (q : ℚ) : Rational.Code :=
  (q.num.toNat, (-q.num).toNat, q.den - 1)

theorem rationalTriple_decode (q : ℚ) : Rational.decode (rationalTriple q) = q := by
  have h : (q.num.toNat : ℤ) - (-q.num).toNat = q.num := by omega
  have h' : (q.num.toNat : ℚ) - (-q.num).toNat = q.num := by
    simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun i : ℤ => (i : ℚ)) h
  simp only [Rational.decode, Rational.den, rationalTriple,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero q.den_ne_zero), h', Rat.num_div_den]

def recurrenceData (f : ℚ[X]) (u : ℕ → ℤ) : VariableInput :=
  ((coefficientBlock (f.natDegree + 1) f.coeff).map rationalTriple,
    (List.range f.natDegree).map u)

theorem characteristic_data (f : ℚ[X]) (u : ℕ → ℤ) :
    characteristic (recurrenceData f u) = f := by
  have h : Rational.decode ∘ rationalTriple = id := funext rationalTriple_decode
  unfold characteristic recurrenceData
  rw [List.map_map, h, List.map_id]
  exact coordinatePoly_block (f.natDegree + 1) f
    (fun _ h => coeff_eq_zero_of_natDegree_lt h)

theorem variable_recurrence_algorithm :
    ∃ run : VariableInput → Part (ℕ × List ℕ), Partrec run ∧
      ∀ (f : ℚ[X]) (hf : Irreducible f) (hd : 1 < f.natDegree)
        (_ : ∀ i j : f.rootSet ℂ, i ≠ j →
          ¬ IsOfFinOrder (splittingRootUnit hf hd i / splittingRootUnit hf hd j))
        (u : ℕ → ℤ) (_ : ∃ n, u n ≠ 0)
        (_ : ∀ n : ℕ, ∑ i ∈ Finset.range (f.natDegree + 1),
          f.coeff i * (u (n + i) : ℚ) = 0),
        ∃ out ∈ run (recurrenceData f u), (∀ n ≥ out.1, HasSimplePrime (u n)) ∧
          ∀ n, n ∈ out.2 ↔ IsPerfectPower (u n) := by
  obtain ⟨run,hr,hs⟩ := variable_perfect_powers
  refine ⟨run,hr,?_⟩
  intro f hf hd hnt u hu hrec
  have aux (input : VariableInput) (he : characteristic input = f)
      (hseed : input.2 = (List.range f.natDegree).map u) :
      ∃ out ∈ run input, (∀ n ≥ out.1, HasSimplePrime (u n)) ∧
        ∀ n, n ∈ out.2 ↔ IsPerfectPower (u n) := by
    subst f
    exact hs input ⟨u,hf,hd,hnt,hu,hseed,hrec⟩
  exact aux _ (characteristic_data f u) rfl

end
end Q474.Arithmetic.StackField

