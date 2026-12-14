import Q474.Arithmetic.StackSeries
import Q474.Arithmetic.PisotProgression

/-! Effective witnesses for the full power classes. The identity check
includes the zeroth value even when an input term has base zero. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
noncomputable section
variable {K : Type*} [Field K]

def simpleTerms (s : List (K × K)) : List (K × Polynomial K) :=
  s.map fun z => (z.1, Polynomial.C z.2)

def termProduct (L R : List (K × Polynomial K)) : List (K × Polynomial K) :=
  L.flatMap fun z => R.map fun t => (z.1 * t.1, z.2 * t.2)

theorem termProduct_eval (L R : List (K × Polynomial K)) (m : ℕ) :
    evalTermList (termProduct L R) m = evalTermList L m * evalTermList R m := by
  have aux (z : K × Polynomial K) :
      evalTermList (R.map fun t => (z.1 * t.1, z.2 * t.2)) m =
        z.2.eval (m : K) * z.1 ^ m * evalTermList R m := by
    induction R with
    | nil => simp [evalTermList]
    | cons t R ih =>
      rw [List.map_cons, evalTermList_cons, evalTermList_cons t, ih,
        Polynomial.eval_mul, mul_pow]
      ring
  unfold termProduct
  induction L with
  | nil => simp [evalTermList]
  | cons z L ih =>
    rw [List.flatMap_cons, evalTermList_append, aux, ih, evalTermList_cons z, add_mul]

def termPower (L : List (K × Polynomial K)) : ℕ → List (K × Polynomial K)
  | 0 => [(1,1)]
  | d + 1 => termProduct (termPower L d) L

theorem termPower_eval (L : List (K × Polynomial K)) (d m : ℕ) :
    evalTermList (termPower L d) m = evalTermList L m ^ d := by
  induction d with
  | zero => simp [termPower, evalTermList]
  | succ d ih => rw [termPower, termProduct_eval, ih, pow_succ]

def RootWitness (F : List (List K × K)) (w r d : ℕ) (s : List (K × K)) : Prop :=
  (∀ z ∈ s, z.1 ≠ 0) ∧
    ∀ m, evalTermList (simpleTerms s) m ^ d = seriesValue F (w * m + r)

theorem rootWitness_exists (F : List (List K × K)) (w r d : ℕ)
    (h : ∃ b : ℕ → K, SimpleRepresentation b ∧ ∀ m, b m ^ d = seriesValue F (w * m + r)) :
    ∃ s, RootWitness F w r d s := by
  obtain ⟨b,hb,he⟩ := h
  obtain ⟨S,c,hc⟩ := simple_expansion hb
  let e := (Fintype.equivFin ↥S).symm
  let s := List.ofFn fun j => (((e j).val : K), c (e j).val)
  refine ⟨s, ?_, fun m => ?_⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact Units.ne_zero _
  rw [← he, hc]
  apply congrArg (· ^ d)
  let f := fun x : S => c x.val * (x.val : K) ^ m
  simp only [evalTermList, simpleTerms, s, List.map_ofFn, Function.comp_def, Polynomial.eval_C]
  change (List.ofFn (fun j => f (e j))).sum = _
  rw [Fin.sum_ofFn, Equiv.sum_comp e f]
  exact Finset.sum_attach S (fun i => c i * (i : K) ^ m)

theorem rootWitness_test [CharZero K] (F : List (List K × K)) (w r d : ℕ) (s : List (K × K)) :
    RootWitness F w r d s ↔
      (∀ z ∈ s, z.1 ≠ 0) ∧ evalTermList (simpleTerms s) 0 ^ d = seriesValue F r ∧
        ∀ m ≥ 1, evalTermList (mergeProgression (decodedTerms F) w r) m =
          evalTermList (termPower (simpleTerms s) d) m * evalTermList [(1,1)] m := by
  have hu (m : ℕ) : evalTermList ([(1,1)] : List (K × Polynomial K)) m = 1 := by
    simp [evalTermList]
  simp only [RootWitness, mergeProgression_eval, decodedTerms_eval, termPower_eval, hu, mul_one]
  refine and_congr_right fun _ => ⟨fun h => ⟨by simpa using h 0,fun m _ => (h m).symm⟩, ?_⟩
  rintro ⟨h0,h⟩ m
  cases m with
  | zero => simpa using h0
  | succ m => exact (h _ (Nat.succ_pos _)).symm

theorem effective_termPower :
    Can (ALL (K : Type*) [Field K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (L : List (K × Polynomial K)) (d : ℕ), getE (termPower L d)) := by
  eff_intro' K L
  eff_apply can_nat_induction (fun d => getE (termPower L d))
  · rw [termPower]
    eff
  · eff_intro d _
    rw [termPower]
    unfold termProduct
    eff

theorem effective_root_test :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K], fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (F : List (List K × K)) (w r d : ℕ) (s : List (K × K)),
        getE (RootWitness F w r d s)) := by
  eff_intro' K F w r d s
  rw [rootWitness_test, ← decodedTerms_eval]
  eff_have : getE (decodedTerms F)
  · eff_apply effective_decodedTerms K _ <;> eff
  eff_have : getE (simpleTerms s)
  · unfold simpleTerms
    eff
  eff_have : getE (mergeProgression (decodedTerms F) w r)
  · eff_apply effective_mergeProgression K _ _ _ <;> eff
  eff_have : getE (termPower (simpleTerms s) d)
  · eff_apply effective_termPower K _ _ <;> eff
  eff_have : getE (∀ m ≥ 1, evalTermList (mergeProgression (decodedTerms F) w r) m =
      evalTermList (termPower (simpleTerms s) d) m * evalTermList [(1,1)] m)
  · eff_apply effective_check_quotient K _ _ _ <;> eff
  eff_have : getE (evalTermList (simpleTerms s) 0)
  · unfold evalTermList
    eff
  eff_have : getE (evalTermList (decodedTerms F) r)
  · unfold evalTermList
    eff
  eff

theorem effective_root_witness :
    Can (ALL (K : Type*) [Field K] [CharZero K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ enumerate K ⟶ₑ
      INPUT (F : List (List K × K)) (w r d : ℕ),
      ALL (_ : ∃ b : ℕ → K, SimpleRepresentation b ∧ ∀ m, b m ^ d = seriesValue F (w * m + r)),
      FIND s : List (K × K), RootWitness F w r d s) := by
  eff_intro' K F w r d h
  eff_search
  · exact rootWitness_exists _ _ _ _ h
  · eff
  · eff_intro s
    eff_apply can_semi_of_decide
    eff_apply effective_root_test K _ _ _ _ _ <;> eff

end
end Q474.Arithmetic.StackField
