import Q474.Arithmetic.FactorBounds

/-! An effective finite coefficient alphabet for all divisors whose
complement is monic. -/
namespace Q474.Arithmetic
open Q474.Decision Q474.Decision.FieldCode OAI.NumberTheory.Transcendence.Effective
open Polynomial
noncomputable section

variable {K : Type*} [Field K]

def factorAlphabet (a : K) (rel : List Rational.Code)
    (qs : List (List Rational.Code)) (n : ℕ) : List K :=
  trialBox (dualValues a rel) (Rational.bundleDen qs)
    (rel.length * Rational.bundleDen qs *
      (2 ^ n * ((n+1) * familyBound rel qs)) * Rational.rootBound rel ^ rel.length)

def allCoeffs (p : K[X]) : List K :=
  0 :: (List.range (p.natDegree+1)).map p.coeff

theorem mem_allCoeffs (p : K[X]) (i : ℕ) : p.coeff i ∈ allCoeffs p := by
  by_cases hi : i ≤ p.natDegree
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le hi),rfl⟩)
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)]
    exact List.mem_cons_self

variable [NumberField K] {a : K} {rel : List Rational.Code}

theorem mem_factorAlphabet (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    {p g h : K[X]} (hp : p ≠ 0) (he : p = g * h) (hm : h.Monic)
    {qs : List (List Rational.Code)} (hc : CoversValues a (allCoeffs p) qs) (n : ℕ) :
    g.coeff n ∈ factorAlphabet a rel qs p.natDegree := by
  have hi := factor_integral he hm (D := Rational.bundleDen qs)
    (fun i => cover_integral ha hc _ (mem_allCoeffs p i)) n
  have hb := factor_arch_bound hp he hm (Y := familyBound rel qs)
    (fun i => cover_bound hr hc _ (mem_allCoeffs p i)) n
  have hY : 1 ≤ 2 ^ p.natDegree * ((p.natDegree+1) * familyBound rel qs) :=
    Nat.mul_pos (pow_pos (by decide) _) (Nat.mul_pos (Nat.succ_pos _) (familyBound_pos _ _))
  obtain ⟨t,ht,ht'⟩ := trace_root_box a hgen (Rational.rootBound rel) _ _
    (Nat.succ_pos _) hY (Rational.bundleDen_pos _) ha (g.coeff n) hi (Rational.root_norm hr)
    hb Nat.zero_lt_one (pow_one (g.coeff n))
  obtain ⟨js,hjs,heq⟩ := trace_digits (traceDualPower a hgen) t ht
  rw [factorAlphabet,dualValues_eq hgen hr,hr.1,trialBox,List.length_ofFn]
  exact List.mem_map.mpr ⟨js,hjs,(congrArg (fun b : K =>
    b / (Rational.bundleDen qs : K)) heq).trans ht'.symm⟩

theorem effective_factorAlphabet :
    Can (ALL (K : Type*) [Field K] [NumberField K] [ERep K],
      fieldOps K ⟶ₑ decEqE K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (p : K[X]),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (_ : p ≠ 0),
      FIND xs : List K, ∀ g h : K[X], p = g * h → h.Monic → ∀ n, g.coeff n ∈ xs) := by
  eff_intro' K a rel p hgen ha hr hp
  eff_have : getE (allCoeffs p)
  · unfold allCoeffs
    eff
  eff_obtain qs hqs := effective_value_cover K a rel (allCoeffs p) hgen hr
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_have : getE (syntheticValues a rel)
  · eff_apply effective_syntheticValues K a rel <;> eff
  eff_have : getE (Q474.Decision.horner a (syntheticValues a rel).2)
  · eff_apply effective_horner K a (syntheticValues a rel).2 <;> eff
  eff_have : getE (dualValues a rel)
  · unfold dualValues
    eff
  eff_have : getE (familyBound rel qs)
  · eff_apply effective_familyBound (rel,qs)
    eff
  eff_have : getE (Rational.bundleDen qs)
  · eff_apply effective_bundleDen qs
    eff
  eff_have : getE (Rational.rootBound rel)
  · eff_apply effective_rootBound rel
    eff
  eff_use factorAlphabet a rel qs p.natDegree
  · unfold factorAlphabet
    eff_apply effective_trialBox K _ _ _ <;> eff
  · exact fun _ _ he hm n => mem_factorAlphabet hgen ha hr hp he hm hqs n

end
end Q474.Arithmetic
