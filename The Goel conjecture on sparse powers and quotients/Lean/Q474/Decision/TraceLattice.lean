import Q474.Decision.ExactPower
import Q474.Decision.SIntegerCriterion

namespace Q474.Decision.FieldCode

def latticeBudget (rel q : List Rational.Code) : ℕ :=
  rel.length * Rational.valueBound rel q * Rational.rootBound rel ^ rel.length

theorem latticeBudget_primrec : Primrec₂ latticeBudget := by
  have hl : Primrec (fun z : List Rational.Code × List Rational.Code => z.1.length) :=
    Primrec.list_length.comp Primrec.fst
  exact Primrec₂.mk (Primrec.nat_mul.comp
    (Primrec.nat_mul.comp hl (Rational.valueBound_primrec.comp Primrec.fst Primrec.snd))
    (Rational.pow_nat_primrec.comp (Rational.rootBound_primrec.comp Primrec.fst) hl))

variable {K : Type*} [Field K] [NumberField K] {a : K} {rel : List Rational.Code}

private theorem lattice_sum {B : ℕ} {vs : List K}
    (h : ∀ v ∈ vs, IsIntegral ℤ ((B : K) * v)) (M : ℕ) (js : List ℕ) :
    IsIntegral ℤ ((B : K) * ((vs.zip js).map
      (fun t => ((t.2 : K) - (M : K)) * t.1)).sum) := by
  have hc (n : ℕ) : IsIntegral ℤ (n : K) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := (n : ℤ)))
  induction vs generalizing js with
  | nil => simpa using hc 0
  | cons x xs ih =>
    cases js with
    | nil => simpa using hc 0
    | cons j js =>
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, mul_add]
      rw [mul_left_comm (B : K) ((j : K) - (M : K)) x]
      exact (((hc j).sub (hc M)).mul (h x (by simp))).add
        (ih (fun v hv => h v (List.mem_cons_of_mem x hv)) js)

/-- A power of an integral element is in the lattice spanned by the trace dual.
Conversely, a denominator bound for this lattice detects every negative valuation. -/
theorem lattice_iff (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel)
    {basis : List Code} (hb : List.Forall₂ (Represents a) basis
      (List.ofFn (traceDualPower a hgen)))
    {B : ℕ} (hB : 0 < B)
    (hint : ∀ v ∈ List.ofFn (traceDualPower a hgen), IsIntegral ℤ ((B : K) * v))
    {q : List Rational.Code} {x : K}
    (hq : x ^ (B ^ Module.finrank ℚ K) = Rational.eval a q) :
    boxSearch rel q basis 1 1 (latticeBudget rel q) = true ↔ IsIntegral ℤ x := by
  rw [boxSearch_iff hr hb]
  simp only [Nat.cast_one, div_one, pow_one]
  constructor
  · rintro ⟨js, _, he⟩
    apply isIntegral_of_mul_pow B hB
    rw [hq, ← he]
    exact lattice_sum hint _ js
  · intro hx
    have hy : IsIntegral ℤ (((1 : ℕ) : K) * Rational.eval a q) := by
      rw [Nat.cast_one, one_mul, ← hq]
      exact hx.pow _
    obtain ⟨t, ht, he⟩ := trace_root_box a hgen (Rational.rootBound rel)
      (Rational.valueBound rel q) 1 (Nat.succ_pos _) (Nat.succ_pos _) Nat.zero_lt_one
      ha _ hy (Rational.root_norm hr) (Rational.valueBound_spec hr q)
      Nat.zero_lt_one (pow_one (Rational.eval a q))
    have hm : ∀ i, (t i).natAbs ≤ latticeBudget rel q := by
      simpa only [latticeBudget, hr.1, mul_one] using ht
    obtain ⟨js, hj, hs⟩ := trace_digits (traceDualPower a hgen) t hm
    have hl : basis.length = (minpoly ℚ a).natDegree := by simpa using hb.length_eq
    refine ⟨js, by rwa [hl], hs.trans ?_⟩
    simpa only [Nat.cast_one, div_one] using he.symm

end Q474.Decision.FieldCode
