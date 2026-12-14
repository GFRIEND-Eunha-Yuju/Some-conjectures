import Mathlib

/-!
An integral relation for each trace-dual coordinate in the number field
root search.  The quotient algebra is used only to prove termination.
The executable search compares coefficients of a proposed factorization.
-/

namespace Q472.Abelian.Integral

open Polynomial

private theorem positive_multiple {A : Type*} [CommRing A] [Algebra ℚ A]
    [Module.Finite ℚ A] (x : A) :
    ∃ D : ℕ, 0 < D ∧ IsIntegral ℤ ((D : A) * x) := by
  have h : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ A).mpr (IsIntegral.of_finite ℚ x).isAlgebraic
  obtain ⟨t, ht, hx⟩ := h.exists_integral_multiple
  rw [zsmul_eq_mul] at hx
  refine ⟨t.natAbs, Int.natAbs_pos.mpr ht, ?_⟩
  rw [← Int.cast_natCast]
  rcases show (t.natAbs : ℤ) = t ∨ (t.natAbs : ℤ) = -t by omega with h | h
  · rw [h]
    exact hx
  · rw [h, Int.cast_neg, neg_mul]
    exact hx.neg

variable {K : Type*} [Field K]

/-- The universal root retains multiplicities, including for reducible p. -/
theorem exists_relation [NumberField K] (p : K[X]) (hp : p ≠ 0) (b : K) :
    ∃ D : ℕ, 0 < D ∧ ∃ q : ℤ[X], q.Monic ∧
      p ∣ (q.map (algebraMap ℤ K)).comp (C ((D : K) * b) * X) := by
  let _ : Module.Finite K (AdjoinRoot p) := (AdjoinRoot.powerBasis hp).finite
  let _ : Module.Finite ℚ (AdjoinRoot p) := Module.Finite.trans K _
  obtain ⟨D, hD, q, hq, hz⟩ := positive_multiple
    (algebraMap K (AdjoinRoot p) b * AdjoinRoot.root p)
  refine ⟨D, hD, q, hq, AdjoinRoot.mk_eq_zero.mp ?_⟩
  rw [← AdjoinRoot.aeval_eq, aeval_comp, map_mul, aeval_C, aeval_X,
    aeval_map_algebraMap, map_mul, map_natCast, mul_assoc]
  exact hz

/-- It suffices to have a surjective enumeration of the field elements. -/
class Operations (K : Type*) where
  enumerate : ℕ → K
  enumerates : Function.Surjective enumerate

@[instance_reducible] def ofEncodable (K : Type*) [Zero K] [Encodable K] : Operations K where
  enumerate n := (Encodable.decode (α := K) n).getD 0
  enumerates a := ⟨Encodable.encode a, by simp [Encodable.encodek]⟩

private theorem scaled_coeff (q : K[X]) (a : K) (i : ℕ) :
    (q.comp (C a * X)).coeff i = q.coeff i * a ^ i := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, add_mul]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, mul_pow,
      ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    by_cases h : i = n
    · simp [h]
    · simp [h]

variable [DecidableEq K]

private def agrees (p f : K[X]) (q : ℤ[X]) (a : K) : Bool :=
  decide (∀ i : Fin (max q.natDegree (p.natDegree + f.natDegree) + 1),
    (q.coeff i.val : K) * a ^ i.val =
      ∑ j ∈ Finset.HasAntidiagonal.antidiagonal i.val, p.coeff j.1 * f.coeff j.2)

private theorem agrees_iff (p f : K[X]) (q : ℤ[X]) (a : K) :
    agrees p f q a = true ↔
      (q.map (algebraMap ℤ K)).comp (C a * X) = p * f := by
  rw [agrees, decide_eq_true_eq]
  have hc (i : ℕ) : ((q.map (algebraMap ℤ K)).comp (C a * X)).coeff i =
      (q.coeff i : K) * a ^ i := by
    simp [scaled_coeff, coeff_map]
  constructor
  · intro h
    ext i
    rw [hc]
    by_cases hi : i < max q.natDegree (p.natDegree + f.natDegree) + 1
    · rw [coeff_mul]
      exact h ⟨i, hi⟩
    · have hpf : (p * f).natDegree < i :=
        lt_of_le_of_lt natDegree_mul_le (by omega)
      rw [coeff_eq_zero_of_natDegree_lt (show q.natDegree < i by omega),
        Int.cast_zero, zero_mul, coeff_eq_zero_of_natDegree_lt hpf]
  · intro h i
    rw [← hc, ← coeff_mul, h]

private abbrev Code :=
  ℕ × (Σ n : ℕ, Fin n → ℤ) × (Σ n : ℕ, Fin n → ℕ)

variable [Operations K]

private def trial (K : Type*) [Field K] [DecidableEq K] [Operations K] (n : ℕ) :
    ℕ × ℤ[X] × K[X] :=
  let c := (Encodable.decode (α := Code) n).getD (0, ⟨0, Fin.elim0⟩, ⟨0, Fin.elim0⟩)
  (c.1, Polynomial.ofFn c.2.1.1 c.2.1.2,
    Polynomial.ofFn c.2.2.1 (fun i => Operations.enumerate (c.2.2.2 i)))

private theorem trial_complete (D : ℕ) (q : ℤ[X]) (f : K[X]) :
    ∃ n, trial K n = (D, q, f) := by
  have surj : ∀ x : K, ∃ i : ℕ, Operations.enumerate i = x := Operations.enumerates
  choose u hu using surj
  let c : Code := (D, ⟨q.natDegree + 1, Polynomial.toFn _ q⟩,
    ⟨f.natDegree + 1, fun i => u (Polynomial.toFn _ f i)⟩)
  refine ⟨Encodable.encode c, ?_⟩
  unfold trial
  rw [Encodable.encodek]
  change (D, Polynomial.ofFn (q.natDegree + 1) (Polynomial.toFn _ q),
    Polynomial.ofFn (f.natDegree + 1) (fun i =>
      Operations.enumerate (u (Polynomial.toFn _ f i)))) = (D, q, f)
  simp only [hu]
  rw [ofFn_comp_toFn_eq_id_of_natDegree_lt (p := q) (Nat.lt_succ_self _),
    ofFn_comp_toFn_eq_id_of_natDegree_lt (p := f) (Nat.lt_succ_self _)]

private def test (p : K[X]) (b : K) (n : ℕ) : Bool :=
  let c := trial K n
  decide (0 < c.1) && decide c.2.1.Monic && agrees p c.2.2 c.2.1 ((c.1 : K) * b)

private theorem test_iff (p : K[X]) (b : K) (n : ℕ) :
    test p b n = true ↔
      0 < (trial K n).1 ∧ (trial K n).2.1.Monic ∧
      ((trial K n).2.1.map (algebraMap ℤ K)).comp (C (((trial K n).1 : K) * b) * X) =
        p * (trial K n).2.2 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, agrees_iff, and_assoc]

variable [NumberField K]

private theorem succeeds (p : K[X]) (hp : p ≠ 0) (b : K) :
    ∃ n, test p b n = true := by
  obtain ⟨D, hD, q, hq, f, hf⟩ := exists_relation p hp b
  obtain ⟨n, hn⟩ := trial_complete D q f
  refine ⟨n, (test_iff p b n).mpr ?_⟩
  rw [hn]
  exact ⟨hD, hq, hf⟩

set_option maxHeartbeats 1800000 in
/-- The first successful code supplies the denominator and polynomial. -/
def certificate (p : K[X]) (hp : p ≠ 0) (b : K) :
    {c : ℕ × ℤ[X] // 0 < c.1 ∧ c.2.Monic ∧
      p ∣ (c.2.map (algebraMap ℤ K)).comp (C ((c.1 : K) * b) * X)} :=
  let n := Nat.find (succeeds p hp b)
  let h := (test_iff p b n).mp (Nat.find_spec (succeeds p hp b))
  ⟨((trial K n).1, (trial K n).2.1), h.1, h.2.1, (trial K n).2.2, h.2.2⟩

theorem eval_certificate (p : K[X]) (hp : p ≠ 0) (b x : K) (hx : p.eval x = 0) :
    aeval (((certificate p hp b).val.1 : K) * b * x) (certificate p hp b).val.2 = 0 := by
  obtain ⟨f, hf⟩ := (certificate p hp b).property.2.2
  have h := congrArg (Polynomial.eval x) hf
  rw [eval_comp, eval_mul, eval_C, eval_X, eval_map_algebraMap, eval_mul, hx, zero_mul] at h
  exact h

end Q472.Abelian.Integral
