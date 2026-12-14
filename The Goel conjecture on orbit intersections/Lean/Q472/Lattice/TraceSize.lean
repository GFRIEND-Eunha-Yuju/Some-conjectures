import Q472.FieldModel.Lists

/-!
An elementary computable bound for every conjugate of a field element.
Search over rational coefficient lists with an implicit leading one.
Above the bound, every intermediate value in Horner evaluation has norm
at least one. The embeddings occur only in the proof.
-/

namespace Q472.Lattice.TraceSize

open Polynomial Q472.FieldModel

private theorem monic_list (n : ℕ) (p : Polynomial ℚ)
    (hd : p.natDegree = n) (hc : p.coeff n = 1) :
    ∃ l : List ℚ, Lists.poly (l ++ [1]) = p := by
  induction n generalizing p with
  | zero =>
    refine ⟨[], ?_⟩
    simpa [hc] using (Polynomial.eq_C_of_natDegree_eq_zero hd).symm
  | succ n ih =>
    have hd' : p.divX.natDegree = n := by
      simp [Polynomial.natDegree_divX_eq_natDegree_tsub_one, hd]
    have hc' : p.divX.coeff n = 1 := by
      rw [Polynomial.coeff_divX]
      exact hc
    obtain ⟨l, hl⟩ := ih p.divX hd' hc'
    refine ⟨p.coeff 0 :: l, ?_⟩
    rw [List.cons_append, Lists.poly_cons, hl, add_comm, X_mul_divX_add]

private def bound : List ℚ → ℕ
  | [] => 1
  | a :: l => max (⌈|a|⌉₊ + 1) (bound l)

private def decode (n : ℕ) : List ℚ :=
  (Encodable.decode n : Option (List ℚ)).getD []

variable {K : Type*} [Field K] [_root_.NumberField K]

private def value (x : K) (l : List ℚ) : K :=
  Lists.eval (l.map (fun a : ℚ => (a : K))) x

private theorem value_eq (x : K) (l : List ℚ) :
    value x l = aeval x (Lists.poly l) := by
  unfold value
  induction l with
  | nil => simp [Lists.eval]
  | cons a l ih =>
    have hc : algebraMap ℚ K a = (a : K) := by
      simpa using map_ratCast (algebraMap ℚ K) a
    rw [List.map_cons, Lists.eval, ih, Lists.poly_cons, map_add, map_mul,
      aeval_C, aeval_X, hc]

private theorem exists_index (x : K) :
    ∃ n : ℕ, value x (decode n ++ [1]) = 0 := by
  have hm := minpoly.monic (IsIntegral.of_finite ℚ x)
  obtain ⟨l, hl⟩ := monic_list _ (minpoly ℚ x) rfl hm.leadingCoeff
  refine ⟨Encodable.encode l, ?_⟩
  rw [decode, Encodable.encodek, Option.getD_some, value_eq, hl, minpoly.aeval]

private theorem step (a z w : ℂ) (ha : ‖a‖ + 1 ≤ ‖z‖) (hw : 1 ≤ ‖w‖) :
    1 ≤ ‖a + z * w‖ := by
  have ht := norm_sub_le (a + z * w) a
  rw [add_sub_cancel_left, norm_mul] at ht
  have hm := le_mul_of_one_le_right (norm_nonneg z) hw
  linarith

private theorem large_value (x : K) (σ : K →+* ℂ) (l : List ℚ)
    (hz : (bound l : ℝ) < ‖σ x‖) : 1 ≤ ‖σ (value x (l ++ [1]))‖ := by
  induction l with
  | nil => simp [value, Lists.eval]
  | cons a l ih =>
    rw [bound] at hz
    have ht : (bound l : ℝ) < ‖σ x‖ :=
      lt_of_le_of_lt (Nat.cast_le.mpr (le_max_right _ _)) hz
    have ha : ((⌈|a|⌉₊ + 1 : ℕ) : ℝ) < ‖σ x‖ :=
      lt_of_le_of_lt (Nat.cast_le.mpr (le_max_left _ _)) hz
    have hnorm : ‖(a : ℂ)‖ ≤ (⌈|a|⌉₊ : ℝ) := by
      rw [show (a : ℂ) = ((a : ℝ) : ℂ) by norm_cast, Complex.norm_real, Real.norm_eq_abs]
      exact_mod_cast (Nat.le_ceil |a|)
    change 1 ≤ ‖σ ((a : K) + x * value x (l ++ [1]))‖
    rw [map_add, map_mul, map_ratCast]
    refine step _ _ _ ?_ (ih ht)
    rw [Nat.cast_add, Nat.cast_one] at ha
    linarith

variable [DecidableEq K]

/-- The search requires equality on the field, and enumerates only rational lists. -/
def size (x : K) : ℕ := bound (decode (Nat.find (exists_index x)))

theorem estimate (x : K) (σ : K →+* ℂ) : ‖σ x‖ ≤ (size x : ℝ) := by
  by_contra! hz
  have h := large_value x σ (decode (Nat.find (exists_index x))) hz
  rw [Nat.find_spec (exists_index x), map_zero, norm_zero] at h
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ) < 1)) h

end Q472.Lattice.TraceSize
