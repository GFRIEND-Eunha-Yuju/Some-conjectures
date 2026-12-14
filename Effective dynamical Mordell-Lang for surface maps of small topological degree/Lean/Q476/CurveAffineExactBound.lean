import Q476.CurveAffineExactData

/-! A direct packing bound. With conjugate norms at most B, distinct
algebraic integers remain distinct modulo 2B+1. For a hit a^n=y, a
denominator for y makes the first n+1 powers integral simultaneously. -/

namespace Q476.CurveAffineExact

open NumberField IntermediateField

section Packing

variable {E : Type*} [Field E] [NumberField E]

private theorem tiny_integer (x : E) (integral : IsIntegral ℤ x)
    (small : ∀ σ : E →+* ℂ, ‖σ x‖ < 1) : x = 0 := by
  by_contra ne
  obtain ⟨n, pos, eq⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one E ℂ ne
    integral (fun σ => (small σ).le)
  obtain ⟨σ⟩ := (inferInstance : Nonempty (E →+* ℂ))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have h : ‖σ x‖ ^ (k + 1) < 1 := by
    rw [pow_succ']
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀
      (norm_nonneg _) (small σ).le)).trans_lt (small σ)
  rw [← norm_pow, ← map_pow, eq, map_one, norm_one] at h
  exact (lt_irrefl _ h)

private theorem residue_injective (B : ℕ) (x y : 𝓞 E)
    (hx : ∀ σ : E →+* ℂ, ‖σ (x : E)‖ ≤ (B : ℝ))
    (hy : ∀ σ : E →+* ℂ, ‖σ (y : E)‖ ≤ (B : ℝ))
    (eq : Ideal.Quotient.mk (Ideal.span {((2 * B + 1 : ℕ) : 𝓞 E)}) x =
      Ideal.Quotient.mk (Ideal.span {((2 * B + 1 : ℕ) : 𝓞 E)}) y) : x = y := by
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
  have id : (x : E) - (y : E) = ((2 * B + 1 : ℕ) : E) * (w : E) := by
    have h := congrArg (algebraMap (𝓞 E) E) hw
    rw [map_sub, map_mul, map_natCast] at h
    exact h
  have zero : (w : E) = 0 := by
    apply tiny_integer _ w.isIntegral_coe
    intro σ
    have h := (norm_sub_le (σ (x : E)) (σ (y : E))).trans (add_le_add (hx σ) (hy σ))
    rw [← map_sub, id, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h
    by_contra! bad
    have m := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (2 * B + 1)) bad
    have false_bound := m.trans h
    push_cast at false_bound
    linarith
  apply RingOfIntegers.ext
  exact sub_eq_zero.mp (by rw [id, zero, mul_zero])

theorem packing (N B : ℕ) (g : Fin (N + 1) → E)
    (distinct : Function.Injective g) (integral : ∀ i, IsIntegral ℤ (g i))
    (bounded : ∀ i, ∀ σ : E →+* ℂ, ‖σ (g i)‖ ≤ (B : ℝ)) :
    N + 1 ≤ (2 * B + 1) ^ Module.finrank ℚ E := by
  let I : Ideal (𝓞 E) := Ideal.span {((2 * B + 1 : ℕ) : 𝓞 E)}
  have card : Nat.card ((𝓞 E) ⧸ I) = (2 * B + 1) ^ Module.finrank ℚ E := by
    rw [← Ideal.absNorm_eq_natCard, ← RingOfIntegers.rank]
    exact Ideal.absNorm_span_natCast _
  have : Finite ((𝓞 E) ⧸ I) := Nat.finite_of_card_ne_zero (by rw [card]; positivity)
  let v : Fin (N + 1) → 𝓞 E := fun i => ⟨g i, integral i⟩
  have inj : Function.Injective (fun i => Ideal.Quotient.mk I (v i)) := by
    intro i j h
    have same := residue_injective B (v i) (v j) (bounded i) (bounded j) h
    exact distinct (congrArg (fun x : 𝓞 E => (x : E)) same)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    (Nat.card_le_card_of_injective _ inj).trans card.le

omit [NumberField E] in
private theorem power_integral (u : E) (D n i : ℕ) (hn : 0 < n) (hi : i ≤ n)
    (ann : IsIntegral ℤ ((D : E) * u ^ n)) : IsIntegral ℤ ((D : E) * u ^ i) := by
  have intD : IsIntegral ℤ (D : E) := by
    simpa only [map_natCast] using
      (isIntegral_algebraMap (R := ℤ) (A := E) (x := (D : ℤ)))
  apply IsIntegral.of_pow hn
  have id : ((D : E) * u ^ i) ^ n = (D : E) ^ (n - i) * ((D : E) * u ^ n) ^ i := by
    rw [mul_pow, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi,
      ← pow_mul, ← pow_mul, Nat.mul_comm i n]
  rw [id]
  exact (intD.pow _).mul (ann.pow _)

omit [NumberField E] in
private theorem power_bound (u : E) (D B n i : ℕ) (hi : i ≤ n) (hd : D ≤ B)
    (σ : E →+* ℂ) (last : ‖σ ((D : E) * u ^ n)‖ ≤ (B : ℝ)) :
    ‖σ ((D : E) * u ^ i)‖ ≤ (B : ℝ) := by
  simp only [map_mul, map_natCast, map_pow, norm_mul, norm_pow, Complex.norm_natCast] at last ⊢
  rcases le_total ‖σ u‖ 1 with small | big
  · exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (pow_le_one₀ (norm_nonneg _) small)).trans (Nat.cast_le.mpr hd)
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ big hi) (Nat.cast_nonneg D)).trans last

end Packing

private theorem rank_of_module {K : Type*} [Field K] [NumberField K]
    {A : Module ℚ K} {d : ℕ} (h : @Module.finrank ℚ K _ _ A ≤ d) :
    @Module.finrank ℚ K _ _ (Algebra.toModule : Module ℚ K) ≤ d := by
  have same : A = (Algebra.toModule : Module ℚ K) := Subsingleton.elim _ _
  rw [same] at h
  exact h

universe u

variable {L : Type u} [Field L] [CharZero L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L]
  [DecidableEq L]

def powerLimit (a x : L) : ℕ := (2 * bound x + 1) ^ (equation a).2.length

private theorem field_for (a : L) :
    ∃ E : IntermediateField ℚ L, FiniteDimensional ℚ E ∧
      Module.finrank ℚ E ≤ (equation a).2.length ∧ a ∈ E := by
  let y := ((equation a).1 : L) * a
  have hy : IsIntegral ℚ y := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y).isIntegral
  refine ⟨ℚ⟮y⟯, IntermediateField.adjoin.finiteDimensional hy, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank hy]
    exact degree_le y _ (equation_spec a).2
  · have mem : y ∈ ℚ⟮y⟯ := IntermediateField.mem_adjoin_simple_self ℚ y
    have hd : ((equation a).1 : L) ≠ 0 := Nat.cast_ne_zero.mpr (equation_spec a).1
    have div := (ℚ⟮y⟯).div_mem mem ((ℚ⟮y⟯).natCast_mem (equation a).1)
    rwa [show y / ((equation a).1 : L) = a from mul_div_cancel_left₀ _ hd] at div

omit [CharZero L] [Algebra.IsAlgebraic ℚ L] [DecidableEq L] in
private theorem present_field (E : IntermediateField ℚ L) (finite : FiniteDimensional ℚ E)
    (a : L) (ha : a ∈ E) (d : ℕ) (rank : Module.finrank ℚ E ≤ d) :
    ∃ (K : Type u) (_ : Field K) (_ : NumberField K) (f : K →+* L) (v : K),
      f v = a ∧ Module.finrank ℚ K ≤ d := by
  let : NumberField E := CurveFieldDescent.numberField E finite
  refine ⟨E, inferInstance, inferInstance, E.toSubfield.subtype, ⟨a, ha⟩, rfl, ?_⟩
  exact rank_of_module (K := E) (A := E.module' (R := ℚ)) (d := d) rank

private theorem packed_powers {K : Type*} [Field K] [NumberField K]
    (v : K) (N n D B d : ℕ) (pos : 0 < N) (late : N ≤ n)
    (nonzero : D ≠ 0) (hd : D ≤ B) (rank : Module.finrank ℚ K ≤ d)
    (last : IsIntegral ℤ ((D : K) * v ^ n))
    (bounded : ∀ σ : K →+* ℂ, ‖σ ((D : K) * v ^ n)‖ ≤ (B : ℝ))
    (distinct : Function.Injective (fun i : Fin (N + 1) => v ^ (i : ℕ))) :
    N + 1 ≤ (2 * B + 1) ^ d := by
  have nz : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr nonzero
  have early (i : Fin (N + 1)) : (i : ℕ) ≤ n := (Nat.le_of_lt_succ i.isLt).trans late
  have packed := packing N B (fun i => (D : K) * v ^ (i : ℕ))
    (fun _ _ h => distinct (mul_left_cancel₀ nz h))
    (fun i => power_integral v D n i (pos.trans_le late) (early i) last)
    (fun i σ => power_bound v D B n i (early i) hd σ (bounded σ))
  exact packed.trans (Nat.pow_le_pow_right (show 0 < 2 * B + 1 from Nat.succ_pos _) rank)

omit [CharZero L] in
private theorem integral_lift {K : Type*} [Field K] (f : K →+* L) (v : K)
    (x : L) (eq : f v = x) : IsIntegral ℤ (((equation x).1 : K) * v) := by
  apply integral_of_word _ (equation x).2
  apply f.injective
  rw [map_evalWord, map_mul, map_natCast, eq, map_zero]
  exact (equation_spec x).2

theorem hit_bound (a x : L) (N n : ℕ) (pos : 0 < N) (late : N ≤ n) (hit : a ^ n = x)
    (distinct : Function.Injective (fun i : Fin (N + 1) => a ^ (i : ℕ))) :
    N + 1 ≤ powerLimit a x := by
  obtain ⟨E, finite, rank, ha⟩ := field_for a
  obtain ⟨K, field, numberField, f, v, hv, degree⟩ :=
    present_field E finite a ha (equation a).2.length rank
  have lift (i : ℕ) : f (v ^ i) = a ^ i := by rw [map_pow, hv]
  have eq : f (v ^ n) = x := (lift n).trans hit
  have inj : Function.Injective (fun i : Fin (N + 1) => v ^ (i : ℕ)) := by
    intro i j h
    exact distinct ((lift i).symm.trans ((congrArg f h).trans (lift j)))
  have hd : (equation x).1 ≤ bound x := le_max_left _ _
  exact packed_powers v N n (equation x).1 (bound x) (equation a).2.length pos late
    (equation_spec x).1 hd degree (integral_lift f (v ^ n) x eq)
    (lifted_bound f (v ^ n) x eq) inj

end Q476.CurveAffineExact
