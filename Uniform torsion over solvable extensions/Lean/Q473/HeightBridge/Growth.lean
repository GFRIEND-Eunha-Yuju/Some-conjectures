import Q473.HeightBridge.LineBundle

/-!
# Upper growth on a hyperplane by an ample twist

The local ring of the hyperplane on a chart is the quotient by its
Cartier equation. The twist section is regular in the sense of being
a non-zero-divisor, which also works on a nonreduced hyperplane.
The Hilbert polynomial is given after extending coefficients to the reals.
-/

namespace Q473.Height

noncomputable section

/-- The scaled Hilbert polynomial is bounded by a single monomial for
all positive integral arguments, including when the polynomial is zero. -/
theorem hilbert_monomial_bound (P : Polynomial ℝ) (n q : ℕ)
    (degree : P.natDegree ≤ n) (hq : 0 < q) :
    ∃ C : ℝ, ∀ m : ℕ, 0 < m → P.eval ((q : ℝ) * m) ≤ C * (m : ℝ) ^ n := by
  refine ⟨(∑ i ∈ P.support, |P.coeff i|) * (q : ℝ) ^ n, ?_⟩
  intro m hm
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hprod : (1 : ℝ) ≤ (q : ℝ) * m := one_le_mul_of_one_le_of_one_le hq' hm'
  rw [mul_assoc, ← mul_pow, Finset.sum_mul, Polynomial.eval_eq_sum, Polynomial.sum_def]
  apply Finset.sum_le_sum
  intro i hi
  have hi' := (Polynomial.le_natDegree_of_ne_zero
    (Polynomial.mem_support_iff.mp hi)).trans degree
  exact mul_le_mul (le_abs_self _) (pow_le_pow_right₀ hprod hi')
    (pow_nonneg (zero_le_one.trans hprod) _) (abs_nonneg _)

private theorem mul_power_injective {R : Type*} [Monoid R] {z : R}
    (regular : Function.Injective (fun r : R => z * r)) (m : ℕ) :
    Function.Injective (fun r : R => z ^ m * r) := by
  induction m with
  | zero =>
    intro x y h
    simpa only [pow_zero, one_mul] using h
  | succ m ih =>
    intro x y h
    simp only [pow_succ', mul_assoc] at h
    exact ih (regular h)

namespace LineAtlas

variable {k F A : Type} [Field k] [Field F] [Algebra k F]
    (L : LineAtlas k F A) (σ : ↥L.Hyper)

def equation (a : A) : ↥(L.chart a) := ⟨σ.val / L.H a, σ.property a⟩

abbrev hyperplaneRing (a : A) :=
  ↥(L.chart a) ⧸ Ideal.span ({L.equation σ a} : Set ↥(L.chart a))

def localizeSection (m : ℕ) (a : A) : ↥(L.V m) →ₗ[k] ↥(L.chart a) where
  toFun s := ⟨s.val / L.J a ^ m, s.property a⟩
  map_add' s t := by
    apply Subtype.ext
    exact add_div s.val t.val (L.J a ^ m)
  map_smul' r s := by
    apply Subtype.ext
    change (r • s.val) / L.J a ^ m = r • (s.val / L.J a ^ m)
    rw [Algebra.smul_def, Algebra.smul_def, mul_div_assoc]

def reduceSection (m : ℕ) (a : A) : ↥(L.V m) →ₗ[k] L.hyperplaneRing σ a :=
  (Ideal.Quotient.mkₐ k (Ideal.span ({L.equation σ a} : Set ↥(L.chart a)))).toLinearMap.comp
    (L.localizeSection m a)

theorem reduceSection_zero_iff (m : ℕ) (a : A) (s : ↥(L.V m)) :
    L.reduceSection σ m a s = 0 ↔
      ∃ r ∈ L.chart a, s.val / L.J a ^ m = r * (σ.val / L.H a) := by
  change Ideal.Quotient.mk (Ideal.span ({L.equation σ a} : Set ↥(L.chart a)))
    (L.localizeSection m a s) = 0 ↔ _
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r.val, r.property, ?_⟩
    rw [mul_comm]
    exact congrArg (fun z : ↥(L.chart a) => z.val) hr
  · rintro ⟨r, hr, he⟩
    refine ⟨⟨r, hr⟩, ?_⟩
    apply Subtype.ext
    change s.val / L.J a ^ m = σ.val / L.H a * r
    exact he.trans (mul_comm _ _)

/-- The target is the subspace of compatible local coefficients of the
very ample powers on the hyperplane. In geometric use the multipliers
are the coefficients of one section of O(qH) tensor the inverse of K.
The Hilbert polynomial of the full section spaces bounds the dimensions
of these targets from above. -/
structure HyperplaneTwist (n : ℕ) where
  q : ℕ
  positive : 0 < q
  multiplier : ∀ a, L.hyperplaneRing σ a
  regular : ∀ a, Function.Injective (fun z : L.hyperplaneRing σ a => multiplier a * z)
  target : ℕ → Submodule k (∀ a, L.hyperplaneRing σ a)
  finite : ∀ d, FiniteDimensional k ↥(target d)
  products : ∀ m (s : ↥(L.V m)),
    (fun a => multiplier a ^ m * L.reduceSection σ m a s) ∈ target (q * m)
  polynomial : Polynomial ℝ
  degree : polynomial.natDegree ≤ n
  hilbert : ∃ start : ℕ, ∀ d : ℕ, start ≤ d →
    (Module.finrank k ↥(target d) : ℝ) ≤ polynomial.eval (d : ℝ)

namespace HyperplaneTwist

variable {L σ} {n : ℕ} (T : L.HyperplaneTwist σ n)

/-- Restrict pluricanonical sections, then multiply by the m-th power of
the twist section. -/
def twistedRestriction (m : ℕ) : ↥(L.V m) →ₗ[k] ↥(T.target (T.q * m)) where
  toFun s := ⟨_, T.products m s⟩
  map_add' s t := by
    apply Subtype.ext
    funext a
    change T.multiplier a ^ m * L.reduceSection σ m a (s + t) =
      T.multiplier a ^ m * L.reduceSection σ m a s +
      T.multiplier a ^ m * L.reduceSection σ m a t
    rw [map_add, mul_add]
  map_smul' r s := by
    apply Subtype.ext
    funext a
    change T.multiplier a ^ m * L.reduceSection σ m a (r • s) =
      r • (T.multiplier a ^ m * L.reduceSection σ m a s)
    rw [map_smul]
    exact mul_smul_comm _ _ _

theorem local_test (m : ℕ) (s : ↥(L.V m)) :
    T.twistedRestriction m s = 0 ↔ ∀ a, ∃ r ∈ L.chart a,
      s.val / L.J a ^ m = r * (σ.val / L.H a) := by
  constructor
  · intro hs a
    apply (L.reduceSection_zero_iff σ m a s).mp
    apply mul_power_injective (T.regular a) m
    change T.multiplier a ^ m * L.reduceSection σ m a s = T.multiplier a ^ m * 0
    rw [mul_zero]
    exact congrArg (fun z : ↥(T.target (T.q * m)) => z.val a) hs
  · intro h
    apply Subtype.ext
    funext a
    change T.multiplier a ^ m * L.reduceSection σ m a s = 0
    rw [(L.reduceSection_zero_iff σ m a s).mpr (h a), mul_zero]

theorem exactness (hσ : σ.val ≠ 0) (m : ℕ) :
    LinearMap.range (L.incl σ m) = LinearMap.ker (T.twistedRestriction m) := by
  rw [L.range_incl σ hσ m]
  apply Submodule.ext
  intro s
  exact (T.local_test m s).symm

set_option maxHeartbeats 800000 in
theorem restriction_bound (m : ℕ) [FiniteDimensional k ↥(L.V m)] :
    Module.finrank k (L.W σ m) ≤ Module.finrank k ↥(T.target (T.q * m)) := by
  let _ : FiniteDimensional k ↥(T.target (T.q * m)) := T.finite _
  exact L.restriction_finrank_le σ m (Y := ↥(T.target (T.q * m)))
    (T.twistedRestriction m) (T.local_test m)

end HyperplaneTwist

/-- The restriction estimate in the exact form used by twisted_of_growth. -/
theorem hyperplane_of_twist [∀ m, FiniteDimensional k ↥(L.V m)]
    (n : ℕ) (T : L.HyperplaneTwist σ n) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (Module.finrank k (L.W σ m) : ℝ) ≤ C * (m : ℝ) ^ n := by
  obtain ⟨C, hC⟩ := hilbert_monomial_bound T.polynomial n T.q T.degree T.positive
  obtain ⟨start, heval⟩ := T.hilbert
  refine ⟨C, max start 1, ?_⟩
  intro m hm
  have hstart : start ≤ m := (le_max_left _ _).trans hm
  have hpos : 0 < m := (le_max_right _ _).trans hm
  have hscale : m ≤ T.q * m := by
    simpa only [one_mul] using Nat.mul_le_mul_right m (show 1 ≤ T.q from T.positive)
  calc
    (Module.finrank k (L.W σ m) : ℝ) ≤ Module.finrank k ↥(T.target (T.q * m)) :=
      Nat.cast_le.mpr (T.restriction_bound m)
    _ ≤ T.polynomial.eval ((T.q : ℝ) * m) := by
      simpa only [Nat.cast_mul] using heval _ (hstart.trans hscale)
    _ ≤ C * (m : ℝ) ^ n := hC m hpos

end LineAtlas

end

end Q473.Height
