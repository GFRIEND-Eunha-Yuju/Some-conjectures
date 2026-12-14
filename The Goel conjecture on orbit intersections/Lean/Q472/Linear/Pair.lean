import Q472.Linear.Chain
import Q472.Linear.Duals
import Q472.Linear.Growth
import Q472.Linear.Projection

/-!
# Eliminating the polynomial factors of a matched pair

Section 3, equations (2) and (3). Evaluate the right polynomial at zero
with the left reader to fix the ratio before considering the indices.
Only the forward implication needs a lower bound on the two indices.
The manuscript gives the computation of the cutoff.
-/

namespace Q472.Linear.Pair

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The two coefficient bounds suffice to fix a single ratio. -/
theorem reduction_at {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x y : ℕ → V) (L M : V →ₗ[ℂ] ℂ)
    (hx : ∀ n, L (x n) = 1) (hy : ∀ m, M (y m) = 1)
    (p q : Polynomial ℂ)
    (hp : ∀ m : ℕ, L (y m) = p.eval (m : ℂ))
    (hq : ∀ n : ℕ, M (x n) = q.eval (n : ℂ))
    (n m : ℕ) (hn : Growth.cutoff q p < (n : ℝ)) (hm : Growth.cutoff p q < (m : ℝ)) :
    a ^ n • x n = b ^ m • y m ↔
      a ^ n = b ^ m * L (y 0) ∧ L (y 0) • x n = y m := by
  constructor
  · intro h
    have hprod := Projection.cross_mul_eq_one L M (pow_ne_zero n ha)
      (pow_ne_zero m hb) (hx n) (hy m) h
    rw [hp m, hq n] at hprod
    have hconst := (Growth.constant_of_eval_mul_eq_one p q m n hm hn hprod).1
    have hratio : L (y m) = L (y 0) := by
      rw [hp m, hp 0, hconst]
      simp
    have hpair := (Projection.smul_eq_iff L (pow_ne_zero m hb) (hx n)).mp h
    rw [hratio] at hpair
    exact hpair
  · rintro ⟨heq, hvec⟩
    rw [heq, mul_smul, hvec]

/-- On the tail, one fixed ratio works for all matches of this pair. -/
theorem reduction {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (x y : ℕ → V) (L M : V →ₗ[ℂ] ℂ)
    (hx : ∀ n, L (x n) = 1) (hy : ∀ m, M (y m) = 1)
    (p q : Polynomial ℂ)
    (hp : ∀ m : ℕ, L (y m) = p.eval (m : ℂ))
    (hq : ∀ n : ℕ, M (x n) = q.eval (n : ℂ)) :
    ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      (a ^ n • x n = b ^ m • y m ↔
        a ^ n = b ^ m * L (y 0) ∧ L (y 0) • x n = y m) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (Growth.cutoff q p) (Growth.cutoff p q))
  obtain ⟨hn, hm⟩ := max_lt_iff.mp hN
  refine ⟨N, ?_⟩
  intro n m hn' hm'
  exact reduction_at ha hb x y L M hx hy p q hp hq n m
    (hn.trans_le (Nat.cast_le.mpr hn')) (hm.trans_le (Nat.cast_le.mpr hm'))

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A finite family of vector coefficients with scalar polynomial weights. -/
noncomputable def vectorPolynomial (v : ι → V) (f : ι → Polynomial ℂ) (n : ℕ) : V :=
  ∑ i, (f i).eval (n : ℂ) • v i

theorem linear_evaluation (v : ι → V) (f : ι → Polynomial ℂ) (L : V →ₗ[ℂ] ℂ) :
    ∃ p : Polynomial ℂ, ∀ n : ℕ, L (vectorPolynomial v f n) = p.eval (n : ℂ) := by
  refine ⟨∑ i, f i * Polynomial.C (L (v i)), ?_⟩
  intro n
  unfold vectorPolynomial
  change _ = Polynomial.evalRingHom (n : ℂ) (∑ i, f i * Polynomial.C (L (v i)))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change L ((f i).eval (n : ℂ) • v i) =
    Polynomial.eval (n : ℂ) (f i * Polynomial.C (L (v i)))
  rw [map_smul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C]

theorem normalized_reader (v : ι → V) (f : ι → Polynomial ℂ) (i : ι)
    (hv : LinearIndependent ℂ v) (hi : f i = 1) :
    ∃ L : V →ₗ[ℂ] ℂ, ∀ n, L (vectorPolynomial v f n) = 1 := by
  obtain ⟨L, hL⟩ := Duals.exists_reader hv i
  refine ⟨L, ?_⟩
  intro n
  unfold vectorPolynomial
  rw [hL (fun j => (f j).eval (n : ℂ)), hi, Polynomial.eval_one]

/-- The readers and both cross polynomials come from two independent
families. No independence between the two families is needed. -/
theorem finite_reduction {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (v : ι → V) (w : κ → V) (f : ι → Polynomial ℂ) (g : κ → Polynomial ℂ)
    (i : ι) (j : κ) (hv : LinearIndependent ℂ v) (hw : LinearIndependent ℂ w)
    (hi : f i = 1) (hj : g j = 1) :
    ∃ L : V →ₗ[ℂ] ℂ, (∀ n, L (vectorPolynomial v f n) = 1) ∧
      ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
        (a ^ n • vectorPolynomial v f n = b ^ m • vectorPolynomial w g m ↔
          a ^ n = b ^ m * L (vectorPolynomial w g 0) ∧
          L (vectorPolynomial w g 0) • vectorPolynomial v f n = vectorPolynomial w g m) := by
  obtain ⟨L, hL⟩ := normalized_reader v f i hv hi
  obtain ⟨M, hM⟩ := normalized_reader w g j hw hj
  obtain ⟨p, hp⟩ := linear_evaluation w g L
  obtain ⟨q, hq⟩ := linear_evaluation v f M
  exact ⟨L, hL, reduction ha hb _ _ L M hL hM p q hp hq⟩

/-- Apply the reduction directly to two primary chains. The scalar weights
can absorb the inverse powers of the corresponding eigenvalue. -/
theorem chain_reduction {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (T S : Module.End ℂ V) (x y : V) (d e : ℕ)
    (hx : (T ^ d) x ≠ 0) (hx' : (T ^ (d + 1)) x = 0)
    (hy : (S ^ e) y ≠ 0) (hy' : (S ^ (e + 1)) y = 0)
    (f : Fin (d + 1) → Polynomial ℂ) (g : Fin (e + 1) → Polynomial ℂ)
    (hf : f 0 = 1) (hg : g 0 = 1) :
    ∃ c : ℂ, ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m →
      (a ^ n • vectorPolynomial (fun i : Fin (d + 1) => (T ^ i.val) x) f n =
       b ^ m • vectorPolynomial (fun j : Fin (e + 1) => (S ^ j.val) y) g m ↔
       a ^ n = b ^ m * c ∧
       c • vectorPolynomial (fun i : Fin (d + 1) => (T ^ i.val) x) f n =
         vectorPolynomial (fun j : Fin (e + 1) => (S ^ j.val) y) g m) := by
  obtain ⟨L, _, h⟩ := finite_reduction ha hb _ _ f g 0 0
    (Chain.linearIndependent_pow_apply T x d hx hx')
    (Chain.linearIndependent_pow_apply S y e hy hy') hf hg
  exact ⟨L (vectorPolynomial (fun j : Fin (e + 1) => (S ^ j.val) y) g 0), h⟩

end Q472.Linear.Pair
