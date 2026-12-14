import Q472.Arithmetic.Coefficients
import Q472.Arithmetic.Local
import Q472.Height.Blocks

/-!
# From finite support of orders to the radical of a block

The local input for each nonunit is that the absolute local logarithm
dominates the weight of one prime. All heights use degree normalization.
-/

namespace Q472.Arithmetic

variable {K P ι : Type*} [Field K] [NumberField K]

structure Places (K P : Type*) [Field K] [NumberField K] where
  weight : P → ℝ
  nonneg : ∀ v, 0 ≤ weight v
  place : P → _root_.Height.AdmissibleAbsValues.nonarchAbsVal (K := K)
  inj : Function.Injective place
  ord : Kˣ → P → ℤ
  ord_mul : ∀ x y v, ord (x * y) v = ord x v + ord y v
  support : Kˣ → Finset P
  outside : ∀ x v, v ∉ support x → ord x v = 0
  local_bound : ∀ x v, v ∈ support x →
    weight v ≤ Real.log ((place v).val (x : K)) / (Module.finrank ℚ K : ℝ) ∨
    weight v ≤ Real.log ((place v).val ((x : K)⁻¹)) / (Module.finrank ℚ K : ℝ)

namespace Places

variable (S : Places K P)

theorem ord_pow_zero {x : Kˣ} {v : P} (hx : S.ord x v = 0) (n : ℕ) :
    S.ord (x ^ n) v = 0 := by
  induction n with
  | zero =>
    rw [pow_zero]
    have h := S.ord_mul 1 1 v
    rw [one_mul] at h
    omega
  | succ n ih =>
    rw [pow_succ, S.ord_mul, ih, hx, add_zero]

noncomputable def radical (t : ι → Kˣ) (b : Finset ι) : Finset P := by
  classical
  exact (b.biUnion fun i => S.support (t i)).filter
    (fun v => ∃ i ∈ b, ∃ j ∈ b, S.ord (t i) v ≠ S.ord (t j) v)

theorem mem_radical (t : ι → Kˣ) (b : Finset ι) (v : P) :
    v ∈ S.radical t b ↔ ∃ i ∈ b, ∃ j ∈ b, S.ord (t i) v ≠ S.ord (t j) v := by
  classical
  unfold radical
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨i, hi, j, hj, hne⟩ := h
  apply Finset.mem_biUnion.mpr
  by_cases hv : v ∈ S.support (t i)
  · exact ⟨i, hi, hv⟩
  refine ⟨j, hj, ?_⟩
  by_contra h'
  exact hne ((S.outside (t i) v hv).trans (S.outside (t j) v h').symm)

noncomputable def count (t : ι → Kˣ) (b : Finset ι) : ℝ :=
  ∑ v ∈ S.radical t b, S.weight v

variable [Fintype ι]

noncomputable def bad (x : ι → Kˣ) : Finset P := by
  classical
  exact Finset.univ.biUnion (fun i => S.support (x i))

noncomputable def cost (x : ι → Kˣ) (p : ι → Polynomial K) : ℝ :=
  (∑ v ∈ S.bad x, S.weight v) + 2 * Coefficients.cost p

theorem count_le (x a : ι → Kˣ) (p : ι → Polynomial K) (k : ι → ℕ) {N : ℕ}
    (ha : ∀ i, ∃ n ≤ N, (a i : K) = (p i).eval (n : K)) (b : Finset ι) :
    S.count (fun i => a i * x i ^ k i) b ≤
      S.cost x p * (1 + Real.log ((N : ℝ) + 2)) := by
  classical
  refine Coefficients.radical_le p a ha b (S.bad x)
    (S.radical (fun i => a i * x i ^ k i) b) (fun i => S.support (a i))
    S.weight S.nonneg (fun i => S.ord (a i * x i ^ k i)) ?_ ?_ ?_
  · exact fun v hv => (S.mem_radical _ b v).mp hv
  · intro i _ v hv hs
    have hx : v ∉ S.support (x i) := by
      intro h
      apply hv
      unfold bad
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h⟩
    rw [S.ord_mul, S.outside _ _ hs, S.ord_pow_zero (S.outside _ _ hx), add_zero]
  · intro i _
    exact Local.support_le (a i) (S.support (a i)) S.place S.inj S.weight
      (S.local_bound (a i))

end Places
end Q472.Arithmetic
