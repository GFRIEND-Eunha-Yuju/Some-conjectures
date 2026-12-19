import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCExponent

open AlgebraicGeometry CategoryTheory

namespace Positive

set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

universe u

theorem sign_of_stalk_products {X S : Scheme.{u}} {f : X ⟶ S} {x : X}
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    {D : ι → X.IdealSheafData} {a : ι → X.Os x}
    {I : κ → X.IdealSheafData} {n : κ → ι → ℕ}
    (h : f.SNCAt x D) (ha : ∀ i, (D i).stalk x = Ideal.span {a i})
    (hI : ∀ k, (I k).stalk x = Ideal.span {∏ i, a i ^ n k i}) (w : κ → ℤ)
    (hc : (∏ k, (I k).stalk x ^ (w k).toNat) ≤ (∏ k, (I k).stalk x ^ (-w k).toNat) ∨
          (∏ k, (I k).stalk x ^ (-w k).toNat) ≤ (∏ k, (I k).stalk x ^ (w k).toNat)) :
    (∀ i, x ∈ (D i).support → 0 ≤ ∑ k, w k * (n k i : ℤ)) ∨
    (∀ i, x ∈ (D i).support → (∑ k, w k * (n k i : ℤ)) ≤ 0) := by
  have product (p : κ → ℕ) :
      (∏ k, (I k).stalk x ^ p k) = Ideal.span {∏ i, a i ^ (∑ k, n k i * p k)} := by
    classical
    suffices ∀ s : Finset κ, (∏ k ∈ s, (I k).stalk x ^ p k) =
        Ideal.span {∏ i, a i ^ (∑ k ∈ s, n k i * p k)} from this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.prod_insert hk, ih, hI, Ideal.span_singleton_pow]
      simp only [Finset.sum_insert hk, pow_add, Finset.prod_mul_distrib, pow_mul,
        Finset.prod_pow, Ideal.span_singleton_mul_span_singleton]
  have compare (p q : κ → ℕ)
      (hle : (∏ k, (I k).stalk x ^ p k) ≤ (∏ k, (I k).stalk x ^ q k)) :
      ∀ i, x ∈ (D i).support → (∑ k, n k i * q k) ≤ ∑ k, n k i * p k := by
    rw [product p, product q, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton] at hle
    exact (h.monomial_dvd ha (fun i => ∑ k, n k i * q k)
      (fun i => ∑ k, n k i * p k)).mp hle
  have diff (i : ι) : (∑ k, w k * (n k i : ℤ)) =
      ((∑ k, n k i * (w k).toNat : ℕ) : ℤ) -
      ((∑ k, n k i * (-w k).toNat : ℕ) : ℤ) := by
    simp only [Nat.cast_sum, Nat.cast_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_sub, mul_comm (w k), show ((w k).toNat : ℤ) - ((-w k).toNat : ℤ) = w k by omega]
  rcases hc with hc | hc
  · left
    intro i hi
    rw [diff, sub_nonneg]
    exact Int.ofNat_le.mpr (compare (fun k => (w k).toNat) (fun k => (-w k).toNat) hc i hi)
  · right
    intro i hi
    rw [diff, sub_nonpos]
    exact Int.ofNat_le.mpr (compare (fun k => (-w k).toNat) (fun k => (w k).toNat) hc i hi)

end Positive
