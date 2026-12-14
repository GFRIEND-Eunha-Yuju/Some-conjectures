import Q476.GeomPencilSpace
import Q476.AlgoMonomialBasis

/-! A reduction in a single degree gives a linear bound for the dimensions
of all later homogeneous images in the quotient. -/

namespace Q476.Algo

open MvPolynomial
open scoped Pointwise

variable {K : Type*} [Field K] [Infinite K] {d : ℕ}

private theorem expand_monomialBasis (r : ℕ) (p : MvPolynomial (Fin d) K)
    (hp : p ∈ homogeneousSubmodule (Fin d) K r) :
    ∃ c : Fin (monomialCount d r) → K,
      p = ∑ t, c t • (monomialBasis (K := K) d r t).toMv := by
  obtain ⟨c, hc⟩ := monomialBasis_spans d r p hp
  refine ⟨c, MvPolynomial.funext fun x => ?_⟩
  simpa only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, eval_C,
    PolyExpr.value_eq_eval] using hc x

/-- For fixed total excess degree n, keep track of the powers already
extracted and reduce just one factor of degree r+1 in each product. -/
private theorem pencil_span_bound (I : Ideal (MvPolynomial (Fin d) K))
    (L M : MvPolynomial (Fin d) K) (r : ℕ)
    (step : ∀ p ∈ homogeneousSubmodule (Fin d) K (r + 1),
      ∃ q ∈ homogeneousSubmodule (Fin d) K r, ∃ u ∈ homogeneousSubmodule (Fin d) K r,
        p - L * q - M * u ∈ I) (n : ℕ) :
    Module.finrank K (GeomPencilSpace.piece I (r + n)) ≤ monomialCount d r * (n + 1) := by
  let φ := Ideal.Quotient.mkₐ K I
  let generators : Fin (monomialCount d r) × Fin (n + 1) → MvPolynomial (Fin d) K ⧸ I :=
    fun t => φ L ^ t.2.val * φ M ^ (n - t.2.val) * φ (monomialBasis d r t.1).toMv
  let S := Submodule.span K (Set.range generators)
  have reduce : ∀ k i j : ℕ, i + j + k = n →
      ∀ p ∈ homogeneousSubmodule (Fin d) K (r + k), φ L ^ i * φ M ^ j * φ p ∈ S := by
    intro k
    induction k with
    | zero =>
      intro i j h p hp
      obtain ⟨c, hc⟩ := expand_monomialBasis r p hp
      rw [hc, map_sum, Finset.mul_sum]
      apply S.sum_mem
      intro t _
      rw [map_smul, mul_smul_comm]
      apply S.smul_mem
      apply Submodule.subset_span
      refine ⟨(t, ⟨i, by omega⟩), ?_⟩
      change φ L ^ i * φ M ^ (n - i) * φ (monomialBasis d r t).toMv = _
      rw [show n - i = j by omega]
    | succ k ih =>
      intro i j h p hp
      rw [show r + (k + 1) = (r + 1) + k by omega, ← homogeneousSubmodule_one_pow,
        pow_add, homogeneousSubmodule_one_pow, homogeneousSubmodule_one_pow] at hp
      refine Submodule.mul_induction_on hp ?_ ?_
      · intro a ha b hb
        obtain ⟨q, hq, u, hu, relation⟩ := step a ha
        have eq : φ (a - L * q - M * u) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr relation
        rw [map_sub, map_sub, map_mul, map_mul, sub_eq_zero, sub_eq_iff_eq_add] at eq
        have left := ih (i + 1) j (by omega) (q * b) (IsHomogeneous.mul hq hb)
        have right := ih i (j + 1) (by omega) (u * b) (IsHomogeneous.mul hu hb)
        have split : φ L ^ i * φ M ^ j * φ (a * b) =
            φ L ^ (i + 1) * φ M ^ j * φ (q * b) +
            φ L ^ i * φ M ^ (j + 1) * φ (u * b) := by
          rw [map_mul, eq, map_mul, map_mul, pow_succ, pow_succ]
          ring
        rw [split]
        exact S.add_mem left right
      · intro a b ha hb
        rw [map_add, mul_add]
        exact S.add_mem ha hb
  have incl : GeomPencilSpace.piece I (r + n) ≤ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Submodule.mem_map.mp hx
    change φ p ∈ S
    simpa only [pow_zero, one_mul] using reduce n 0 0 (by omega) p hp
  let : Module.Finite K S := Module.Finite.of_fg (Submodule.fg_span (Set.finite_range generators))
  refine (Submodule.finrank_mono incl).trans ?_
  have card := finrank_range_le_card (R := K) generators
  rw [Set.finrank, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at card
  exact card

theorem linear_upper (I : Ideal (MvPolynomial (Fin d) K))
    (L M : MvPolynomial (Fin d) K) (r : ℕ)
    (step : ∀ p ∈ homogeneousSubmodule (Fin d) K (r + 1),
      ∃ q ∈ homogeneousSubmodule (Fin d) K r, ∃ u ∈ homogeneousSubmodule (Fin d) K r,
        p - L * q - M * u ∈ I) :
    ∃ N : ℕ, ∀ m ≥ N, (Module.finrank K (GeomPencilSpace.piece I m) : ℝ) ≤
      (monomialCount d r : ℝ) * (m : ℝ) + (monomialCount d r : ℝ) := by
  refine ⟨r, ?_⟩
  intro m hm
  have bound := pencil_span_bound I L M r step (m - r)
  rw [Nat.add_sub_of_le hm] at bound
  have rank : Module.finrank K (GeomPencilSpace.piece I m) ≤
      monomialCount d r * m + monomialCount d r := by
    rw [← Nat.mul_succ]
    exact bound.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.sub_le m r)))
  exact_mod_cast rank

end Q476.Algo
