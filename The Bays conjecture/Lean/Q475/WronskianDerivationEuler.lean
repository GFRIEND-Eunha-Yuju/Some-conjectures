import Mathlib

/-!
Q475 §6. Algorithm review, 2026-12-13, 19:04:21–19:13:44 UTC.
Instead of computing gcds and total degrees in a multivariate rational function
field, or minimizing denominator support, work in the entire field. Over the
field of constants, distinct monomials are eigenvectors with distinct eigenvalues.
Transcendence degree then handles the algebraic extension in the same step.
This saves repeated polynomial manipulations and a separate extension argument.
The weights come from one prime cyclotomic polynomial. Check this module on
the project VPS first, then combine it with the prescribed derivation theorem.
-/

namespace Q475
noncomputable section

open Polynomial

theorem exists_euler_weights (K ι : Type) [Field K] [CharZero K] [IsAlgClosed K]
    [Fintype ι] : ∃ c : ι → K, LinearIndependent ℚ c := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (Fintype.card ι + 1)
  have hirr := cyclotomic.irreducible_rat hp'.pos
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero K (cyclotomic p ℚ)
    (degree_pos_of_ne_zero_of_nonunit hirr.ne_zero hirr.not_isUnit).ne'
  have hmin := minpoly.eq_of_irreducible_of_monic hirr hz (cyclotomic.monic p ℚ)
  have hle : Fintype.card ι ≤ Fintype.card (Fin (minpoly ℚ z).natDegree) := by
    rw [Fintype.card_fin, ← hmin, natDegree_cyclotomic, Nat.totient_prime hp']
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ⟨_, (linearIndependent_pow (K := ℚ) z).comp e e.injective⟩

variable {K F ι : Type} [Field K] [Field F] [Algebra K F]

private def eulerConstants (D : Derivation K F F) : IntermediateField K F where
  carrier := {x | D x = 0}
  zero_mem' := D.map_zero
  one_mem' := D.map_one_eq_zero
  add_mem' := by
    intro x y (hx : D x = 0) (hy : D y = 0)
    change D (x + y) = 0
    rw [D.map_add, hx, hy, add_zero]
  mul_mem' := by
    intro x y (hx : D x = 0) (hy : D y = 0)
    change D (x * y) = 0
    rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  inv_mem' := by
    intro x (hx : D x = 0)
    change D x⁻¹ = 0
    rw [D.leibniz_inv, hx, smul_zero]
  algebraMap_mem' := fun r => D.map_algebraMap r

private def eulerLinear (D : Derivation K F F) : Module.End (eulerConstants D) F where
  toFun := D
  map_add' := D.map_add
  map_smul' := by
    intro a x
    change D ((a : F) * x) = (a : F) * D x
    have ha : D (a : F) = 0 := a.property
    rw [D.leibniz, ha, smul_zero, add_zero, smul_eq_mul]

private theorem euler_product {t : ι → F} {c : ι → K} (D : Derivation K F F)
    (hD : ∀ i, D (t i) = algebraMap K F (c i) * t i)
    (m : ι →₀ ℕ) (s : Finset ι) :
    D (∏ i ∈ s, t i ^ m i) =
      algebraMap K F (∑ i ∈ s, (m i : K) * c i) * (∏ i ∈ s, t i ^ m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [D.map_one_eq_zero]
  | @insert i s hi ih =>
    have hp : D (t i ^ m i) = algebraMap K F ((m i : K) * c i) * t i ^ m i := by
      rw [D.leibniz_pow, hD, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
      cases m i with
      | zero => simp
      | succ n => rw [Nat.succ_sub_one, pow_succ]; ring
    rw [Finset.prod_insert hi, Finset.sum_insert hi, D.leibniz, hp, ih, map_add,
      smul_eq_mul, smul_eq_mul]
    ring

variable [Fintype ι]

private theorem euler_weight_injective [CharZero K] {c : ι → K}
    (hc : LinearIndependent ℚ c) :
    Function.Injective (fun m : ι →₀ ℕ => ∑ i, (m i : K) * c i) := by
  intro m n he
  have h : ∑ i, (m i : ℚ) • c i = ∑ i, (n i : ℚ) • c i := by
    simpa only [Algebra.smul_def, map_natCast] using he
  ext i
  exact_mod_cast Fintype.linearIndependent_iffₛ.mp hc _ _ h i

set_option synthInstance.maxHeartbeats 80000 in
private theorem euler_monomials_independent [CharZero K] {t : ι → F} {c : ι → K}
    (ht : ∀ i, t i ≠ 0) (hc : LinearIndependent ℚ c) (D : Derivation K F F)
    (hD : ∀ i, D (t i) = algebraMap K F (c i) * t i) :
    LinearIndependent (eulerConstants D) (fun m : ι →₀ ℕ => ∏ i, t i ^ m i) := by
  apply (eulerLinear D).eigenvectors_linearIndependent'
    (fun m : ι →₀ ℕ => algebraMap K (eulerConstants D) (∑ i, (m i : K) * c i))
    ((algebraMap K (eulerConstants D)).injective.comp (euler_weight_injective hc))
  intro m
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, Finset.prod_ne_zero_iff.mpr
    (fun i _ => pow_ne_zero _ (ht i))⟩
  exact euler_product D hD m Finset.univ

private theorem euler_algebraicIndependent [CharZero K] {t : ι → F} {c : ι → K}
    (ht : ∀ i, t i ≠ 0) (hc : LinearIndependent ℚ c) (D : Derivation K F F)
    (hD : ∀ i, D (t i) = algebraMap K F (c i) * t i) :
    AlgebraicIndependent (eulerConstants D) t := by
  classical
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have hsum : ∑ m ∈ p.support, p.coeff m • (∏ i, t i ^ m i) = 0 := by
    rw [p.as_sum, map_sum] at hp
    refine Eq.trans (Finset.sum_congr rfl fun m _ => ?_) hp
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def,
      Finsupp.prod_fintype m (fun i k => t i ^ k) (fun _ => pow_zero _)]
  ext m : 1
  change p.coeff m = 0
  by_cases hm : m ∈ p.support
  · exact linearIndependent_iff'.mp (euler_monomials_independent ht hc D hD)
      p.support (fun d => p.coeff d) hsum m hm
  · exact MvPolynomial.notMem_support_iff.mp hm

theorem euler_constants [CharZero K] [IsAlgClosed K] {t : ι → F} {c : ι → K}
    (ht : IsTranscendenceBasis K t) (hc : LinearIndependent ℚ c) (D : Derivation K F F)
    (hD : ∀ i, D (t i) = algebraMap K F (c i) * t i) :
    ∀ x : F, D x = 0 → ∃ k : K, algebraMap K F k = x := by
  have h := euler_algebraicIndependent ht.1.ne_zero hc D hD
  have halg : Algebra.IsAlgebraic K (eulerConstants D) := by
    rw [← trdeg_eq_zero_iff]
    by_contra hn
    have hle := (add_le_add (Cardinal.one_le_iff_ne_zero.mpr hn)
      h.cardinalMk_le_trdeg).trans_eq (trdeg_add_eq K (eulerConstants D) (A := F))
    rw [← ht.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at hle
    have hbad : 1 + Fintype.card ι ≤ Fintype.card ι := by exact_mod_cast hle
    omega
  have hbot := IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (eulerConstants D)
  intro x hx
  have hmem : x ∈ eulerConstants D := hx
  rw [hbot] at hmem
  exact hmem

end
end Q475
