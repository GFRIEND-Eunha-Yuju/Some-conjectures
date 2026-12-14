import Q474.Geometry.UnitCharacter
import Mathlib.Algebra.Polynomial.Roots

/-! When all characters of the quotient have only a time component, a
single minimally supported relation bounds the indices on the stratum. -/

open AlgebraicGeometry CategoryTheory
open scoped Polynomial

namespace Q474.Geometry

variable {K α κ : Type} [Field K] [Fintype α] [Fintype κ]

theorem finite_time_roots [CharZero K] {ι : Type} (s : Finset ι)
    (hs : s.Nonempty) (c : ι → K) (hc : ∀ i ∈ s, c i ≠ 0)
    (a : ι → ℤ) (ha : Set.InjOn a (s : Set ι)) :
    ∃ B : ℕ, ∀ m : ℕ, 0 < m →
      (∑ i ∈ s, c i * (m : K) ^ a i) = 0 → m ≤ B := by
  classical
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image a hs
  let b := fun j => (a j - a i).toNat
  let P : K[X] := ∑ j ∈ s, Polynomial.monomial (b j) (c j)
  have hP : P ≠ 0 := by
    have hcoeff : P.coeff 0 = c i := by
      unfold P
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem i hi]
      · simp [Polynomial.coeff_monomial, b]
      · intro j hj hji
        have hlt : a i < a j := lt_of_le_of_ne (hmin _ hj)
          (fun h => hji (ha hj hi h.symm))
        have hn : b j ≠ 0 := by unfold b; omega
        simp [Polynomial.coeff_monomial, hn, Ne.symm hn]
    intro h
    rw [h, Polynomial.coeff_zero] at hcoeff
    exact hc _ hi hcoeff.symm
  have hfin : Set.Finite {m : ℕ | P.IsRoot (m : K)} :=
    (Polynomial.finite_setOf_isRoot hP).preimage (Nat.cast_injective (R := K)).injOn
  obtain ⟨B, hB⟩ := hfin.bddAbove
  refine ⟨B, ?_⟩
  intro m hm he
  have hn : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  apply hB
  change P.eval (m : K) = 0
  apply mul_right_cancel₀ (zpow_ne_zero (a i) hn)
  rw [zero_mul, ← he]
  unfold P
  rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  have hnat : (b j : ℤ) = a j - a i := Int.toNat_of_nonneg (sub_nonneg.mpr (hmin j hj))
  rw [Polynomial.eval_monomial, mul_assoc, ← zpow_natCast, ← zpow_add₀ hn, hnat, sub_add_cancel]

theorem pure_time_support {I : Submodule K ((Option α → ℤ) →₀ K)}
    (e : minimalDifferenceLattice I ≃ₗ[ℤ] (κ → ℤ))
    (ht : ∀ j i, (e.symm (Pi.basisFun ℤ κ j)).val (some i) = 0)
    {p : (Option α → ℤ) →₀ K} (hp : MinimalSupport I p)
    {u v : Option α → ℤ} (hu : u ∈ p.support) (hv : v ∈ p.support) (i : α) :
    u (some i) = v (some i) := by
  let f := (LinearMap.proj (some i) : (Option α → ℤ) →ₗ[ℤ] ℤ).comp
    ((minimalDifferenceLattice I).subtype.comp e.symm.toLinearMap)
  have hzero : f = 0 := (Pi.basisFun ℤ κ).ext fun j => ht j i
  have hmem : u - v ∈ minimalDifferenceLattice I := le_characterSaturation _
    (supportDifference_mem (fun a : {p // MinimalSupport I p} => a.val.support)
      (i := ⟨p, hp⟩) hu hv)
  have h := DFunLike.congr_fun hzero (e ⟨u - v, hmem⟩)
  change (e.symm (e ⟨u - v, hmem⟩)).val (some i) = 0 at h
  rw [e.symm_apply_apply] at h
  exact sub_eq_zero.mp h

theorem pure_time_bound [CharZero K] {I : Submodule K ((Option α → ℤ) →₀ K)}
    (e : minimalDifferenceLattice I ≃ₗ[ℤ] (κ → ℤ))
    (ht : ∀ j i, (e.symm (Pi.basisFun ℤ κ j)).val (some i) = 0)
    {p : (Option α → ℤ) →₀ K} (hp : MinimalSupport I p) :
    ∃ B : ℕ, ∀ m : ℕ, 0 < m → ∀ x : Option α → K, x none = m →
      (∀ i, x (some i) ≠ 0) →
      (∑ u ∈ p.support, p u * (∏ j, x j ^ u j)) = 0 → m ≤ B := by
  have hne : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
    (fun h => hp.2.1 (Finsupp.support_eq_empty.mp h))
  have hinj : Set.InjOn (fun u : Option α → ℤ => u none) p.support := by
    intro u hu v hv h
    funext i
    cases i with
    | none => exact h
    | some i => exact pure_time_support e ht hp hu hv i
  obtain ⟨B, hb⟩ := finite_time_roots p.support hne p
    (fun _ h => Finsupp.mem_support_iff.mp h) _ hinj
  obtain ⟨v, hv⟩ := hne
  refine ⟨B, ?_⟩
  intro m hm x hx hn he
  apply hb m hm
  apply mul_right_cancel₀ (show (∏ i, x (some i) ^ v (some i)) ≠ 0 from
    Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hn i))
  rw [zero_mul, ← he, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro u hu
  rw [Fintype.prod_option, hx, mul_assoc]
  simp only [pure_time_support e ht hp hu hv]

end Q474.Geometry
