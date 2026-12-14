import Q474.Geometry.NoCancellation
import Mathlib.RingTheory.Derivation.Basic

/-! Euler operators on actual Laurent characters of a field. -/

namespace Q474.Geometry

variable {K F κ : Type*} [Field K] [Field F] [Algebra K F]

private theorem derivation_prod_vanish (D : Derivation K F F) (s : Finset κ)
    (f : κ → F) (h : ∀ j ∈ s, D (f j) = 0) : D (∏ j ∈ s, f j) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, D.leibniz, ih (fun j hj => h j (Finset.mem_insert_of_mem hj)),
      h i (Finset.mem_insert_self _ _), smul_zero, smul_zero, add_zero]

/-- The coordinate Euler operator on a Laurent monomial. The exponents
may be negative, including those arising from the normalization of a
hyperplane equation in a chart of its projective graph. -/
theorem euler_laurent_character [Fintype κ] [DecidableEq κ]
    (x : κ → F) (hx : ∀ j, x j ≠ 0)
    (T : F →ₗ[K] F) (leib : ∀ a b, T (a*b) = T a * b + a * T b)
    (i : κ) (coord : ∀ j, T (x j) = if i = j then x j else 0)
    (u : κ → ℤ) :
    T (∏ j, x j ^ u j) = (u i : K) • (∏ j, x j ^ u j) := by
  let D : Derivation K F F := Derivation.mk' T (fun a b => by
    rw [leib, smul_eq_mul, smul_eq_mul, add_comm, mul_comm (T a) b])
  have hcoord : ∀ j, D (x j) = if i = j then x j else 0 := coord
  have hrest : D (∏ j ∈ Finset.univ.erase i, x j ^ u j) = 0 := by
    apply derivation_prod_vanish
    intro j hj
    have hne := (Finset.mem_erase.mp hj).1
    rw [D.leibniz_zpow, hcoord, if_neg (Ne.symm hne), smul_zero, smul_zero]
  change D (∏ j, x j ^ u j) = _
  rw [← Finset.mul_prod_erase Finset.univ (fun j => x j ^ u j) (Finset.mem_univ i),
      D.leibniz, hrest, smul_zero, zero_add, D.leibniz_zpow, hcoord, if_pos rfl,
      smul_eq_mul, smul_eq_mul, ← zpow_add_one₀ (hx i), sub_add_cancel,
      Int.cast_smul_eq_zsmul, zsmul_eq_mul, zsmul_eq_mul]
  ac_rfl

/-- A normalized Laurent equation cannot lie in an invariant proper
subspace if its normalized support contains the zero vector with nonzero
coefficient and the subspace does not contain 1. -/
theorem laurent_not_mem_of_constant [Fintype κ] [DecidableEq κ] [CharZero K]
    (x : κ → F) (hx : ∀ j, x j ≠ 0)
    (W : Submodule K F) (proper : (1 : F) ∉ W)
    (T : κ → F →ₗ[K] F)
    (leib : ∀ i a b, T i (a*b) = T i a * b + a * T i b)
    (coord : ∀ i j, T i (x j) = if i = j then x j else 0)
    (stable : ∀ i v, v ∈ W → T i v ∈ W)
    (s : Finset (κ → ℤ)) (h0 : 0 ∈ s)
    (c : (κ → ℤ) → K) (hc : c 0 ≠ 0) :
    ∑ u ∈ s, c u • (∏ j, x j ^ u j) ∉ W := by
  refine normalized_sum_not_mem W T stable (fun u : κ → ℤ => u) (fun _ _ h => h)
    (fun u => c u • (∏ j, x j ^ u j)) ?_ s ?_
  · intro i u
    rw [map_smul, euler_laurent_character x hx (T i) (leib i) i (coord i), smul_comm]
  · refine ⟨0, h0, ?_⟩
    intro h
    have h' := W.smul_mem (c 0)⁻¹ h
    apply proper
    simpa only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, smul_smul,
      inv_mul_cancel₀ hc, one_smul] using h'

end Q474.Geometry
