import Mathlib
import Q472.Linear.Duals

/-!
Sections 5–6. Select the linear coefficient of the polynomial orbit
and express the resulting rational functional in ambient coordinates.
Its weights can be used in Closure.affine_readout with constant zero.
-/

namespace Q472.Univariate.Readout

variable {r D : ℕ} (P : Fin r → Polynomial ℚ)

theorem weighted_coordinates (L : (Fin r → ℚ) →ₗ[ℚ] ℚ) (x : Fin r → ℚ) :
    (∑ j, L (fun i => if j = i then 1 else 0) * x j) = L x := by
  have h : (∑ j : Fin r, x j • (fun i : Fin r => if j = i then (1 : ℚ) else 0)) = x := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hji
      simp [hji]
  calc
    _ = L (∑ j : Fin r, x j • (fun i : Fin r => if j = i then (1 : ℚ) else 0)) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, smul_eq_mul, mul_comm]
    _ = L x := congrArg L h

theorem exists_weights (hD : 1 ≤ D) (hdeg : ∀ j, (P j).natDegree ≤ D)
    (hlin : LinearIndependent ℚ (fun k : Fin (D + 1) => fun j : Fin r => (P j).coeff k.val)) :
    ∃ w : Fin r → ℚ, ∀ t : ℚ, (∑ j, w j * (P j).eval t) = t := by
  obtain ⟨L, hL⟩ := Q472.Linear.Duals.exists_reader hlin ⟨1, Nat.lt_succ_of_le hD⟩
  refine ⟨fun j => L (fun i => if j = i then 1 else 0), ?_⟩
  intro t
  have heval : (fun j => (P j).eval t) =
      ∑ k : Fin (D + 1), t ^ k.val • (fun j : Fin r => (P j).coeff k.val) := by
    funext j
    rw [Finset.sum_apply, Polynomial.eval_eq_sum_range' (p := P j)
      (n := D + 1) (Nat.lt_succ_of_le (hdeg j))]
    refine (Finset.sum_range (fun k : ℕ => (P j).coeff k * t ^ k)).trans ?_
    apply Finset.sum_congr rfl
    intro k _
    change (P j).coeff k.val * t ^ k.val = t ^ k.val * (P j).coeff k.val
    exact mul_comm _ _
  calc
    _ = L (fun j => (P j).eval t) := weighted_coordinates L _
    _ = t := by
      rw [heval]
      simpa only [pow_one] using hL (fun k => t ^ k.val)

theorem exists_positive_degree (w : Fin r → ℚ)
    (hw : ∀ t : ℚ, (∑ j, w j * (P j).eval t) = t) :
    ∃ j, 0 < (P j).natDegree := by
  by_contra h
  apply (zero_ne_one : (0 : ℚ) ≠ 1)
  calc
    (0 : ℚ) = ∑ j, w j * (P j).eval 0 := (hw 0).symm
    _ = ∑ j, w j * (P j).eval 1 := by
      apply Finset.sum_congr rfl
      intro j _
      have hj := (not_exists.mp h) j
      have hd : (P j).natDegree = 0 := by omega
      simp [Polynomial.eval_eq_sum_range, hd]
    _ = 1 := hw 1

theorem exists_top_degree (hdeg : ∀ j, (P j).natDegree ≤ D)
    (hlin : LinearIndependent ℚ (fun k : Fin (D + 1) => fun j : Fin r => (P j).coeff k.val)) :
    ∃ j, (P j).natDegree = D := by
  by_contra h
  apply hlin.ne_zero ⟨D, Nat.lt_succ_self D⟩
  funext j
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (hdeg j) ((not_exists.mp h) j))

end Q472.Univariate.Readout
