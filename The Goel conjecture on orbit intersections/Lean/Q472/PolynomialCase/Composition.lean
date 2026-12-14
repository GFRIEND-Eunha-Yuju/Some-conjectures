import Mathlib

/-!
For polynomial trajectories over ℚ, linear readouts are polynomial.  The
two residual tests below are univariate even when the trajectories have
many coordinates.  A left inverse on all rational inputs forces a readout
to be affine, with coefficients determined by its first two values.
-/

namespace Q472.PolynomialCase.Composition

open Polynomial

/-- A polynomial representative whose natural degree is at most `D`. -/
def HasDegree (f : ℚ → ℚ) (D : ℕ) : Prop :=
  ∃ p : ℚ[X], p.natDegree ≤ D ∧ ∀ t : ℚ, p.eval t = f t

theorem vector_degree {r D : ℕ} (c : Fin (D + 1) → Fin r → ℚ) (i : Fin r) :
    HasDegree (fun t : ℚ => ∑ k, c k i * t ^ k.val) D := by
  refine ⟨∑ k, C (c k i) * X ^ k.val, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k _
    exact (natDegree_C_mul_le _ _).trans
      ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ k.isLt))
  · intro t
    rw [eval_finsetSum]
    simp only [eval_mul, eval_C, eval_pow, eval_X]

theorem readout {r D : ℕ} {P : ℚ → Fin r → ℚ}
    (hP : ∀ i, HasDegree (fun t => P t i) D) (w : Fin r → ℚ) :
    HasDegree (fun t => ∑ i, w i * P t i) D := by
  unfold HasDegree at hP
  choose p hd he using hP
  refine ⟨∑ i, C (w i) * p i, ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (hd i)
  · intro t
    rw [eval_finsetSum]
    simp only [eval_mul, eval_C, he]

theorem comp_degree {f g : ℚ → ℚ} {D E : ℕ}
    (hf : HasDegree f D) (hg : HasDegree g E) :
    HasDegree (fun t => g (f t)) (D * E) := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hqeval⟩ := hg
  refine ⟨q.comp p, ?_, ?_⟩
  · rw [natDegree_comp, Nat.mul_comm q.natDegree p.natDegree]
    exact Nat.mul_le_mul hp hq
  · intro t
    rw [eval_comp, he, hqeval]

private theorem sub_degree {f g : ℚ → ℚ} {D E B : ℕ}
    (hf : HasDegree f D) (hg : HasDegree g E) (hD : D ≤ B) (hE : E ≤ B) :
    HasDegree (fun t => f t - g t) B := by
  obtain ⟨p, hp, he⟩ := hf
  obtain ⟨q, hq, hqeval⟩ := hg
  refine ⟨p - q, (natDegree_sub_le p q).trans (max_le (hp.trans hD) (hq.trans hE)), ?_⟩
  intro t
  rw [eval_sub, he, hqeval]

theorem left_residual {f g : ℚ → ℚ} {D E : ℕ}
    (hf : HasDegree f D) (hg : HasDegree g E) :
    HasDegree (fun t => g (f t) - t) (D * E + D + 1) := by
  have hid : HasDegree (fun t => t) 1 := ⟨X, by simp, by simp⟩
  exact sub_degree (comp_degree hf hg) hid (by omega) (by omega)

theorem coordinate_residual {f p q : ℚ → ℚ} {D E : ℕ}
    (hf : HasDegree f D) (hp : HasDegree p D) (hq : HasDegree q E) :
    HasDegree (fun t => q (f t) - p t) (D * E + D + 1) := by
  exact sub_degree (comp_degree hf hq) hp (by omega) (by omega)

theorem affine_of_leftInverse {f g : ℚ → ℚ} {D E : ℕ}
    (hf : HasDegree f D) (hg : HasDegree g E) (h : ∀ t, g (f t) = t) (t : ℚ) :
    f t = (f 1 - f 0) * t + f 0 := by
  obtain ⟨p, _, he⟩ := hf
  obtain ⟨q, _, hqeval⟩ := hg
  have hcomp : q.comp p = X := by
    apply Polynomial.funext
    intro x
    rw [eval_comp, he, hqeval, h, eval_X]
  have hmul : q.natDegree * p.natDegree = 1 := by
    rw [← natDegree_comp, hcomp, natDegree_X]
  have hp : p.natDegree = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact ⟨q.natDegree, by rw [Nat.mul_comm, hmul]⟩
  rw [natDegree_eq_one] at hp
  obtain ⟨a, _, b, hpoly⟩ := hp
  rw [← hpoly] at he
  rw [← he t, ← he 1, ← he 0]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  ring

end Q472.PolynomialCase.Composition
