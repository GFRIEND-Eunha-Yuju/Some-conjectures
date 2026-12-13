import Base408

namespace Q408
open Matrix
set_option maxHeartbeats 800000

private theorem coeffs (r : ℕ) :
    ∃ c : Fin (2*r+1+1) → ℚ, c 0 = -(-1 : ℚ)^(r+1) ∧
    ∀ (a : ℤ → ℚ) (n : ℤ), D^[r+1] a n =
      a (n + ↑(2*r+1+1 : ℕ)) - ∑ i, c i * a (n + i.val) := by
  induction r with
  | zero =>
    refine ⟨fun _ => 1, by norm_num, ?_⟩
    intro a n
    simp [D, Fin.sum_univ_two]
    ring
  | succ r ih =>
    obtain ⟨c,hc,h⟩ := ih
    let k := 2*r+1+1
    let δ : ℕ → Fin (2*(r+1)+1+1) → ℚ := fun j i => if i.val = j then 1 else 0
    have eval (a : ℤ → ℚ) (n : ℤ) (j : ℕ) (hj : j < 2*(r+1)+1+1) :
        ∑ i, δ j i * a (n+i.val) = a (n+j) := by
      rw [Finset.sum_eq_single (⟨j,hj⟩ : Fin (2*(r+1)+1+1))]
      · simp [δ]
      · intro b _ hb
        simp [δ, show b.val ≠ j from fun e => hb (Fin.ext e)]
      · simp
    refine ⟨fun i => δ (k+1) i + δ k i +
      ∑ j, c j * (δ (j.val+2) i - δ (j.val+1) i - δ j.val i), ?_, ?_⟩
    · have hk : k ≠ 0 := by unfold k; omega
      simp [δ, hk.symm, eq_comm (a := (0:ℕ)), Fin.val_eq_zero_iff, hc, pow_succ]
    · intro a n
      rw [Function.iterate_succ_apply, h]
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc,
        sub_mul]
      rw [eval a n _ (by unfold k; omega), eval a n _ (by unfold k; omega), Finset.sum_comm]
      have e (j : Fin (2*r+1+1)) :
          (∑ i, c j * (δ (j.val+2) i * a (n+i.val) - δ (j.val+1) i * a (n+i.val) -
             δ j.val i * a (n+i.val))) = c j * D a (n+j.val) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          eval a n _ (by omega), eval a n _ (by omega), eval a n _ (by omega)]
        simp [D, add_assoc]
      simp_rw [e]
      unfold D
      dsimp [k]

      ring

private def step {k : ℕ} (c : Fin (k+1) → ℚ) : Matrix (Fin (k+1)) (Fin (k+1)) ℚ :=
  Matrix.of (Fin.lastCases c (fun i j => if i.succ = j then 1 else 0))

private theorem step_det {k : ℕ} (c : Fin (k+1) → ℚ) :
    (step c).det = (-1 : ℚ)^k * c 0 := by
  have E : (step c).submatrix (Fin.last k).succAbove Fin.succ = 1 := by
    ext i j
    simp [step, Matrix.one_apply]
  rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (Fin.last k)]
  · rw [E]
    simp [step]
  · intro i _ hi
    obtain ⟨l, rfl⟩ := Fin.eq_castSucc_of_ne_last hi
    simp [step]
  · simp

theorem shift (r : ℕ) (a : ℤ → ℚ) (h : D^[r+1] a = 0) :
    ∃ S : Matrix (Fin (2*r+1+1)) (Fin (2*r+1+1)) ℚ,
    S.det = (-1 : ℚ)^(r+1) ∧ ∀ n : ℤ, S * T r a n = T r a (n+1) := by
  obtain ⟨c,hc,e⟩ := coeffs r
  refine ⟨step c, ?_, ?_⟩
  · rw [step_det, hc, pow_succ (-1 : ℚ) (2*r), pow_mul]
    norm_num
  · intro n
    ext i j
    induction i using Fin.lastCases with
    | last =>
      have q := e a (n - j.val)
      rw [h, Pi.zero_apply, eq_comm, sub_eq_zero] at q
      simp only [Matrix.mul_apply, step, Matrix.of_apply, Fin.lastCases_last, T,
        Fin.val_last]
      convert q.symm using 1
      · apply Finset.sum_congr rfl
        intro i _
        congr 2
        omega
      · congr 1
        omega
    | cast i =>
      simp [Matrix.mul_apply, step, T]
      congr 1
      omega
end Q408

