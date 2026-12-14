import Mathlib

/-! The powers of the evaluation ideal are detected by low-degree
coefficients after translating the prescribed point to the origin. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {L : Type*} [Field L] {d : ℕ}

noncomputable def shift (x : Fin d → L) :
    MvPolynomial (Fin d) L →ₐ[L] MvPolynomial (Fin d) L :=
  MvPolynomial.aeval (fun i : Fin d => (X i : MvPolynomial (Fin d) L) + C (x i))

theorem shift_cancel (x : Fin d → L) (P : MvPolynomial (Fin d) L) :
    shift x (shift (-x) P) = P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add P Q hp hq => simp only [map_add, hp, hq]
  | mul_X P i hp =>
    have hx : shift x (shift (-x) (X i)) = X i := by simp [shift, add_assoc]
    simp only [map_mul, hp, hx]

theorem shift_surjective (x : Fin d → L) : Function.Surjective (shift x) :=
  fun P => ⟨shift (-x) P, shift_cancel x P⟩

theorem eval_zero_shift (x : Fin d → L) (P : MvPolynomial (Fin d) L) :
    eval (0 : Fin d → L) (shift x P) = eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [shift]
  | add P Q hp hq => simp only [map_add, hp, hq]
  | mul_X P i hp =>
    have hx : eval (0 : Fin d → L) (shift x (X i)) = eval x (X i) := by simp [shift]
    simp only [map_mul, hp, hx]

private theorem origin_iff (P : MvPolynomial (Fin d) L) :
    P ∈ idealOfVars (Fin d) L ↔ eval (0 : Fin d → L) P = 0 := by
  constructor
  · have hle : idealOfVars (Fin d) L ≤ RingHom.ker (eval (0 : Fin d → L)) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      simp [RingHom.mem_ker]
    intro hp
    have hm := hle hp
    rw [RingHom.mem_ker] at hm
    exact hm
  · have h : P - C (eval (0 : Fin d → L) P) ∈ idealOfVars (Fin d) L := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add P Q hp hq =>
        rw [map_add, map_add, add_sub_add_comm]
        exact (idealOfVars (Fin d) L).add_mem hp hq
      | mul_X P i _ =>
        have hi : (X i : MvPolynomial (Fin d) L) ∈ idealOfVars (Fin d) L :=
          Ideal.subset_span ⟨i, rfl⟩
        simpa using (idealOfVars (Fin d) L).mul_mem_left P hi
    intro hp
    rw [hp, map_zero, sub_zero] at h
    exact h

private theorem transport_power (x : Fin d → L)
    (I J : Ideal (MvPolynomial (Fin d) L)) (h : ∀ P, P ∈ I ↔ shift x P ∈ J)
    (N : ℕ) (P : MvPolynomial (Fin d) L) (hp : P ∈ I ^ N) :
    shift x P ∈ J ^ N := by
  have heq : I = Ideal.comap (shift x).toRingHom J := by
    ext Q
    exact h Q
  have image : Ideal.map (shift x).toRingHom I = J := by
    rw [heq]
    exact Ideal.map_comap_of_surjective (shift x).toRingHom (shift_surjective x) J
  have hm := Ideal.mem_map_of_mem (shift x).toRingHom hp
  rw [Ideal.map_pow, image] at hm
  exact hm

theorem mem_pow_iff (x : Fin d → L) (N : ℕ) (P : MvPolynomial (Fin d) L) :
    P ∈ (RingHom.ker (MvPolynomial.eval x)) ^ N ↔
      ∀ a : Fin d →₀ ℕ, a.degree < N → (shift x P).coeff a = 0 := by
  rw [← MvPolynomial.mem_pow_idealOfVars_iff' N (shift x P)]
  have forwardKer (Q : MvPolynomial (Fin d) L) :
      Q ∈ RingHom.ker (eval x) ↔ shift x Q ∈ idealOfVars (Fin d) L := by
    rw [RingHom.mem_ker, origin_iff, eval_zero_shift]
  constructor
  · exact transport_power x _ _ forwardKer N P
  · intro hp
    have backwardKer (Q : MvPolynomial (Fin d) L) :
        Q ∈ idealOfVars (Fin d) L ↔ shift (-x) Q ∈ RingHom.ker (eval x) := by
      rw [forwardKer, shift_cancel]
    have h := transport_power (-x) _ _ backwardKer N (shift x P) hp
    have inverse : shift (-x) (shift x P) = P := by
      simpa only [neg_neg] using shift_cancel (-x) P
    rw [inverse] at h
    exact h

end Q476.Algo.LocalCharts
