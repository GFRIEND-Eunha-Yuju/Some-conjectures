import Q476.GeomInverse
import Q476.AlgoVector

/-! Reserve one unit of slope for a homogeneous form vanishing on the
other components. Zeros introduced on the selected curve are finite. -/

namespace Q476.GeomSeparatedInverse

open GeomCurveKernel GeomReturnGraph GeomInverse GeomGraded

variable {L : Type*} [Field L] {d Δ b : ℕ}

theorem spare (C : Component d Δ b L) (pos : 0 < b ^ (length d Δ) * (2*d*Δ)) :
    (d-1) * (1+1) * C.second <
      b ^ (length d Δ) * (2*d*Δ) * C.first + C.second := by
  have main : (d-1) * (1+1) * C.second ≤
      b ^ (length d Δ) * (2*d*Δ) * C.first := by
    calc
      _ ≤ d * (1+1) * (b ^ (length d Δ) * Δ) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le d 1)) C.second_bound
      _ = b ^ (length d Δ) * (2*d*Δ) := by ring
      _ ≤ _ := Nat.le_mul_of_pos_right _ C.first_positive
  by_cases h : C.second = 0
  · rw [h, mul_zero, add_zero]
    exact Nat.mul_pos pos C.first_positive
  exact lt_of_le_of_lt main (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero h))

theorem finite_zeros (C : Component d Δ b L) {m : ℕ}
    (G : MvPolynomial (Algo.VectorCert.Vars 1 d) L)
    (hG : HasDegrees (D := fun _ : Fin 1 => Fin d) G ![m] 0)
    (u : C.Z) (hu : MvPolynomial.eval (GeomLocal.coordinates
      (D := fun _ : Fin 1 => Fin d) ![C.x u] (C.y u)) G ≠ 0) :
    {z | MvPolynomial.eval (GeomLocal.coordinates
      (D := fun _ : Fin 1 => Fin d) ![C.x z] (C.y z)) G = 0}.Finite := by
  letI := C.topology
  let x := fun z => ![C.x z]
  have eq (n : ℕ) : (fun _ : Fin 1 => n * 1) = ![n] := by
    funext i
    fin_cases i
    simp
  have eq' (n : ℕ) : (fun i : Fin 1 => n * ![1] i) = ![n] := by
    funext i
    fin_cases i
    simp
  obtain ⟨c,N,hN⟩ := C.hilbert
  have full : ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      (Module.finrank L (GeomCurveSeparation.space x C.y (n*1) n) : ℝ) =
        ((C.first + C.second : ℕ) : ℝ) * n + c := by
    refine ⟨N, ?_⟩
    intro n hn
    have hr := GeomCurveEventual.chart_dimension C.chart x C.y C.dense 1 n
      (fun r h => C.closed r n n (by rw [eq' n] at h; exact h))
    unfold pairDimension at hr
    rw [eq' n] at hr
    unfold GeomCurveSeparation.space
    rw [eq n, hr]
    have h := hN n n hn hn
    simp only [x, Function.comp_def] at h ⊢
    rw [h, Nat.cast_add, add_mul]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp (C.hy u)
  change C.y u j ≠ 0 at hj
  have deg := hG.mul (y_pow_degrees (D := fun _ : Fin 1 => Fin d) j m)
  rw [add_zero, zero_add, ← eq m] at deg
  have zero := GeomCurveSeparation.finite_polynomial_zeros x C.y C.hx C.hy C.distinct
    (B := 1) (by decide) C.irreducible
    (fun n r h => C.closed r n n (by rw [eq n] at h; exact h))
    c full _ deg ⟨u, by
      rw [map_mul, map_pow, MvPolynomial.eval_X]
      exact mul_ne_zero hu (pow_ne_zero _ hj)⟩
  refine zero.subset ?_
  intro z hz
  simp only [Set.mem_setOf_eq, map_mul]
  exact mul_eq_zero_of_left hz _

end Q476.GeomSeparatedInverse
