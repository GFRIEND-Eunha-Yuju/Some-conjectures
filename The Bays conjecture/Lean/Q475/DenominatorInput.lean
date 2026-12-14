import Q475.DenominatorBase

noncomputable section
namespace Q475

/-!
Günaydın, Rational solutions of polynomial-exponential equations, Theorem 1.1.
The integer lattice is flattened into a rectangular array. Each coefficient
is a polynomial composed with a fixed rational-linear map into complex space.
The projection to any fixed complement gives the representative b below.
-/
def Gunaydin : Prop :=
  ∀ {I : Type} {n r k : ℕ} (S : Finset I), S.Nonempty →
    ∀ (p : I → MvPolynomial (Fin k) ℂ)
      (d : (Fin n → Fin r → ℚ) →ₗ[ℚ] (Fin k → ℂ))
      (l : I → (Fin n → Fin r → ℚ) →ₗ[ℚ] ℂ),
    ∃ N : ℕ, 0 < N ∧ ∀ Q : Fin n → Fin r → ℚ,
      (∑ u ∈ S, MvPolynomial.eval (d Q) (p u) * Complex.exp (l u Q)) = 0 →
      (∀ R : Finset I, R ⊂ S → R.Nonempty →
        (∑ u ∈ R, MvPolynomial.eval (d Q) (p u) * Complex.exp (l u Q)) ≠ 0) →
      ∃ b : Fin n → Fin r → ℚ, (∀ i j, ∃ a : ℤ, (N : ℚ) * b i j = a) ∧
        ∀ u ∈ S, ∀ w ∈ S, l u (Q - b) = l w (Q - b)

variable {n r : ℕ}

def rationalPointLinear (β : Fin r → ℂ) :
    (Fin n → Fin r → ℚ) →ₗ[ℚ] (Fin n → ℂ) where
  toFun := rationalPoint β
  map_add' Q R := by
    funext i
    simp only [rationalPoint, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' a Q := by
    funext i
    simp only [rationalPoint, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_assoc]

def exponentLinear (β : Fin r → ℂ) (u : Fin n → ℤ) :
    (Fin n → Fin r → ℚ) →ₗ[ℚ] ℂ where
  toFun Q := ∑ i, (u i : ℂ) * rationalPointLinear β Q i
  map_add' Q R := by
    simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a Q := by
    simp only [map_smul, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, mul_smul_comm]

theorem exponentLinear_formula (β : Fin r → ℂ) (u : Fin n → ℤ)
    (Q : Fin n → Fin r → ℚ) :
    exponentLinear β u Q = ∑ j, (∑ i, (u i : ℚ) * Q i j) • β j := by
  change (∑ i, (u i : ℂ) * ∑ j, Q i j • β j) = _
  simp only [Rat.smul_def, Finset.mul_sum, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast,
    Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem exponentLinear_graph (β : Fin r → ℂ) (u : Fin n → ℤ)
    (Q : Fin n → Fin r → ℚ) :
    Complex.exp (exponentLinear β u Q) =
      character u (graph (rationalPoint β Q)).2 := by
  change Complex.exp (∑ i, (u i : ℂ) * rationalPoint β Q i) =
    ∏ i, Complex.exp (rationalPoint β Q i) ^ u i
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ => Complex.exp_int_mul _ _

theorem exponentLinear_difference (β : Fin r → ℂ) (hli : LinearIndependent ℚ β)
    (u w : Fin n → ℤ) (Q b : Fin n → Fin r → ℚ)
    (h : exponentLinear β u (Q - b) = exponentLinear β w (Q - b)) (j : Fin r) :
    (∑ i, ((u i - w i : ℤ) : ℚ) * Q i j) =
      ∑ i, ((u i - w i : ℤ) : ℚ) * b i j := by
  rw [exponentLinear_formula, exponentLinear_formula] at h
  let c := fun t => ∑ i, ((u i - w i : ℤ) : ℚ) * (Q i t - b i t)
  have hc : ∑ t, c t • β t = 0 := by
    simp only [c, Int.cast_sub, sub_mul, Finset.sum_sub_distrib, sub_smul]
    exact sub_eq_zero.mpr h
  have hz := Fintype.linearIndependent_iff.mp hli c hc j
  simpa only [c, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hz

end Q475
