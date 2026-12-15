import JacSpecialize

namespace Bridge434.Jac

open MvPolynomial

variable {k : Type*} [Field k] [Algebra ℚ k]

noncomputable def joinFirst (n : ℕ) :
    MvPolynomial (Fin n) (Polynomial ℚ) →+* MvPolynomial (Fin (n+1)) ℚ :=
  eval₂Hom (Polynomial.aeval (X 0 : MvPolynomial (Fin (n+1)) ℚ)).toRingHom
    (fun j => X j.succ)

theorem joinFirst_surjective (n : ℕ) : Function.Surjective (joinFirst n) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C (Polynomial.C a), ?_⟩
    simp [joinFirst, algebraMap_eq]
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a + b, map_add _ _ _⟩
  | mul_X p i hp =>
    obtain ⟨a, rfl⟩ := hp
    cases i using Fin.cases with
    | zero => exact ⟨a * C Polynomial.X, by rw [map_mul]; simp [joinFirst]⟩
    | succ j => exact ⟨a * X j, by rw [map_mul]; simp [joinFirst]⟩

theorem specAt_joinFirst (α : k) (n : ℕ) (q : MvPolynomial (Fin n) (Polynomial ℚ)) :
    specAt α n (joinFirst n q) = MvPolynomial.map (Polynomial.aeval α).toRingHom q := by
  let u : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin (n+1)) ℚ := Polynomial.aeval (X 0)
  let c := IsScalarTower.toAlgHom ℚ k (MvPolynomial (Fin n) k)
  have hu : (specAt α n).comp u = c.comp (Polynomial.aeval α) := by
    apply Polynomial.algHom_ext
    change specAt α n (Polynomial.aeval (X 0 : MvPolynomial (Fin (n+1)) ℚ)
      (Polynomial.X : Polynomial ℚ)) = C (Polynomial.aeval α (Polynomial.X : Polynomial ℚ))
    rw [Polynomial.aeval_X, Polynomial.aeval_X, specAt_zero_var]
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [joinFirst, eval₂Hom_C, map_C]
    exact DFunLike.congr_fun hu a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hx : joinFirst n (X i) = X i.succ := by simp [joinFirst]
    simp only [map_mul, hp, hx, specAt_succ_var, map_X]

theorem specAt_ker_le (α : k) (n : ℕ) :
    RingHom.ker (specAt α n) ≤
      Ideal.span {Polynomial.aeval (X 0 : MvPolynomial (Fin (n+1)) ℚ) (minpoly ℚ α)} := by
  intro p hp
  obtain ⟨q, rfl⟩ := joinFirst_surjective n p
  rw [RingHom.mem_ker, specAt_joinFirst] at hp
  have hd : C (minpoly ℚ α) ∣ q :=
    (MvPolynomial.C_dvd_iff_map_hom_eq_zero (Polynomial.aeval α).toRingHom
      (minpoly ℚ α) (fun _ => minpoly.dvd_iff.symm) q).mpr hp
  rw [Ideal.mem_span_singleton]
  have hm := map_dvd (joinFirst n) hd
  rw [joinFirst, eval₂Hom_C] at hm
  exact hm

end Bridge434.Jac
