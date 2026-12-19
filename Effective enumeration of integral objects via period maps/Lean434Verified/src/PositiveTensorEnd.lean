import PositiveTensorFaithful

namespace Positive
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {M : Type} [AddCommGroup M] [Module ℝ M]

def endConjugation : (M ≃ₗ[ℝ] M) →* (Module.End ℝ M ≃ₗ[ℝ] Module.End ℝ M) where
  toFun A := A.conj
  map_one' := by
    apply LinearEquiv.ext
    intro T
    exact LinearMap.ext fun _ => rfl
  map_mul' A B := by
    apply LinearEquiv.ext
    intro T
    exact LinearMap.ext fun _ => rfl

theorem endConjugation_apply (A : M ≃ₗ[ℝ] M) (T : Module.End ℝ M) (x : M) :
    endConjugation A T x = A (T (A.symm x)) := rfl

theorem endConjugation_one (A : M ≃ₗ[ℝ] M) :
    endConjugation A (1 : Module.End ℝ M) = 1 :=
  LinearMap.ext fun x => A.apply_symm_apply x

variable [Nontrivial M]

theorem endConjugation_fixed_nonzero :
    (1 : Module.End ℝ M) ≠ 0 ∧
    ∀ A : M ≃ₗ[ℝ] M, endConjugation A (1 : Module.End ℝ M) = 1 :=
  ⟨one_ne_zero,endConjugation_one⟩

theorem endConjugation_ker (A : M ≃ₗ[ℝ] M) :
    endConjugation A = 1 ↔ ∃ a : ℝ, a ≠ 0 ∧ ∀ x, A x = a • x := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : M)
    obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one ℝ hx
    have scalar (y : M) : A y = d (A x) • y := by
      have he := congrArg (fun B : Module.End ℝ M ≃ₗ[ℝ] Module.End ℝ M =>
        B (d.smulRight y) (A x)) h
      change A (d (A.symm (A x)) • y) = d (A x) • y at he
      rwa [A.symm_apply_apply, hd, one_smul] at he
    refine ⟨d (A x),?_,scalar⟩
    intro hz
    apply hx
    apply A.injective
    rw [scalar x,hz,zero_smul,map_zero]
  · rintro ⟨a,_,ha⟩
    apply LinearEquiv.ext
    intro T
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := A.surjective y
    change A (T (A.symm (A x))) = T (A x)
    rw [A.symm_apply_apply, ha (T x), ha x, map_smul]

variable [FiniteDimensional ℝ M]

theorem tensorEnd_eq_iff {n : ℕ} (hn : 0 < n) (A B : M ≃ₗ[ℝ] M) :
    tensorAction n (endConjugation A) = tensorAction n (endConjugation B) ↔
      endConjugation A = endConjugation B :=
  ⟨tensorAction_eq_of_fixed hn (one_ne_zero : (1 : Module.End ℝ M) ≠ 0)
    (endConjugation_one A) (endConjugation_one B), congrArg (tensorAction n)⟩

theorem tensorEnd_ker {n : ℕ} (hn : 0 < n) (A : M ≃ₗ[ℝ] M) :
    tensorAction n (endConjugation A) = 1 ↔ ∃ a : ℝ, a ≠ 0 ∧ ∀ x, A x = a • x := by
  rw [← endConjugation_ker]
  simpa only [map_one] using tensorEnd_eq_iff hn A 1

theorem tensorEndMatrix_ker {n : ℕ} (hn : 0 < n) (A : M ≃ₗ[ℝ] M) :
    complexMatrix (TensorPower ℝ n (Module.End ℝ M)) (tensorAction n (endConjugation A)) = 1 ↔
      ∃ a : ℝ, a ≠ 0 ∧ ∀ x, A x = a • x := by
  rw [← tensorEnd_ker hn A]
  constructor
  · intro h
    exact complexMatrix_injective _ (h.trans (map_one _).symm)
  · intro h
    rw [h,map_one]

#print axioms tensorEndMatrix_ker
end
end Positive
