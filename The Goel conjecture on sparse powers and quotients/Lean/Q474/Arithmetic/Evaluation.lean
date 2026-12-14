import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.Basic

/-! Evaluation of simple and polynomial-exponential sums by the same algebra map. -/
namespace Q474.Arithmetic
open scoped BigOperators

variable {K R Γ : Type*} [Field K] [CommRing R] [CommGroup Γ]

/-- At index m the exponent γ contributes χ(γ)^m. -/
def powerCharacter (χ : Γ →* K) (m : ℕ) : Γ →* K where
  toFun γ := χ γ ^ m
  map_one' := by simp
  map_mul' := by intro a b; rw [map_mul, mul_pow]

noncomputable def orbitEval (ev : R →+* K) (χ : Γ →* K) (m : ℕ) :
    MonoidAlgebra R Γ →+* K :=
  MonoidAlgebra.liftNCRingHom ev (powerCharacter χ m) (fun _ _ => mul_comm _ _)

@[simp] theorem orbitEval_single (ev : R →+* K) (χ : Γ →* K) (m : ℕ) (γ : Γ) (c : R) :
    orbitEval ev χ m (MonoidAlgebra.single γ c) = ev c * χ γ ^ m := by
  exact MonoidAlgebra.liftNCRingHom_single ev (powerCharacter χ m)
    (fun x y => mul_comm _ _) γ c

theorem orbitEval_expansion (ev : R →+* K) (χ : Γ →* K) (m : ℕ)
    (P : MonoidAlgebra R Γ) :
    orbitEval ev χ m P = ∑ γ ∈ P.coeff.support, ev (P.coeff γ) * χ γ ^ m := by
  calc
    orbitEval ev χ m P =
        orbitEval ev χ m (P.coeff.sum MonoidAlgebra.single) :=
      congrArg (orbitEval ev χ m) (MonoidAlgebra.sum_coeff_single P).symm
    _ = _ := by simp only [Finsupp.sum, map_sum, orbitEval_single]

/-- A simple sum with nonzero characteristic roots. -/
def SimpleRepresentation (a : ℕ → K) : Prop :=
  ∃ P : MonoidAlgebra K Kˣ, ∀ m,
    a m = orbitEval (RingHom.id K) (Units.coeHom K) m P

theorem simple_expansion {a : ℕ → K} (h : SimpleRepresentation a) :
    ∃ (s : Finset Kˣ) (c : Kˣ → K), ∀ m, a m = ∑ b ∈ s, c b * (b : K) ^ m := by
  obtain ⟨P, hp⟩ := h
  refine ⟨P.coeff.support, fun b => P.coeff b, fun m => ?_⟩
  rw [hp, orbitEval_expansion]
  rfl

theorem simple_of_expansion {ι : Type*} (s : Finset ι) (c : ι → K) (b : ι → Kˣ) :
    SimpleRepresentation (fun m => ∑ i ∈ s, c i * (b i : K) ^ m) := by
  refine ⟨∑ i ∈ s, MonoidAlgebra.single (b i) (c i), fun m => ?_⟩
  simp only [map_sum, orbitEval_single]
  rfl

/-- The product expression occurring in a progression root stays in the
finite group algebra, including when the family of factors is empty. -/
theorem simple_root_product {ι : Type*} [Fintype ι] (b : K) (u : Kˣ)
    (f : ι → ℕ → K) (e : ι → ℕ) (hf : ∀ i, SimpleRepresentation (f i)) :
    SimpleRepresentation (fun m => b * (u : K) ^ m * ∏ i, f i m ^ e i) := by
  classical
  let P : ι → MonoidAlgebra K Kˣ := fun i => Classical.choose (hf i)
  have he (i : ι) (m : ℕ) :
      f i m = orbitEval (RingHom.id K) (Units.coeHom K) m (P i) :=
    Classical.choose_spec (hf i) m
  refine ⟨MonoidAlgebra.single u b * ∏ i, P i ^ e i, fun m => ?_⟩
  simp only [map_mul, map_prod, map_pow, orbitEval_single, he]
  rfl

/-- Evaluation of the polynomial variable at the same index as the roots. -/
noncomputable def recurrenceEval (χ : Γ →* K) (m : ℕ) :
    MonoidAlgebra (Polynomial K) Γ →+* K :=
  orbitEval (Polynomial.evalRingHom (m : K)) χ m

theorem recurrence_expansion (χ : Γ →* K) (m : ℕ)
    (P : MonoidAlgebra (Polynomial K) Γ) :
    recurrenceEval χ m P =
      ∑ γ ∈ P.coeff.support, (P.coeff γ).eval (m : K) * χ γ ^ m :=
  orbitEval_expansion _ _ _ _

theorem recurrence_multiplier (χ : Γ →* K) (m : ℕ) (C : Polynomial K)
    (F G H : MonoidAlgebra (Polynomial K) Γ)
    (h : MonoidAlgebra.single (1 : Γ) C * F = G * H) :
    C.eval (m : K) * recurrenceEval χ m F = recurrenceEval χ m G * recurrenceEval χ m H := by
  have h' := congrArg (recurrenceEval χ m) h
  rw [map_mul, map_mul] at h'
  have hc : recurrenceEval χ m (MonoidAlgebra.single (1 : Γ) C) = C.eval (m : K) := by
    unfold recurrenceEval
    rw [orbitEval_single, map_one, one_pow, mul_one]
    rfl
  rw [hc] at h'
  exact h'

end Q474.Arithmetic
