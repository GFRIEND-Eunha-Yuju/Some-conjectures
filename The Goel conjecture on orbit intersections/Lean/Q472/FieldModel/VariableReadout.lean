import Q472.Spectrum.Readers

/-!
Sections 3 and 4 of Q472. A supplied row acts on any branch after scalar
extension. A row selecting a specified chain position recovers its weight.
-/

namespace Q472.FieldModel.VariableReadout

open Q472.Spectrum Q472.Spectrum.Branch
open Polynomial

variable {K ι : Type*} [Field K] [Fintype ι]

noncomputable def reader (σ : K →+* ℂ) (row : ι → K) : (ι → ℂ) →ₗ[ℂ] ℂ where
  toFun v := ∑ l, σ (row l) * v l
  map_add' v w := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a v := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem cross_eval [DecidableEq ι] [CharZero K]
    {B : Module.End K (ι → K)} {w : ι → K} {N s t : ℕ}
    (E : Data B w N s t) (σ : K →+* ℂ) (row : ι → K) (j : ↥E.s) (n : ℕ) :
    reader σ row (E.vector σ j n) = σ ((∑ l, C (row l) * E.poly j l).eval (n : K)) := by
  change (∑ l, σ (row l) * σ ((E.poly j l).eval (n : K))) =
    σ ((evalRingHom (n : K)) (∑ l, C (row l) * E.poly j l))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl ?_
  intro l _
  change _ = σ ((C (row l) * E.poly j l).eval (n : K))
  rw [eval_mul, eval_C, map_mul]

theorem weight_of_row (T : Module.End K (ι → K)) (a : K) (v : ι → K)
    (d : ℕ) (row : ι → K) (u : Fin (d + 1))
    (h : ∀ i : Fin (d + 1), (∑ l, row l * ((T - a • 1) ^ i.val) v l) =
      if i.val = u.val then 1 else 0) :
    (∑ l, C (row l) * PolynomialOrbit.poly T a v d l) = PolynomialOrbit.weight a u.val := by
  have hpiece (i : Fin (d + 1)) :
      (∑ l, C (row l) * (PolynomialOrbit.weight a i.val * C (((T - a • 1) ^ i.val) v l))) =
        PolynomialOrbit.weight a i.val * C (if i.val = u.val then (1 : K) else 0) := by
    rw [← h i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [map_mul, mul_left_comm]
  simp only [PolynomialOrbit.poly, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hpiece]
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp
  · intro i _ hi
    have hne : i.val ≠ u.val := fun he => hi (Fin.ext he)
    simp [hne]

theorem weight_one : PolynomialOrbit.weight (1 : K) 1 = Polynomial.X := by
  simp [PolynomialOrbit.weight, descPochhammer_one]

end Q472.FieldModel.VariableReadout
