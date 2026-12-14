import Q476.GeomPairDegrees

/-!
# Q476. Positive degree of the birational projection

If a power of a generating space stops growing, the field of multipliers
of that power contains the entire function field. As the power contains
one, this forces the function field to be finite over the ground field.
-/

namespace Q476.GeomPositiveSlope

open GeomPairSlope GeomProjection GeomFunctionField GeomFinitePowers Algebra
open scoped Pointwise

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Nonzero multipliers act bijectively on a finite-dimensional space. -/
private theorem inverse_preserves (W : Submodule K E) [FiniteDimensional K W]
    (x : E) (hx : ∀ w ∈ W, x * w ∈ W) : ∀ w ∈ W, x⁻¹ * w ∈ W := by
  intro w hw
  by_cases hzero : x = 0
  · simp [hzero]
  let L : W →ₗ[K] W :=
    ((LinearMap.mulLeft K x).comp W.subtype).codRestrict W (fun z => hx z.val z.property)
  have hinj : Function.Injective L := by
    intro y z h
    have heq : x * y.val = x * z.val := congrArg (fun a : W => a.val) h
    exact Subtype.ext (mul_left_cancel₀ hzero heq)
  obtain ⟨z, hz⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨w, hw⟩
  have heq : x * z.val = w := congrArg (fun a : W => a.val) hz
  rw [← heq, ← mul_assoc, inv_mul_cancel₀ hzero, one_mul]
  exact z.property

private def multiplierField (W : Submodule K E) [FiniteDimensional K W] :
    IntermediateField K E where
  carrier := {x | ∀ w ∈ W, x * w ∈ W}
  zero_mem' := by intro w _; rw [zero_mul]; exact W.zero_mem
  one_mem' := by intro w hw; rwa [one_mul]
  add_mem' := by
    intro x y hx hy w hw
    rw [add_mul]
    exact W.add_mem (hx w hw) (hy w hw)
  mul_mem' := by
    intro x y hx hy w hw
    rw [mul_assoc]
    exact hx _ (hy w hw)
  algebraMap_mem' := by
    intro k w hw
    rw [← Algebra.smul_def]
    exact W.smul_mem k hw
  inv_mem' := fun x hx => inverse_preserves W x hx

private theorem unit_in_power (U : Submodule K E) (h1U : (1 : E) ∈ U) (n : ℕ) :
    (1 : E) ∈ U ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact Submodule.one_le.mp le_rfl
  | succ n ih =>
    rw [pow_succ]
    simpa only [one_mul] using Submodule.mul_mem_mul ih h1U

/-- Strict growth holds in every degree. -/
theorem strict_growth (U : Submodule K E) [FiniteDimensional K U]
    (h1U : (1 : E) ∈ U) (gen : functionField U = ⊤) (hE : Algebra.trdeg K E = 1)
    (n : ℕ) :
    Module.finrank K ↥(U ^ n) < Module.finrank K ↥(U ^ (n+1)) := by
  rw [pow_succ]
  letI := finite_pow U n
  letI := finite_mul (U ^ n) U
  have incl : U ^ n ≤ U ^ n * U := by
    intro z hz
    simpa only [mul_one] using Submodule.mul_mem_mul hz h1U
  by_contra! h
  have eq := Submodule.eq_of_le_of_finrank_le incl h
  have le : functionField U ≤ multiplierField (U ^ n) := by
    apply functionField_le_iff.mpr
    intro x hx
    change ∀ w ∈ U ^ n, x * w ∈ U ^ n
    intro w hw
    rw [mul_comm, eq]
    exact Submodule.mul_mem_mul hw hx
  have all : ∀ x : E, x ∈ U ^ n := by
    intro x
    have hx : x ∈ functionField U := by rw [gen]; trivial
    have hm : ∀ w ∈ U ^ n, x * w ∈ U ^ n := le hx
    simpa only [mul_one] using hm 1 (unit_in_power U h1U n)
  letI : FiniteDimensional K E :=
    FiniteDimensional.of_surjective (U ^ n).subtype (fun x => ⟨⟨x, all x⟩, rfl⟩)
  have hz : Algebra.trdeg K E = 0 := trdeg_eq_zero
  exact zero_ne_one (hz.symm.trans hE)

variable {X I : Type*} [Fintype I]

/-- Use the same coordinates in the two factors. Multiplying the two
powers adds their exponents and gives the one-variable affine formula. -/
theorem first_slope (x : X → Fin 1 → I → K)
    (m : MonomialOrder (Sigma (GeomGraphLinear.PadIndex I) ⊕ I))
    (R : Subalgebra K (X → K)) (hx : ∀ i, (fun z => x z 0 i) ∈ R)
    (η : R →ₐ[K] E) (hη : Function.Injective η) (hE : Algebra.trdeg K E = 1)
    (U : Submodule K E)
    (hU : U = Submodule.span K (Set.range fun i : I => η ⟨fun z => x z 0 i, hx i⟩))
    (h1U : (1 : E) ∈ U) (gen : functionField U = ⊤) :
    ∃ d : ℝ, 0 < d ∧ HasSlope (fun n : ℕ => Module.finrank K ↥(U ^ n)) d := by
  letI : FiniteDimensional K U := by
    rw [hU]
    exact Module.Finite.span_of_finite K (Set.finite_range _)
  obtain ⟨a, b, c, N, hN⟩ := GeomPairRank.pair_linear x (fun z => x z 0) m R hx hx η hη hE
  have pair : Affine U U (a : ℝ) (b : ℝ) c := by
    rw [hU]
    exact ⟨N, hN⟩
  obtain ⟨M, hM⟩ := pair
  have formula (n : ℕ) (hn : M + M ≤ n) :
      (Module.finrank K ↥(U ^ n) : ℝ) =
        (a : ℝ) * n + ((b : ℝ) * M + c - (a : ℝ) * M) := by
    have h := hM (n-M) M (by omega) le_rfl
    rw [← pow_add, Nat.sub_add_cancel (by omega : M ≤ n), Nat.cast_sub (by omega : M ≤ n)] at h
    rw [h]
    ring
  refine ⟨(a : ℝ), ?_, HasSlope.of_affine _ (M + M) formula⟩
  have growth : (Module.finrank K ↥(U ^ (M+M)) : ℝ) <
      (Module.finrank K ↥(U ^ (M+M+1)) : ℝ) :=
    Nat.cast_lt.mpr (strict_growth U h1U gen hE (M+M))
  rw [formula (M+M) le_rfl, formula (M+M+1) (by omega), Nat.cast_add (M+M) 1,
    Nat.cast_one, mul_add, mul_one] at growth
  linarith only [growth]

end Q476.GeomPositiveSlope
