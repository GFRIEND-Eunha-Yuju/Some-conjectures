import Mathlib

/-!
# Q476, §4. Clearing denominators on a finite projection

On a chart of the line, A is the finite free coordinate algebra and a is a
chosen denominator in a trivialization. The norm is on the base. Its value
at a fiber where a is a unit is nonzero, including for nonreduced fibers.
-/

open Polynomial
open scoped TensorProduct

namespace Q476.GeomCurveProjection

section Clearing

variable (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]
    [Module.Free R A] [Module.Finite R A]

/-- Remove the constant coefficient of the characteristic polynomial of
multiplication by a. Evaluating the remaining multiple of X gives the cofactor. -/
theorem norm_cofactor (a : A) :
    ∃ v : A, a * v = algebraMap R A (Algebra.norm R a) := by
  let P := (Algebra.lmul R A a).charpoly
  have annihilates : aeval a P = 0 := Algebra.aeval_self_charpoly_lmul a
  have constant : algebraMap R A (P.coeff 0) = -(a * aeval a P.divX) := by
    have h : a * aeval a P.divX + algebraMap R A (P.coeff 0) = 0 := by
      calc
        _ = aeval a (X * P.divX + C (P.coeff 0)) := by
          rw [map_add, map_mul, aeval_X, aeval_C]
        _ = 0 := by rw [X_mul_divX_add, annihilates]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  refine ⟨-(algebraMap R A ((-1 : R) ^ Module.finrank R A) * aeval a P.divX), ?_⟩
  rw [Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, map_mul, constant]
  ring

/-- One cofactor works for all numerators and all powers simultaneously.
This form makes sense without dividing in the coordinate algebra. -/
theorem common_denominator (a : A) :
    ∃ v : A, ∀ (y : A) (q : ℕ),
      a ^ q * (v * y) ^ q = algebraMap R A ((Algebra.norm R a) ^ q) * y ^ q := by
  obtain ⟨v, hv⟩ := norm_cofactor R a
  refine ⟨v, fun y q => ?_⟩
  rw [← mul_pow, ← mul_assoc, hv, mul_pow, map_pow]

/-- In a field of rational functions this identifies a regular representative
for the norm times each coordinate ratio, raised to any nonnegative power. -/
theorem regular_ratios {F : Type*} [Field F] (ι : A →+* F)
    (a : A) (ha : ι a ≠ 0) :
    ∃ v : A, ∀ (y : A) (q : ℕ),
      ι ((v * y) ^ q) =
        ι (algebraMap R A (Algebra.norm R a)) ^ q * (ι y / ι a) ^ q := by
  obtain ⟨v, hv⟩ := norm_cofactor R a
  refine ⟨v, fun y q => ?_⟩
  rw [map_pow, ← mul_pow, ← hv, map_mul, map_mul, ← mul_div_assoc]
  congr 1
  exact (eq_div_iff ha).2 (by ring)

end Clearing

/-- Over an infinite field a single linear combination can avoid all closed
points of a finite fiber. The residue fields need not equal the base field. -/
theorem exists_fiber_unit {k B V : Type*} [Field k] [Infinite k]
    [CommRing B] [Algebra k B] [Module.Finite k B] [AddCommGroup V] [Module k V]
    (forms : V →ₗ[k] B)
    (basepointFree : ∀ m : MaximalSpectrum B, ∃ v, forms v ∉ m.asIdeal) :
    ∃ v, IsUnit (forms v) := by
  letI : IsArtinianRing B := IsArtinianRing.of_finite k B
  let vanishing (m : MaximalSpectrum B) : Submodule k V :=
    (m.asIdeal.restrictScalars k).comap forms
  have proper : ∀ m, vanishing m ≠ ⊤ := by
    intro m h
    obtain ⟨v, hv⟩ := basepointFree m
    apply hv
    change v ∈ vanishing m
    rw [h]
    exact Submodule.mem_top
  obtain ⟨v, avoids⟩ := Submodule.exists_forall_notMem_of_forall_ne_top vanishing proper
  refine ⟨v, ?_⟩
  by_contra notUnit
  have properIdeal : Ideal.span ({forms v} : Set B) ≠ ⊤ :=
    fun h => notUnit (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨m, maximal, contains⟩ := Ideal.exists_le_maximal _ properIdeal
  exact avoids ⟨m, maximal⟩ (contains (Ideal.subset_span (Set.mem_singleton _)))

section Fibers

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Module.Free R A] [Module.Finite R A]

/-- Multiplication commutes with base change on pure tensors. -/
theorem lmul_base_change (k : Type*) [CommRing k] [Algebra R k] (a : A) :
    (Algebra.lmul R A a).baseChange k =
      Algebra.lmul k (k ⊗[R] A) ((1 : k) ⊗ₜ[R] a) := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro x y
  rw [LinearMap.baseChange_tmul]
  change x ⊗ₜ[R] (a * y) = ((1 : k) ⊗ₜ[R] a) * (x ⊗ₜ[R] y)
  rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The determinant on the special fiber evaluates the norm on the base. -/
theorem norm_base_change (k : Type*) [CommRing k] [Algebra R k] (a : A) :
    algebraMap R k (Algebra.norm R a) =
      Algebra.norm k ((1 : k) ⊗ₜ[R] a) := by
  rw [Algebra.norm_apply, Algebra.norm_apply, ← LinearMap.det_baseChange,
    lmul_base_change]

/-- The denominator is required to be a unit on the whole special fiber. -/
theorem norm_nonzero_on_fiber (k : Type*) [Field k] [Algebra R k] (a : A)
    (unit : IsUnit ((1 : k) ⊗ₜ[R] a)) :
    algebraMap R k (Algebra.norm R a) ≠ 0 := by
  rw [norm_base_change]
  exact (unit.map (Algebra.norm k)).ne_zero

/-- Local output for a basepoint-free family of denominators. A linear
specialization describes the family on the fiber, and its lift gives a
single regular formula for all powers of all coordinate ratios. -/
theorem exists_local_denominator (k : Type*) [Field k] [Infinite k] [Algebra R k]
    {V : Type*} [AddCommGroup V] [Module k V]
    (forms : V → A) (fiberForms : V →ₗ[k] (k ⊗[R] A))
    (specialize : ∀ v, fiberForms v = (1 : k) ⊗ₜ[R] forms v)
    (basepointFree : ∀ m : MaximalSpectrum (k ⊗[R] A), ∃ v, fiberForms v ∉ m.asIdeal) :
    ∃ c : V, algebraMap R k (Algebra.norm R (forms c)) ≠ 0 ∧
      ∃ v : A, ∀ (y : A) (q : ℕ),
        (forms c) ^ q * (v * y) ^ q =
          algebraMap R A ((Algebra.norm R (forms c)) ^ q) * y ^ q := by
  obtain ⟨c, hc⟩ := exists_fiber_unit fiberForms basepointFree
  rw [specialize] at hc
  exact ⟨c, norm_nonzero_on_fiber k (forms c) hc, common_denominator R (forms c)⟩

end Fibers

end Q476.GeomCurveProjection
