import Q476.GeomKernel
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.AdelicGenus
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd
import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantsAreBaseDegEqOne
import Nyll.AlgebraicCurves.Places.Rational.RatFuncFiniteDimensionalLSpaceZero

/-!
# Bounded rational expressions from pole degrees

Given independent products bⱼ yᵗ, compare their span with its multiple
by x^(4N) inside a common space of sections. The quotient by the first
span has dimension strictly smaller than the coefficient space, giving
a nonzero denominator even when x vanishes.
-/

namespace Q476.CurveRRKernel

open AlgebraicCurve

variable (L : Type*) {F : Type*} [Field L] [Field F] [Algebra L F]

section LinearAlgebra

variable {I : Type*} [Fintype I]

private def combine (v : I → F) : (I → L) →ₗ[L] F where
  toFun c := ∑ j, c j • v j
  map_add' c d := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    change (∑ j, (r * c j) • v j) = r • ∑ j, c j • v j
    simp only [Finset.smul_sum, mul_smul]

private theorem ratio_of_rank (v : I → F) (z : F)
    (U V : Submodule L F) [FiniteDimensional L V]
    (ind : LinearIndependent L v) (mem : ∀ j, v j ∈ U) (incl : U ≤ V)
    (product : ∀ w ∈ U, z * w ∈ V)
    (small : Module.finrank L V < 2 * Fintype.card I) :
    ∃ p q : I → L, (∑ j, q j • v j) ≠ 0 ∧
      z * (∑ j, q j • v j) = ∑ j, p j • v j := by
  classical
  have inside (c : I → L) : combine L v c ∈ U :=
    Submodule.sum_mem _ fun j _ => U.smul_mem _ (mem j)
  have injective : Function.Injective (combine L v) := by
    intro c d eq
    have zero : combine L v (c - d) = 0 := by rw [map_sub, eq, sub_self]
    apply sub_eq_zero.mp
    funext j
    exact Fintype.linearIndependent_iff.mp ind (c - d) zero j
  let includeSum : (I → L) →ₗ[L] V :=
    (combine L v).codRestrict V (fun c => incl (inside c))
  let multiply : (I → L) →ₗ[L] V :=
    ((LinearMap.mulLeft L z).comp (combine L v)).codRestrict V
      (fun c => product _ (inside c))
  have inj : Function.Injective includeSum := by
    intro c d eq
    exact injective (congrArg (fun u : V => u.val) eq)
  have dim : Fintype.card Unit * (Module.finrank L V - Module.finrank L (I → L)) <
      Module.finrank L (I → L) := by
    simp only [Fintype.card_unit, one_mul, Module.finrank_pi]
    omega
  obtain ⟨q, hq, p, hp⟩ := GeomKernel.exists_simultaneous_lift includeSum
    (fun _ : Unit => multiply) inj dim
  refine ⟨p (), q, ?_, congrArg (fun u : V => u.val) (hp ()).symm⟩
  intro hz
  apply hq
  apply injective
  rw [map_zero]
  exact hz

end LinearAlgebra

variable [IsCurveOver L F]

private theorem exists_poles (f : F) :
    ∃ P : Divisor L F, ∀ v, P v = max 0 (-v.ord f) := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, by intro v; simp⟩
  obtain ⟨D, ord, _⟩ := HasPrincipalDivisors.exists_divisor (K := L) f hf
  refine ⟨D.mapRange (fun n => max 0 (-n)) (by simp), fun v => ?_⟩
  simp only [Finsupp.mapRange_apply, ord]

/-- The effective pole divisor, with the zero function assigned zero. -/
noncomputable def poles (f : F) : Divisor L F :=
  Classical.choose (exists_poles L f)

theorem poles_apply (f : F) (v : Place L F) :
    poles L f v = max 0 (-v.ord f) :=
  Classical.choose_spec (exists_poles L f) v

theorem poles_nonneg (f : F) : 0 ≤ poles L f := by
  intro v
  rw [poles_apply]
  exact le_max_left _ _

private theorem mem_poles (f : F) : f ∈ LSpace (poles L f) := by
  apply mem_lSpace_iff_ord.mpr
  refine Or.inr fun v => ?_
  rw [poles_apply]
  omega

private theorem pow_mem (f : F) (n : ℕ) : f ^ n ∈ LSpace (n • poles L f) := by
  induction n with
  | zero =>
    rw [pow_zero, zero_nsmul]
    exact one_mem_lSpace_zero
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_lSpace_add ih (mem_poles L f)

private theorem products_mem {D N : ℕ} (y : F) (b : Fin D → F)
    (jt : Fin D × Fin (N+1)) :
    b jt.1 * y ^ jt.2.val ∈ LSpace ((∑ j, poles L (b j)) + N • poles L y) := by
  have basisBound : poles L (b jt.1) ≤ ∑ j, poles L (b j) :=
    Finset.single_le_sum (f := fun j => poles L (b j))
      (fun j _ => poles_nonneg L (b j)) (Finset.mem_univ jt.1)
  have powers : jt.2.val • poles L y ≤ N • poles L y := by
    have le : jt.2.val ≤ N := Nat.le_of_lt_succ jt.2.isLt
    intro v
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (poles_nonneg L y v)
  exact mul_mem_lSpace_add (lSpace_mono basisBound (mem_poles L (b jt.1)))
    (lSpace_mono powers (pow_mem L y jt.2.val))

private theorem section_bound {D N : ℕ} (x y : F) (B : Divisor L F)
    (constants : ConstantsAreBase L F)
    [FiniteDimensional L (LSpace (0 : Divisor L F))]
    (effective : 0 ≤ B) (enough : B.degree.toNat + 2 ≤ N)
    (large : 4 * Divisor.degree (poles L x) < (D : ℤ))
    (degree : Divisor.degree (poles L y) = (D : ℤ)) :
    ell ((4*N) • poles L x + (B + N • poles L y)) < 2 * (D * (N+1)) := by
  have upper := ell_le_degree_add_ellZero
    (add_nonneg (nsmul_nonneg (poles_nonneg L x) (4*N))
      (add_nonneg effective (nsmul_nonneg (poles_nonneg L y) N)))
  rw [ell_zero_eq_one_of_constantsAreBase constants, map_add, map_nsmul, map_add,
    map_nsmul, degree, nsmul_eq_mul, nsmul_eq_mul] at upper
  push_cast at upper
  have margin : B.degree + 2 ≤ (N : ℤ) := by omega
  have gap : 4 * Divisor.degree (poles L x) + 1 ≤ (D : ℤ) := by omega
  have scaled := mul_le_mul_of_nonneg_left gap (Int.natCast_nonneg N)
  have bound : (ell ((4*N) • poles L x + (B + N • poles L y)) : ℤ) <
      2 * ((D : ℤ) * ((N : ℤ) + 1)) := by
    linarith only [upper, margin, scaled, Int.natCast_nonneg D]
  exact_mod_cast bound

variable [IsAlgClosed L] {D : ℕ}

/-- A uniform threshold depending only on the pole divisors of the basis.
The product relation retains the numerator and the nonvanishing denominator. -/
theorem ratio_at (x y : F) (b : Fin D → F) (N : ℕ)
    (enough : (Divisor.degree (∑ j, poles L (b j))).toNat + 2 ≤ N)
    (large : 4 * Divisor.degree (poles L x) < (D : ℤ))
    (degree : Divisor.degree (poles L y) = (D : ℤ))
    (ind : LinearIndependent L
      (fun jt : Fin D × Fin (N+1) => b jt.1 * y ^ jt.2.val)) :
    ∃ p q : Fin D × Fin (N+1) → L,
      (∑ jt, q jt • (b jt.1 * y ^ jt.2.val)) ≠ 0 ∧
      x ^ (4*N) * (∑ jt, q jt • (b jt.1 * y ^ jt.2.val)) =
        ∑ jt, p jt • (b jt.1 * y ^ jt.2.val) := by
  classical
  have nonzero : poles L y ≠ 0 := by
    intro zero
    have nonneg := Divisor.degree_nonneg_of_nonneg (D := poles L x)
      (fun v => poles_nonneg L x v)
    rw [zero, map_zero] at degree
    omega
  obtain ⟨v, _⟩ := Finsupp.support_nonempty_iff.mpr nonzero
  have constants := constantsAreBase_of_deg_eq_one v
    (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  haveI : FiniteDimensional L (LSpace (0 : Divisor L F)) :=
    RationalFunctionField.finiteDimensional_lSpace_zero_of_constantsAreBase L F constants
  let B : Divisor L F := ∑ j, poles L (b j)
  have effective : 0 ≤ B := Finset.sum_nonneg fun j _ => poles_nonneg L (b j)
  haveI : FiniteDimensional L (LSpace ((4*N) • poles L x + (B + N • poles L y))) :=
    finiteDimensional_lSpace _
  refine ratio_of_rank L _ (x ^ (4*N)) (LSpace (B + N • poles L y))
    (LSpace ((4*N) • poles L x + (B + N • poles L y))) ind
    (products_mem L y b) ?_ ?_ ?_
  · exact lSpace_mono (le_add_of_nonneg_left (nsmul_nonneg (poles_nonneg L x) (4*N)))
  · exact fun _ hw => mul_mem_lSpace_add (pow_mem L x (4*N)) hw
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact section_bound L x y B constants effective enough large degree

theorem exists_ratio (x y : F) (b : Fin D → F)
    (large : 4 * Divisor.degree (poles L x) < (D : ℤ))
    (degree : ∀ P : Divisor L F, (∀ v, P v = max 0 (-v.ord y)) → P.degree = D)
    (ind : ∀ N : ℕ, LinearIndependent L
      (fun jt : Fin D × Fin (N+1) => b jt.1 * y ^ jt.2.val)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ p q : Fin D × Fin (N+1) → L,
      (∑ jt, q jt • (b jt.1 * y ^ jt.2.val)) ≠ 0 ∧
      x ^ (4*N) * (∑ jt, q jt • (b jt.1 * y ^ jt.2.val)) =
        ∑ jt, p jt • (b jt.1 * y ^ jt.2.val) :=
  ⟨(Divisor.degree (∑ j, poles L (b j))).toNat + 2, fun N hN =>
    ratio_at L x y b N hN large (degree _ (poles_apply L y)) (ind N)⟩

theorem exists_ratios {d : ℕ} (a : Fin d → F) (y : F) (b : Fin D → F)
    (large : ∀ i, 4 * Divisor.degree (poles L (a i)) < (D : ℤ))
    (degree : ∀ P : Divisor L F, (∀ v, P v = max 0 (-v.ord y)) → P.degree = D)
    (ind : ∀ N : ℕ, LinearIndependent L
      (fun jt : Fin D × Fin (N+1) => b jt.1 * y ^ jt.2.val)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ i, ∃ p q : Fin D × Fin (N+1) → L,
      (∑ jt, q jt • (b jt.1 * y ^ jt.2.val)) ≠ 0 ∧
      a i ^ (4*N) * (∑ jt, q jt • (b jt.1 * y ^ jt.2.val)) =
        ∑ jt, p jt • (b jt.1 * y ^ jt.2.val) :=
  ⟨(Divisor.degree (∑ j, poles L (b j))).toNat + 2, fun N hN i =>
    ratio_at L (a i) y b N hN (large i) (degree _ (poles_apply L y)) (ind N)⟩

end Q476.CurveRRKernel
