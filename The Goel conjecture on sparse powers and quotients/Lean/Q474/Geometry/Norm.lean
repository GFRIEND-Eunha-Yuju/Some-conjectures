import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Trace.Defs

/-!
Logarithmic differentials descend by the field norm. Differentiating a
multiplication matrix also differentiates its basis. These extra terms
cancel under the trace, so no normality or separability is required.
-/

namespace Q474.Geometry

open Module

variable {K L F : Type*} [Field K] [Field L] [Field F]
  [Algebra K L] [Algebra K F] [Algebra L F]
variable {ν : Type*} [DecidableEq ν]

private theorem deriv_prod (d : Derivation K L L) (f : ν → L) (s : Finset ν) :
    d (∏ k ∈ s, f k) = ∑ j ∈ s, d (f j) * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction_on with
  | empty => simp [d.map_one_eq_zero]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, d.leibniz, smul_eq_mul, smul_eq_mul, ih,
      Finset.mul_sum, Finset.sum_insert hi, Finset.erase_insert hi, add_comm,
      mul_comm (∏ k ∈ s, f k)]
    refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    have herase : (insert i s).erase j = insert i (s.erase j) := by
      ext k
      by_cases hk : k = i
      · simp [hk, hji.symm]
      · simp [hk]
    rw [herase, Finset.prod_insert (by simp [hi]), mul_left_comm]

variable [Fintype ν]

private theorem deriv_det (d : Derivation K L L) (M : Matrix ν ν L) :
    d M.det = ∑ j, (M.updateCol j (fun i => d (M i j))).det := by
  simp only [Matrix.det_apply', map_sum, d.leibniz, smul_eq_mul, d.map_intCast,
    mul_zero, add_zero, deriv_prod, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun σ _ => ?_
  apply congrArg (_ * ·)
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i => M.updateCol j (fun k => d (M k j)) (σ i) i) (Finset.mem_univ j),
    Matrix.updateCol_self]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => ?_)
  exact (Matrix.updateCol_ne (Finset.mem_erase.mp hi).1).symm

private theorem deriv_det_of_mul (d : Derivation K L L) (M N : Matrix ν ν L)
    (h : M * N = M.map d) : d M.det = N.trace * M.det := by
  rw [deriv_det, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcol : (fun i => d (M i j)) = fun i => ∑ k, N k j • M i k := by
    funext i
    change M.map d i j = _
    rw [← h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hcol]
  exact M.det_updateCol_sum j (fun k => N k j)

variable (d : Derivation K L L) (D : Derivation K F F)
  (compat : ∀ a, D (algebraMap L F a) = algebraMap L F (d a))

include compat in
private theorem deriv_coord (b : Basis ν L F) (x : F) (i : ν) :
    b.repr (D x) i =
      d (b.repr x i) + ∑ k, b.repr (D (b k)) i * b.repr x k := by
  have hx : D x = ∑ k, (d (b.repr x k) • b k + b.repr x k • D (b k)) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.smul_def, D.leibniz, compat, smul_eq_mul, smul_eq_mul,
      Algebra.smul_def, Algebra.smul_def, add_comm, mul_comm (b k)]
  change b.coord i (D x) = _
  rw [hx, Finset.sum_add_distrib, map_add, map_sum, map_sum]
  simp only [map_smul, Basis.coord_apply, smul_eq_mul, Basis.repr_self_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => mul_comm _ _)

include compat in
private theorem deriv_leftMulMatrix (b : Basis ν L F) (y : F) :
    (Algebra.leftMulMatrix b y).map d +
      (Matrix.of fun i j => b.repr (D (b j)) i) * Algebra.leftMulMatrix b y =
    Algebra.leftMulMatrix b (D y) +
      Algebra.leftMulMatrix b y * (Matrix.of fun i j => b.repr (D (b j)) i) := by
  ext i j
  have h := deriv_coord d D compat b (y * b j) i
  rw [D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (b j), map_add,
    Finsupp.add_apply, add_comm] at h
  have hmul := congrFun (Algebra.leftMulMatrix_mulVec_repr b y (D (b j))) i
  change (∑ k, Algebra.leftMulMatrix b y i k * b.repr (D (b j)) k) =
    b.repr (y * D (b j)) i at hmul
  simp only [Algebra.leftMulMatrix_eq_repr_mul] at hmul
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
    Algebra.leftMulMatrix_eq_repr_mul]
  rw [← h]
  exact congrArg (_ + ·) hmul.symm

variable [FiniteDimensional L F]

include compat in
/-- The logarithmic derivative of a norm is the trace of a logarithmic derivative. -/
theorem logDeriv_norm (y : F) (hy : y ≠ 0) :
    d (Algebra.norm L y) / Algebra.norm L y = Algebra.trace L F (D y / y) := by
  let b := Module.finBasis L F
  let M := Algebra.leftMulMatrix b y
  let N := Algebra.leftMulMatrix b y⁻¹
  let B := Matrix.of fun i j => b.repr (D (b j)) i
  have hMN : M * N = 1 := by
    dsimp only [M, N]
    rw [← map_mul, mul_inv_cancel₀ hy, map_one]
  have hNM : N * M = 1 := by
    dsimp only [M, N]
    rw [← map_mul, inv_mul_cancel₀ hy, map_one]
  have h : M.map d + B * M = Algebra.leftMulMatrix b (D y) + M * B :=
    deriv_leftMulMatrix d D compat b y
  have ht := congrArg (fun A => Matrix.trace (N * A)) h
  rw [mul_add, mul_add, Matrix.trace_add, Matrix.trace_add,
    ← Matrix.mul_assoc N B M, Matrix.trace_mul_cycle N B M, hMN, one_mul,
    ← Matrix.mul_assoc N M B, hNM, one_mul] at ht
  have hn : Algebra.norm L y ≠ 0 := Algebra.norm_ne_zero_iff.mpr hy
  rw [div_eq_iff hn, Algebra.norm_eq_matrix_det b, Algebra.trace_eq_matrix_trace b,
    div_eq_mul_inv, mul_comm (D y), map_mul]
  rw [deriv_det_of_mul d M (N * M.map d) (by rw [← Matrix.mul_assoc, hMN, one_mul])]
  exact congrArg (· * M.det) (add_right_cancel ht)

include compat in
/-- A family of linear logarithmic relations with coefficients in the base
field also holds for the coordinate norms, with the same coefficients. -/
theorem logDeriv_norm_relation {ι κ : Type*} [Fintype κ]
    (x : ι → F) (hx : ∀ i, x i ≠ 0) (j : κ → ι) (a : κ → ι → L)
    (h : ∀ i, D (x i) / x i =
      ∑ l, algebraMap L F (a l i) * (D (x (j l)) / x (j l))) (i : ι) :
    d (Algebra.norm L (x i)) / Algebra.norm L (x i) =
      ∑ l, a l i * (d (Algebra.norm L (x (j l))) / Algebra.norm L (x (j l))) := by
  rw [logDeriv_norm d D compat _ (hx i), h i, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [logDeriv_norm d D compat _ (hx (j l)), ← Algebra.smul_def, map_smul, smul_eq_mul]

end Q474.Geometry
