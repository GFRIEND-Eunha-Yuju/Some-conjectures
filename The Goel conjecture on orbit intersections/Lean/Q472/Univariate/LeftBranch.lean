import Q472.Spectrum.Branch

/-!
# The integer chain on a branch with unique active root 1

On such a branch the shifted integer starting vector is exactly the single
spectral summand after scalar extension. Its last nonzero difference gives
the degree needed for the polynomial readout.
-/

namespace Q472.Univariate.LeftBranch

open Q472.Spectrum

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

theorem difference_apply (A : Matrix (Fin r) (Fin r) ℤ) (M t : ℕ) (v : Fin r → ℤ) :
    ((FieldData.operator (K := K) A ^ M - 1) ^ t) (fun i => (v i : K)) =
      fun i => ((((A ^ M - 1) ^ t).mulVec v i : ℤ) : K) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply, ih, LinearMap.sub_apply,
      FieldData.operator_pow_apply, pow_succ', ← Matrix.mulVec_mulVec,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    funext i
    simp

theorem cast_eq_zero (v : Fin r → ℤ) :
    (fun i => (v i : K)) = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hcoord : (v i : K) = 0 := congrFun h i
    change v i = 0
    exact_mod_cast hcoord
  · rintro rfl
    funext i
    simp

theorem chain (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) {M b k : ℕ}
    (D : Branch.Data (FieldData.operator (K := K) A) (fun l => (y l : K)) M b k)
    (hs : D.s = {1}) :
    ((A ^ M - 1) ^ D.d 1).mulVec ((A ^ (M * k + b)).mulVec y) ≠ 0 ∧
      ((A ^ M - 1) ^ (D.d 1 + 1)).mulVec ((A ^ (M * k + b)).mulVec y) = 0 := by
  have hbase : (fun i => (((A ^ (M * k + b)).mulVec y i : ℤ) : K)) = D.x 1 := by
    rw [← FieldData.operator_pow_apply (K := K) A (M * k + b) y,
      pow_add, pow_mul, Module.End.mul_apply,
      D.sum_eq, hs, Finset.sum_singleton]
  have ht := (D.terminal 1 (by rw [hs]; exact Finset.mem_singleton_self _)).2
  rw [one_smul, ← hbase, difference_apply, difference_apply] at ht
  exact ⟨fun h => ht.1 ((cast_eq_zero (K := K) _).mpr h), (cast_eq_zero (K := K) _).mp ht.2⟩

end Q472.Univariate.LeftBranch
