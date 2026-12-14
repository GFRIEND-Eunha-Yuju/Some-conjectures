import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Field.Basic

/-!
Present polynomial-coefficient group sums by ordinary polynomials in the
index and in a positive and a negative variable for each generator.
-/

namespace Q474.Arithmetic
open MonoidAlgebra
open scoped BigOperators

variable {K Γ ι : Type*} [Field K] [CommGroup Γ]

noncomputable def laurentEval (g : ι → Γ) :
    MvPolynomial (Option (Bool × ι)) K →+* MonoidAlgebra (Polynomial K) Γ :=
  MvPolynomial.eval₂Hom (singleOneRingHom.comp Polynomial.C) fun
    | none => single 1 Polynomial.X
    | some (true, i) => single (g i) 1
    | some (false, i) => single (g i)⁻¹ 1

@[simp] theorem laurentEval_C (g : ι → Γ) (c : K) :
    laurentEval g (MvPolynomial.C c) = single 1 (Polynomial.C c) := by
  unfold laurentEval
  exact MvPolynomial.eval₂Hom_C _ _ c

@[simp] theorem laurentEval_X_none (g : ι → Γ) :
    laurentEval (K := K) g (MvPolynomial.X none) = single 1 Polynomial.X := by
  unfold laurentEval
  rw [MvPolynomial.eval₂Hom_X']

@[simp] theorem laurentEval_X_pos (g : ι → Γ) (i : ι) :
    laurentEval (K := K) g (MvPolynomial.X (some (true, i))) = single (g i) 1 := by
  unfold laurentEval
  rw [MvPolynomial.eval₂Hom_X']

@[simp] theorem laurentEval_X_neg (g : ι → Γ) (i : ι) :
    laurentEval (K := K) g (MvPolynomial.X (some (false, i))) = single (g i)⁻¹ 1 := by
  unfold laurentEval
  rw [MvPolynomial.eval₂Hom_X']

noncomputable def laurentRelation (K : Type*) [Field K] (i : ι) :
    MvPolynomial (Option (Bool × ι)) K :=
  MvPolynomial.X (some (true, i)) * MvPolynomial.X (some (false, i)) - 1

@[simp] theorem laurentEval_relation (g : ι → Γ) (i : ι) :
    laurentEval g (laurentRelation K i) = 0 := by
  rw [laurentRelation, map_sub, map_mul, laurentEval_X_pos, laurentEval_X_neg,
    single_mul_single, mul_inv_cancel, one_mul, map_one, ← MonoidAlgebra.one_def, sub_self]

/-- Polynomial coefficients use only the distinguished variable. -/
theorem laurentEval_coefficient_preimage (g : ι → Γ) (P : Polynomial K) :
    ∃ A, laurentEval g A = single (1 : Γ) P := by
  refine Polynomial.induction_on (motive := fun Q =>
    ∃ A, laurentEval g A = single (1 : Γ) Q) P ?_ ?_ ?_
  · intro c
    exact ⟨MvPolynomial.C c, laurentEval_C g c⟩
  · rintro _ _ ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨A + B, by rw [map_add, hA, hB, single_add]⟩
  · rintro n c ⟨A, hA⟩
    refine ⟨A * MvPolynomial.X none, ?_⟩
    rw [map_mul, hA, laurentEval_X_none, single_mul_single, one_mul, pow_succ, mul_assoc]

/-- Both signs of a generator exponent have polynomial representatives. -/
theorem laurentEval_zpow_preimage (g : ι → Γ) (i : ι) (z : ℤ) :
    ∃ A, laurentEval (K := K) g A = single (g i ^ z) 1 := by
  cases z with
  | ofNat n =>
    refine ⟨MvPolynomial.X (some (true, i)) ^ n, ?_⟩
    rw [map_pow, laurentEval_X_pos, single_pow, one_pow]
    exact congrArg (fun γ => single γ (1 : Polynomial K)) (zpow_natCast (g i) n).symm
  | negSucc n =>
    refine ⟨MvPolynomial.X (some (false, i)) ^ (n + 1), ?_⟩
    rw [map_pow, laurentEval_X_neg, single_pow, one_pow, inv_pow, zpow_negSucc]

theorem laurentEval_surjective [Fintype ι] (g : ι → Γ)
    (hg : ∀ γ, ∃ e : ι → ℤ, ∏ i, g i ^ e i = γ) :
    Function.Surjective (laurentEval (K := K) g) := by
  classical
  intro P
  refine MonoidAlgebra.induction_linear (motive := fun Q =>
    ∃ A, laurentEval (K := K) g A = Q) P ?_ ?_ ?_
  · exact ⟨0, map_zero _⟩
  · rintro _ _ ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨A + B, by rw [map_add, hA, hB]⟩
  · intro γ Q
    obtain ⟨e, he⟩ := hg γ
    obtain ⟨B, hB⟩ := laurentEval_coefficient_preimage g Q
    have hprod (s : Finset ι) :
        ∃ A, laurentEval (K := K) g A = single (∏ i ∈ s, g i ^ e i) 1 := by
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨1, ?_⟩
        rw [map_one, Finset.prod_empty, MonoidAlgebra.one_def]
      | @insert i s hi ih =>
        obtain ⟨A, hA⟩ := ih
        obtain ⟨D, hD⟩ := laurentEval_zpow_preimage (K := K) g i (e i)
        refine ⟨D * A, ?_⟩
        rw [map_mul, hD, hA, single_mul_single, one_mul, Finset.prod_insert hi]
    obtain ⟨A, hA⟩ := hprod Finset.univ
    exact ⟨A * B, by rw [map_mul, hA, he, hB, single_mul_single, mul_one, one_mul]⟩

end Q474.Arithmetic
