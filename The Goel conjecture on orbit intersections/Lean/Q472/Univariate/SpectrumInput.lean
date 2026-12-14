import Q472.Spectrum.Readers
import Q472.Univariate.MatrixDecision

/-!
The mixed decision procedure on a shifted integer orbit.  The same
primary decomposition gives all coordinate expansions and a scalar
projection to a single infinite-order power.
-/

namespace Q472.Univariate.SpectrumInput

open Q472.Spectrum

variable {r d : ℕ}

theorem shift (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) (M b k m : ℕ) :
    ((A ^ M) ^ m).mulVec ((A ^ (M * k + b)).mulVec y) =
      (A ^ (M * (m + k) + b)).mulVec y := by
  rw [Matrix.mulVec_mulVec, ← pow_mul, ← pow_add, Nat.mul_add, Nat.add_assoc]

variable {K : Type*} [Field K] [_root_.NumberField K]

section

variable {A : Matrix (Fin r) (Fin r) ℤ} {y : Fin r → ℤ} {M b k : ℕ}
    (D : Branch.Data (FieldData.operator (K := K) A) (fun l => (y l : K)) M b k)

theorem hex (m : ℕ) (j : Fin r) :
    (Integral.vectorQ (RightOrbit.values (A ^ M) ((A ^ (M * k + b)).mulVec y) m) j : K) =
      ∑ i : ↥D.s, (D.poly i j).eval (m : K) * (D.base i : K) ^ m := by
  have he := D.expansion m j
  rw [FieldData.operator_pow_apply] at he
  calc
    _ = (((A ^ (M * (m + k) + b)).mulVec y j : ℤ) : K) := by
      rw [RightOrbit.values, shift]
      simp [Integral.vectorQ]
    _ = ∑ i : ↥D.s, (D.base i : K) ^ m * (D.poly i j).eval (m : K) := he
    _ = _ := Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

noncomputable def project (i : ↥D.s) (v : Fin r → ℤ) : K :=
  ∑ l, D.row i l * (Integral.vectorQ v l : K)

theorem hroot (i : ↥D.s) (m : ℕ) :
    project D i (RightOrbit.values (A ^ M) ((A ^ (M * k + b)).mulVec y) m) =
      ((D.base i ^ m : Kˣ) : K) := by
  classical
  have hc (j : ↥D.s) :
      (∑ l, D.row i l * ((D.poly j l).eval (m : K) * (D.base j : K) ^ m)) =
        (D.cross D i j).eval (m : K) * (D.base j : K) ^ m := by
    simp only [Branch.Data.cross, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.sum_mul, mul_assoc]
  simp only [project, hex D, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [hc]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · have he : D.cross D i i = 1 := (Classical.choose_spec (D.exists_row i)).1
    rw [he, Polynomial.eval_one, one_mul, Units.val_pow_eq_pow_val]
  · intro j _ hji
    have he : D.cross D i j = 0 := (Classical.choose_spec (D.exists_row i)).2 j hji
    rw [he, Polynomial.eval_zero, zero_mul]

end

variable [DecidableEq K]

/-- The search uses the step matrix and the shifted starting vector.
The conclusion records the original integer orbit index. -/
theorem correctness (c : Fin (d + 1) → Fin r → ℚ)
    (hh : Arithmetic.ProjectiveInput (Q472.Arithmetic.FinitePlaces.standard K))
    (hd : 1 ≤ d) (hli : LinearIndependent ℚ c)
    (A : Matrix (Fin r) (Fin r) ℤ) (y : Fin r → ℤ) {M b k : ℕ}
    (D : Branch.Data (FieldData.operator (K := K) A) (fun l => (y l : K)) M b k)
    (hsep : Branch.Separated D.s) (i : ↥D.s) (hi : i.val ≠ 1)
    (B : ℕ) (hB : Module.finrank ℚ K ≤ B) :
    ∃ (supports : ℕ → Fin r → Finset Kˣ) (E L C : ℕ),
      Concrete.Certificate (A ^ M) ((A ^ (M * k + b)).mulVec y)
        (MatrixDecision.polynomial c) (MatrixDecision.weights c hd hli)
        supports (Period.degreePeriod B) E L C ∧
      ∀ limit ≥ Bound.cutoff E L C,
      (MatrixDecision.run c hd hli (A ^ M) ((A ^ (M * k + b)).mulVec y)
        (Period.degreePeriod B) limit = true ↔
        ∃ m n : ℕ, MatrixDecision.left c n =
          Integral.vectorQ ((A ^ (M * (m + k) + b)).mulVec y)) := by
  obtain ⟨supports, E, L, C, hcert, hsolve⟩ :=
    MatrixDecision.correctness c hh hd hli (A ^ M) ((A ^ (M * k + b)).mulVec y)
      (Finset.univ : Finset ↥D.s) D.base (fun j i => D.poly i j) (hex D)
      (project D i) (D.base i) (D.base_infinite hsep i hi) (hroot D i) B hB
  refine ⟨supports, E, L, C, hcert, ?_⟩
  intro limit hlim
  simpa only [shift A y M b k] using hsolve limit hlim

end Q472.Univariate.SpectrumInput
