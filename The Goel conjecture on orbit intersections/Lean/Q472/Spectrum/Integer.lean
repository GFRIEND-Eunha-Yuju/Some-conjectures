import Q472.Spectrum.Produce

/-!
# Integer input for the finite spectral search

The user of this interface provides a splitting field with encodings,
arithmetic and decidable equality, and an upper bound on its degree.
All returned vectors and exponents are in a finite table. The theorem
identifies its polynomial expansion in the original integer orbit.
-/

namespace Q472.Spectrum.Integer

open Branch

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [NumberField K]
  [DecidableEq K] [Encodable K] [Encodable (ι → K)]

def step (degreeBound : ℕ) : ℕ := (2 * degreeBound).factorial

theorem step_pos (degreeBound : ℕ) : 0 < step degreeBound := Nat.factorial_pos _

def table (A : Matrix ι ι ℤ) (x : ι → ℤ) (degreeBound r : ℕ)
    (hsplit : (FieldData.operator (K := K) A).charpoly.Splits) : Search.Table K ι :=
  Produce.certificate (A.map (Int.castRingHom K)) (fun i => (x i : K))
    (step degreeBound) r hsplit

theorem table_spec (A : Matrix ι ι ℤ) (x : ι → ℤ) (degreeBound r : ℕ)
    (hsplit : (FieldData.operator (K := K) A).charpoly.Splits)
    (hw : Module.finrank ℚ K ≤ degreeBound) :
    ∃ D : Data (FieldData.operator (K := K) A) (fun i => (x i : K))
        (step degreeBound) r (Fintype.card ι),
      D.s = Search.roots (table A x degreeBound r hsplit) ∧
      D.x = Search.vectors (table A x degreeBound r hsplit) ∧
      D.d = Search.indices (table A x degreeBound r hsplit) ∧ Separated D.s ∧
      ∀ (n : ℕ) (l : ι),
        ((((A ^ (step degreeBound * (n + Fintype.card ι) + r)).mulVec x) l : ℤ) : K) =
          ∑ i : ↥D.s, (D.base i : K) ^ n * (D.poly i l).eval (n : K) := by
  have hM : (2 * Module.finrank ℚ K).factorial ∣ step degreeBound :=
    Nat.factorial_dvd_factorial (Nat.mul_le_mul_left 2 hw)
  obtain ⟨D, hs, hx, hd, hsep, _⟩ := Produce.certificate_spec
    (A.map (Int.castRingHom K)) (fun i => (x i : K)) (step degreeBound) r hsplit hM
  refine ⟨D, hs, hx, hd, hsep, ?_⟩
  intro n l
  have h : ((FieldData.operator (K := K) A) ^
        (step degreeBound * (n + Fintype.card ι) + r)) (fun i => (x i : K)) l =
      ∑ i : ↥D.s, (D.base i : K) ^ n * (D.poly i l).eval (n : K) := D.expansion n l
  rw [FieldData.operator_pow_apply] at h
  exact h

/-- Coverage of the original indices outside the initial finite segment. -/
theorem coverage (degreeBound dim m : ℕ) (hm : step degreeBound * dim ≤ m) :
    ∃ r < step degreeBound, ∃ n : ℕ, m = step degreeBound * (n + dim) + r := by
  have hdiv : dim ≤ m / step degreeBound :=
    (Nat.le_div_iff_mul_le (step_pos degreeBound)).mpr (by rwa [Nat.mul_comm])
  refine ⟨m % step degreeBound, Nat.mod_lt m (step_pos degreeBound), m / step degreeBound - dim, ?_⟩
  rw [Nat.sub_add_cancel hdiv, Nat.add_comm]
  exact (Nat.mod_add_div m (step degreeBound)).symm

end Q472.Spectrum.Integer
