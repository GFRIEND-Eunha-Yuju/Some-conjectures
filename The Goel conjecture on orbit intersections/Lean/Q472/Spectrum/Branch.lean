import Q472.Spectrum.Field
import Q472.Spectrum.Polynomial
import Q472.Spectrum.Power
import Q472.Spectrum.Shift
import Q472.Spectrum.Torsion
import Q472.Spectrum.Verify

/-!
# Number-field spectrum of an integer orbit

The common field is the splitting field over ℚ of the product of the
two characteristic polynomials. A positive step works for every residue
class, including those whose active root set is empty. Each witness is
tested by finite field operations and equality once a decidable field
presentation and the step have been supplied.
-/

namespace Q472.Spectrum.Branch

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K] [CharZero K]

/-- Witness for the residue r after k steps of length M. -/
structure Data (A : Module.End K (ι → K)) (z : ι → K) (M r k : ℕ) where
  s : Finset K
  x : K → ι → K
  d : K → ℕ
  sum_eq : ((A ^ M) ^ k) ((A ^ r) z) = ∑ a ∈ s, x a
  terminal : ∀ a ∈ s, a ≠ 0 ∧
    ((A ^ M - a • 1) ^ d a) (x a) ≠ 0 ∧
    ((A ^ M - a • 1) ^ (d a + 1)) (x a) = 0

/-- Equality of positive powers is injective on the active roots and 1.
This excludes both unwanted finite-order roots and torsion ratios. -/
def Separated (s : Finset K) : Prop :=
  ∀ a b : K, (a ∈ s ∨ a = 1) → (b ∈ s ∨ b = 1) →
    ∀ n : ℕ, 0 < n → a ^ n = b ^ n → a = b

theorem exists_data (A : Module.End K (ι → K)) (z : ι → K)
    (hsplit : A.charpoly.Splits) (M r : ℕ) :
    ∃ k : ℕ, Nonempty (Data A z M r k) := by
  obtain ⟨k, s, x, d, hsum, ht⟩ :=
    Shift.exists_data (A ^ M) ((A ^ r) z) (Power.splits_pow A hsplit M)
  exact ⟨k, ⟨⟨s, x, d, hsum, ht⟩⟩⟩

namespace Data

variable {A : Module.End K (ι → K)} {z : ι → K} {M r k : ℕ}
    (D : Data A z M r k)

def base (i : ↥D.s) : Kˣ :=
  Units.mk0 i.val (D.terminal i.val i.property).1

noncomputable def poly (i : ↥D.s) : ι → Polynomial K :=
  PolynomialOrbit.poly (A ^ M) i.val (D.x i.val) (D.d i.val)

theorem expansion (n : ℕ) (l : ι) :
    (A ^ (M * (n + k) + r)) z l =
      ∑ i : ↥D.s, (D.base i : K) ^ n * (D.poly i l).eval (n : K) := by
  rw [pow_add A _ r, pow_mul A M, pow_add (A ^ M) n k,
    Module.End.mul_apply, Module.End.mul_apply, D.sum_eq, map_sum, Finset.sum_apply]
  rw [← Finset.sum_attach D.s (fun a => ((A ^ M) ^ n) (D.x a) l)]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact PolynomialOrbit.expansion (A ^ M) i.val (D.terminal i.val i.property).1
    (D.x i.val) (D.d i.val) (D.terminal i.val i.property).2.2 n l

theorem separated (hsplit : A.charpoly.Splits)
    (hM : ∀ a b : K, ∀ n : ℕ, 0 < n → (a ^ M) ^ n = (b ^ M) ^ n → a ^ M = b ^ M) :
    Separated D.s := by
  have preimage (a : K) (ha : a ∈ D.s ∨ a = 1) : ∃ u : K, u ^ M = a := by
    rcases ha with ha | rfl
    · exact Power.root_pow A hsplit M (Split.hasEigenvalue_of_terminal (A ^ M) a
        (D.x a) (D.d a) (D.terminal a ha).2.1 (D.terminal a ha).2.2)
    · exact ⟨1, one_pow _⟩
  intro a b ha hb n hn he
  obtain ⟨u, rfl⟩ := preimage a ha
  obtain ⟨v, rfl⟩ := preimage b hb
  exact hM u v n hn he

end Data


/-- A single step works on every residue class. Both indices use the
same shift in the new parameter, namely the size of the matrix. -/
theorem data_at_card (A : Module.End K (ι → K)) (z : ι → K)
    (hsplit : A.charpoly.Splits) (M r : ℕ) :
    Nonempty (Data A z M r (Fintype.card ι)) := by
  obtain ⟨s, x, d, hsum, ht⟩ :=
    Shift.finrank_data (A ^ M) ((A ^ r) z) (Power.splits_pow A hsplit M)
  rw [Module.finrank_pi] at hsum
  exact ⟨⟨s, x, d, hsum, ht⟩⟩

/-- A branch for an integer input, with coefficients in the chosen
splitting field and all indices still expressed in the original orbit. -/
def Expanded (K : Type*) [Field K] [CharZero K]
    (A : Matrix ι ι ℤ) (z : ι → ℤ) (M : ℕ) : Prop :=
  ∀ r : ℕ, ∃ D : Data (FieldData.operator (K := K) A) (fun l => (z l : K))
      M r (Fintype.card ι), Separated D.s ∧
    ∀ (n : ℕ) (l : ι),
      ((((A ^ (M * (n + Fintype.card ι) + r)).mulVec z) l : ℤ) : K) =
        ∑ i : ↥D.s, (D.base i : K) ^ n * (D.poly i l).eval (n : K)

theorem expanded_of_split (A : Matrix ι ι ℤ) (z : ι → ℤ)
    (hsplit : (FieldData.operator (K := K) A).charpoly.Splits)
    (M : ℕ)
    (hM : ∀ a b : K, ∀ n : ℕ, 0 < n → (a ^ M) ^ n = (b ^ M) ^ n → a ^ M = b ^ M) :
    Expanded K A z M := by
  intro r
  obtain ⟨D⟩ := data_at_card (FieldData.operator (K := K) A) (fun l => (z l : K)) hsplit M r
  refine ⟨D, D.separated hsplit hM, ?_⟩
  intro n l
  have h := D.expansion n l
  rw [FieldData.operator_pow_apply] at h
  exact h

theorem simultaneous (A B : Matrix ι ι ℤ) (z w : ι → ℤ) :
    ∃ M : ℕ, 0 < M ∧ Expanded (FieldData.commonField A B) A z M ∧
      Expanded (FieldData.commonField A B) B w M := by
  letI : NumberField (FieldData.commonField A B) := FieldData.commonField_numberField A B
  obtain ⟨hA, hB⟩ := FieldData.operator_splits A B
  obtain ⟨M, hM, hpow⟩ := Torsion.exists_power (FieldData.commonField A B)
  exact ⟨M, hM, expanded_of_split A z hA M hpow, expanded_of_split B w hB M hpow⟩

/-- The input matrix and vector here are already over the coefficient
field. This test uses no choice of bases, splitting, or root finding. -/
def check [DecidableEq K] (A : Matrix ι ι K) (z : ι → K)
    (M r k : ℕ) (s : Finset K) (x : K → ι → K) (d : K → ℕ) : Bool :=
  Verify.check (A ^ M) ((A ^ (M * k + r)).mulVec z) s x d

theorem check_iff [DecidableEq K] (A : Matrix ι ι K) (z : ι → K)
    (M r k : ℕ) (s : Finset K) (x : K → ι → K) (d : K → ℕ) :
    check A z M r k s x d = true ↔
      ∃ D : Data A.toLin' z M r k, D.s = s ∧ D.x = x ∧ D.d = d := by
  have heval : (A ^ (M * k + r)).mulVec z =
      ((A.toLin' ^ M) ^ k) ((A.toLin' ^ r) z) := by
    change (A ^ (M * k + r)).toLin' z = _
    rw [Matrix.toLin'_pow, pow_add, pow_mul, Module.End.mul_apply]
  rw [check, Verify.check_iff, heval, Matrix.toLin'_pow]
  constructor
  · rintro ⟨hs, ht⟩
    exact ⟨⟨s, x, d, hs, ht⟩, rfl, rfl, rfl⟩
  · rintro ⟨D, rfl, rfl, rfl⟩
    exact ⟨D.sum_eq, D.terminal⟩

theorem exists_checked [DecidableEq K] (A : Matrix ι ι K) (z : ι → K)
    (hsplit : A.toLin'.charpoly.Splits) (M r : ℕ) :
    ∃ (s : Finset K) (x : K → ι → K) (d : K → ℕ),
      check A z M r (Fintype.card ι) s x d = true := by
  obtain ⟨D⟩ := data_at_card A.toLin' z hsplit M r
  exact ⟨D.s, D.x, D.d, (check_iff A z M r _ _ _ _).mpr ⟨D, rfl, rfl, rfl⟩⟩

end Q472.Spectrum.Branch
