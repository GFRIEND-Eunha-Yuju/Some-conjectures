import Q472.Arithmetic.Enumerate

/-!
# Searching for an integer polynomial annihilating a rational matrix

Horner evaluation and the search use rational matrix arithmetic. Clearing
the denominators of the characteristic polynomial supplies a termination
witness in the proof only. The evaluation argument works in the full
matrix ring, without commutativity of matrix multiplication.
-/

namespace Q472.Arithmetic.MatrixSearch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def horner (M : Matrix ι ι ℚ) : List ℤ → Matrix ι ι ℚ
  | [] => 0
  | a :: l => M * horner M l + (a : Matrix ι ι ℚ)

theorem aeval_eq (M : Matrix ι ι ℚ) (l : List ℤ) :
    Polynomial.aeval M ((Enumerate.polynomial l).map (algebraMap ℤ ℚ)) =
      horner M l := by
  induction l with
  | nil => simp [Enumerate.polynomial, horner]
  | cons a l ih =>
    have hcast : algebraMap ℤ ℚ a = (a : ℚ) := by
      simpa only [Int.cast_id] using map_intCast (algebraMap ℤ ℚ) a
    rw [Enumerate.polynomial, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_X, Polynomial.map_C, map_add, map_mul, Polynomial.aeval_X,
      Polynomial.aeval_C, ih, horner, hcast, map_intCast]

def hit (M : Matrix ι ι ℚ) (n : ℕ) : Bool :=
  (Enumerate.candidate n).any (fun a => decide (a ≠ 0)) &&
    decide (horner M (Enumerate.candidate n) = 0)

theorem hit_iff (M : Matrix ι ι ℚ) (n : ℕ) :
    hit M n = true ↔ Enumerate.polynomial (Enumerate.candidate n) ≠ 0 ∧
      horner M (Enumerate.candidate n) = 0 := by
  simp [hit, Enumerate.poly_ne_zero, List.any_eq_true]

theorem exists_hit (M : Matrix ι ι ℚ) : ∃ n, hit M n = true := by
  let f := IsLocalization.integerNormalization (nonZeroDivisors ℤ) M.charpoly
  have hf : f ≠ 0 := by
    intro hz
    exact M.charpoly_monic.ne_zero (IsFractionRing.integerNormalization_eq_zero_iff.mp hz)
  have he : Polynomial.aeval M (f.map (algebraMap ℤ ℚ)) = 0 := by
    obtain ⟨b, _, hb⟩ :=
      IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) M.charpoly
    unfold f
    rw [hb, zsmul_eq_mul, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  obtain ⟨l, hl⟩ := Enumerate.list_of_polynomial f.natDegree f le_rfl
  refine ⟨Encodable.encode l, (hit_iff M _).mpr ?_⟩
  have hc : Enumerate.candidate (Encodable.encode l) = l := by simp [Enumerate.candidate]
  rw [hc, ← aeval_eq, hl]
  exact ⟨hf, he⟩

def find (M : Matrix ι ι ℚ) : List ℤ :=
  Enumerate.candidate (Nat.find (exists_hit M))

theorem find_ne (M : Matrix ι ι ℚ) : Enumerate.polynomial (find M) ≠ 0 :=
  ((hit_iff M _).mp (Nat.find_spec (exists_hit M))).1

theorem find_zero (M : Matrix ι ι ℚ) : horner M (find M) = 0 :=
  ((hit_iff M _).mp (Nat.find_spec (exists_hit M))).2

end Q472.Arithmetic.MatrixSearch
