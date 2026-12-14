import Mathlib

/-!
# Q472. Integer matrices for the augmented branches

The extra coordinate occupies index zero. The two orbits use the same
coordinate map, so equality can be tested after applying their matrix powers.
-/

namespace Q472.Presentation.Matrices

variable {s : ℕ}

def pack (x : (Fin s → ℤ) × ℤ) : Fin (s + 1) → ℤ :=
  Fin.cons x.2 x.1

def unpack (v : Fin (s + 1) → ℤ) : (Fin s → ℤ) × ℤ :=
  (fun i => v i.succ, v 0)

theorem unpack_pack (x : (Fin s → ℤ) × ℤ) : unpack (pack x) = x := by
  apply Prod.ext
  · funext i
    simp [unpack, pack]
  · simp [unpack, pack]

theorem pack_unpack (v : Fin (s + 1) → ℤ) : pack (unpack v) = v := by
  funext i
  cases i using Fin.cases with
  | zero => simp [pack, unpack]
  | succ j => simp [pack, unpack]

theorem pack_injective : Function.Injective (pack (s := s)) := by
  intro x y h
  simpa only [unpack_pack] using congrArg unpack h

variable (A : ((Fin s → ℤ) × ℤ) →+ ((Fin s → ℤ) × ℤ))

private def action : (Fin (s + 1) → ℤ) →+ (Fin (s + 1) → ℤ) where
  toFun v := pack (A (unpack v))
  map_zero' := by
    change pack (A 0) = 0
    rw [map_zero]
    funext i
    cases i using Fin.cases with
    | zero => simp [pack]
    | succ j => simp [pack]
  map_add' v w := by
    change pack (A (unpack v + unpack w)) = pack (A (unpack v)) + pack (A (unpack w))
    rw [map_add]
    funext i
    cases i using Fin.cases with
    | zero => simp [pack]
    | succ j => simp [pack]

/-- Column j is the image of the j-th standard basis vector. -/
def matrix : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ :=
  Matrix.of fun i j => action A (Pi.single j (1 : ℤ)) i

private theorem matrix_action (v : Fin (s + 1) → ℤ) :
    (matrix A).mulVec v = action A v := by
  have expand : v = ∑ j : Fin (s + 1), v j • (Pi.single j (1 : ℤ) : Fin (s + 1) → ℤ) := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  have image : action A v = ∑ j : Fin (s + 1), v j • action A (Pi.single j (1 : ℤ)) := by
    simpa only [map_sum, map_zsmul] using congrArg (action A) expand
  rw [image]
  funext i
  rw [Finset.sum_apply]
  change (∑ j : Fin (s + 1), action A (Pi.single j (1 : ℤ)) i * v j) = _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Pi.smul_apply, zsmul_eq_mul, mul_comm]
  simp

theorem matrix_mulVec (x : (Fin s → ℤ) × ℤ) :
    (matrix A).mulVec (pack x) = pack (A x) := by
  rw [matrix_action]
  change pack (A (unpack (pack x))) = _
  rw [unpack_pack]

theorem iterate_matrix (x : (Fin s → ℤ) × ℤ) (n : ℕ) :
    (matrix A ^ n).mulVec (pack x) = pack (A^[n] x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, matrix_mulVec, ih, Function.iterate_succ_apply]

end Q472.Presentation.Matrices
