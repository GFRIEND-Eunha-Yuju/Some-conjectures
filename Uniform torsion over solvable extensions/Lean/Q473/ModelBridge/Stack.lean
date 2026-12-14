import Mathlib

/-! Stacking the split coordinates of a power of a simple factor. -/
namespace Q473.ModelBridge

variable {B K : Type} [Field K]

/-- Within each copy, stack the square matrices vertically. -/
def stackColumns (t m s : B → ℕ) :
    (∀ b, Fin (t b) → Fin (m b) → Matrix (Fin (s b)) (Fin (s b)) K) ≃ₗ[K]
      (∀ b, Fin (t b) → Matrix (Fin (m b) × Fin (s b)) (Fin (s b)) K) where
  toFun X b u := Matrix.of fun i k => X b u i.1 i.2 k
  invFun Y b u i := Matrix.of fun j k => Y b u (i, j) k
  left_inv X := by rfl
  right_inv Y := by rfl
  map_add' X Y := by rfl
  map_smul' a X := by rfl

theorem stackColumns_apply (t m s : B → ℕ)
    (X : ∀ b, Fin (t b) → Fin (m b) → Matrix (Fin (s b)) (Fin (s b)) K)
    (b : B) (u : Fin (t b)) (i : Fin (m b) × Fin (s b)) (k : Fin (s b)) :
    stackColumns t m s X b u i k = X b u i.1 i.2 k := rfl

/-- Flatten an endomorphism matrix whose entries are themselves matrices. -/
def flattenBlocks {m s : ℕ} (A : Matrix (Fin m) (Fin m) (Matrix (Fin s) (Fin s) K)) :
    Matrix (Fin m × Fin s) (Fin m × Fin s) K :=
  Matrix.of fun i j => A i.1 j.1 i.2 j.2

/-- The row index of the large matrix records a factor of the power
and a row within its split division algebra. -/
theorem stackColumns_mul (t m s : B → ℕ)
    (A : ∀ b, Matrix (Fin (m b)) (Fin (m b)) (Matrix (Fin (s b)) (Fin (s b)) K))
    (X : ∀ b, Fin (t b) → Fin (m b) → Matrix (Fin (s b)) (Fin (s b)) K)
    (b : B) (u : Fin (t b)) :
    stackColumns t m s (fun c r i => ∑ j, A c i j * X c r j) b u =
      flattenBlocks (A b) * stackColumns t m s X b u := by
  apply Matrix.ext
  intro i k
  simp only [stackColumns_apply, Matrix.sum_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, flattenBlocks, Matrix.of_apply]

end Q473.ModelBridge
