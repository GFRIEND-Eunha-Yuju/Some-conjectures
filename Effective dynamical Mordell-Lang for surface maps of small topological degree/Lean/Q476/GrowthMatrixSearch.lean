import Mathlib

namespace Q476.Growth

variable {r : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- The two integer matrices generate the same column lattice. -/
def SquarePresentation (G : Matrix (Fin r) I ℤ) (A : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∃ (P : Matrix I (Fin r) ℤ) (Q : Matrix (Fin r) I ℤ), G * P = A ∧ A * Q = G

/-- Search for the two change-of-generators matrices. Each trial computes
    the candidate square matrix directly as the product G * P. -/
def searchSquare [Encodable I] (G : Matrix (Fin r) I ℤ)
    (h : ∃ A, SquarePresentation G A) : {A // SquarePresentation G A} :=
  let test : (I → Fin r → ℤ) × (Fin r → I → ℤ) → Prop :=
    fun pair => (G * Matrix.of pair.1) * Matrix.of pair.2 = G
  letI : DecidablePred test := fun _ => by
    unfold test
    infer_instance
  have succeeds : ∃ pair, test pair := by
    obtain ⟨A, P, Q, forward, backward⟩ := h
    refine ⟨(fun i j => P i j, fun i j => Q i j), ?_⟩
    change (G * P) * Q = G
    rw [forward, backward]
  let pair := Encodable.choose succeeds
  ⟨G * Matrix.of pair.1, Matrix.of pair.1, Matrix.of pair.2, rfl,
    Encodable.choose_spec succeeds⟩

end Q476.Growth
