import Mathlib

namespace Q473.ModelBridge

variable {B : Type} [Fintype B] [DecidableEq B] {V : B → Type}
  [∀ b, AddCommGroup (V b)] [∀ b, Module ℚ (V b)]

theorem sum_factor_entries (m : B → ℕ) (x : ∀ b, Fin (m b) → V b) :
    (∑ c : B, ∑ j : Fin (m c),
      (Pi.single c (Pi.single j (x c j)) : ∀ b, Fin (m b) → V b)) = x := by
  funext b i
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · simp [Pi.single_apply]
  · intro c _ hc
    apply Finset.sum_eq_zero
    intro j _
    simp only [Pi.single_eq_of_ne hc.symm, Pi.zero_apply]
  · simp

theorem factor_entries {D : B → Type} [∀ b, DivisionRing (D b)]
    [∀ b, Module (D b) (V b)] (m : B → ℕ)
    (L : Module.End ℚ (∀ b, Fin (m b) → V b))
    (P : ∀ b, Matrix (Fin (m b)) (Fin (m b)) (D b))
    (hoff : ∀ (b c : B), b ≠ c → ∀ (i : Fin (m b)) (j : Fin (m c)) (v : V c),
      L (Pi.single c (Pi.single j v)) b i = 0)
    (hon : ∀ (b : B) (i j : Fin (m b)) (v : V b),
      L (Pi.single b (Pi.single j v)) b i = P b i j • v)
    (x : ∀ b, Fin (m b) → V b) (b : B) (i : Fin (m b)) :
    L x b i = ∑ j, P b i j • x b j := by
  refine (congrArg (fun y => L y b i) (sum_factor_entries m x).symm).trans ?_
  simp only [map_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single b]
  · exact Finset.sum_congr rfl fun j _ => hon b i j (x b j)
  · intro c _ hc
    exact Finset.sum_eq_zero fun j _ => hoff b c hc.symm i j (x c j)
  · simp

end Q473.ModelBridge
