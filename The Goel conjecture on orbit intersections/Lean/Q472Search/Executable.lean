import Q472Search.ExecutableConfig
import Q472Search.Integer

/-! Executable prefix sum and integer envelope, with no external code input. -/

namespace Q472Search.Executable

private def accumulate (f : ℕ × ℕ → ℕ) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => accumulate f d k + f (k, d)

private theorem accumulate_eq (f g : ℕ × ℕ → ℕ) (h : ∀ i, f i = g i)
    (d k : ℕ) :
    accumulate f d k =
      Nat.rec (motive := fun _ => ℕ) 0 (fun j s => s + g (j, d)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [accumulate, ih, h]

/-- Uniform over every length at most n. The data are the length limit,
the field degree limit and the absolute value of the discriminant. -/
def envelope (n d D : ℕ) : ℕ :=
  accumulate run d (n + 1) * (1 + D + n)

theorem envelope_eq (n d D : ℕ) :
    envelope n d D = Q472Search.envelope n d D := by
  exact congrArg (fun z : ℕ => z * (1 + D + n)) (accumulate_eq run bound run_eq d (n + 1))

theorem envelope_ge {m n d D : ℕ} (h : m ≤ n) :
    run (m, d) * (1 + D + n) ≤ envelope n d D := by
  rw [envelope_eq, run_eq]
  exact Q472Search.envelope_ge h

end Q472Search.Executable
