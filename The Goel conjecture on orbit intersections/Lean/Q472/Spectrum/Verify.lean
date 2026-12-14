import Mathlib

/-!
Executable checks for the primary components of one orbit branch.
The input supplies a matrix, a finite list of active roots and a vector and
terminal index per root. The power test uses a supplied exponent. Its ability
to detect every torsion ratio is a separate number field input.
-/

namespace Q472.Spectrum.Verify

variable {K ι : Type*} [Field K] [DecidableEq K] [Fintype ι] [DecidableEq ι]

/-- Repeated action of the shifted matrix on one vector. -/
def chain (A : Matrix ι ι K) (a : K) (v : ι → K) : ℕ → (ι → K)
  | 0 => v
  | n + 1 =>
    let w := chain A a v n
    A.mulVec w - a • w

theorem chain_eq (A : Matrix ι ι K) (a : K) (v : ι → K) (n : ℕ) :
    chain A a v n = ((A.toLin' - a • 1) ^ n) v := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, ih, pow_succ'] <;> rfl

/-- A component must have precisely the supplied terminal index. -/
def check (A : Matrix ι ι K) (z : ι → K) (s : Finset K)
    (x : K → ι → K) (d : K → ℕ) : Bool :=
  decide (z = (∑ a ∈ s, x a) ∧ ∀ a ∈ s, a ≠ 0 ∧
    chain A a (x a) (d a) ≠ 0 ∧ chain A a (x a) (d a + 1) = 0)

theorem check_iff (A : Matrix ι ι K) (z : ι → K) (s : Finset K)
    (x : K → ι → K) (d : K → ℕ) :
    check A z s x d = true ↔
      (z = (∑ a ∈ s, x a) ∧ ∀ a ∈ s, a ≠ 0 ∧
        ((A.toLin' - a • 1) ^ d a) (x a) ≠ 0 ∧
        ((A.toLin' - a • 1) ^ (d a + 1)) (x a) = 0) := by
  simp only [check, decide_eq_true_eq, chain_eq]

/-- Test separation of the roots after powering, allowing the root one. -/
def checkPowers (s : Finset K) (N : ℕ) : Bool :=
  decide ((∀ a ∈ s, a ^ N = 1 → a = 1) ∧
    ∀ a ∈ s, ∀ b ∈ s, a ^ N = b ^ N → a = b)

theorem checkPowers_iff (s : Finset K) (N : ℕ) :
    checkPowers s N = true ↔
      (∀ a ∈ s, a ^ N = 1 → a = 1) ∧
      Set.InjOn (fun a : K => a ^ N) (↑s : Set K) := by
  rw [checkPowers, decide_eq_true_eq]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h a ha b hb
    exact h a ha b hb
  · intro h a ha b hb
    exact h ha hb

end Q472.Spectrum.Verify
