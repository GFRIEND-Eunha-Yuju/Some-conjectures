import Mathlib
namespace EES
variable {V : Type}
def Fits (G : SimpleGraph V) (d : ℝ) : Prop :=
  ∃ x : V → ℝ, Function.Injective x ∧ ∀ u v, G.Adj u v → 1 ≤ |x u - x v| ∧ |x u - x v| ≤ d

def Fails (G : SimpleGraph V) (d : ℝ) : Prop :=
  (∀ δ : ℝ, d < δ → Fits G δ) ∧ ¬ Fits G d
end EES
